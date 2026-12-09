/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# MiniC parser (printer validation)

A recursive-descent parser for exactly the C subset produced by
`LeanHPC.C.Print`.  It is used for *translation validation of the printer*:
the code generator checks `parseFunc (printFunc f) = .ok f` for every emitted
function, so a printer bug can only go unnoticed if the parser has a matching
bug.  The parser is executable code, not part of any proof; it is listed in the
trusted computing base together with the printer (see `docs/TCB.md`).
-/
import LeanHPC.C.Syntax

namespace LeanHPC.C.Parse

open Vec

inductive Tok where
  | ident (s : String)
  /-- decimal literal with an optional `u` suffix -/
  | num (n : Nat) (u : Bool)
  | sym (s : String)
  deriving DecidableEq, Repr, Inhabited

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Two-character symbols (checked before one-character ones). -/
def syms2 : List String := ["==", "!=", "<=", ">=", "<<", ">>"]
def syms1 : List Char := ['(', ')', '[', ']', '{', '}', ';', ',', '?', ':', '=', '<', '>', '+', '-',
  '*', '/', '%', '&', '|', '^', '~', '!']

partial def tokenize (cs : List Char) (acc : Array Tok) : Except String (Array Tok) :=
  match cs with
  | [] => .ok acc
  | c :: rest =>
    if c.isWhitespace then tokenize rest acc
    else if isIdStart c then
      let id := (c :: rest).takeWhile isIdChar
      tokenize ((c :: rest).drop id.length) (acc.push (.ident (String.ofList id)))
    else if c.isDigit then
      let ds := (c :: rest).takeWhile Char.isDigit
      let rest' := (c :: rest).drop ds.length
      let n := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0
      match rest' with
      | 'u' :: r => tokenize r (acc.push (.num n true))
      | _ => tokenize rest' (acc.push (.num n false))
    else
      match rest with
      | d :: rest2 =>
        let two := String.ofList [c, d]
        if syms2.contains two then tokenize rest2 (acc.push (.sym two))
        else if syms1.contains c then tokenize rest (acc.push (.sym (String.ofList [c])))
        else .error s!"unexpected character '{c}'"
      | [] =>
        if syms1.contains c then tokenize rest (acc.push (.sym (String.ofList [c])))
        else .error s!"unexpected character '{c}'"

abbrev P := StateT (List Tok) (Except String)

def peek : P (Option Tok) := do return (← get).head?
def next : P Tok := do
  match (← get) with
  | [] => throw "unexpected end of input"
  | t :: ts => set ts; return t
def expect (t : Tok) : P Unit := do
  let t' ← next
  if t' != t then throw s!"expected {repr t}, got {repr t'}"
def expectSym (s : String) : P Unit := expect (.sym s)
def ident : P String := do
  match (← next) with
  | .ident s => return s
  | t => throw s!"expected identifier, got {repr t}"
def number : P (Nat × Bool) := do
  match (← next) with
  | .num n u => return (n, u)
  | t => throw s!"expected number, got {repr t}"

def typeOfName : String → Option CIntTy
  | "uint8_t" => some .uchar | "uint16_t" => some .ushort | "int" => some .int
  | "uint32_t" => some .uint | "uint64_t" => some .ulong | _ => none

def binOpOfSym : String → Option CBinOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div | "%" => some .mod
  | "&" => some .band | "|" => some .bor | "^" => some .bxor | "<<" => some .shl | ">>" => some .shr
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le | ">" => some .gt
  | ">=" => some .ge | _ => none

def intTy : P CIntTy := do
  let s ← ident
  match typeOfName s with
  | some t => return t
  | none => throw s!"expected a type, got {s}"

partial def expr : P CExpr := do
  match (← next) with
  | .num n false => return .const .int n
  | .ident "UINT64_C" => do expectSym "("; let (n, _) ← number; expectSym ")"; return .const .ulong n
  | .ident "UINT32_C" => do expectSym "("; let (n, _) ← number; expectSym ")"; return .const .uint n
  | .ident x =>
    if (← peek) == some (.sym "[") then do
      let _ ← next; let i ← expr; expectSym "]"; return .index x i
    else if (← peek) == some (.sym "(") then do
      let _ ← next
      match BitOp.all.find? (·.name == x), VReduceOp.all.find? (·.name == x) with
      | some op, _ => do let e ← expr; expectSym ")"; return .call1 op e
      | none, some op => do let v ← ident; expectSym ")"; return .vred op v
      | none, none => throw s!"unknown scalar builtin {x}"
    else return .var x
  | .sym "(" => do
    match (← peek) with
    | some (.sym "-") => do let _ ← next; let e ← expr; expectSym ")"; return .unop .neg e
    | some (.sym "~") => do let _ ← next; let e ← expr; expectSym ")"; return .unop .bnot e
    | some (.sym "!") => do let _ ← next; let e ← expr; expectSym ")"; return .unop .lnot e
    | some (.sym "(") =>
      let ts ← get
      match ts with
      | _ :: .ident tn :: .sym ")" :: rest =>
        match typeOfName tn with
        | some t =>
          set rest
          -- type-exact constants `((uint8_t)Nu)` / `((uint16_t)Nu)`
          match rest with
          | .num n true :: .sym ")" :: rest' =>
            if t == .uchar || t == .ushort then do set rest'; return .const t n
            else throw "unexpected suffixed literal"
          | _ => do let e ← expr; expectSym ")"; return .cast t e
        | none => binOrCond
      | _ => binOrCond
    | _ => binOrCond
  | t => throw s!"unexpected token {repr t} in expression"
where
  binOrCond : P CExpr := do
    let a ← expr
    match (← next) with
    | .sym "?" => do
      let b ← expr; expectSym ":"; let c ← expr; expectSym ")"; return .cond a b c
    | .sym s =>
      match binOpOfSym s with
      | some op => do let b ← expr; expectSym ")"; return .binop op a b
      | none => throw s!"unexpected operator {s}"
    | t => throw s!"unexpected token {repr t}"

/-- Element type of a vector load/store builtin suffix. -/
def eltOfSuffix : String → Option CIntTy
  | "u8" => some .uchar | "u16" => some .ushort | "u32" => some .uint | "u64" => some .ulong | _ => none

partial def vexpr : P CVExpr := do
  let f ← ident
  if (← peek) != some (.sym "(") then return .var f
  let _ ← next
  if f.startsWith "lhpc_vload_" then
    match eltOfSuffix (f.drop 11).toString with
    | some elt => do let a ← ident; expectSym ","; let i ← expr; expectSym ")"; return .load elt a i
    | none => throw s!"unknown vector load {f}"
  match VSplatOp.all.find? (·.name == f) with
  | some op => do let e ← expr; expectSym ")"; return .splat op e
  | none =>
  match VUnOp.all.find? (·.name == f) with
  | some op => do let a ← vexpr; expectSym ")"; return .un op a
  | none =>
  match VBinOp.all.find? (·.name == f) with
  | some op => do let a ← vexpr; expectSym ","; let b ← vexpr; expectSym ")"; return .bin op a b
  | none =>
  match VTernOp.all.find? (·.name == f) with
  | some op => do
    let a ← vexpr; expectSym ","; let b ← vexpr; expectSym ","; let c ← vexpr; expectSym ")"
    return .tern op a b c
  | none => throw s!"unknown vector builtin {f}"

/-- An optional leading `if ((!b)) break;` of a loop body. -/
def brkPrefix : P (Option CExpr) := do
  let saved ← get
  if (← peek) != some (.ident "if") then return none
  let _ ← next
  expectSym "("; let e ← expr; expectSym ")"
  if (← peek) == some (.ident "break") then do
    let _ ← next; expectSym ";"
    match e with
    | .unop .lnot b => return some b
    | _ => throw "break condition must be printed as a negation"
  else do set saved; return none

/-- Fold a statement list the way the printer unfolds sequences. -/
def seqOf : List CStmt → CStmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqOf ss)

mutual
/-- A statement; `vs` are the declared vector variables. -/
partial def stmt (vs : List String) : P CStmt := do
  match (← next) with
  | .sym ";" => return .skip
  | .sym "{" => do let ss ← stmts vs; return seqOf ss
  | .ident "if" => do
    expectSym "("; let c ← expr; expectSym ")"
    expectSym "{"; let s₁ ← stmts vs
    expect (.ident "else")
    expectSym "{"; let s₂ ← stmts vs
    return .ifThenElse c (seqOf s₁) (seqOf s₂)
  | .ident "while" => do
    expectSym "("; let c ← expr; expectSym ")"
    expectSym "{"
    match (← brkPrefix) with
    | some b => do let s ← stmts vs; return .whileBrk c b (seqOf s)
    | none => do let s ← stmts vs; return .whileLoop c (seqOf s)
  | .ident "for" => do
    expectSym "("; let x ← ident; expectSym "="; let init ← expr; expectSym ";"
    let c ← expr; expectSym ";"
    let x' ← ident; expectSym "="; let step ← expr; expectSym ")"
    if x != x' then throw "for loop must update its own counter"
    expectSym "{"
    match (← brkPrefix) with
    | some b => do let s ← stmts vs; return .forBrk x init c step b (seqOf s)
    | none => do let s ← stmts vs; return .forLoop x init c step (seqOf s)
  | .ident x =>
    if x.startsWith "lhpc_vstore_" then
      match eltOfSuffix (x.drop 12).toString with
      | some elt => do
        expectSym "("; let a ← ident; expectSym ","; let i ← expr; expectSym ","
        let e ← vexpr; expectSym ")"; expectSym ";"
        return .vstore elt a i e
      | none => throw s!"unknown vector store {x}"
    else if vs.contains x then do
      expectSym "="; let e ← vexpr; expectSym ";"; return .vassign x e
    else
    match (← next) with
    | .sym "[" => do
      let i ← expr; expectSym "]"; expectSym "="; let e ← expr; expectSym ";"
      return .store x i e
    | .sym "=" => do let e ← expr; expectSym ";"; return .assign x e
    | t => throw s!"unexpected token {repr t} after {x}"
  | t => throw s!"unexpected token {repr t} at statement start"

/-- Statements up to (and consuming) the closing `}`. -/
partial def stmts (vs : List String) : P (List CStmt) := do
  if (← peek) == some (.sym "}") then do let _ ← next; return []
  else do
    let s ← stmt vs
    let ss ← stmts vs
    return s :: ss
end

def param : P (String × CType) := do
  let isConst ← do
    if (← peek) == some (.ident "const") then do let _ ← next; pure true else pure false
  let t ← intTy
  if (← peek) == some (.sym "*") then do
    let _ ← next
    match (← next) with
    | .ident "restrict" | .ident "__restrict__" => pure ()
    | t => throw s!"expected restrict qualifier, got {repr t}"
    let x ← ident
    return (x, .ptr t isConst)
  else
    if isConst then throw "const scalar parameters are not produced"
    let x ← ident
    return (x, .int t)

partial def params : P (List (String × CType)) := do
  if (← peek) == some (.ident "void") then do let _ ← next; expectSym ")"; return []
  let p ← param
  match (← next) with
  | .sym "," => do let ps ← params; return p :: ps
  | .sym ")" => return [p]
  | t => throw s!"unexpected token {repr t} in parameter list"

partial def locals : P (List (String × CIntTy)) := do
  match (← get) with
  | .ident tn :: .ident x :: .sym ";" :: rest =>
    match typeOfName tn with
    | some t => do set rest; let ls ← locals; return (x, t) :: ls
    | none => return []
  | _ => return []

partial def vlocals : P (List String) := do
  match (← get) with
  | .ident "simde__m256i" :: .ident x :: .sym ";" :: rest => do set rest; let ls ← vlocals; return x :: ls
  | _ => return []

partial def bodyStmts (vs : List String) : P (List CStmt) := do
  if (← peek) == some (.ident "return") then return []
  let s ← stmt vs
  let ss ← bodyStmts vs
  return s :: ss

def func : P CFunc := do
  let retTy ← intTy
  let name ← ident
  expectSym "("
  let ps ← params
  expectSym "{"
  let ls ← locals
  let vls ← vlocals
  let ss ← bodyStmts vls
  expect (.ident "return")
  let r ← expr
  expectSym ";"
  expectSym "}"
  return { name, params := ps, locals := ls, body := seqOf ss, ret := r, retTy, vlocals := vls }

/-- Parse a printed function definition (the whole input must be consumed). -/
def parseFunc (s : String) : Except String CFunc := do
  let toks ← tokenize s.toList #[]
  let (f, rest) ← func.run toks.toList
  if rest.isEmpty then return f else throw "trailing input after function"

end LeanHPC.C.Parse
