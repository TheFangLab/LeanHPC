/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# MiniC pretty printer

The printer is designed so that the printed text has exactly one parse, and so
that this parse can be checked mechanically (`LeanHPC.C.Parse`):

* every compound expression is fully parenthesised, so C precedence and
  associativity never matter;
* every constant is spelled with its exact C type: `UINT64_C(n)`,
  `UINT32_C(n)`, `((uint16_t)nu)`, `((uint8_t)nu)`, and non-negative `int`
  literals `n` (negative `int` constants are printed as `(-n)`, which does not
  round-trip and is therefore rejected by the validator);
* a sequence whose left part is itself a sequence is printed as a nested block
  `{ … }`, so that block structure determines the AST exactly.
-/
import LeanHPC.C.Syntax

namespace LeanHPC.C

open Vec

def CUnOp.sym : CUnOp → String
  | .neg => "-" | .bnot => "~" | .lnot => "!"

def CBinOp.sym : CBinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .band => "&" | .bor => "|" | .bxor => "^" | .shl => "<<" | .shr => ">>"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- Type-exact spelling of an integer constant. -/
def printConst (t : CIntTy) (v : Int) : String :=
  match t with
  | .ulong => s!"UINT64_C({v})"
  | .uint => s!"UINT32_C({v})"
  | .ushort => s!"((uint16_t){v}u)"
  | .uchar => s!"((uint8_t){v}u)"
  | .int => if v < 0 then s!"(-{-v})" else s!"{v}"

def printExpr : CExpr → String
  | .const t v => printConst t v
  | .var x => x
  | .unop op e => s!"({op.sym}{printExpr e})"
  | .binop op a b => s!"({printExpr a} {op.sym} {printExpr b})"
  | .cast t e => s!"(({t.name}){printExpr e})"
  | .index a i => s!"{a}[{printExpr i}]"
  | .cond c a b => s!"({printExpr c} ? {printExpr a} : {printExpr b})"
  | .call1 op e => s!"{op.name}({printExpr e})"
  | .vred op x => s!"{op.name}({x})"

/-- Element-type suffix of the vector load/store builtins. -/
def CIntTy.vsuffix : CIntTy → String
  | .uchar => "u8" | .ushort => "u16" | .uint => "u32" | .ulong => "u64" | .int => "i32"

def printVExpr : CVExpr → String
  | .var x => x
  | .load elt a i => s!"lhpc_vload_{elt.vsuffix}({a}, {printExpr i})"
  | .splat op e => s!"{op.name}({printExpr e})"
  | .un op a => s!"{op.name}({printVExpr a})"
  | .bin op a b => s!"{op.name}({printVExpr a}, {printVExpr b})"
  | .tern op a b c => s!"{op.name}({printVExpr a}, {printVExpr b}, {printVExpr c})"

def indent (n : Nat) : String := String.ofList (List.replicate (2 * n) ' ')

/-- Print a statement as a list of lines (at indentation level `n`). -/
def printStmt (n : Nat) : CStmt → List String
  | .skip => [indent n ++ ";"]
  | .assign x e => [indent n ++ s!"{x} = {printExpr e};"]
  | .store a i e => [indent n ++ s!"{a}[{printExpr i}] = {printExpr e};"]
  | .seq s₁ s₂ =>
      let first := match s₁ with
        | .seq _ _ => [indent n ++ "{"] ++ printStmt (n + 1) s₁ ++ [indent n ++ "}"]
        | _ => printStmt n s₁
      first ++ printStmt n s₂
  | .ifThenElse c s₁ s₂ =>
      [indent n ++ s!"if ({printExpr c}) " ++ "{"] ++ printStmt (n + 1) s₁ ++
        [indent n ++ "} else {"] ++ printStmt (n + 1) s₂ ++ [indent n ++ "}"]
  | .whileLoop c s =>
      [indent n ++ s!"while ({printExpr c}) " ++ "{"] ++ printStmt (n + 1) s ++ [indent n ++ "}"]
  | .forLoop x init c step s =>
      [indent n ++ s!"for ({x} = {printExpr init}; {printExpr c}; {x} = {printExpr step}) " ++ "{"] ++
        printStmt (n + 1) s ++ [indent n ++ "}"]
  | .vassign x e => [indent n ++ s!"{x} = {printVExpr e};"]
  | .vstore elt a i e => [indent n ++ s!"lhpc_vstore_{elt.vsuffix}({a}, {printExpr i}, {printVExpr e});"]
  | .whileBrk c b s =>
      [indent n ++ s!"while ({printExpr c}) " ++ "{", indent (n + 1) ++ s!"if ({printExpr (.unop .lnot b)}) break;"] ++
        printStmt (n + 1) s ++ [indent n ++ "}"]
  | .forBrk x init c step b s =>
      [indent n ++ s!"for ({x} = {printExpr init}; {printExpr c}; {x} = {printExpr step}) " ++ "{",
       indent (n + 1) ++ s!"if ({printExpr (.unop .lnot b)}) break;"] ++
        printStmt (n + 1) s ++ [indent n ++ "}"]

def printCType : CType → String
  | .int t => t.name
  | .ptr elt c => (if c then "const " else "") ++ elt.name ++ " * __restrict__"
  | .m256i => "simde__m256i"

def printParam (p : String × CType) : String :=
  match p.2 with
  | .int t => s!"{t.name} {p.1}"
  | _ => s!"{printCType p.2} {p.1}"

/-- The function signature (without trailing `;` or body). -/
def printSignature (f : CFunc) : String :=
  let ps := if f.params.isEmpty then "void" else ", ".intercalate (f.params.map printParam)
  s!"{f.retTy.name} {f.name}({ps})"

/-- Print a function definition. -/
def printFunc (f : CFunc) : String :=
  let decls := f.locals.map (fun (x, t) => indent 1 ++ s!"{t.name} {x};") ++
    f.vlocals.map (fun x => indent 1 ++ s!"simde__m256i {x};")
  let lines := [printSignature f ++ " {"] ++ decls ++ printStmt 1 f.body ++
    [indent 1 ++ s!"return {printExpr f.ret};", "}"]
  "\n".intercalate lines ++ "\n"

end LeanHPC.C
