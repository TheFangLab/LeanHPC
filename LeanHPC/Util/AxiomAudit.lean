/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

Axiom audit command.

`#assert_axioms foo bar` fails (as an elaboration error, hence a build error)
unless every listed constant depends only on Lean's three standard axioms
`propext`, `Classical.choice` and `Quot.sound`.  In particular it rejects any
dependency on `sorryAx` (i.e. `sorry`/`admit`), on `Lean.ofReduceBool`
(`native_decide`) and on any user-declared `axiom`.

The audit file `LeanHPC/Audit.lean` applies this command to every headline
theorem of the project, so `lake build` itself certifies the audit.
-/
import Lean

namespace LeanHPC.Util

open Lean Elab Command

/-- The axioms that the trusted base of Lean-HPC is allowed to use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#assert_axioms c₁ c₂ …` : check that each constant uses only standard axioms. -/
syntax (name := assertAxioms) "#assert_axioms " (ppSpace ident)+ : command

@[command_elab assertAxioms]
def elabAssertAxioms : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  for id in ids do
    let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← liftCoreM <| collectAxioms declName
    let bad := axioms.filter (fun a => !allowedAxioms.contains a)
    if bad.isEmpty then
      logInfo m!"{declName}: axioms ⊆ \{propext, Classical.choice, Quot.sound}: {axioms.toList}"
    else
      throwErrorAt id m!"axiom audit FAILED for {declName}: non-standard axioms {bad.toList}"

end LeanHPC.Util
