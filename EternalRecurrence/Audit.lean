/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Lean

/-!
# Axiom audit

`#print axioms` in `Axioms.lean` checks the headline theorems one by one. This file checks every
declaration at once.

**What is checked.** Every declaration (theorem, definition, structure, instance, and the
auxiliary declarations Lean generates for them) in every module whose name begins with a given
prefix. For each one, `Lean.collectAxioms` walks its **whole dependency closure**: every constant
it uses, every constant those use, and so on, through Mathlib and Lean's core library. It reports
every axiom met on the way.

**What passes.** Only Lean's three standard axioms:
* `propext`, propositional extensionality: equivalent propositions are equal;
* `Classical.choice`, the axiom of choice: one can pick an element from any nonempty type;
* `Quot.sound`, soundness of quotients: related elements become equal in a quotient.

**What it establishes.** That every declaration under the prefix depends only on these three
axioms. Not that the project uses no axioms: it uses these. Which modules are under the prefix is
checked separately: `scripts/check_module_coverage.py` fails unless every tracked source module,
and every source module on disk that git does not ignore, is imported here and at the root.

**What fails.** Anything else in any dependency closure: an axiom the project declares itself, an
axiom declared anywhere else and used indirectly, and `sorryAx`, which every `sorry` leaves
behind. `lake build --wfail` and `leanchecker` do not catch a declared axiom: both accept it as a
legitimate declaration. The fixtures in `test/AuditFixture` plant an axiom in one module and a
`sorry` in another and check that the audit catches both in a third module that only imports them.

**The audit trail.** `#write_axiom_report` writes each checked declaration with the axioms in its
closure to a file. `scripts/AxiomReport.lean` writes `docs/AxiomReport.txt`, and CI checks that the
committed report is current, so every change to what any declaration rests on shows up in review.
-/

namespace EternalRecurrence.Audit

open Lean Elab Command

/-- The three axioms every declaration may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every declaration from an imported module whose name begins with `pre`, and every
declaration of the current file whose own name begins with `pre`, sorted by name. -/
def declarationsUnder (pre : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut names : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if pre.isPrefixOf env.header.moduleNames[i] then
      names := names ++ (env.header.moduleData[i]!).constNames
  for (n, _) in env.constants.map₂.toList do
    if pre.isPrefixOf n then names := names.push n
  return names.qsort Name.lt

/-- Each declaration under `pre` with the axioms in its dependency closure, sorted by name. -/
def axiomsUnder (pre : Name) : CommandElabM (Array (Name × Array Name)) := do
  let names ← declarationsUnder pre
  names.mapM fun n => do
    let ax ← collectAxioms n
    return (n, ax.qsort Name.lt)

/-- Fail unless every declaration under `pre` depends only on `allowedAxioms`. -/
def audit (pre : Name) : CommandElabM Unit := do
  let entries ← axiomsUnder pre
  if entries.isEmpty then throwError "axiom audit: no declarations under {pre}"
  let bad := entries.filterMap fun (n, ax) =>
    let extra := ax.filter (fun a => !allowedAxioms.contains a)
    if extra.isEmpty then none else some m!"{n}: {extra.toList}"
  unless bad.isEmpty do
    let listing := MessageData.joinSep bad.toList Format.line
    throwError "axioms outside the allowlist under {pre}:{indentD listing}"
  logInfo m!"axiom audit: all {entries.size} declarations under {pre} use only {allowedAxioms}"

/-- `#audit_axioms` audits every `EternalRecurrence` module. -/
elab "#audit_axioms" : command => audit `EternalRecurrence

/-- `#audit_axioms_in M` audits the modules whose names begin with `M`. -/
elab "#audit_axioms_in " pre:ident : command => audit pre.getId

/-- `#write_axiom_report "path"` writes every `EternalRecurrence` declaration, one per line, with
the axioms in its dependency closure. -/
elab "#write_axiom_report " path:str : command => do
  let entries ← axiomsUnder `EternalRecurrence
  let header := s!"# Axiom report\n# Allowed: {allowedAxioms}\n# Declarations: {entries.size}\n"
  let body := entries.foldl (init := "") fun acc (n, ax) =>
    acc ++ s!"{n} : {ax.toList}\n"
  IO.FS.writeFile path.getString (header ++ body)

end EternalRecurrence.Audit
