import EternalRecurrence.Audit
import AuditFixture.Downstream

/-!
# The axiom audit catches what it must

`Downstream` declares no axiom and writes no `sorry`; it only imports a module that declares an
axiom and a module with an unfinished proof. Auditing `Downstream` alone must still report both,
through the dependency closure, and must pass `downstream_clean`. `#guard_msgs` makes that a
test: if the audit stopped catching either, this file would fail to build.
-/

/--
error: axioms outside the allowlist under AuditFixture.Downstream:
  AuditFixture.downstream_axiom: [AuditFixture.planted]
  AuditFixture.downstream_sorry: [sorryAx]
-/
#guard_msgs in
#audit_axioms_in AuditFixture.Downstream
