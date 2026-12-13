import EternalRecurrence
import EternalRecurrence.Audit

/-! Writes `docs/AxiomReport.txt`: every `EternalRecurrence` declaration with the axioms in its
dependency closure. Run from the repository root:

    lake env lean scripts/AxiomReport.lean

CI runs it and fails if the committed report differs. -/

#write_axiom_report "docs/AxiomReport.txt"
