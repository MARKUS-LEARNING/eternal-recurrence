import AuditFixture.Helper
import AuditFixture.Unfinished

/-! A module that declares no axiom and writes no `sorry`, but depends on both. -/

namespace AuditFixture

theorem downstream_axiom : (2 : Nat) = 1 := helper_uses_planted

theorem downstream_sorry : (4 : Nat) = 3 := unfinished.symm

theorem downstream_clean : (1 : Nat) = 1 := rfl

end AuditFixture
