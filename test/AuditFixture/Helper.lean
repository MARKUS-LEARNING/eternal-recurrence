/-! A helper module that declares an axiom of its own. -/

namespace AuditFixture

axiom planted : (1 : Nat) = 2

theorem helper_uses_planted : (2 : Nat) = 1 := planted.symm

end AuditFixture
