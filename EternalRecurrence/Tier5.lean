/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic

/-!
# Tier 5. Quantum recurrence, finite-dimensional case

In quantum mechanics the state of a system is a vector `ψ`, and time acts on it by
`ψ ↦ exp(-i t H) ψ`, where `H` (the *Hamiltonian*) is the self-adjoint operator of energy, in
units where `ħ = 1`. Bocchieri and Loinger (1957) showed that when the energy levels are
discrete, the state returns arbitrarily close to where it began.

This file proves the case of a finite-dimensional state space. Physically, each energy level is a
wheel turning at its own speed, so this is Simmel's machine once more (see
`docs/QuantumRecurrence.md`). The proof does not use wheels. It takes a shorter route: the
evolution operators are unitary, the unitary operators form a compact group, and in a compact
group the powers of any element come back near the identity infinitely often.
-/

namespace EternalRecurrence

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A finite-dimensional space is complete, so callers need not say so. -/
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- The evolution operator `exp(-i t H)`. -/
noncomputable def evolve (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • H)

omit [FiniteDimensional ℂ E] in
/-- Evolving for `n` periods of length `τ` is the same as evolving for `τ`, `n` times over. -/
theorem evolve_nat_mul [CompleteSpace E] (H : E →L[ℂ] E) (τ : ℝ) (n : ℕ) :
    evolve H (n * τ) = evolve H τ ^ n := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [evolve, evolve, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
/-- Evolution is unitary: it preserves lengths and angles, hence total probability. -/
theorem evolve_mem_unitary [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    evolve H t ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
  rw [star_smul, hH.star_eq, ← neg_smul]
  congr 1
  simp

/-- In finite dimension the unitary operators form a compact space: closed and bounded. -/
theorem compactSpace_unitary : CompactSpace (unitary (E →L[ℂ] E)) := by
  have : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_unitary
  · refine (Metric.isBounded_closedBall (x := (0 : E →L[ℂ] E)) (r := 1)).subset fun U hU => ?_
    rw [mem_closedBall_zero_iff]
    rcases subsingleton_or_nontrivial (E →L[ℂ] E) with _ | _
    · simp [Subsingleton.elim U 0]
    · exact (CStarRing.norm_of_mem_unitary hU).le

/-- **Quantum recurrence, finite-dimensional case.**

*Informal claim.* A quantum system whose space of states is finite-dimensional (so it has finitely
many energy levels) returns arbitrarily close to
its starting state, infinitely often.

*How the statement matches.* `H` is the energy operator. For each initial state `ψ`, each
tolerance `ε` and each clock tick `τ`, there are infinitely many whole numbers `n` such that
after time `n * τ` the state is within `ε` of `ψ`.

*Where it is narrower.* The state space is finite-dimensional. The theorem of 1957 allows
infinitely many discrete levels.

*What it shows.* Quantum recurrence for finitely many energy levels.
*What it does not show.* Finitely many states: a finite-dimensional Hilbert space still has a
continuum of possible states, so this is approximate return, not Nietzsche's exact return. The
infinite-dimensional case (Bocchieri and Loinger, 1957) is not formalized.
*Hypotheses.* A finite-dimensional Hilbert space and a self-adjoint Hamiltonian (formal assumptions,
not Nietzsche's).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* Established physics: a closed quantum system whose state space is
finite-dimensional evolves by `exp(-iHt)`; this is that evolution. -/
theorem quantum_recurrence {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ : E)
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, ‖evolve H (n * τ) ψ - ψ‖ < ε := by
  have := compactSpace_unitary (E := E)
  let U : unitary (E →L[ℂ] E) := ⟨evolve H τ, evolve_mem_unitary hH τ⟩
  have hcont : Continuous fun V : unitary (E →L[ℂ] E) => ‖(V : E →L[ℂ] E) ψ - ψ‖ := by
    fun_prop
  have hone : ‖((1 : unitary (E →L[ℂ] E)) : E →L[ℂ] E) ψ - ψ‖ < ε := by simpa using hε
  have hnear := hcont.continuousAt.eventually_lt continuousAt_const hone
  refine ((mapClusterPt_one_atTop_pow U).frequently hnear).mono fun n hn => ?_
  rw [evolve_nat_mul]
  simpa [U] using hn

end EternalRecurrence
