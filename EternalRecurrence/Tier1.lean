import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import EternalRecurrence.Tier0

/-!
# Tier 1. Any finite world

Tier 0 worked with the concrete state space `Fin n`. Here the states can be any
finite type `α`, and the results say exactly *what shape* a history has:

* in general it looks like the Greek letter ρ: a tail that is walked once, then a loop
  that is walked forever (`eternal_recurrence_fintype`);
* if the rule is a bijection there is no tail, and *this very moment* returns
  (`this_very_moment_returns`);
* without bijectivity a moment can be lost for good (`transient_never_returns`).

Mathlib writes "apply `f` to `s`, `t` times" as `f^[t] s`.
-/

namespace EternalRecurrence

open Function

variable {α : Type*}

/-- Tier 0's `orbit` is the same thing as Mathlib's iterate `f^[t] s`. -/
theorem orbit_eq_iterate {α : Type} (f : α → α) (s : α) (t : ℕ) : orbit f s t = f^[t] s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ← ih]; rfl

/-- The pigeonhole step: among the moments `0, 1, …, card α` two show the same state. -/
theorem exists_first_repeat [Fintype α] (f : α → α) (s : α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ f^[i] s = f^[j] s := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card α + 1) => f^[t] s) (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, Nat.lt_succ_iff.mp j.isLt, he⟩
  · exact ⟨j, i, h, Nat.lt_succ_iff.mp i.isLt, he.symm⟩

/-- **Eternal recurrence in any finite deterministic world, with the exact shape of history.**

*Informal claim.* A world with finitely many states and a fixed rule eventually runs around
one loop forever, and the loop has at most as many steps as there are states.

*How the statement matches.* There is a time `N` (the end of the tail) and a period `p > 0`,
with `N + p ≤ card α`, such that two moments `a, b ≥ N` show the same state **exactly when**
they differ by a multiple of `p`. Read right to left, every late moment returns after each
multiple of `p`. Read left to right, those are the *only* returns, so any later return time is
divisible by `p`.

*Where it is narrower.* Moments before `N` are not claimed to return; see
`transient_never_returns` for why they cannot be. -/
theorem eternal_recurrence_fintype [Fintype α] (f : α → α) (s : α) :
    ∃ N p, 0 < p ∧ N + p ≤ Fintype.card α ∧
      ∀ a b, N ≤ a → N ≤ b → (f^[a] s = f^[b] s ↔ a ≡ b [MOD p]) := by
  obtain ⟨i, j, hij, hj, he⟩ := exists_first_repeat f s
  have hper : IsPeriodicPt f (j - i) (f^[i] s) := by
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact he.symm
  refine ⟨i, minimalPeriod f (f^[i] s), hper.minimalPeriod_pos (by omega), ?_, ?_⟩
  · have := hper.minimalPeriod_le (by omega)
    omega
  · intro a b ha hb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
    have hpos := hper.minimalPeriod_pos (by omega)
    rw [Nat.add_comm i a, Nat.add_comm i b, iterate_add_apply, iterate_add_apply,
      ← iterate_mod_minimalPeriod_eq, ← iterate_mod_minimalPeriod_eq (n := b),
      iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)]
    exact ⟨fun h => Nat.ModEq.add_right i h, fun h => Nat.ModEq.add_right_cancel' i h⟩

/-- The weaker, more familiar form: from some time on, every moment recurs after
`p, 2p, 3p, …` ticks. This is Tier 0's `eternal_recurrence` for an arbitrary finite type. -/
theorem eternal_recurrence_forever [Fintype α] (f : α → α) (s : α) :
    ∃ N p, 0 < p ∧ N + p ≤ Fintype.card α ∧ ∀ m, N ≤ m → ∀ r, f^[m + r * p] s = f^[m] s := by
  obtain ⟨N, p, hp, hle, h⟩ := eternal_recurrence_fintype f s
  exact ⟨N, p, hp, hle, fun m hm r => (h _ _ (by omega) hm).2 (by simp [Nat.ModEq])⟩

/-- **"This very moment returns."**

*Informal claim.* If the rule also runs backwards (no two pasts lead to the same present),
then the whole history repeats, starting with the very first moment.

*How the statement matches.* `Bijective f` says the rule is reversible. The conclusion holds
for every moment `m`, including `m = 0`, and for every number `r` of laps, with no waiting
time `N`.

*Where it is narrower.* Reversibility is an extra assumption. Nietzsche never states it. -/
theorem this_very_moment_returns [Fintype α] (f : α → α) (hf : Bijective f) (s : α) :
    ∃ p, 0 < p ∧ p ≤ Fintype.card α ∧ ∀ m r, f^[m + r * p] s = f^[m] s := by
  obtain ⟨N, p, hp, hle, h⟩ := eternal_recurrence_forever f s
  refine ⟨p, hp, by omega, fun m r => ?_⟩
  -- The claim holds `N` ticks later; a bijection lets us rewind those `N` ticks.
  apply hf.injective.iterate N
  rw [← iterate_add_apply, ← iterate_add_apply, ← Nat.add_assoc]
  exact h (N + m) (by omega) r

/-- In a finite world, reversibility is not just enough for every state to return: it is
exactly what is needed. -/
theorem every_state_returns_iff_bijective [Fintype α] (f : α → α) :
    (∀ s, ∃ p, 0 < p ∧ f^[p] s = s) ↔ Bijective f := by
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.mp fun s => ?_
    obtain ⟨p, hp, hs⟩ := h s
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨f^[q] s, by rw [← iterate_succ_apply' f q s]; exact hs⟩
  · intro hf s
    obtain ⟨p, hp, -, h⟩ := this_very_moment_returns f hf s
    exact ⟨p, hp, by simpa using h 0 1⟩

/-- **A moment that never comes back.** Two states, and a rule sending both to `true`.
Start at `false`: it is left at the first tick and never seen again, although the world is
finite and deterministic. So the bijectivity in `this_very_moment_returns` cannot be dropped. -/
theorem transient_never_returns :
    ∃ (f : Bool → Bool) (s : Bool), ¬ Bijective f ∧ ∀ t, 0 < t → f^[t] s ≠ s := by
  refine ⟨fun _ => true, false, fun h => ?_, fun t ht => ?_⟩
  · exact Bool.false_ne_true (h.injective rfl)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [iterate_succ_apply']
    simp

end EternalRecurrence
