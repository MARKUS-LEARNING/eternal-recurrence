/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import EternalRecurrence.Tier0

/-!
# Tier 1. Any finite world

Tier 0 worked with the concrete state space `Fin n`. Here the states can be any
finite type `α`, and the results say exactly *what shape* a history has:

* in general it looks like the Greek letter ρ: a tail whose moments never return, then a loop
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

/-- The pigeonhole step: among the moments `0, 1, …, card α` some two show the same state. -/
theorem exists_repeat [Fintype α] (f : α → α) (s : α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ f^[i] s = f^[j] s := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card α + 1) => f^[t] s) (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, Nat.lt_succ_iff.mp j.isLt, he⟩
  · exact ⟨j, i, h, Nat.lt_succ_iff.mp i.isLt, he.symm⟩

/-- **Eternal recurrence in any finite deterministic world, with the exact shape of history.**

*Informal claim.* A world with finitely many states and a fixed rule first runs through a tail of
moments that never come back, then around one loop forever. Tail and loop together take at most
as many steps as there are states.

*How the statement matches.* `N` is the length of the tail and `p > 0` the length of the loop.
1. Two moments `a, b ≥ N` show the same state **exactly when** they differ by a multiple of `p`.
   Read right to left: every late moment returns after each multiple of `p`. Read left to right:
   those are the *only* returns, so every later return time is divisible by `p`.
2. A moment `a < N` shows a state seen at no other moment, before or after.
3. `N + p ≤ card α`.

Part 2 makes `N` the true tail length, the smallest that works, and not just some time after
which the loop has begun.

*What it shows.* History in a finite world with a fixed rule is a tail followed by a loop, and late
moments match exactly when their times differ by a multiple of the loop length.
*What it does not show.* That the first moments return: without reversibility they need not
(`transient_never_returns`). Nothing about force or time; those come in `Argument.lean`.
*Hypotheses.* Finitely many states and one rule `f`: formal assumptions.
*Textual status.* The abstract core of the step in 11[202] from finitely many states to repetition.
The hypotheses are the model's, not quotations.
*Physical correspondence.* None claimed. -/
theorem eternal_recurrence_fintype [Fintype α] (f : α → α) (s : α) :
    ∃ N p, 0 < p ∧ N + p ≤ Fintype.card α ∧
      (∀ a b, N ≤ a → N ≤ b → (f^[a] s = f^[b] s ↔ a ≡ b [MOD p])) ∧
      (∀ a b, a < N → a ≠ b → f^[a] s ≠ f^[b] s) := by
  classical
  -- Some moment lies on a loop, by pigeonhole. Let `N` be the first such moment.
  have hex : ∃ n, f^[n] s ∈ periodicPts f := by
    obtain ⟨i, j, hij, -, he⟩ := exists_repeat f s
    refine ⟨i, j - i, by omega, ?_⟩
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact he.symm
  set N := Nat.find hex
  have hN : f^[N] s ∈ periodicPts f := Nat.find_spec hex
  set p := minimalPeriod f (f^[N] s)
  have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts hN
  -- Late moments: equal exactly when congruent mod `p`.
  have late : ∀ a b, N ≤ a → N ≤ b → (f^[a] s = f^[b] s ↔ a ≡ b [MOD p]) := by
    intro a b ha hb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Nat.add_comm N a, Nat.add_comm N b, iterate_add_apply, iterate_add_apply,
      ← iterate_mod_minimalPeriod_eq, ← iterate_mod_minimalPeriod_eq (n := b),
      iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)]
    exact ⟨fun h => Nat.ModEq.add_right N h, fun h => Nat.ModEq.add_right_cancel' N h⟩
  -- Early moments: a repeat would put an earlier moment on a loop.
  have early : ∀ a b, a < N → a ≠ b → f^[a] s ≠ f^[b] s := by
    intro a b ha hab he
    have onloop : ∀ x y, x < y → f^[x] s = f^[y] s → f^[x] s ∈ periodicPts f := by
      intro x y hxy hxy'
      refine ⟨y - x, by omega, ?_⟩
      rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hxy.le]
      exact hxy'.symm
    rcases lt_or_gt_of_ne hab with h | h
    · exact Nat.find_min hex ha (onloop a b h he)
    · exact Nat.find_min hex (h.trans ha) (onloop b a h he.symm)
  refine ⟨N, p, hp, ?_, late, early⟩
  -- The first `N + p` moments are all different, so there are at least `N + p` states.
  have hinj : Function.Injective (fun t : Fin (N + p) => f^[t] s) := by
    intro x y hxy
    by_contra hne
    have hne' : (x : ℕ) ≠ y := fun h => hne (Fin.ext h)
    by_cases hx : (x : ℕ) < N
    · exact early x y hx hne' hxy
    by_cases hy : (y : ℕ) < N
    · exact early y x hy hne'.symm hxy.symm
    have hmod := (late x y (by omega) (by omega)).1 hxy
    have hx' := x.isLt; have hy' := y.isLt
    have h1 : (x - N) + N ≡ (y - N) + N [MOD p] := by
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    have h2 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' N h1) (by omega) (by omega)
    omega
  simpa using Fintype.card_le_of_injective _ hinj

/-- The weaker, more familiar form: from some time on, every moment recurs after
`p, 2p, 3p, …` ticks. This is Tier 0's `eternal_recurrence` for an arbitrary finite type. -/
theorem eternal_recurrence_forever [Fintype α] (f : α → α) (s : α) :
    ∃ N p, 0 < p ∧ N + p ≤ Fintype.card α ∧ ∀ m, N ≤ m → ∀ r, f^[m + r * p] s = f^[m] s := by
  obtain ⟨N, p, hp, hle, h, -⟩ := eternal_recurrence_fintype f s
  exact ⟨N, p, hp, hle, fun m hm r => (h _ _ (by omega) hm).2 (by simp [Nat.ModEq])⟩

/-- **"This very moment returns."**

*Informal claim.* If the rule also runs backwards (no two pasts lead to the same present),
then the whole history repeats, starting with the very first moment.

*How the statement matches.* `Bijective f` says the rule is reversible. The conclusion holds
for every moment `m`, including `m = 0`, and for every number `r` of laps, with no waiting
time `N`.

*Where it is narrower.* Reversibility is an extra assumption. Nietzsche never states it.

*What it shows.* With a reversible rule every moment, the first included, comes back.
*What it does not show.* That Nietzsche's law is reversible. In `Argument.lean` the infinite past
does this work instead (`returns_backward_forever`).
*Hypotheses.* Finitely many states and a reversible rule: formal assumptions.
*Textual status.* Bears on 11[245]'s "vorwärts — und rückwärts" (forwards and backwards): here
reversibility gives the backward returns.
*Physical correspondence.* None claimed. -/
theorem this_very_moment_returns [Fintype α] (f : α → α) (hf : Bijective f) (s : α) :
    ∃ p, 0 < p ∧ p ≤ Fintype.card α ∧ ∀ m r, f^[m + r * p] s = f^[m] s := by
  obtain ⟨N, p, hp, hle, h⟩ := eternal_recurrence_forever f s
  refine ⟨p, hp, by omega, fun m r => ?_⟩
  -- The claim holds `N` ticks later; a bijection lets us rewind those `N` ticks.
  apply hf.injective.iterate N
  rw [← iterate_add_apply, ← iterate_add_apply, ← Nat.add_assoc]
  exact h (N + m) (by omega) r

/-- In a finite world, reversibility is not just enough for every state to return: it is
exactly what is needed.

*What it shows.* In a finite world, reversibility is exactly what makes every state return.
*What it does not show.* Anything about states the world never visits being excluded; it is stated
for every starting state.
*Hypotheses.* Finitely many states and one rule: formal assumptions.
*Textual status.* None: a lemma about finite rules.
*Physical correspondence.* None claimed. -/
theorem every_state_returns_iff_bijective [Finite α] (f : α → α) :
    (∀ s, ∃ p, 0 < p ∧ f^[p] s = s) ↔ Bijective f := by
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.mp fun s => ?_
    obtain ⟨p, hp, hs⟩ := h s
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨f^[q] s, by rw [← iterate_succ_apply' f q s]; exact hs⟩
  · intro hf s
    have := Fintype.ofFinite α
    obtain ⟨p, hp, -, h⟩ := this_very_moment_returns f hf s
    exact ⟨p, hp, by simpa using h 0 1⟩

/-- **A moment that never comes back.** Two states, and a rule sending both to `true`.
Start at `false`: it is left at the first tick and never seen again, although the world is
finite and deterministic. So the bijectivity in `this_very_moment_returns` cannot be dropped.

*What it shows.* Without reversibility, a moment can be lost for good even in a finite world.
*What it does not show.* That such a world contradicts Nietzsche: with an infinite past there is no
first moment (`Argument.lean`).
*Hypotheses.* None; a countermodel.
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem transient_never_returns :
    ∃ (f : Bool → Bool) (s : Bool), ¬ Bijective f ∧ ∀ t, 0 < t → f^[t] s ≠ s := by
  refine ⟨fun _ => true, false, fun h => ?_, fun t ht => ?_⟩
  · exact Bool.false_ne_true (h.injective rfl)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [iterate_succ_apply']
    simp

end EternalRecurrence
