/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import EternalRecurrence.Argument

/-!
# Equilibrium: standstill, macroscopic equilibrium, and a final state

Nietzsche argues that the world never reaches an equilibrium. This file asks what that claim can
mean, keeps the candidate meanings apart, and proves exactly what his premises give for each. It
does not settle which meaning he intended: that is an interpretive question, and the evidence
below points both ways.

## Three concepts, kept distinct

* **Mechanical standstill** (`StandstillFrom`): from some moment on, the complete arrangement
  stops changing. This is the negation of `NeverAtRest` from that moment on.
* **Macroscopic equilibrium** (`PermanentFrom` applied to a macroscopic condition `E`): from some
  moment on, a specified condition of the whole holds, such as "the temperature is uniform". The
  arrangement underneath may keep changing. The heat death of thermodynamics, in William
  Thomson's (Lord Kelvin's) sense, is of this kind: temperature differences vanish and no
  mechanical work can be extracted, while the molecules keep moving.
* **The final state Nietzsche argues against.** Which of these, if either, is his target is not
  decided here. `PermanentFrom` is stated for an arbitrary condition `P` of the complete
  arrangement, so standstill (`P` is "being this one arrangement", `standstill_is_permanent`) and
  macroscopic equilibrium (`P` is `E`) are both instances, and every theorem below holds for each.

## The textual evidence

Translations are this project's own. Confidence: *direct* (he says it), *inference* (a reasonable
reading), *contested* (the passages pull different ways).

* **11[148]** (1881), *direct*. "Die Welt der Kräfte kommt also nie in ein Gleichgewicht, sie hat
  nie einen Augenblick der Ruhe" (the world of forces never reaches an equilibrium, it never has a
  moment of rest). Equilibrium is tied to rest: the narrow reading.
* **11[190]** (1881), *direct*. "Folglich auch kein Stillstand der Kraft überhaupt" (consequently
  no standstill of force at all). Equilibrium is tied to standstill.
* **11[150]** (1881), *inference*. "wir nennen das „Todte“ das Bewegungslose! Als ob es etwas
  Bewegungsloses gäbe!" (we call the "dead" the motionless! As if there were anything
  motionless!). The dead is not the motionless, so a dead world need not be a standstill.
* **14[188]** (1888), *inference*. "einen Gleichgewichtszustand … oder … irgend ein Ziel …, das die
  Dauer, die Unveränderlichkeit, das Ein-für-alle-Mal in sich schlösse" (a state of equilibrium …
  or any goal that would include duration, unchangeability, the once-for-all); the same note names
  "Thompson". A broader target, any condition reached once for all: the broad reading.
* **11[245]** (1881), *direct*. "Der augenblickliche Zustand widerspricht der Annahme" (the present
  state contradicts the assumption). The present-state premise of
  `no_permanent_equilibrium_from_non_equilibrium`.

So the 1881 notes tie equilibrium to standstill, 11[150] denies that anything is motionless, and the
later 14[188] widens the target. Whether that target includes Thomson's macroscopic equilibrium is
*contested*.

## What is proved

* `never_at_rest_compatible_with_equilibrium`: all six premises and the whole conclusion of
  `nietzsche_argument` hold in a world whose temperature never changes. So `NeverAtRest` by itself
  cannot tell macroscopic equilibrium from standstill. That is all it shows: not that his
  argument fails against Thomson, nor that it succeeds.
* `state_condition_always_of_permanent`: in a world with a great year, a condition *of the
  complete arrangement* that holds from some moment on holds at every moment. It is stated for
  conditions of the state only; it is false for arbitrary claims about time.
* `no_permanent_equilibrium_from_non_equilibrium`: under the first five premises, a condition of
  the complete arrangement that fails now is never established for good. The chain is explicit:
  premises 1 and 2 give finitely many states (`finite_states_of_force`); with the law and the
  infinite past, a great year (`great_year_of_finite_states`); with the infinite future, on all of
  time (`great_year_of_first_five`); then `state_condition_always_of_permanent`.
* Countermodels, one for each premise of that theorem (`permanent_equilibrium_without_…`).
* `observable_great_year`, `observable_great_year_without_micro`: if the arrangements return, so
  does every quantity read off them; the converse fails.

## What is not claimed

Nothing here says that thermodynamic heat death is physically impossible. That would need premises
about our universe that the model does not contain: that it has finitely many arrangements, a law
and an infinite past. Even granted those, a great year could be far longer than any time that
matters to thermodynamics. And the approximate recurrence of Tier 3, Poincaré's, is not the exact
great year these theorems use: it does not give `state_condition_always_of_permanent`.

The answers behind `state_condition_always_of_permanent` and
`no_permanent_equilibrium_from_non_equilibrium` (what a condition holding forever after says about
every earlier moment, and what the present then says) were worked out by MARKUS-LEARNING and
formalized with Claude.
-/

namespace EternalRecurrence.Equilibrium

open EternalRecurrence.Argument

variable {S : Type*}

/-! ## The concepts -/

/-- **Mechanical standstill from `t₀`.** From `t₀` on, the complete arrangement no longer
changes. -/
def StandstillFrom (T : Set ℤ) (w : ℤ → S) (t₀ : ℤ) : Prop :=
  ∀ t ∈ T, t₀ ≤ t → w t = w t₀

/-- **A condition holding permanently from `t₀`.** `P` is a condition of the complete
arrangement: a macroscopic one such as uniform temperature, or any other. -/
def PermanentFrom (T : Set ℤ) (w : ℤ → S) (P : S → Prop) (t₀ : ℤ) : Prop :=
  ∀ t ∈ T, t₀ ≤ t → P (w t)

/-- **Standstill is one permanent condition among others:** being the one arrangement reached at
`t₀`. -/
theorem standstill_is_permanent {T : Set ℤ} {w : ℤ → S} {t₀ : ℤ} (h : StandstillFrom T w t₀) :
    PermanentFrom T w (· = w t₀) t₀ :=
  h

/-! ## Motion does not distinguish equilibrium from standstill -/

/-- **Never at rest, and in equilibrium throughout.** There is a world in which all six of
Nietzsche's premises and his whole conclusion hold, including `NeverAtRest`, while a macroscopic
quantity, its temperature, is the same at every moment.

*How it matches.* The world is that of `premises_consistent`; each of its states has the same
temperature, as when molecules trade places without the whole growing hotter or colder.
*What it shows.* Only that `NeverAtRest`, a claim about the complete arrangement, cannot by itself
distinguish a macroscopic equilibrium from a standstill. It does not show that Nietzsche's
argument fails against Thomson, nor that it succeeds. -/
theorem never_at_rest_compatible_with_equilibrium :
    ∃ (T : Set ℤ) (w : ℤ → Fin 3) (force temperature : Fin 3 → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ Recurrence T w ∧
      ∀ t ∈ T, temperature (w t) = temperature (w 0) := by
  obtain ⟨T, w, force, h1, h2, h3, h4, h5, h6, -⟩ := Argument.possible_states_need_not_occur
  exact ⟨T, w, force, fun _ => 0, h1, h2, h3, h4, h5, h6,
    nietzsche_argument h1 h2 h3 h4 h5 h6, fun _ _ => rfl⟩

/-! ## Recurrence rules out a permanent condition reached from its absence -/

/-- **A permanent condition of the state, in a world with a great year, always held.** If the
world has a great year on all of time and a condition `P` of the complete arrangement holds from
`t₀` on, then `P` holds at every moment. Each earlier moment comes round again after `t₀`,
carrying its arrangement with it.

*Where it is narrower.* `P` is a condition of the arrangement at a moment, `P (w t)`. The
statement is false for arbitrary claims about time, such as "the time is later than `t₀`". -/
theorem state_condition_always_of_permanent {w : ℤ → S} {P : S → Prop}
    (hgy : GreatYear Set.univ w) {t₀ : ℤ} (hperm : PermanentFrom Set.univ w P t₀) (t : ℤ) :
    P (w t) := by
  obtain ⟨p, hp, hret⟩ := hgy
  have hper : Function.Periodic w p := fun u => hret u trivial trivial
  set k := (t₀ - t).toNat
  rw [← hper.nat_mul k t]
  apply hperm _ trivial
  have h1 : t₀ - t ≤ (k : ℤ) := Int.self_le_toNat _
  have h2 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  nlinarith

/-- **The first five premises give a great year on all of time.** Premises 1 and 2 give finitely
many states (`finite_states_of_force`), premise 5 and the infinite past a great year
(`great_year_of_finite_states`), and the infinite past and future make every moment exist
(`all_of_time`). Premise 6 is not used. -/
theorem great_year_of_first_five {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_det : Deterministic T w)
    {now : ℤ} (hnow : now ∈ T) : GreatYear Set.univ w := by
  have hT := all_of_time h_past h_future hnow
  obtain ⟨p, hp, hret⟩ :=
    great_year_of_finite_states h_past h_det (finite_states_of_force h_force h_arr)
  exact ⟨p, hp, fun u _ _ => hret u (hT u) (hT _)⟩

/-- **No permanent equilibrium reached from non-equilibrium.** Under Nietzsche's first five
premises, a condition of the complete arrangement that fails at some moment, now, is never
established for good.

*How it matches.* The present-state premise is 11[245]'s "Der augenblickliche Zustand widerspricht
der Annahme", and 14[188]'s "Aber er ist nicht erreicht" (but it has not been reached). `P` can be
a standstill (`standstill_is_permanent`), a macroscopic equilibrium, or any other condition of the
arrangement: which of these Nietzsche targets is left open. The proof is the chain
`great_year_of_first_five`, then `state_condition_always_of_permanent`.

*Where it is narrower.* It follows from exact recurrence. It is not a physical demonstration that
heat death cannot occur: that needs premises about our universe, and a great year could be
immensely long. -/
theorem no_permanent_equilibrium_from_non_equilibrium {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    {P : S → Prop} (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_det : Deterministic T w)
    (h_present : ∃ now ∈ T, ¬ P (w now)) :
    ¬ ∃ t₀, PermanentFrom T w P t₀ := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨now, hnow, hne⟩ := h_present
  have hT := all_of_time h_past h_future hnow
  exact hne (state_condition_always_of_permanent
    (great_year_of_first_five h_force h_arr h_past h_future h_det hnow)
    (fun u _ hu => ht₀ u (hT u) hu) now)

/-! ## Each premise is needed

Each countermodel is a world in which every premise of
`no_permanent_equilibrium_from_non_equilibrium` holds but one, the condition fails now, and it
holds for good from some moment on. Without the present-state premise, the world of
`never_at_rest_compatible_with_equilibrium` is in equilibrium throughout. -/

/-- **Without finitely many arrangements.** The state is a count that goes up by one each step,
so the world never rests. The temperature gap is how far the count is below zero: it shrinks to
zero at time `0` and stays there while the count goes on. Every state has the same force.

*Physically:* a restless world with infinitely many states to move through can settle into a
final macroscopic equilibrium. This is the case of Thomson's heat death, and it is what premise 2
excludes. -/
theorem permanent_equilibrium_without_finite_arrangements :
    ∃ (w : ℤ → ℤ) (force : ℤ → ℝ) (P : ℤ → Prop),
      FixedForce Set.univ w force ∧ InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧
      Deterministic Set.univ w ∧ NeverAtRest Set.univ w ∧ ¬ P (w (-1)) ∧
      PermanentFrom Set.univ w P 0 := by
  refine ⟨id, fun _ => 0, fun s => max (-s) 0 = 0, ⟨0, fun _ _ => rfl⟩, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => s + 1, fun _ _ _ => rfl⟩, fun t _ _ h => ?_, ?_,
    fun t _ ht => ?_⟩
  · simp only [id] at h
    omega
  · simp
  · simp only [id]
    omega

/-- **Without a fixed force.** The same world, but each state carries its own amount of force,
so there is only one arrangement for each amount and premise 2 holds; premise 1 fails.

*Physically:* merely consistent. It shows that premise 2 does its work only together with
premise 1, as in `finite_states_of_force`. -/
theorem permanent_equilibrium_without_fixed_force :
    ∃ (w : ℤ → ℤ) (force : ℤ → ℝ) (P : ℤ → Prop),
      FiniteArrangements Set.univ w force ∧ InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧
      Deterministic Set.univ w ∧ ¬ P (w (-1)) ∧ PermanentFrom Set.univ w P 0 := by
  refine ⟨id, fun s => (s : ℝ), fun s => max (-s) 0 = 0, fun c _ => ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => s + 1, fun _ _ _ => rfl⟩, by simp, fun t _ ht => ?_⟩
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    exact_mod_cast (show (a : ℝ) = b from ha.trans hb.symm)
  · simp only [id]
    omega

/-- **Without an infinite past.** Time begins at `0`, out of equilibrium, and from `1` on the
world is in equilibrium for good. Two states, a law, a fixed force.

*Physically:* a world with a beginning can run down, as the second law of thermodynamics
predicts. Nietzsche's answer to heat death needs the past to be infinite. -/
theorem permanent_equilibrium_without_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfiniteFuture T ∧
      Deterministic T w ∧ (0 ∈ T ∧ ¬ P (w 0)) ∧ PermanentFrom T w P 1 := by
  refine ⟨Set.Ici 0, fun t => decide (1 ≤ t), fun _ => 0, (· = true), ⟨0, fun _ _ => rfl⟩,
    fun _ _ => Set.toFinite _, fun t ht => ?_, ⟨fun _ => true, fun t ht _ => ?_⟩,
    ⟨Set.mem_Ici.mpr le_rfl, by simp⟩, fun t _ ht => by simpa using ht⟩
  · simp only [Set.mem_Ici] at ht ⊢
    omega
  · simp only [Set.mem_Ici] at ht
    simpa using (show (1 : ℤ) ≤ t + 1 by omega)

/-- **Without an infinite future.** Time ends at `0`, and the world, alternating between two
states, ends in equilibrium. "From `0` on" covers only the last moment.

*Physically:* merely consistent. With no moments after it, the last state is "permanent"
trivially. -/
theorem permanent_equilibrium_without_infinite_future :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧
      Deterministic T w ∧ (-1 ∈ T ∧ ¬ P (w (-1))) ∧ PermanentFrom T w P 0 := by
  refine ⟨Set.Iic 0, fun t => decide (t % 2 = 0), fun _ => 0, (· = true), ⟨0, fun _ _ => rfl⟩,
    fun _ _ => Set.toFinite _, fun t ht => ?_, ⟨fun b => !b, fun t _ _ => ?_⟩,
    ⟨by simp, by decide⟩, fun t ht h0 => ?_⟩
  · simp only [Set.mem_Iic] at ht ⊢
    omega
  · rcases Int.emod_two_eq_zero_or_one t with h | h <;>
      simp [h, Int.add_emod]
  · simp only [Set.mem_Iic] at ht
    simp [show t = 0 by omega]

/-- **Without a law.** Two states on all of time: out of equilibrium before `0`, in equilibrium
from `0` on. No rule takes each state to the next, since the same state is followed by different
ones.

*Physically:* a world without necessity can change once and for all. This is what Nietzsche's
"Es giebt nur Nothwendigkeiten" (FW §109) excludes. -/
theorem permanent_equilibrium_without_determinism :
    ∃ (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce Set.univ w force ∧ FiniteArrangements Set.univ w force ∧
      InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧ ¬ Deterministic Set.univ w ∧
      ¬ P (w (-1)) ∧ PermanentFrom Set.univ w P 0 := by
  refine ⟨fun t => decide (0 ≤ t), fun _ => 0, (· = true), ⟨0, fun _ _ => rfl⟩,
    fun _ _ => Set.toFinite _, fun _ _ => trivial, fun _ _ => trivial, ?_, by decide,
    fun t _ ht => by simpa using ht⟩
  rintro ⟨f, hf⟩
  have a : false = f false := by simpa using hf (-2) trivial trivial
  have b : true = f false := by simpa using hf (-1) trivial trivial
  exact Bool.false_ne_true (a.trans b.symm)

/-! ## Return of the whole -/

/-- **If the arrangements return, so does everything read off them.** A great year of the world
is a great year of each macroscopic quantity `o`. -/
theorem observable_great_year {O : Type*} {T : Set ℤ} {w : ℤ → S} (o : S → O)
    (h : GreatYear T w) : GreatYear T (o ∘ w) := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun t ht htp => by simp only [Function.comp, h t ht htp]⟩

/-- **The whole can return without the parts.** A world that never returns, the counting world,
has a macroscopic quantity that returns at every step: one that reads nothing off the
arrangement. Returns of the whole do not show returns of the parts. -/
theorem observable_great_year_without_micro :
    ∃ (w : ℤ → ℤ) (o : ℤ → Unit), GreatYear Set.univ (o ∘ w) ∧ ¬ GreatYear Set.univ w := by
  refine ⟨id, fun _ => (), ⟨1, one_pos, fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨p, hp, h⟩
  have := h 0 trivial trivial
  simp only [id, zero_add] at this
  omega

end EternalRecurrence.Equilibrium
