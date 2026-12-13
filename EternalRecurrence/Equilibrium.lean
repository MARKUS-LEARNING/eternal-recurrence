/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import EternalRecurrence.Argument

/-!
# Equilibrium: standstill and heat death

Nietzsche argues that the world never reaches an equilibrium, and he means a standstill:

* 11[148]: "Die Welt der Kräfte kommt also nie in ein Gleichgewicht, sie hat nie einen Augenblick
  der Ruhe, ihre Kraft und ihre Bewegung sind gleich groß für jede Zeit" (the world of forces
  therefore never reaches an equilibrium, it never has a moment of rest, its force and its motion
  are equally great at every time).
* 11[190]: "Ein labiles Gleichgewicht kommt in der Natur so wenig vor, wie zwei congruente
  Dreiecke. Folglich auch kein Stillstand der Kraft überhaupt" (an unstable equilibrium occurs in
  nature as little as two congruent triangles. Consequently no standstill of force at all).

`NeverAtRest` in `Argument.lean` formalizes that standstill: the complete arrangement stops
changing. But the final state he argues against in 14[188], where he names Thompson, is the heat
death of thermodynamics: a uniform temperature, with the molecules still moving and the energy
still all there. That is an equilibrium of the whole, not a standstill of the parts. It keeps
his "Kraft und Bewegung gleich groß".

This file separates the two. A *macroscopic* property is any property `E : S → Prop` read off a
complete arrangement, such as "the temperature is uniform". A macroscopic equilibrium is `E`
holding; the arrangement underneath may keep changing.

* **Motion does not rule out equilibrium** (`equilibrium_with_motion`). All six premises and the
  whole conclusion of `nietzsche_argument` hold in a world whose temperature never changes. So
  "never at rest" alone does not answer heat death.
* **Recurrence does** (`final_state_was_always`, `no_heat_death`). If the world returns exactly
  and from some moment on is in equilibrium forever, then every earlier moment, which comes round
  again after that moment, was in equilibrium too. The present is not, so no such final state is
  ever reached. That is 11[245] at the level heat death is stated: "Wäre ein Gleichgewicht der
  Kraft irgendwann einmal erreicht worden, so dauerte es noch: also ist es nie eingetreten. Der
  augenblickliche Zustand widerspricht der Annahme" (had an equilibrium of force ever been
  reached, it would still last: so it never occurred. The present state contradicts the
  assumption). Here the present state is the premise that the world is not, now, in equilibrium.
* **Without finitely many arrangements, heat death is possible**
  (`heat_death_without_finite_arrangements`). A world that never rests can still settle into a
  final equilibrium if it has infinitely many states to move through. So what answers Thomson is
  the finite count, through recurrence, not the motion.
* **What returns at the level of the whole** (`observable_great_year`,
  `observable_great_year_without_micro`). If the arrangements return, so does every quantity read
  off them; the converse fails.

The answers behind `final_state_was_always` and `no_heat_death` (what equilibrium forever after
says about every earlier moment, and what the present then says) were worked out by
MARKUS-LEARNING and formalized with Claude.
-/

namespace EternalRecurrence.Equilibrium

open EternalRecurrence.Argument

variable {S : Type*}

/-! ## Motion without change of the whole -/

/-- **Never at rest, yet always in equilibrium.** There is a world in which all six of
Nietzsche's premises and his whole conclusion hold, including that it never rests, while a
macroscopic quantity, its temperature, is the same at every moment.

*How it matches.* The world is that of `premises_consistent`; the temperature is the same for
each of its states, as for molecules that trade places without the whole growing hotter or
colder. *Where it is narrower.* It shows only that the two are compatible: "never at rest" is a
claim about the parts, heat death a claim about the whole. -/
theorem equilibrium_with_motion :
    ∃ (T : Set ℤ) (w : ℤ → Fin 3) (force temperature : Fin 3 → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ Recurrence T w ∧
      ∀ t ∈ T, temperature (w t) = temperature (w 0) := by
  obtain ⟨T, w, force, h1, h2, h3, h4, h5, h6, -⟩ := Argument.possible_states_need_not_occur
  exact ⟨T, w, force, fun _ => 0, h1, h2, h3, h4, h5, h6,
    nietzsche_argument h1 h2 h3 h4 h5 h6, fun _ _ => rfl⟩

/-! ## Recurrence rules out a final equilibrium -/

/-- **A final state that recurs was always there.** If the world has a great year and some
macroscopic property `E` holds from a moment `t₀` on, then `E` holds at every moment, before
`t₀` as well. Each earlier moment comes round again after `t₀`, carrying its state with it. -/
theorem final_state_was_always {w : ℤ → S} {E : S → Prop} (hgy : GreatYear Set.univ w)
    (hfinal : ∃ t₀, ∀ t, t₀ ≤ t → E (w t)) (t : ℤ) : E (w t) := by
  obtain ⟨p, hp, hret⟩ := hgy
  obtain ⟨t₀, ht₀⟩ := hfinal
  have hper : Function.Periodic w p := fun u => hret u trivial trivial
  set k := (t₀ - t).toNat
  rw [← hper.nat_mul k t]
  apply ht₀
  have h1 : t₀ - t ≤ (k : ℤ) := Int.self_le_toNat _
  have h2 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  nlinarith

/-- **No heat death.** Under Nietzsche's first five premises, if the world is not in
macroscopic equilibrium now, it never settles into one for good.

*How it matches.* `E` is any property of the total arrangement, such as a uniform temperature.
The present premise replaces premise 6: Nietzsche's "Der augenblickliche Zustand widerspricht der
Annahme" (11[245]), read at the level of the whole. Premises 1 and 2 give finitely many states,
premise 5 and the infinite past a great year (`great_year_of_finite_states`), and
`final_state_was_always` does the rest. *Where it is narrower.* It needs exact recurrence. Under
approximate recurrence, as in Tier 3, the same reasoning would need `E` to be stable under small
changes. -/
theorem no_heat_death {T : Set ℤ} {w : ℤ → S} {force : S → ℝ} {E : S → Prop}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_det : Deterministic T w)
    (h_present : ∃ now ∈ T, ¬ E (w now)) :
    ¬ ∃ t₀, ∀ t ∈ T, t₀ ≤ t → E (w t) := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨now, hnow, hne⟩ := h_present
  have hT := all_of_time h_past h_future hnow
  obtain ⟨p, hp, hret⟩ :=
    great_year_of_finite_states h_past h_det (finite_states_of_force h_force h_arr)
  exact hne (final_state_was_always ⟨p, hp, fun u _ _ => hret u (hT u) (hT _)⟩
    ⟨t₀, fun u hu => ht₀ u (hT u) hu⟩ now)

/-- **With infinitely many states, heat death is possible.** A world with a fixed force, an
infinite past and future and a law, which never rests and is not in equilibrium now, can still
settle into an equilibrium from some moment on, if it has infinitely many states.

*How it matches.* The state is a count that goes up by one each step, so the world never rests.
The temperature gap is how far the count is below zero: it shrinks by one each step, reaches zero
at time `0` and stays there, while the count goes on. Only premise 2, finitely many
arrangements, fails. So `no_heat_death` needs it, and "never at rest" does not replace it. -/
theorem heat_death_without_finite_arrangements :
    ∃ (w : ℤ → ℤ) (force : ℤ → ℝ) (gap : ℤ → ℤ),
      FixedForce Set.univ w force ∧ InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧
      Deterministic Set.univ w ∧ NeverAtRest Set.univ w ∧ (∃ now, gap (w now) ≠ 0) ∧
      ∃ t₀, ∀ t, t₀ ≤ t → gap (w t) = 0 := by
  refine ⟨id, fun _ => 0, fun s => max (-s) 0, ⟨0, fun _ _ => rfl⟩, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => s + 1, fun _ _ _ => rfl⟩, fun t _ _ h => ?_, ⟨-1, ?_⟩,
    0, fun t ht => ?_⟩
  · simp only [id] at h
    omega
  · simp
  · simp only [id]
    omega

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
