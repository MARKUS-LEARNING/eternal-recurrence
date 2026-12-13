/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import EternalRecurrence.Argument

/-!
# Equilibrium: standstill, a constant macrostate, and a permanent condition

Nietzsche argues that the world never reaches an equilibrium. This file asks what that claim can
mean, keeps the candidate meanings apart, and proves exactly what his premises give for each. It
does not settle which meaning he intended: that is an interpretive question, and the evidence
below points both ways.

## Three concepts, kept distinct

* **Mechanical standstill** (`StandstillFrom`): from some moment on, the complete arrangement
  stops changing. This is the negation of `NeverAtRest` from that moment on.
* **A constant macrostate** (`MacroConstantFrom`): from some moment on, a coarse description of
  the whole, `coarse : S → M`, stops changing, while the arrangement underneath may keep changing.
* **A permanent condition** (`PermanentFrom`): from some moment on, a condition `P` of the
  complete arrangement holds. Standstill (`standstill_is_permanent`) and a constant macrostate
  (`macro_constant_is_permanent`) are both instances, so every theorem about `PermanentFrom`
  holds for each.

Which of these, if any, is the final state Nietzsche argues against is not decided here.

## A motivating example, not a model: heat death

William Thomson's (Lord Kelvin's) heat death, which 14[188] names, is the case that makes the
distinction matter: a world whose temperature differences vanish while its molecules keep moving.
Uniform temperature alone is not thermodynamic equilibrium; a model would need the relevant
gradients and the impossibility of extracting work. Nothing here models that.
Whether Nietzsche's argument answers Thomson is an *open problem* for this project.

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
  `no_permanent_condition_from_present_absence`.

So the 1881 notes tie equilibrium to standstill, 11[150] denies that anything is motionless, and the
later 14[188] widens the target. Whether that target includes a constant macrostate is
*contested*.

## What is proved

* `never_at_rest_compatible_with_constant_macrostate`: all six premises and the whole conclusion of
  `nietzsche_argument` hold in a world whose macrostate never changes, for a coarse description
  that does distinguish states. So `NeverAtRest`, a condition on complete states, cannot by itself
  tell a constant macrostate from a standstill.
* `state_condition_always_of_permanent`: in a world with a great year, a condition *of the
  complete arrangement* that holds from some moment on holds at every moment.
* `no_permanent_condition_from_present_absence`: under the first five premises, a condition of
  the complete arrangement that fails now is never established for good. The chain is explicit:
  premises 1 and 2 give finitely many states (`finite_states_of_force`); with the law and the
  infinite past, a great year (`great_year_of_finite_states`); with the infinite future, on all of
  time (`great_year_of_first_five`); then `state_condition_always_of_permanent`.
* Countermodels, one for each premise of that theorem (`permanent_condition_without_…`).
* `observable_great_year`, `observable_great_year_without_micro`: if the arrangements return, so
  does every quantity read off them; the converse fails.

## What is not claimed

Nothing here says that thermodynamic heat death is physically impossible. That would need premises
about our universe that the model does not contain: that it has finitely many arrangements, an
autonomous law and an infinite past. Even granted those, a great year could be far longer than any
time that matters to thermodynamics. And the approximate recurrence of Tier 3, Poincaré's, is not
the exact great year these theorems use: it does not give `state_condition_always_of_permanent`.

The answers behind `state_condition_always_of_permanent` and
`no_permanent_condition_from_present_absence` (what a condition holding forever after says about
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

/-- **A constant macrostate from `t₀`.** `coarse` describes the complete arrangement coarsely,
by a macrostate in any type `M`; from `t₀` on, that description no longer changes. -/
def MacroConstantFrom {M : Type*} (T : Set ℤ) (w : ℤ → S) (coarse : S → M) (t₀ : ℤ) : Prop :=
  ∀ t ∈ T, t₀ ≤ t → coarse (w t) = coarse (w t₀)

/-- **A condition holding permanently from `t₀`.** `P` is any condition of the complete
arrangement. -/
def PermanentFrom (T : Set ℤ) (w : ℤ → S) (P : S → Prop) (t₀ : ℤ) : Prop :=
  ∀ t ∈ T, t₀ ≤ t → P (w t)

/-- **Standstill is a permanent condition:** being the one arrangement reached at `t₀`.

*What it shows.* That theorems about `PermanentFrom` apply to standstill. *What it does not show.*
That standstill is the only permanent condition, or Nietzsche's target. *Hypotheses.* A
standstill. *Textual status.* None: a fact about the definitions. *Physical correspondence.* None
claimed. -/
theorem standstill_is_permanent {T : Set ℤ} {w : ℤ → S} {t₀ : ℤ} (h : StandstillFrom T w t₀) :
    PermanentFrom T w (· = w t₀) t₀ :=
  h

/-- **A constant macrostate is a permanent condition:** having the macrostate reached at `t₀`.

*What it shows.* That theorems about `PermanentFrom` apply to a constant macrostate.
*What it does not show.* That a constant macrostate is Nietzsche's target, or that it models any
physical equilibrium. *Hypotheses.* A constant macrostate. *Textual status.* None: a fact about
the definitions. *Physical correspondence.* None claimed. -/
theorem macro_constant_is_permanent {M : Type*} {T : Set ℤ} {w : ℤ → S} {coarse : S → M}
    {t₀ : ℤ} (h : MacroConstantFrom T w coarse t₀) :
    PermanentFrom T w (fun s => coarse s = coarse (w t₀)) t₀ :=
  h

/-- **Standstill gives a constant macrostate, for every coarse description.**

*What it shows.* A constant macrostate is weaker than standstill; the converse fails
(`never_at_rest_compatible_with_constant_macrostate`). *What it does not show.* Anything about
which of the two Nietzsche meant. *Hypotheses.* A standstill. *Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem macro_constant_of_standstill {M : Type*} {T : Set ℤ} {w : ℤ → S} {t₀ : ℤ}
    (coarse : S → M) (h : StandstillFrom T w t₀) : MacroConstantFrom T w coarse t₀ :=
  fun t ht h₀ => congrArg coarse (h t ht h₀)

/-! ## Motion does not distinguish a constant macrostate from standstill -/

/-- Two abstract macrostates. They carry no physical names: the theorem below is not a model of
temperature, entropy or heat. -/
inductive Macro
  | A
  | B
  deriving DecidableEq

/-- The four-state world: alternating `0, 1, 0, 1, …`. -/
private def swapWorld (t : ℤ) : Fin 4 := if t % 2 = 0 then 0 else 1

/-- The coarse description, defined on every state: `0` and `1` are `A`, `2` and `3` are `B`. -/
private def coarse4 (s : Fin 4) : Macro := if s.val < 2 then .A else .B

private theorem coarse4_swapWorld (t : ℤ) : coarse4 (swapWorld t) = .A := by
  unfold swapWorld
  split_ifs <;> rfl

/-- **Never at rest, with a macrostate that never changes.** There is a world in which all six of
Nietzsche's premises and his whole conclusion hold, `NeverAtRest` included, while a coarse
description of the whole is the same at every moment. The description is not trivial: it tells
some states apart, and it does not tell apart two states the world actually visits.

*The world.* Four arrangements; `coarse` sends `0, 1` to `Macro.A` and `2, 3` to `Macro.B`. The law
swaps `0 ↔ 1` and `2 ↔ 3`; the world alternates `0, 1, 0, 1, …`. The arrangement changes at every
step and the macrostate never does. An illustration, and only that: molecules trading places
while a whole stays the same.

*What it shows.* That `NeverAtRest`, a condition on complete states, cannot by itself tell a
constant macrostate from a standstill. *What it does not show.* That Nietzsche's argument fails
against Thomson, or that it succeeds; it is not a model of temperature, entropy or heat transfer.
*Hypotheses.* None; a countermodel. *Textual status.* Bears on the *contested* question of what
"Gleichgewicht" means. *Physical correspondence.* None claimed. -/
theorem never_at_rest_compatible_with_constant_macrostate :
    ∃ (T : Set ℤ) (w : ℤ → Fin 4) (force : Fin 4 → ℝ) (coarse : Fin 4 → Macro),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧
      InfiniteFuture T ∧ AutonomousLaw T w ∧ StillMoving T w ∧ Recurrence T w ∧
      (∃ a b, coarse a ≠ coarse b) ∧
      (∃ s₁ s₂, s₁ ≠ s₂ ∧ s₁ ∈ Actual T w ∧ s₂ ∈ Actual T w ∧ coarse s₁ = coarse s₂) ∧
      ∀ t ∈ T, MacroConstantFrom T w coarse t := by
  have h1 : FixedForce Set.univ swapWorld (fun _ => (0 : ℝ)) := ⟨0, fun _ _ => rfl⟩
  have h2 : FiniteArrangements Set.univ swapWorld (fun _ => (0 : ℝ)) :=
    fun _ _ => Set.toFinite _
  have h3 : InfinitePast (Set.univ : Set ℤ) := fun _ _ => trivial
  have h4 : InfiniteFuture (Set.univ : Set ℤ) := fun _ _ => trivial
  have h5 : AutonomousLaw Set.univ swapWorld := by
    refine ⟨![1, 0, 3, 2], fun t _ _ => ?_⟩
    unfold swapWorld
    rcases Int.emod_two_eq_zero_or_one t with h | h <;>
      simp [h, Int.add_emod]
  have h6 : StillMoving Set.univ swapWorld := ⟨0, trivial, trivial, by decide⟩
  refine ⟨Set.univ, swapWorld, fun _ => 0, coarse4, h1, h2, h3, h4, h5, h6,
    nietzsche_argument h1 h2 h3 h4 h5 h6, ⟨0, 2, by decide⟩,
    ⟨0, 1, by decide, ⟨0, trivial, by decide⟩, ⟨1, trivial, by decide⟩, rfl⟩,
    fun t₀ _ t _ _ => by rw [coarse4_swapWorld, coarse4_swapWorld]⟩

/-! ## Recurrence rules out a permanent condition reached from its absence -/

/-- **A permanent condition of the state, in a world with a great year, always held.** If the
world has a great year on all of time and a condition `P` of the complete arrangement holds from
`t₀` on, then `P` holds at every moment. Each earlier moment comes round again after `t₀`,
carrying its arrangement with it.

*What it shows.* Under exact recurrence, "from now on" and "always" coincide for conditions of
the state. *What it does not show.* The same for arbitrary claims about time, such as "the time is
later than `t₀`": `P` is a condition of the arrangement at a moment, `P (w t)`, and the statement
is false otherwise. *Hypotheses.* A great year on all of time. *Textual status.* None: a lemma.
*Physical correspondence.* None claimed; it uses exact recurrence, not Poincaré's approximate
one. -/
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
(`all_of_time`).

*What it shows.* Premise 6 is not needed for the great year. *What it does not show.* Never at
rest, which needs premise 6. *Hypotheses.* Premises 1–5 and one moment in `T`. *Textual status.*
The premises' statuses are in `docs/Premises.md`. *Physical correspondence.* None claimed. -/
theorem great_year_of_first_five {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_law : AutonomousLaw T w)
    {now : ℤ} (hnow : now ∈ T) : GreatYear Set.univ w := by
  have hT := all_of_time h_past h_future hnow
  obtain ⟨p, hp, hret⟩ :=
    great_year_of_finite_states h_past h_law (finite_states_of_force h_force h_arr)
  exact ⟨p, hp, fun u _ _ => hret u (hT u) (hT _)⟩

/-- **No permanent condition reached from its present absence.** Under Nietzsche's first five
premises, a condition of the complete arrangement that fails at some moment, now, is never
established for good.

*What it shows.* `P` can be a standstill (`standstill_is_permanent`), a constant macrostate
(`macro_constant_is_permanent`), or any other condition of the arrangement; the theorem holds for
each. The proof is the chain `great_year_of_first_five`, then
`state_condition_always_of_permanent`. *What it does not show.* Which condition Nietzsche
targets, or that heat death cannot occur: that needs premises about our universe, and a great
year could be immensely long. *Hypotheses.* Premises 1–5 and a moment at which `P` fails.
*Textual status.* The passage is a *direct textual statement*: 11[245]'s "Der augenblickliche
Zustand widerspricht der Annahme" (the present state contradicts the assumption), said of an
equilibrium of force. Its use here, for any condition of the complete arrangement, is a *textual
inference*. Later evidence: 14[188]'s "Aber er ist nicht erreicht" (but it has not been reached).
*Physical correspondence.* None claimed. -/
theorem no_permanent_condition_from_present_absence {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    {P : S → Prop} (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_law : AutonomousLaw T w)
    (h_present : ∃ now ∈ T, ¬ P (w now)) :
    ¬ ∃ t₀, PermanentFrom T w P t₀ := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨now, hnow, hne⟩ := h_present
  have hT := all_of_time h_past h_future hnow
  exact hne (state_condition_always_of_permanent
    (great_year_of_first_five h_force h_arr h_past h_future h_law hnow)
    (fun u _ hu => ht₀ u (hT u) hu) now)

/-! ## Each premise is needed

Each countermodel is a world in which every premise of
`no_permanent_condition_from_present_absence` holds but one, the condition fails now, and it holds
for good from some moment on. Without the present-state premise, the world of
`never_at_rest_compatible_with_constant_macrostate` has a constant macrostate throughout.

Each says whether it is *physically meaningful* or *merely consistent*; none is a thermodynamic
model. -/

/-- **Without finitely many arrangements.** The state is a count that goes up by one each step,
so the world never rests. The condition is that the count is at least zero: it fails before `0`
and holds from `0` on, while the count goes on. Every state has the same force.

*What it shows.* A restless world with infinitely many states can reach a condition for good;
premise 2 excludes this. *What it does not show.* Anything about temperature or entropy: it has
the logical shape of a run-down, illustrative and not a thermodynamic model. *Hypotheses.* None; a
countermodel. *Textual status.* Isolates premise 2, a formal assumption. *Physical
correspondence.* Illustrative only. -/
theorem permanent_condition_without_finite_arrangements :
    ∃ (w : ℤ → ℤ) (force : ℤ → ℝ) (P : ℤ → Prop),
      FixedForce Set.univ w force ∧ InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧
      AutonomousLaw Set.univ w ∧ NeverAtRest Set.univ w ∧ ¬ P (w (-1)) ∧
      PermanentFrom Set.univ w P 0 := by
  refine ⟨id, fun _ => 0, (0 ≤ ·), ⟨0, fun _ _ => rfl⟩, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => s + 1, fun _ _ _ => rfl⟩, fun t _ _ h => ?_, by simp,
    fun t _ ht => ht⟩
  simp only [id] at h
  omega

/-- **Without a fixed force.** The same world, but each state carries its own amount of force,
so there is only one arrangement for each amount and premise 2 holds; premise 1 fails.

*What it shows.* Premise 2 does its work only together with premise 1, as in
`finite_states_of_force`. *What it does not show.* Anything physical: merely consistent.
*Hypotheses.* None; a countermodel. *Textual status.* Isolates premise 1. *Physical
correspondence.* None. -/
theorem permanent_condition_without_fixed_force :
    ∃ (w : ℤ → ℤ) (force : ℤ → ℝ) (P : ℤ → Prop),
      FiniteArrangements Set.univ w force ∧ InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧
      AutonomousLaw Set.univ w ∧ ¬ P (w (-1)) ∧ PermanentFrom Set.univ w P 0 := by
  refine ⟨id, fun s => (s : ℝ), (0 ≤ ·), fun c _ => ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => s + 1, fun _ _ _ => rfl⟩, by simp, fun t _ ht => ht⟩
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  exact_mod_cast (show (a : ℝ) = b from ha.trans hb.symm)

/-- **Without an infinite past.** Time begins at `0`, where the condition fails, and from `1` on
it holds for good. Two states, a law, a fixed force.

*What it shows.* A world with a beginning can reach a condition once for all; the argument needs
the past to be infinite. *What it does not show.* The second law, or any run-down of energy: the
resemblance is illustrative. *Hypotheses.* None; a countermodel. *Textual status.* Isolates the
infinite past, "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen" (11[202]).
*Physical correspondence.* Illustrative only. -/
theorem permanent_condition_without_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ (0 ∈ T ∧ ¬ P (w 0)) ∧ PermanentFrom T w P 1 := by
  refine ⟨Set.Ici 0, fun t => decide (1 ≤ t), fun _ => 0, (· = true), ⟨0, fun _ _ => rfl⟩,
    fun _ _ => Set.toFinite _, fun t ht => ?_, ⟨fun _ => true, fun t ht _ => ?_⟩,
    ⟨Set.mem_Ici.mpr le_rfl, by simp⟩, fun t _ ht => by simpa using ht⟩
  · simp only [Set.mem_Ici] at ht ⊢
    omega
  · simp only [Set.mem_Ici] at ht
    simpa using (show (1 : ℤ) ≤ t + 1 by omega)

/-- **Without an infinite future.** Time ends at `0`, and the world, alternating between two
states, ends where the condition holds. "From `0` on" covers only the last moment.

*What it shows.* The theorem needs moments after `t₀` to have content. *What it does not show.*
Anything physical: merely consistent, since "permanent" is trivial at a last moment.
*Hypotheses.* None; a countermodel. *Textual status.* Isolates the infinite future. *Physical
correspondence.* None. -/
theorem permanent_condition_without_infinite_future :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧
      AutonomousLaw T w ∧ (-1 ∈ T ∧ ¬ P (w (-1))) ∧ PermanentFrom T w P 0 := by
  refine ⟨Set.Iic 0, fun t => decide (t % 2 = 0), fun _ => 0, (· = true), ⟨0, fun _ _ => rfl⟩,
    fun _ _ => Set.toFinite _, fun t ht => ?_, ⟨fun b => !b, fun t _ _ => ?_⟩,
    ⟨by simp, by decide⟩, fun t ht h0 => ?_⟩
  · simp only [Set.mem_Iic] at ht ⊢
    omega
  · rcases Int.emod_two_eq_zero_or_one t with h | h <;>
      simp [h, Int.add_emod]
  · simp only [Set.mem_Iic] at ht
    simp [show t = 0 by omega]

/-- **Without an autonomous law.** Two states on all of time: the condition fails before `0` and
holds from `0` on. No rule takes each state to the next, since the same state is followed by
different ones.

*What it shows.* A world whose succession has no autonomous law can change once and for all.
*What it does not show.* That Nietzsche allowed such a world; "Es giebt nur Nothwendigkeiten"
(FW §109) suggests he did not. *Hypotheses.* None; a countermodel. *Textual status.* Isolates
premise 5, a formal assumption with textual motivation. *Physical correspondence.* None
claimed. -/
theorem permanent_condition_without_autonomous_law :
    ∃ (w : ℤ → Bool) (force : Bool → ℝ) (P : Bool → Prop),
      FixedForce Set.univ w force ∧ FiniteArrangements Set.univ w force ∧
      InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧ ¬ AutonomousLaw Set.univ w ∧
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
is a great year of each quantity `o` read off the arrangement.

*What it shows.* Recurrence of the parts gives recurrence of the whole. *What it does not show.*
The converse (`observable_great_year_without_micro`). *Hypotheses.* A great year. *Textual
status.* None. *Physical correspondence.* None claimed. -/
theorem observable_great_year {O : Type*} {T : Set ℤ} {w : ℤ → S} (o : S → O)
    (h : GreatYear T w) : GreatYear T (o ∘ w) := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun t ht htp => by simp only [Function.comp, h t ht htp]⟩

/-- **The whole can return without the parts.** A world that never returns, the counting world,
has a quantity that returns at every step: one that reads nothing off the arrangement.

*What it shows.* Returns of the whole do not show returns of the parts. *What it does not show.*
Anything about quantities that do read the arrangement. *Hypotheses.* None; a countermodel.
*Textual status.* None. *Physical correspondence.* None claimed. -/
theorem observable_great_year_without_micro :
    ∃ (w : ℤ → ℤ) (o : ℤ → Unit), GreatYear Set.univ (o ∘ w) ∧ ¬ GreatYear Set.univ w := by
  refine ⟨id, fun _ => (), ⟨1, one_pos, fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨p, hp, h⟩
  have := h 0 trivial trivial
  simp only [id, zero_add] at this
  omega

end EternalRecurrence.Equilibrium
