/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import EternalRecurrence.Argument
import EternalRecurrence.Tier2

/-!
# Continuous time

The argument in `Argument.lean` counts time in ticks: tick `n` is the `n`-th arrangement of the
world. This file puts continuous clock time back and separates what is proved from what is assumed.

A history that keeps a force with finitely many admissible arrangements cannot change continuously
(`finite_admissible_world_cannot_flow`), if distinct arrangements are separated in a topology on
the states. That separation is a *formal assumption*: without it, even finitely many states allow
continuous change (`finite_world_can_flow_without_separation`). Premise 2 makes only one level of
the force finite, not the whole state space, which may be infinite and allow flow at another level
(`finite_level_in_flowing_space`). The admissible arrangements do not force the world to move in
ticks. The tick model adds three assumptions of its own: change
happens by jumps; each arrangement lasts a finite, positive time; and those times have a positive
lower bound. With finitely many arrangements, the third follows if each arrangement fixes its own
duration (`clock_recurrence_of_lawful_tempo`), and fails otherwise (`zeno_without_lower_bound`).
On one reading, Nietzsche's picture of becoming is one of steps: in 11[245] "es bewegt sich alles
Werden in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände" (all becoming moves
in the repetition of a determinate number of perfectly identical states). The passage counts
states; it does not say how the world passes from one to the next. So the reading is a *textual
inference*.

## Ways a world could move, and their status

* *Continuous trajectories.* Ruled out for a history that keeps a force with finitely many
  admissible arrangements, if distinct arrangements are separated (*proved*,
  `finite_admissible_world_cannot_flow`; the separation is a *formal assumption*). Possible with
  infinitely many states (`infinitely_many_states_can_flow`), or without the separation
  (`finite_world_can_flow_without_separation`).
* *Jumps* between arrangements. A *formal assumption*.
* *Discrete time*, ticks indexed by the integers. A *formal assumption* (`Argument.lean`).
* *Piecewise-constant histories* in clock time. A *formal assumption* (`ClockHistory`).
* *An arrangement lasting for ever.* Excluded only by assumption: each duration is a finite
  number. Without it, infinite time can hold a single transition (`infinite_time_one_transition`).
* *Transitions accumulating in finite time.* Excluded only by a positive lower bound on durations
  (`no_zeno`). Without it, they can (`zeno_without_lower_bound`).

Two non-implications are kept apart. Infinite elapsed time does not give infinitely many completed
transitions (`infinite_time_one_transition`); this is not a failure of the infinite past.
Infinitely many transitions of positive duration do not give unbounded elapsed time
(`zeno_without_lower_bound`).

* **A world with finitely many admissible arrangements cannot flow**
  (`finite_admissible_world_cannot_flow`). To pass continuously from one arrangement to another,
  the world would have to pass through others in between, and between finitely many separated
  arrangements there are none. So it holds each arrangement for a while
  and then passes to the next. With infinitely many states it can flow, as a wheel like Simmel's
  does (`infinitely_many_states_can_flow`).
* **The two infinities coincide.** Nietzsche reasons from infinite time to infinitely many
  states: "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen, d.h. alle möglichen
  Entwicklungen müssen schon dagewesen sein" (up to this moment an infinity has already elapsed,
  that is, all possible developments must already have been here; 11[202]). That direction needs
  every arrangement to end. The model assumes it: each duration is a finite number. This is his
  "never at rest" in clock time, as in 36[15], where the world never has the capacity for "being"
  for even "Einen Augenblick" (one moment). The other direction needs a positive lower bound on
  durations, which `no_zeno` assumes. With finitely many arrangements, each lasting a positive
  time fixed by the arrangement, there is a shortest, so the bound follows
  (`clock_recurrence_of_lawful_tempo`).
* **Exact recurrence in clock time** (`clock_period_of_repeating_durations`,
  `clock_recurrence_of_lawful_tempo`). If the durations repeat along with the arrangements, one
  stretch of clock time brings every instant back. They do repeat if each arrangement fixes its
  own duration. Nietzsche does not state that premise. It holds on one reading of his words, that
  "vollkommen gleiche" states, being perfectly identical, also last equally long. Without it the
  clock need not recur (`clock_needs_repeating_durations`).

**Return of the same, not of the clock.** Applying the law `p` times brings the same arrangement
back whatever each step lasts; only a return of the same clock instant needs the durations to
repeat. MARKUS-LEARNING's point: the return that counts is a return of kind, and the count of steps
is what every measurement agrees on, however long each step is taken to last. Nietzsche's own name
for the doctrine fits this: "Die Wiederkunft des Gleichen" (11[141]), the return of the same. That
duration may be relative is this project's reading, from Leibniz and later physics, not his.

**Modelling choices.**
* Distinct arrangements are separated: the states carry a `T1Space` topology, in which each
  arrangement can be told apart from any other by an open set. For finitely many arrangements this
  makes each one isolated, so two different arrangements have nothing in between. This is a
  *formal assumption*. A topology says which arrangements are near which, and Nietzsche says
  nothing about nearness. It is motivated by 11[202], "zwei verschiedene Gesammtlagen [können]
  nichts Gleiches haben" (two different total arrangements can have nothing the same), but that
  concerns what two arrangements share, not how close they are. Without the separation, finitely
  many states can flow (`finite_world_can_flow_without_separation`).
* Each arrangement lasts a finite, positive time.
* A lawful tempo, where needed, as above.

**Relational time.** If time is nothing but the order of the arrangements, the ticks already are
time and this file adds nothing. It matters if time is something the world exists in: 11[202]
speaks of "die Zeit, in der das All seine Kraft übt" (the time in which the universe exerts its
force).

The answers to the three questions behind this file (why a finite world cannot flow, why there is
no Zeno crowding, and that the durations must repeat) and the distinction between a return of
kind and a return in clock time were worked out by MARKUS-LEARNING and formalized with Claude.
-/

namespace EternalRecurrence.ContinuousTime

open EternalRecurrence.Argument

variable {S : Type*}

/-! ## A finite world cannot flow -/

/-- **A continuous history in a finite space of separated states is constant.** A continuous path
stays in one piece, and finitely many separated states leave no path between two of them. This is
the general fact; `finite_admissible_world_cannot_flow` applies it to Nietzsche's premise 2.

*What it shows.* A continuous path in a finite `T1Space` is constant.
*What it does not show.* That premise 2 makes the state space finite: it makes one level of the
force finite, which is weaker (`finite_level_in_flowing_space`). Nor that the world moves in ticks:
jumps, finite positive durations and a lower bound are formal assumptions.
*Hypotheses.* A finite state space (stronger than P2); separated states, a `T1Space` (formal
assumption); a continuous history (the alternative tested).
*Textual status.* None directly. The separation is motivated by 11[202], "zwei verschiedene
Gesammtlagen [können] nichts Gleiches haben" (two different total arrangements can have nothing the
same), which does not speak of nearness.
*Physical correspondence.* None claimed. -/
theorem finite_world_cannot_flow [TopologicalSpace S] [T1Space S] [Finite S] {x : ℝ → S}
    (hx : Continuous x) (s t : ℝ) : x s = x t :=
  hx.isConst_of_preconnectedSpace s t

/-- **With infinitely many states, the world can flow.** A wheel like those of Simmel's machine
turns continuously and does not stand still: after half a time unit it points the other way. So
`finite_world_cannot_flow` needs its finiteness.

*What it shows.* `finite_world_cannot_flow` needs finitely many states.
*What it does not show.* Anything about Nietzsche's world, which has finitely many.
*Hypotheses.* None; a countermodel.
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem infinitely_many_states_can_flow : Continuous (wheel 1) ∧ wheel 1 (1 / 2) ≠ wheel 1 0 := by
  refine ⟨continuous_quotient_mk'.comp (by fun_prop), fun h => ?_⟩
  simp only [wheel, mul_one, AddCircle.coe_zero] at h
  obtain ⟨k, hk⟩ := (on_mark_iff _).1 h
  have : (2 * k : ℝ) = 1 := by rw [hk]; norm_num
  norm_cast at this
  omega

/-- **A history that keeps a force with finitely many admissible arrangements cannot change
continuously.** This is `finite_world_cannot_flow` stated on Nietzsche's premise 2 as the model
states it: only the arrangements at the world's own force are finitely many. The history, read as
a path into those arrangements, is a continuous path in a finite space of separated states.

*What it shows.* Premise 2, with a fixed force held at every instant, rules out continuous change,
given the separation of arrangements.
*What it does not show.* That the world moves in ticks: jumps, finite positive durations and a
lower bound are formal assumptions. Nor that the separation is Nietzsche's: without it, finitely
many states can flow (`finite_world_can_flow_without_separation`).
*Hypotheses.* Finitely many arrangements at the force `c` (P2); the force is `c` at every instant
(P1 in clock time); separated states, a `T1Space` (formal assumption, motivated by 11[202]); a
continuous history (the alternative tested).
*Textual status.* P1 and P2 are direct textual statements (11[202]; P2 also 11[245]). Holding the
force at every instant of clock time, and the separation, are formal assumptions.
*Physical correspondence.* None claimed. -/
theorem finite_admissible_world_cannot_flow [TopologicalSpace S] [T1Space S] {force : S → ℝ}
    {c : ℝ} (hfin : (Admissible force c).Finite) {x : ℝ → S} (hx : Continuous x)
    (hforce : ∀ t, force (x t) = c) (s t : ℝ) : x s = x t := by
  have := hfin.to_subtype
  let y : ℝ → Admissible force c := fun t => ⟨x t, hforce t⟩
  exact congrArg Subtype.val (finite_world_cannot_flow (hx.subtype_mk _ : Continuous y) s t)

/-- **Premise 2 does not make the state space finite.** On the real line with the force
`s ↦ max s 0`, the level `1` holds a single arrangement, while the level `0` holds infinitely many,
and a world at that level can change continuously.

*What it shows.* Finitely many arrangements at one force is weaker than a finite state space: the
hypothesis `[Finite S]` of `finite_world_cannot_flow` cannot stand in for premise 2. A world at a
finite level cannot flow (`finite_admissible_world_cannot_flow`); one at an infinite level can.
*What it does not show.* Anything about Nietzsche's world, whose own level is finite.
*Hypotheses.* None; a countermodel.
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem finite_level_in_flowing_space :
    (Admissible (fun s : ℝ => max s 0) 1).Finite ∧ (Admissible (fun s : ℝ => max s 0) 0).Infinite ∧
      ∃ x : ℝ → ℝ, Continuous x ∧ (∀ t, max (x t) 0 = 0) ∧ x 0 ≠ x 1 := by
  refine ⟨(Set.finite_singleton (1 : ℝ)).subset fun s hs => ?_,
    (Set.Iic_infinite (0 : ℝ)).mono fun s hs => max_eq_right hs,
    ⟨fun t => -1 - t ^ 2, by fun_prop, fun t => max_eq_right (by nlinarith [sq_nonneg t]),
      by norm_num⟩⟩
  simp only [Set.mem_ofPred_eq] at hs
  rcases le_total s 0 with h | h
  · rw [max_eq_right h] at hs
    norm_num at hs
  · rw [max_eq_left h] at hs
    exact hs

/-- **Without separation, finitely many states can flow.** Two states, "not yet" and "now", with
the topology in which only "now" is set apart (Sierpiński space): the history that is "now" exactly
at positive times is continuous and changes.

*What it shows.* The separation of arrangements does work in `finite_world_cannot_flow` and
`finite_admissible_world_cannot_flow`: it is not implied by finiteness, so it is an assumption.
*What it does not show.* That Nietzsche's arrangements are not separated; he says nothing about
nearness.
*Hypotheses.* None; a countermodel.
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem finite_world_can_flow_without_separation :
    Finite Prop ∧ ¬ T1Space Prop ∧ ∃ x : ℝ → Prop, Continuous x ∧ x 0 ≠ x 1 := by
  have flow : ∃ x : ℝ → Prop, Continuous x ∧ x 0 ≠ x 1 :=
    ⟨fun t => 0 < t, continuous_Prop.2 isOpen_Ioi, by simp⟩
  refine ⟨inferInstance, fun _ => ?_, flow⟩
  obtain ⟨x, hx, hne⟩ := flow
  exact hne (finite_world_cannot_flow hx 0 1)

/-! ## Clock time -/

/-- The world shows arrangement `w n` from clock time `c n` until clock time `c (n + 1)`. -/
def ClockHistory (x : ℝ → S) (w : ℤ → S) (c : ℤ → ℝ) : Prop :=
  ∀ n t, c n ≤ t → t < c (n + 1) → x t = w n

/-- Every instant of clock time falls within the span of some arrangement. -/
def Covers (c : ℤ → ℝ) : Prop :=
  ∀ t, ∃ n, c n ≤ t ∧ t < c (n + 1)

/-- One stretch `P > 0` of clock time brings every instant back to the same arrangement. -/
def ClockPeriodic (x : ℝ → S) : Prop :=
  ∃ P, 0 < P ∧ ∀ t, x (t + P) = x t

/-- **No Zeno, given a lower bound.** If no arrangement lasts less than some `δ > 0`, the
arrangements fill all of clock time, past and future: infinitely many of them take infinitely long.

*What it shows.* The direction from infinitely many arrangements to infinite time, under a lower
bound. *What it does not show.* The lower bound itself, which it *assumes*: positive durations
alone do not give it (`zeno_without_lower_bound`). Nor Nietzsche's direction, from infinite time to
infinitely many arrangements, which rests on each arrangement ending
(`infinite_time_one_transition`). *Hypotheses.* A positive lower bound on durations.
*Textual status.* None: a lemma. *Physical correspondence.* None claimed. -/
theorem no_zeno {d c : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ n, δ ≤ d n)
    (hc : ∀ n, c (n + 1) = c n + d n) : Covers c := by
  have up : ∀ m : ℕ, c 0 + m * δ ≤ c m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hc m
      have h2 := hmin m
      push_cast
      linarith
  have down : ∀ m : ℕ, c (-m) ≤ c 0 - m * δ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hc (-((m : ℤ) + 1))
      have h2 := hmin (-((m : ℤ) + 1))
      rw [show -((m : ℤ) + 1) + 1 = -m by ring] at h1
      push_cast
      linarith
  intro t
  classical
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => c z ≤ t)
    ⟨⌈(t - c 0) / δ⌉₊, fun z hz => by
      by_contra hlt
      rw [not_le] at hlt
      have hz0 : (0 : ℤ) ≤ z := by omega
      have h1 := up z.toNat
      rw [Int.toNat_of_nonneg hz0] at h1
      have h2 : (t - c 0) / δ < (z.toNat : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈(t - c 0) / δ⌉₊ < z.toNat))
      rw [div_lt_iff₀ hδ] at h2
      have h3 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
      rw [h3] at h1 h2
      linarith⟩
    ⟨-(⌈(c 0 - t) / δ⌉₊ : ℤ), by
      have h1 := down ⌈(c 0 - t) / δ⌉₊
      have h2 := Nat.le_ceil ((c 0 - t) / δ)
      rw [div_le_iff₀ hδ] at h2
      change c (-(⌈(c 0 - t) / δ⌉₊ : ℤ)) ≤ t
      linarith⟩
  refine ⟨n, hn, ?_⟩
  by_contra h
  rw [not_lt] at h
  have := hmax (n + 1) h
  omega

/-- A function on the integers that repeats after `p` steps repeats after any whole number of
such steps. -/
private theorem repeat_mul {α : Type*} {f : ℤ → α} {p : ℤ} (h : ∀ n, f (n + p) = f n) :
    ∀ (k : ℕ) (n : ℤ), f (n + k * p) = f n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [show n + ((k + 1 : ℕ) : ℤ) * p = n + k * p + p by push_cast; ring, h, ih]

/-- **Repeating durations give exact recurrence in clock time.**

*Informal claim.* If the arrangements have a great year and their durations repeat, then one
stretch of clock time brings every instant back to the same arrangement.

*How the statement matches.* `w` is the sequence of arrangements, `d n > 0` how long arrangement
`n` lasts, `c n` the clock time at which it begins, and `x` the history in clock time. After
`q * p` arrangements, both the arrangements and the durations have come round, so the clock has
advanced by the same amount `P` from every starting arrangement.

*Where it is narrower.* The arrangements run over all of time, `T = Set.univ`.

*What it shows.* With repeating durations, the great year of arrangements is a period of clock time.
*What it does not show.* That the durations repeat: without that the clock need not recur
(`clock_needs_repeating_durations`).
*Hypotheses.* A great year on all of time (proved consequence of the premises); durations that
repeat, positive durations, a piecewise-constant history covering clock time (formal assumptions).
*Textual status.* Nietzsche says nothing about durations.
*Physical correspondence.* None claimed. -/
theorem clock_period_of_repeating_durations {w : ℤ → S} {d c : ℤ → ℝ} {x : ℝ → S}
    (hgy : GreatYear Set.univ w) (hrep : ∃ q : ℕ, 0 < q ∧ ∀ n, d (n + q) = d n)
    (hpos : ∀ n, 0 < d n) (hc : ∀ n, c (n + 1) = c n + d n) (hx : ClockHistory x w c)
    (hcov : Covers c) : ClockPeriodic x := by
  obtain ⟨p, hp, hgy⟩ := hgy
  obtain ⟨q, hq, hdq⟩ := hrep
  have hwN : ∀ n, w (n + q * p) = w n := repeat_mul (fun n => hgy n trivial trivial) q
  have hdN : ∀ n, d (n + q * p) = d n := by
    intro n
    have := repeat_mul hdq p.toNat n
    rwa [Int.toNat_of_nonneg hp.le, mul_comm] at this
  have hNpos : 0 < (q : ℤ) * p := by positivity
  generalize (q : ℤ) * p = N at hwN hdN hNpos
  -- Over every `N` arrangements the clock advances by the same amount.
  have step : ∀ n, c (n + 1 + N) - c (n + 1) = c (n + N) - c n := by
    intro n
    have h1 := hc (n + N)
    have h2 := hc n
    have h3 := hdN n
    rw [show n + N + 1 = n + 1 + N by ring] at h1
    linarith
  have hshift : ∀ n, c (n + N) - c n = c N - c 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [step]; exact ih
    | pred k ih =>
      have := step (-k - 1)
      rw [show -(k : ℤ) - 1 + 1 = -k by ring] at this
      linarith
  have hmono : ∀ m : ℕ, c 0 < c ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero =>
      have h1 := hc 0
      have h2 := hpos 0
      simp only [Nat.cast_zero, zero_add] at h1 ⊢
      linarith
    | succ m ih =>
      have h1 := hc ((m : ℤ) + 1)
      have h2 := hpos ((m : ℤ) + 1)
      push_cast
      linarith
  have hP : 0 < c N - c 0 := by
    have := hmono (N - 1).toNat
    rw [show ((N - 1).toNat : ℤ) + 1 = N by omega] at this
    linarith
  refine ⟨c N - c 0, hP, fun t => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := hcov t
  have e1 := hshift n
  have e2 := hshift (n + 1)
  rw [hx n t hn1 hn2, ← hwN n]
  refine hx (n + N) (t + (c N - c 0)) (by linarith) ?_
  rw [show n + N + 1 = n + 1 + N by ring]
  linarith

/-- **A lawful tempo gives exact recurrence in clock time.**

*Informal claim.* Time without beginning or end, a fixed law, finitely many states, and each
arrangement lasting a positive time fixed by the arrangement itself: then the arrangements fill
all of clock time, and one stretch of clock time brings every instant back.

*How the statement matches.* `D s` is how long arrangement `s` lasts. Among finitely many states
there is a shortest duration, so the lower bound that `no_zeno` assumes *follows* here, from the
lawful tempo and finitude. If the duration depended on the occurrence instead, it would not
(`zeno_without_lower_bound`). The great year comes from
`great_year_of_finite_states`, and since each duration is fixed by its arrangement, the durations
repeat with it.

*Where it is narrower.* That the tempo is fixed by the arrangement is a premise Nietzsche does not
state. It is an interpretive reading: "vollkommen gleiche" states, being perfectly identical, also
last equally long.

*What it shows.* A lawful tempo gives both the lower bound and exact recurrence in clock time.
*What it does not show.* That Nietzsche's states fix their own durations: he does not say so.
*Hypotheses.* P5 on all of time; finitely many actual states (from P1 and P2); a duration fixed by
each arrangement (textual inference from "vollkommen gleiche" states); a piecewise-constant history
(formal assumption).
*Textual status.* The tempo premise reads 11[245]'s "vollkommen gleicher Zustände" (perfectly
identical states) as including how long they last: textual inference.
*Physical correspondence.* None claimed. -/
theorem clock_recurrence_of_lawful_tempo {w : ℤ → S} {c : ℤ → ℝ} {x : ℝ → S} (D : S → ℝ)
    (h_det : AutonomousLaw Set.univ w) (hfin : (w '' Set.univ).Finite) (hD : ∀ s, 0 < D s)
    (hc : ∀ n, c (n + 1) = c n + D (w n)) (hx : ClockHistory x w c) :
    Covers c ∧ ClockPeriodic x := by
  have hgy := great_year_of_finite_states (fun _ _ => trivial) h_det hfin
  -- The shortest duration.
  obtain ⟨s₀, -, hmin⟩ := Set.exists_min_image _ D hfin ⟨w 0, 0, trivial, rfl⟩
  have hcov := no_zeno (hD s₀) (fun n => hmin _ ⟨n, trivial, rfl⟩) hc
  refine ⟨hcov, clock_period_of_repeating_durations (d := fun n => D (w n)) hgy ?_
    (fun n => hD _) hc hx hcov⟩
  obtain ⟨p, hp, hgy'⟩ := hgy
  refine ⟨p.toNat, by omega, fun n => ?_⟩
  rw [Int.toNat_of_nonneg hp.le, hgy' n trivial trivial]

/-- **Without repeating durations, the clock need not recur.** Two arrangements alternate
forever, so the arrangements have a great year, and every arrangement lasts at least one second.
But at clock time `0` the tempo slows: before it each arrangement lasts one second, after it two.
No stretch of clock time brings every instant back, because shifting far enough back carries two
instants in one slow arrangement into two different fast ones. So the clock recurs only if the
durations repeat too.

*What it shows.* Exact recurrence in clock time needs the durations to repeat.
*What it does not show.* That the return of the same arrangement after the same number of steps
fails: it holds whatever the durations.
*Hypotheses.* None; a countermodel.
*Textual status.* Bears on "Die Wiederkunft des Gleichen" (11[141]): the return of the same, not of
the same clock instant.
*Physical correspondence.* None claimed. -/
theorem clock_needs_repeating_durations :
    ∃ (w : ℤ → Bool) (d c : ℤ → ℝ) (x : ℝ → Bool), GreatYear Set.univ w ∧ (∀ n, 0 < d n) ∧
      (∀ n, c (n + 1) = c n + d n) ∧ ClockHistory x w c ∧ Covers c ∧ ¬ ClockPeriodic x := by
  set d : ℤ → ℝ := fun n => if n < 0 then 1 else 2 with hd
  set c : ℤ → ℝ := fun n => if n < 0 then (n : ℝ) else 2 * n with hcdef
  set x : ℝ → Bool := fun t => if t < 0 then decide (⌊t⌋ % 2 = 0) else decide (⌊t / 2⌋ % 2 = 0)
    with hxdef
  have hc : ∀ n, c (n + 1) = c n + d n := by
    intro n
    simp only [hd, hcdef]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · omega
    · obtain rfl : n = -1 := by omega
      norm_num
    · push_cast; ring
  refine ⟨fun n => decide (n % 2 = 0), d, c, x, ⟨2, two_pos, fun n _ _ => ?_⟩, fun n => ?_, hc,
    fun n t h1 h2 => ?_, no_zeno one_pos (fun n => ?_) hc, ?_⟩
  · exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · simp only [hd]; split_ifs <;> norm_num
  · -- Inside arrangement `n`, the clock shows `w n`.
    simp only [hcdef] at h1 h2
    simp only [hxdef]
    by_cases hn : n < 0
    · simp only [hn, ↓reduceIte] at h1
      have hlt : t < n + 1 := by
        split_ifs at h2 with h
        · push_cast at h2; exact h2
        · push_cast at h2; obtain rfl : n = -1 := by omega
          push_cast at h2 ⊢; linarith
      have ht : t < 0 := by
        have : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (show n + 1 ≤ 0 by omega)
        linarith
      simp only [ht, ↓reduceIte, Int.floor_eq_iff.mpr ⟨h1, hlt⟩]
    · have hn1 : ¬ n + 1 < 0 := by omega
      simp only [hn, hn1, ↓reduceIte] at h1 h2
      push_cast at h2
      have ht : ¬ t < 0 := by
        have : (0 : ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
        linarith
      have hfl : ⌊t / 2⌋ = n :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      simp only [ht, ↓reduceIte, hfl]
  · simp only [hd]; split_ifs <;> norm_num
  · -- No clock period: go back far enough and compare the instants `0` and `1`.
    rintro ⟨P, hP, hper⟩
    have back : ∀ (k : ℕ) (t : ℝ), x (t - k * P) = x t := by
      intro k
      induction k with
      | zero => intro t; simp
      | succ k ih =>
        intro t
        have := hper (t - ((k + 1 : ℕ) : ℝ) * P)
        rw [show t - ((k + 1 : ℕ) : ℝ) * P + P = t - k * P by push_cast; ring] at this
        rw [← this, ih]
    set k : ℕ := ⌈1 / P⌉₊ + 1
    have hk : 1 < k * P := by
      have h1 : 1 / P < k := by
        have := Nat.le_ceil (1 / P)
        simp only [k]
        push_cast
        linarith
      rwa [div_lt_iff₀ hP] at h1
    have h0 := back k 0
    have h1 := back k 1
    have a0 : (0 : ℝ) - k * P < 0 := by linarith
    have a1 : (1 : ℝ) - k * P < 0 := by linarith
    have b0 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
    have b1 : ¬ (1 : ℝ) < 0 := by norm_num
    simp only [hxdef, a0, a1, b0, b1, ↓reduceIte] at h0 h1
    rw [show (1 : ℝ) - k * P = (0 - k * P) + 1 by ring, Int.floor_add_one] at h1
    norm_num [Int.floor_eq_iff] at h0 h1
    omega

/-! ## What finitude does not give -/

/-- **Without a lower bound on durations, transitions can crowd together.** Every arrangement
lasts a positive time, and the world alternates between two arrangements under an autonomous law.
But arrangement `n ≥ 0` lasts `2⁻ⁿ`, so the transition times converge to `c 0 + 2`: infinitely
many transitions fill a finite stretch of clock time, and no arrangement holds at `c 0 + 2`.

*What it shows.* Infinitely many transitions of positive duration need not take unbounded time.
Finitely many states and an autonomous law do not give `no_zeno`'s lower bound when the duration
depends on the occurrence rather than on the arrangement: the same arrangement lasts `1` at tick
`0` and `1/4` at tick `2`, so no duration function of the state fits. *What it does not show.*
That Nietzsche's durations depend on the occurrence. *Hypotheses.* None; a countermodel.
*Textual status.* Nietzsche says nothing about durations; see `clock_recurrence_of_lawful_tempo`.
*Physical correspondence.* None claimed. -/
theorem zeno_without_lower_bound :
    ∃ (w : ℤ → Bool) (d c : ℤ → ℝ), (∀ n, 0 < d n) ∧ (∀ n, c (n + 1) = c n + d n) ∧
      AutonomousLaw Set.univ w ∧ (¬ ∃ D : Bool → ℝ, ∀ n, d n = D (w n)) ∧
      (∀ n : ℕ, c n < c 0 + 2) ∧
      Filter.Tendsto (fun n : ℕ => c n) Filter.atTop (nhds (c 0 + 2)) ∧ ¬ Covers c := by
  set d : ℤ → ℝ := fun n => if n < 0 then 1 else (1 / 2) ^ n.toNat with hd
  set c : ℤ → ℝ := fun n => if n < 0 then (n : ℝ) else 2 - 2 * (1 / 2) ^ n.toNat with hcdef
  have c0 : c 0 = 0 := by simp [hcdef]
  have cnat : ∀ n : ℕ, c n = 2 - 2 * (1 / 2) ^ n := fun n => by simp [hcdef]
  have clt : ∀ n, c n < 2 := by
    intro n
    simp only [hcdef]
    split_ifs with h
    · have : (n : ℝ) < 0 := by exact_mod_cast h
      linarith
    · have : (0 : ℝ) < (1 / 2) ^ n.toNat := by positivity
      linarith
  have hc : ∀ n, c (n + 1) = c n + d n := by
    intro n
    rcases lt_trichotomy n (-1) with h | rfl | h
    · simp only [hcdef, hd, show n < 0 by omega, show n + 1 < 0 by omega, ↓reduceIte]
      push_cast
      ring
    · norm_num [hcdef, hd]
    · lift n to ℕ using (by omega)
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, cnat, cnat]
      simp only [hd, show ¬ (n : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast]
      ring
  refine ⟨fun n => decide (n % 2 = 0), d, c, fun n => ?_, hc, ⟨fun b => !b, fun t _ _ => ?_⟩,
    ?_, fun n => by rw [c0]; linarith [clt n], ?_, fun hcov => ?_⟩
  · simp only [hd]
    split_ifs <;> positivity
  · rcases Int.emod_two_eq_zero_or_one t with h | h <;>
      simp [h, Int.add_emod]
  · rintro ⟨D, hD⟩
    have a := hD 0
    have b := hD 2
    simp only [hd] at a b
    norm_num at a b
    linarith
  · have e : (fun n : ℕ => c n) = fun n => 2 - 2 * (1 / 2 : ℝ) ^ n := funext cnat
    have lim := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2)
    rw [mul_zero, sub_zero] at lim
    rw [e, c0, zero_add]
    exact lim
  · obtain ⟨n, -, hn⟩ := hcov 2
    linarith [clt (n + 1)]

/-- **Infinite clock time with a single transition.** The world shows one arrangement before
clock time `0` and another from `0` on, for ever. Clock time is infinite in both directions, yet
the world cannot be read as a sequence of arrangements that fill all of clock time, each lasting a
finite, positive time and each different from the last.

*What it shows.* Infinite elapsed time does not give infinitely many completed transitions.
Nietzsche's step in 11[202], "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen, d.h.
alle möglichen Entwicklungen müssen schon dagewesen sein" (up to this moment an infinity has
already elapsed, that is, all possible developments must already have been here), needs every
arrangement to end. The tick model builds that in: each duration is a finite number.
*What it does not show.* A failure of the infinite past: time here has no beginning. Nor that
Nietzsche allowed an arrangement to last for ever; 11[148]'s "nie einen Augenblick der Ruhe"
(never a moment of rest) suggests he did not. *Hypotheses.* None; a countermodel.
*Textual status.* The premise it isolates, that every arrangement ends, is a *formal assumption*
of the tick model. *Physical correspondence.* None claimed. -/
theorem infinite_time_one_transition :
    ∃ x : ℝ → Bool, (∀ t, t < 0 → x t = false) ∧ (∀ t, 0 ≤ t → x t = true) ∧
      ¬ ∃ (w : ℤ → Bool) (c : ℤ → ℝ), ClockHistory x w c ∧ Covers c ∧
        (∀ n, c n < c (n + 1)) ∧ NeverAtRest Set.univ w := by
  refine ⟨fun t => decide (0 ≤ t), fun t ht => by simp [not_le.mpr ht],
    fun t ht => by simp [ht], ?_⟩
  rintro ⟨w, c, hx, hcov, hinc, hrest⟩
  obtain ⟨n, hn1, hn2⟩ := hcov 0
  have a := hx n 0 hn1 hn2
  have b := hx (n + 1) (c (n + 1)) le_rfl (hinc (n + 1))
  simp only [le_refl, decide_true] at a
  simp only [hn2.le, decide_true] at b
  exact hrest n trivial trivial (b.symm.trans a)

end EternalRecurrence.ContinuousTime
