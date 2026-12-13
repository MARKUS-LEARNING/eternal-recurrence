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
world. This file puts continuous clock time back. It shows that, given one reading of his words,
the ticks are forced by Nietzsche's finite count rather than imposed by the model. His own picture
of becoming is already one of steps: in 11[245] "alles Werden bewegt sich in der Wiederholung
einer bestimmten Zahl vollkommen gleicher Zustände" (all becoming moves in the repetition of a
determinate number of perfectly identical states).

* **A finite world cannot flow** (`finite_world_cannot_flow`). To pass continuously from one
  arrangement to another, the world would have to pass through others in between, and between
  finitely many separate arrangements there are none. So it holds each arrangement for a while
  and then passes to the next. With infinitely many states it can flow, as a wheel like Simmel's
  does (`infinitely_many_states_can_flow`).
* **The two infinities coincide.** Nietzsche reasons from infinite time to infinitely many
  states: "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen, d.h. alle möglichen
  Entwicklungen müssen schon dagewesen sein" (up to this moment an infinity has already elapsed,
  that is, all possible developments must already have been here; 11[202]). That direction needs
  every arrangement to end. The model assumes it: each duration is a finite number. This is his
  "never at rest" in clock time, as in 36[15], where the world never has the capacity for "being"
  for even "Einen Augenblick" (one moment). The other direction is proved: among finitely many
  arrangements, each lasting a positive time, there is a shortest, so infinitely many
  arrangements take infinitely long and there is no Zeno crowding (`no_zeno`).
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

**Interpretive choices.**
* "Separate states" is read as a `T1Space`: two different arrangements can each be told apart
  from the other. For a finite space this makes every state isolated, so two different
  arrangements have nothing in between. Support: in 11[202] "zwei verschiedene Gesammtlagen
  [können] nichts Gleiches haben" (two different total arrangements can have nothing the same).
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

/-- **A world of finitely many separate states cannot change continuously.** If its history in
clock time is continuous, it shows the same state at every instant. A continuous path stays in
one piece, and finitely many separate states leave no path between two of them. "Separate" is the
interpretive reading of 11[202] given in the module docstring. -/
theorem finite_world_cannot_flow [TopologicalSpace S] [T1Space S] [Finite S] {x : ℝ → S}
    (hx : Continuous x) (s t : ℝ) : x s = x t :=
  hx.isConst_of_preconnectedSpace s t

/-- **With infinitely many states, the world can flow.** A wheel like those of Simmel's machine
turns continuously and does not stand still: after half a time unit it points the other way. So
`finite_world_cannot_flow` needs its finiteness. -/
theorem infinitely_many_states_can_flow : Continuous (wheel 1) ∧ wheel 1 (1 / 2) ≠ wheel 1 0 := by
  refine ⟨continuous_quotient_mk'.comp (by fun_prop), fun h => ?_⟩
  simp only [wheel, mul_one, AddCircle.coe_zero] at h
  obtain ⟨k, hk⟩ := (on_mark_iff _).1 h
  have : (2 * k : ℝ) = 1 := by rw [hk]; norm_num
  norm_cast at this
  omega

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

/-- **No Zeno.** If no arrangement lasts less than some `δ > 0`, the arrangements fill all of
clock time, past and future: infinitely many of them take infinitely long. This is the direction
from infinitely many arrangements to infinite time. Nietzsche's direction, from infinite time to
infinitely many arrangements, rests on each arrangement ending, which the model assumes. -/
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

*Where it is narrower.* The arrangements run over all of time, `T = Set.univ`. -/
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
there is a shortest duration, so `no_zeno` applies. The great year comes from
`great_year_of_finite_states`, and since each duration is fixed by its arrangement, the durations
repeat with it.

*Where it is narrower.* That the tempo is fixed by the arrangement is a premise Nietzsche does not
state. It is an interpretive reading: "vollkommen gleiche" states, being perfectly identical, also
last equally long. -/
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
durations repeat too. -/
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

end EternalRecurrence.ContinuousTime
