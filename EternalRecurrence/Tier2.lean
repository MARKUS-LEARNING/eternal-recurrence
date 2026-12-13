/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic
import EternalRecurrence.Tier0

/-!
# Tier 2. Simmel's wheels on a real circle

Georg Simmel (1907) answered Nietzsche with a machine: wheels on one axle, turning at speeds
whose ratio is irrational. Even this tiny, deterministic, perfectly regular world never shows
the same configuration twice (`wheels_never_repeat`). What it lacks is finitely many states:
a wheel can point in infinitely many directions.

A wheel's position is a point of `UnitAddCircle`, the real line wrapped around so that `0` and
`1` are the same point. Position `0` is the starting mark, `1/2` is half a turn away. A wheel
with speed `v` (turns per second) is at position `t * v` after `t` seconds.

## What is proved

* Back to whole numbers: `√n` is irrational exactly when `k² = n t²` has no solution with
  `t > 0`, so Tier 0's theorem and "√2 is irrational" are the same fact.
* Wheels: exact return never happens at irrational speed ratios, always happens at rational ones.
* Density: the irrational wheel nevertheless comes as close as you like to *every* position.
-/

namespace EternalRecurrence

open Function Filter Topology

/-! ## √2, twice -/

/-- √2 is irrational. Use Mathlib's `irrational_sqrt_two`, which this only renamed. -/
@[deprecated irrational_sqrt_two (since := "2026-12-13")]
theorem sqrt_two_is_irrational : Irrational (√2) := irrational_sqrt_two

/-- **The whole-number statement and the real-number statement are the same**, for every `n`.

Stated for a general `n` on purpose: for `n = 2` alone both sides are simply true, and an
equivalence between two true statements says nothing. Here both sides can fail together, for
example at `n = 4`.

*What it shows.* The arithmetic behind the wheels that never realign.
*What it does not show.* Anything about the world.
*Hypotheses.* A natural number `n`.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem irrational_sqrt_iff_no_square_ratio (n : ℕ) :
    Irrational (√(n : ℝ)) ↔ ¬ ∃ t k : ℕ, 0 < t ∧ k * k = n * (t * t) := by
  rw [Irrational, not_iff_not]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.den, q.num.natAbs, q.den_pos, ?_⟩
    have hsq : (q : ℝ) * q = n := by rw [hq]; exact Real.mul_self_sqrt n.cast_nonneg
    have hsq : q * q = n := by exact_mod_cast hsq
    have hint : q.num * q.num = n * (q.den * q.den) := by
      have : (q.num : ℚ) * q.num = n * (q.den * q.den) := by
        rw [← hsq, ← Rat.mul_den_eq_num q]
        ring
      exact_mod_cast this
    zify
    rw [← hint, ← abs_mul_abs_self q.num]
  · rintro ⟨t, k, ht, h⟩
    refine ⟨(k : ℚ) / t, ?_⟩
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have h' : (k : ℝ) * k = n * (t * t) := by exact_mod_cast h
    push_cast
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq n.cast_nonneg (by positivity)]
    field_simp
    linarith

/-- Tier 0's hand-made descent argument, on its own, yields the irrationality of `√2`. -/
theorem sqrt_two_irrational_from_tier0 : Irrational (√2) := by
  simpa using (irrational_sqrt_iff_no_square_ratio 2).2 simmel_wheels_never_realign

/-! ## One wheel, observed once per tick -/

/-- One tick of a wheel that turns by `a` (as a fraction of a full turn). -/
def rotate (a x : UnitAddCircle) : UnitAddCircle := x + a

/-- After `n` ticks the wheel has turned by `n` times `a`. -/
theorem rotate_iterate (a x : UnitAddCircle) (n : ℕ) : (rotate a)^[n] x = x + n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, rotate, succ_nsmul, add_assoc]

/-- A real number sits on the starting mark exactly when it is a whole number of turns. -/
theorem on_mark_iff (x : ℝ) : (x : UnitAddCircle) = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

/-- **An irrational wheel never returns exactly.**

*Informal claim.* If each tick turns the wheel by an irrational fraction of a circle, it never
again points in a direction it has pointed in before.

*How the statement matches.* For every start `x` and every `n > 0`, the position after `n` ticks
differs from `x`. Since `x` is arbitrary, this covers repeats between any two moments.

*What it shows.* A world with a continuum of states and an irrational motion never returns exactly.
*What it does not show.* That such a world is Nietzsche's: it has infinitely many states, which
premise 2 excludes.
*Hypotheses.* A wheel turning by an irrational step (formal assumption).
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem irrational_wheel_never_returns {a : ℝ} (ha : Irrational a) (x : UnitAddCircle)
    {n : ℕ} (hn : 0 < n) : (rotate a)^[n] x ≠ x := by
  rw [rotate_iterate, Ne, add_eq_left, ← AddCircle.coe_nsmul, on_mark_iff]
  rintro ⟨k, hk⟩
  refine (ha.natCast_mul hn.ne').ne_int k ?_
  rw [hk, nsmul_eq_mul]

/-- **A rational wheel returns on schedule.** If each tick turns the wheel by `p / q` of a
circle, it is exactly back after `q` ticks, from any starting position.

*What it shows.* Rational motion returns exactly.
*What it does not show.* Anything about irrational motion.
*Hypotheses.* A wheel turning by `p/q` (formal assumption).
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem rational_wheel_returns (p : ℤ) {q : ℕ} (hq : 0 < q) (x : UnitAddCircle) :
    (rotate ((p / q : ℝ) : UnitAddCircle))^[q] x = x := by
  rw [rotate_iterate, add_eq_left, ← AddCircle.coe_nsmul, on_mark_iff]
  refine ⟨p, ?_⟩
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [nsmul_eq_mul]
  field_simp

/-- The two cases together: a wheel ever returns exactly if and only if its step is rational. -/
theorem wheel_returns_iff_rational (a : ℝ) (x : UnitAddCircle) :
    (∃ n, 0 < n ∧ (rotate a)^[n] x = x) ↔ ¬ Irrational a := by
  constructor
  · rintro ⟨n, hn, h⟩ ha
    exact irrational_wheel_never_returns ha x hn h
  · intro ha
    obtain ⟨r, rfl⟩ := not_not.mp ha
    refine ⟨r.den, r.den_pos, ?_⟩
    have := rational_wheel_returns r.num r.den_pos x
    rwa [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_div, Rat.num_div_den] at this

/-! ## Several wheels, in continuous time -/

/-- The position after `t` seconds of a wheel that starts on its mark with speed `v`. -/
def wheel (v t : ℝ) : UnitAddCircle := ((t * v : ℝ) : UnitAddCircle)

/-- **Two wheels at an irrational speed ratio never realign**, in continuous time: no real
moment `t ≠ 0`, before or after the start, has both on their marks.

*What it shows.* Simmel's point: such wheels never come back together.
*What it does not show.* That Nietzsche's world contains such wheels.
*Hypotheses.* Two wheels at an irrational speed ratio (formal assumption).
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem wheels_never_realign {u v : ℝ} (h : Irrational (v / u)) {t : ℝ}
    (ht : t ≠ 0) : ¬ (wheel u t = 0 ∧ wheel v t = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨j, hj⟩ := (on_mark_iff _).1 h1
  obtain ⟨k, hk⟩ := (on_mark_iff _).1 h2
  refine h ⟨(k : ℚ) / j, ?_⟩
  push_cast
  rw [hj, hk, mul_div_mul_left _ _ ht]

/-- **Two wheels at an irrational speed ratio never show the same configuration twice**: at two
different real times, at least one wheel points in a different direction.

*What it shows.* No configuration of the pair ever recurs.
*What it does not show.* That they do not nearly recur: they do (`wheels_return_approximately`).
*Hypotheses.* Two wheels at an irrational speed ratio (formal assumption).
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem wheels_never_repeat {u v : ℝ} (h : Irrational (v / u)) {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    ¬ (wheel u t₁ = wheel u t₂ ∧ wheel v t₁ = wheel v t₂) := by
  rintro ⟨h1, h2⟩
  have shift : ∀ w, wheel w (t₁ - t₂) = wheel w t₁ - wheel w t₂ := by
    intro w
    simp only [wheel, sub_mul, AddCircle.coe_sub]
  refine wheels_never_realign h (sub_ne_zero.2 ht) ⟨?_, ?_⟩
  · rw [shift, h1, sub_self]
  · rw [shift, h2, sub_self]

/-- Tier 0's two wheels, speeds `1` and `√2`, now for every real time `t ≠ 0`.

*What it shows.* The case of the speed ratio √2.
*What it does not show.* Anything beyond that case.
*Hypotheses.* None.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem sqrt_two_wheels_never_realign {t : ℝ} (ht : t ≠ 0) :
    ¬ (wheel 1 t = 0 ∧ wheel (√2) t = 0) :=
  wheels_never_realign (by simpa using irrational_sqrt_two) ht

/-- **Simmel's own machine never realigns.** Three wheels at speeds `1`, `2` and `1/π`, as in
Simmel's footnote (*Schopenhauer und Nietzsche*, 1907, pp. 250–251). Simmel checks only the
moments when the first wheel has made whole turns; this covers every moment. The first and third
wheels alone already prevent a return.

*What it shows.* Simmel's own example.
*What it does not show.* That it refutes Nietzsche's argument, whose premise 2 excludes it.
*Hypotheses.* None.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem three_wheels_never_realign {t : ℝ} (ht : t ≠ 0) :
    ¬ (wheel 1 t = 0 ∧ wheel 2 t = 0 ∧ wheel (1 / Real.pi) t = 0) := fun ⟨h1, _, h3⟩ =>
  wheels_never_realign (by simp [irrational_pi]) ht ⟨h1, h3⟩

/-! ## Never exactly, but arbitrarily close -/

/-- **The irrational wheel's orbit is dense.**

*Informal claim.* The wheel never returns exactly, yet it comes as close as you like to every
position on the circle, its starting point included.

*How the statement matches.* `DenseRange` says that every open arc, however small, contains the
wheel's position at some tick `n = 0, 1, 2, …`. Only forward time is used.

*Source.* Mathlib proves density for `n` ranging over all integers, and that in a compact group
forward multiples have the same closure as two-sided ones. This theorem joins the two.

*What it shows.* Never exactly, but arbitrarily close.
*What it does not show.* Exact return.
*Hypotheses.* An irrational step (formal assumption).
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem irrational_wheel_dense {a : ℝ} (ha : Irrational a) (x : UnitAddCircle) :
    DenseRange (fun n : ℕ => (rotate a)^[n] x) := by
  have hz : DenseRange (· • (a : UnitAddCircle) : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using ha)
  have hn : DenseRange (· • (a : UnitAddCircle) : ℕ → UnitAddCircle) :=
    denseRange_zsmul_iff_nsmul.1 hz
  have := (Homeomorph.addLeft x).surjective.denseRange.comp hn (Homeomorph.addLeft x).continuous
  simpa [Function.comp_def, rotate_iterate] using this

end EternalRecurrence
