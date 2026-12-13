/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import EternalRecurrence.Tier2

/-!
# Tier 3. Poincaré recurrence: what is true of continuous worlds

Henri Poincaré (1890) proved the statement that survives Simmel's objection. Drop "finitely many
states". Ask instead that the space of states have finite total *size*, and that the rule
neither squeeze nor stretch it. Then almost every state that starts in a region comes back to that
region infinitely often (`poincare_recurrence`). If the space also has a notion of nearness,
almost every state comes back *arbitrarily close* to itself (`poincare_recurrence_nhds`).

Time still moves in ticks here: the rule is applied once per tick. What changed from Tier 1 is
that the space of states may be infinite.

"Size" is made precise by a *measure* `μ`: length, area, volume, or probability.

Applied to the wheels, this closes the circle: they never realign exactly (Tier 2), and they come
back as nearly as you please, infinitely often (`sqrt_two_wheels_return_approximately`).
-/

namespace EternalRecurrence

open MeasureTheory Filter Function Topology

/-- **Poincaré recurrence.**

*Informal claim.* Take a world whose states fill a space of finite total size, and a rule that
preserves size. Pick any region `s`. Then almost every state that starts in `s` comes back to `s`
infinitely often.

*How the statement matches.* `IsFiniteMeasure μ` is finite total size. `MeasurePreserving f μ μ`
says the states that land in a region have the same total size as the region. `∀ᵐ x ∂μ` means
"for all `x` outside a set of size zero". `∃ᶠ n in atTop` means "for infinitely many `n`".

*Where it is narrower.* It promises a return to the *region*, not to the exact state, and it
allows exceptions of total size zero. If `s` itself has size zero, it says nothing.

*Source.* Wrapped from Mathlib's theory of conservative systems.

*What it shows.* Poincaré's recurrence theorem: what survives Simmel's objection without finitely
many states.
*What it does not show.* Exact return, or return of every point: only almost every point, and only
to a region.
*Hypotheses.* A measure-preserving map on a space of finite total measure (formal assumption, not
Nietzsche's).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* Established physics, not formalized here: a Hamiltonian flow preserves
phase-space volume (Liouville's theorem), so on a bounded energy surface this theorem applies to it.
Mathlib has no Hamiltonian flows. -/
theorem poincare_recurrence {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n in atTop, f^[n] x ∈ s :=
  hf.conservative.ae_mem_imp_frequently_image_mem hs.nullMeasurableSet

/-- **Poincaré recurrence, "arbitrarily close" form.**

*Informal claim.* In a world of finite total size whose rule preserves size, almost every state
comes back as close as you like to itself, infinitely often.

*How the statement matches.* `U ∈ 𝓝 x` says `U` is a neighbourhood of `x`: it contains every
state close enough to `x`. The conclusion holds for all of them at once, for almost every `x`.

*Where it is narrower.* The space must have a countable basis of open sets (true of every space in
this project), and the open sets must be measurable.

*Source.* Wrapped from Mathlib.

*What it shows.* Approximate return to the starting point itself.
*What it does not show.* Exact return.
*Hypotheses.* As `poincare_recurrence`, with a second-countable topology (formal assumption).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* Established physics, not formalized here: a Hamiltonian flow preserves
phase-space volume (Liouville's theorem), so on a bounded energy surface this theorem applies to it.
Mathlib has no Hamiltonian flows. -/
theorem poincare_recurrence_nhds {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ U :=
  hf.conservative.ae_frequently_mem_of_mem_nhds

/-- A region of positive size really does contain a state that keeps returning. -/
theorem poincare_recurrence_exists {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ) {s : Set X}
    (hs : MeasurableSet s) (hpos : μ s ≠ 0) :
    ∃ x ∈ s, ∃ᶠ n in atTop, f^[n] x ∈ s := by
  obtain ⟨x, hx, h⟩ :=
    ((frequently_ae_mem_iff.2 hpos).and_eventually (poincare_recurrence hf hs)).exists
  exact ⟨x, hx, h hx⟩

/-- Turning a wheel preserves arc length. -/
theorem rotate_measurePreserving (a : UnitAddCircle) :
    MeasurePreserving (rotate a) volume volume :=
  measurePreserving_add_right volume a

/-- **Any finite set of wheels, at any speeds, returns approximately, infinitely often.**

*Informal claim.* However many wheels there are, whatever their speeds and starting positions,
and however small the tolerance `ε`, there are infinitely many ticks at which *all* the wheels
are simultaneously within `ε` of where they started.

*How the proof goes.* The joint position of the wheels is a point of a finite-volume space, and
turning them all preserves volume. So Poincaré recurrence gives *some* starting position `y` that
returns. A turn moves every position by the same amount, so if `y` nearly returns, every
position does. That is how "almost every" becomes "every" here.

*What it shows.* Any finite set of wheels comes back as close as you like, infinitely often
(Dirichlet, Kronecker).
*What it does not show.* Exact return: at irrational ratios it never happens
(`wheels_never_realign`).
*Hypotheses.* Finitely many wheels at any speeds.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem wheels_return_approximately {ι : Type*} [Finite ι] (a x : ι → UnitAddCircle)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, ∀ i, dist ((rotate (a i))^[n] (x i)) (x i) < ε := by
  have := Fintype.ofFinite ι
  have hiter : ∀ (n : ℕ) (y : ι → UnitAddCircle), (· + a)^[n] y = y + n • a := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, succ_nsmul, add_assoc]
  obtain ⟨y, hy, hret⟩ := poincare_recurrence_exists
    (measurePreserving_add_right (volume : Measure (ι → UnitAddCircle)) a)
    (Metric.isOpen_ball (x := (0 : ι → UnitAddCircle)) (ε := ε / 2)).measurableSet
    (Metric.isOpen_ball.measure_ne_zero _ ⟨0, Metric.mem_ball_self (by positivity)⟩)
  refine hret.mono fun n hn i => ?_
  rw [hiter] at hn
  have key : dist (y + n • a) y < ε := by
    have := dist_triangle_right (y + n • a) y 0
    rw [Metric.mem_ball] at hn hy
    linarith
  calc dist ((rotate (a i))^[n] (x i)) (x i)
      = dist (y i + n • a i) (y i) := by simp [rotate_iterate, dist_eq_norm]
    _ ≤ dist (y + n • a) y := dist_le_pi_dist (y + n • a) y i
    _ < ε := key

/-- Reading a wheel of speed `v` at whole second `n` is the same as ticking it `n` times. -/
theorem wheel_natCast (v : ℝ) (n : ℕ) : wheel v n = (rotate (v : UnitAddCircle))^[n] 0 := by
  rw [rotate_iterate, zero_add, wheel, ← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- **Two wheels at speeds `1` and `√2` return approximately, infinitely often, and never exactly.**

*Informal claim.* One wheel turns once per second, the other `√2` times per second. For any
tolerance `ε`, there are infinitely many seconds at which the first wheel is exactly on its mark
and the second is within `ε` of its mark, yet still off it.

*How the statement matches.* `dist` is distance along the circle, in turns. `0 < dist …` is
Simmel's half of the truth, and `dist … < ε` is Poincaré's.

*What it shows.* The answer to Simmel for his simplest case.
*What it does not show.* Exact return.
*Hypotheses.* None.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem sqrt_two_wheels_return_approximately {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, wheel 1 n = 0 ∧
      0 < dist (wheel (√2) n) 0 ∧ dist (wheel (√2) n) 0 < ε := by
  have h := wheels_return_approximately (fun _ : Unit => ((√2 : ℝ) : UnitAddCircle)) 0 hε
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
  have h1 : wheel 1 n = 0 := (on_mark_iff _).2 ⟨n, by simp⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.2.ne'
  refine ⟨h1, dist_pos.2 fun h2 => sqrt_two_wheels_never_realign hn0 ⟨h1, h2⟩, ?_⟩
  simpa [wheel_natCast] using hn.1 ()

@[deprecated sqrt_two_wheels_return_approximately (since := "2026-12-13")]
alias simmel_wheels_return_approximately := sqrt_two_wheels_return_approximately

/-- **Simmel's own machine returns approximately, infinitely often, and never exactly.** Its three
wheels turn at speeds `1`, `2` and `1/π` (`three_wheels_never_realign`).

*What it shows.* The answer to Simmel for his own example.
*What it does not show.* Exact return.
*Hypotheses.* None.
*Textual status.* None: a different question from Nietzsche's. Georg Simmel's objection (1907), not
a passage of Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem three_wheels_return_approximately {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, wheel 1 n = 0 ∧ wheel 2 n = 0 ∧
      0 < dist (wheel (1 / Real.pi) n) 0 ∧ dist (wheel (1 / Real.pi) n) 0 < ε := by
  have h := wheels_return_approximately (fun _ : Unit => ((1 / Real.pi : ℝ) : UnitAddCircle)) 0 hε
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
  have h1 : wheel 1 n = 0 := (on_mark_iff _).2 ⟨n, by simp⟩
  have h2 : wheel 2 n = 0 := (on_mark_iff _).2 ⟨n * 2, by simp⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.2.ne'
  refine ⟨h1, h2, dist_pos.2 fun h3 => three_wheels_never_realign hn0 ⟨h1, h2, h3⟩, ?_⟩
  simpa [wheel_natCast] using hn.1 ()

end EternalRecurrence
