/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import EternalRecurrence.Argument
import EternalRecurrence.ContinuousTime

/-!
# The harmonic oscillator: a comparison

A different question from Nietzsche's. He never discusses oscillators; nothing here formalizes a
passage of his. The oscillator is the simplest physical system with a conserved quantity, an
autonomous law, a continuum of states of the same energy, and exact recurrence. So it is a physical
counterpart of `recurrence_without_finite_arrangements`: finitely many admissible arrangements
suffice for the conclusion, given the other premises, but are not necessary for it.

**The system.** A unit mass on a spring of frequency `ω`. Its state is a position and a momentum,
`z = (x, p)`, and it obeys Newton's equation `x' = p`, `p' = -ω² x` (`flow_solves`). The flow is
written out explicitly, because Mathlib has no general theory of Hamiltonian flows; the theorems
below are proved for this solution, not derived from Hamiltonian mechanics.

**What is proved.**
* The flow solves the equation of motion (`flow_solves`), conserves the energy
  `(p² + ω² x²) / 2` (`energy_flow`), composes like a law that does not depend on the time
  (`flow_add`), and returns exactly after `2π / ω` (`flow_periodic`).
* Each positive energy has infinitely many states (`energy_level_infinite`), and the oscillator
  passes through infinitely many of them continuously (`orbit_infinite`, which uses
  `finite_world_cannot_flow`).
* Observed at ticks of length `τ`, the oscillator is a world in the sense of `Argument.lean`. If
  `ωτ / 2π` is rational it has a great year (`sampled_great_year_of_rational`); if irrational it
  has none, and takes infinitely many states (`sampled_no_great_year_of_irrational`). This is
  `great_year_iff_finite_states` in a physical system.
* At half-turn ticks, all of Nietzsche's premises but the second hold, and so does his whole
  conclusion (`oscillator_recurrence_without_finite_arrangements`).

**What is not claimed.** One oscillator is one degree of freedom, not "the world of forces". The
theorems show that a premise of Nietzsche's is not necessary; they do not show that his world works
this way, and they do not replace his premise 2, which is the route his argument takes. Two
oscillators at an irrational frequency ratio are Simmel's wheels (`Tier2.lean`): they never realign.
-/

namespace EternalRecurrence.Oscillator

open EternalRecurrence.Argument EternalRecurrence.ContinuousTime Real

/-- The state after time `t`, starting from `z = (x, p)`: position and momentum of a unit mass on a
spring of frequency `ω`. -/
noncomputable def flow (ω t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * cos (ω * t) + z.2 / ω * sin (ω * t), -(z.1 * ω * sin (ω * t)) + z.2 * cos (ω * t))

/-- The energy of the state `z = (x, p)`: kinetic plus potential. -/
noncomputable def energy (ω : ℝ) (z : ℝ × ℝ) : ℝ := (z.2 ^ 2 + ω ^ 2 * z.1 ^ 2) / 2

variable {ω : ℝ}

/-! ## The oscillator -/

/-- **The flow solves Newton's equation:** `x' = p` and `p' = -ω² x`.

*What it shows.* `flow` is the motion of a unit mass on a spring. *What it does not show.*
Uniqueness of solutions, or anything about other systems. *Hypotheses.* A nonzero frequency.
*Textual status.* None: a comparison. *Physical correspondence.* Established physics: this is the
equation of motion of a linear spring, Hooke's law with Newton's second law. -/
theorem flow_solves (hω : ω ≠ 0) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => (flow ω s z).1) (flow ω t z).2 t ∧
      HasDerivAt (fun s => (flow ω s z).2) (-(ω ^ 2 * (flow ω t z).1)) t := by
  have hc : HasDerivAt (fun s => cos (ω * s)) (-(sin (ω * t) * ω)) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have hs : HasDerivAt (fun s => sin (ω * s)) (cos (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  constructor
  · change HasDerivAt (fun s => z.1 * cos (ω * s) + z.2 / ω * sin (ω * s)) _ t
    convert (hc.const_mul z.1).add (hs.const_mul (z.2 / ω)) using 1
    simp only [flow]
    field_simp
  · change HasDerivAt (fun s => -(z.1 * ω * sin (ω * s)) + z.2 * cos (ω * s)) _ t
    convert ((hs.const_mul (z.1 * ω)).neg).add (hc.const_mul z.2) using 1
    simp only [flow]
    field_simp
    ring

/-- Writing the momentum as `ω k` clears the division in `flow`. -/
private theorem exists_mom (hω : ω ≠ 0) (b : ℝ) : ∃ k, b = ω * k :=
  ⟨b / ω, by field_simp⟩

/-- **Energy is conserved.**

*What it shows.* The flow keeps the energy `(p² + ω² x²) / 2` fixed: the oscillator satisfies
`FixedForce` with energy as its force. *What it does not show.* That Nietzsche's "Kraft" is energy.
*Hypotheses.* A nonzero frequency. *Textual status.* None: a comparison. *Physical
correspondence.* Established physics: conservation of energy for a linear spring. -/
theorem energy_flow (hω : ω ≠ 0) (t : ℝ) (z : ℝ × ℝ) : energy ω (flow ω t z) = energy ω z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨k, rfl⟩ := exists_mom hω b
  simp only [energy, flow, mul_div_cancel_left₀ k hω]
  linear_combination ω ^ 2 * (a ^ 2 + k ^ 2) / 2 * sin_sq_add_cos_sq (ω * t)

/-- **The law does not depend on the time:** running for `t`, then for `s`, is running for
`s + t`.

*What it shows.* The flow is autonomous: the state after a stretch of time depends only on the
present state and the stretch, not on when it starts. *What it does not show.* Anything about
systems whose law depends on time. *Hypotheses.* A nonzero frequency. *Textual status.* None: a
comparison. *Physical correspondence.* Established physics: the spring's law is the same at every
time. -/
theorem flow_add (hω : ω ≠ 0) (s t : ℝ) (z : ℝ × ℝ) :
    flow ω (s + t) z = flow ω s (flow ω t z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨k, rfl⟩ := exists_mom hω b
  simp only [flow, mul_add, cos_add, sin_add, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- **Exact return after one period, `2π / ω`.**

*What it shows.* Every state of the oscillator returns exactly, in clock time, after the same
stretch. *What it does not show.* That a system of several oscillators returns: at an irrational
frequency ratio they never realign (`Tier2.wheels_never_realign`). *Hypotheses.* A nonzero
frequency. *Textual status.* None: a comparison. *Physical correspondence.* Established physics:
the period of a linear spring. -/
theorem flow_periodic (hω : ω ≠ 0) (z : ℝ × ℝ) :
    Function.Periodic (fun t => flow ω t z) (2 * π / ω) := by
  intro t
  have h : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
  simp only [flow, h, cos_add_two_pi, sin_add_two_pi]

/-- **Exact recurrence in clock time**, in the sense of `ContinuousTime.ClockPeriodic`.

*What it shows.* A system with infinitely many states can recur exactly in clock time, which the
ticks of `ContinuousTime.lean` reach only through finitely many states. *What it does not show.*
That Nietzsche's world is such a system. *Hypotheses.* A positive frequency. *Textual status.*
None: a comparison. *Physical correspondence.* Established physics. -/
theorem flow_clock_periodic (hω : 0 < ω) (z : ℝ × ℝ) : ClockPeriodic (fun t => flow ω t z) :=
  ⟨2 * π / ω, by positivity, flow_periodic hω.ne' z⟩

/-! ## Infinitely many states -/

/-- **Each positive energy has infinitely many states.** For `x` between `0` and `√(2c) / ω`, the
state `(x, √(2c - ω² x²))` has energy `c`.

*What it shows.* The oscillator fails `FiniteArrangements`: at its own energy there are infinitely
many admissible states. *What it does not show.* That it visits them all at a given tick
(`sampled_great_year_of_rational`). *Hypotheses.* A positive frequency and a positive energy.
*Textual status.* None: a comparison. *Physical correspondence.* Established physics: the energy
surface of a linear spring is an ellipse. -/
theorem energy_level_infinite {c : ℝ} (hω : 0 < ω) (hc : 0 < c) :
    {z : ℝ × ℝ | energy ω z = c}.Infinite := by
  have hI : (Set.Icc (0 : ℝ) (√(2 * c) / ω)).Infinite := Set.Icc_infinite (by positivity)
  have hinj : Set.InjOn (fun x : ℝ => (x, √(2 * c - ω ^ 2 * x ^ 2))) (Set.Icc 0 (√(2 * c) / ω)) :=
    fun x _ y _ h => (Prod.mk.inj h).1
  refine (Set.Infinite.image hinj hI).mono ?_
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  have h1 : ω * x ≤ √(2 * c) := by
    rw [le_div_iff₀ hω] at hx1
    linarith
  have h2 : ω ^ 2 * x ^ 2 ≤ 2 * c := by
    have h3 := mul_self_le_mul_self (by positivity) h1
    rw [Real.mul_self_sqrt (by positivity)] at h3
    nlinarith
  simp only [Set.mem_ofPred_eq, energy]
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- Half a period turns every state into its opposite. -/
theorem flow_half_period (hω : ω ≠ 0) (z : ℝ × ℝ) : flow ω (π / ω) z = -z := by
  have h : ω * (π / ω) = π := by field_simp
  ext <;> simp [flow, h]

/-- **The oscillator flows through infinitely many states.** Unless it sits at rest at the origin,
its orbit is infinite. By `finite_world_cannot_flow`: a continuous motion through finitely many
separate states would be constant, but half a period turns the state into its opposite.

*What it shows.* Continuous change with exact recurrence, through infinitely many states: the
case `finite_world_cannot_flow` leaves open. *What it does not show.* That Nietzsche's world could
flow; his has finitely many states. *Hypotheses.* A positive frequency, a state other than the
origin. *Textual status.* None: a comparison. *Physical correspondence.* Established physics. -/
theorem orbit_infinite (hω : 0 < ω) {z : ℝ × ℝ} (hz : z ≠ 0) :
    (Set.range fun t => flow ω t z).Infinite := by
  intro hfin
  have := hfin.to_subtype
  have hcont : Continuous fun t => flow ω t z := by
    unfold flow
    fun_prop
  have h := finite_world_cannot_flow
    (hcont.subtype_mk fun t => Set.mem_range_self (f := fun t => flow ω t z) t) 0 (π / ω)
  rw [Subtype.mk.injEq, flow_half_period hω.ne'] at h
  have h0 : flow ω 0 z = z := by simp [flow]
  rw [h0] at h
  apply hz
  ext
  · have := congrArg Prod.fst h
    simp only [Prod.fst_neg] at this
    simp only [Prod.fst_zero]
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    simp only [Prod.snd_zero]
    linarith

/-! ## The oscillator observed at ticks -/

/-- The oscillator observed every `τ` seconds: a world in the sense of `Argument.lean`. -/
noncomputable def sampled (ω τ : ℝ) (z : ℝ × ℝ) (n : ℤ) : ℝ × ℝ := flow ω (n * τ) z

/-- The sampled oscillator has a fixed force, its energy. -/
theorem sampled_fixed_force (hω : ω ≠ 0) (τ : ℝ) (z : ℝ × ℝ) :
    FixedForce Set.univ (sampled ω τ z) (energy ω) :=
  ⟨energy ω z, fun _ _ => energy_flow hω _ z⟩

/-- The sampled oscillator obeys an autonomous law: one tick of the flow. -/
theorem sampled_autonomous (hω : ω ≠ 0) (τ : ℝ) (z : ℝ × ℝ) :
    AutonomousLaw Set.univ (sampled ω τ z) :=
  ⟨flow ω τ, fun n _ _ => by
    simp only [sampled, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm (n * τ) τ,
      flow_add hω]⟩

/-- Away from the origin, the sampled oscillator fails `FiniteArrangements`. -/
theorem sampled_not_finite_arrangements (hω : 0 < ω) (τ : ℝ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    ¬ FiniteArrangements Set.univ (sampled ω τ z) (energy ω) := by
  intro h
  have hpos : 0 < energy ω z := by
    obtain ⟨a, b⟩ := z
    have : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hab
      rw [not_or, not_not, not_not] at hab
      exact hz (by simp [hab.1, hab.2])
    simp only [energy]
    rcases this with ha | hb
    · have := pow_pos (sq_pos_of_ne_zero ha) 1
      positivity
    · have := sq_pos_of_ne_zero hb
      positivity
  exact energy_level_infinite hω hpos (h _ ⟨0, trivial, energy_flow hω.ne' _ z⟩)

/-- **A rational tick gives a great year.** If `ωτ = 2π · p / q`, the sampled oscillator repeats
after `q` ticks, and so takes only finitely many states, out of infinitely many of the same energy.

*What it shows.* A physical system with a conserved quantity, an autonomous law and infinitely many
admissible states that has Nietzsche's great year. *What it does not show.* That the tick is
rational in any physical sense: it is the observer's choice. *Hypotheses.* A positive frequency, a
tick commensurate with the period (formal assumption). *Textual status.* None: a comparison.
*Physical correspondence.* Established physics, sampled. -/
theorem sampled_great_year_of_rational (hω : 0 < ω) {τ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hτ : ω * τ = 2 * π * (p / q)) (z : ℝ × ℝ) :
    GreatYear Set.univ (sampled ω τ z) ∧ (Actual Set.univ (sampled ω τ z)).Finite := by
  have hgy : GreatYear Set.univ (sampled ω τ z) := by
    refine ⟨q, by exact_mod_cast hq, fun n _ _ => ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have key : ω * (((n + q : ℤ) : ℝ) * τ) = ω * (n * τ) + p * (2 * π) := by
      push_cast
      calc ω * ((n + q) * τ) = ω * (n * τ) + q * (ω * τ) := by ring
        _ = ω * (n * τ) + p * (2 * π) := by rw [hτ]; field_simp
    simp only [sampled, flow, key, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨hgy, (great_year_iff_finite_states (fun _ _ => trivial)
    (sampled_autonomous hω.ne' τ z)).1 hgy⟩

/-- A state other than the origin returns only after whole turns. -/
private theorem flow_eq_self (hω : ω ≠ 0) {z : ℝ × ℝ} (hz : z ≠ 0) {s : ℝ}
    (h : flow ω s z = z) : cos (ω * s) = 1 := by
  obtain ⟨a, b⟩ := z
  obtain ⟨k, rfl⟩ := exists_mom hω b
  simp only [flow, Prod.mk.injEq, mul_div_cancel_left₀ k hω] at h
  obtain ⟨h1, h2⟩ := h
  have hpos : 0 < a ^ 2 + k ^ 2 := by
    by_contra hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg k]
    have hk : k = 0 := by nlinarith [sq_nonneg a, sq_nonneg k]
    exact hz (by simp [ha, hk])
  have e : (cos (ω * s) - 1) * (ω ^ 2 * (a ^ 2 + k ^ 2)) = 0 := by
    linear_combination ω ^ 2 * a * h1 + ω * k * h2
  have hw : 0 < ω ^ 2 * (a ^ 2 + k ^ 2) := by positivity
  linarith [(mul_eq_zero.mp e).resolve_right hw.ne']

/-- **An irrational tick gives no great year.** If `ωτ / 2π` is irrational, the sampled
oscillator never returns exactly, and takes infinitely many states.

*What it shows.* The other side of `great_year_iff_finite_states` in the same physical system:
no great year, and infinitely many actual states. Only approximate return remains (Tier 3).
*What it does not show.* Anything about the oscillator in clock time, which returns exactly
(`flow_periodic`). *Hypotheses.* A positive frequency, a state other than the origin, an
irrational ratio of tick to period (formal assumption). *Textual status.* None: a comparison.
*Physical correspondence.* Established physics, sampled. -/
theorem sampled_no_great_year_of_irrational (hω : 0 < ω) {τ : ℝ}
    (hirr : Irrational (ω * τ / (2 * π))) {z : ℝ × ℝ} (hz : z ≠ 0) :
    ¬ GreatYear Set.univ (sampled ω τ z) ∧ (Actual Set.univ (sampled ω τ z)).Infinite := by
  have hno : ¬ GreatYear Set.univ (sampled ω τ z) := by
    rintro ⟨p, hp, hret⟩
    have h := hret 0 trivial trivial
    simp only [sampled, zero_add, Int.cast_zero, zero_mul] at h
    have h0 : flow ω 0 z = z := by simp [flow]
    rw [h0] at h
    obtain ⟨m, hm⟩ := Real.cos_eq_one_iff _ |>.mp (flow_eq_self hω.ne' hz h)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    refine (irrational_iff_ne_rational _).mp hirr m p hp.ne' ?_
    rw [div_eq_div_iff (by positivity) hp']
    linarith
  refine ⟨hno, fun hfin => hno ?_⟩
  exact (great_year_iff_finite_states (fun _ _ => trivial) (sampled_autonomous hω.ne' τ z)).2 hfin

/-! ## Nietzsche's conclusion without premise 2 -/

/-- **The physical counterpart of `recurrence_without_finite_arrangements`.** A unit oscillator
observed at half-turns, from the state `(1, 0)`: the world alternates between `(1, 0)` and
`(-1, 0)`. Energy is conserved, the law is autonomous, time is infinite both ways, the world never
rests, and it has a great year that returns forever. But each amount of energy has infinitely many
states.

*What it shows.* Nietzsche's whole conclusion holds in a physical system in which his premise 2
fails: finitely many admissible arrangements are sufficient, not necessary. *What it does not
show.* That his world is an oscillator, or that his premise 2 should be replaced: it is the route
his argument takes. One degree of freedom is not "the world of forces". *Hypotheses.* None; a
countermodel. *Textual status.* Isolates P2 (direct textual statement), as
`recurrence_without_finite_arrangements` does. *Physical correspondence.* Established physics: a
linear spring, observed every half period. -/
theorem oscillator_recurrence_without_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℝ × ℝ) (force : ℝ × ℝ → ℝ),
      FixedForce T w force ∧ ¬ FiniteArrangements T w force ∧ InfinitePast T ∧
      InfiniteFuture T ∧ AutonomousLaw T w ∧ StillMoving T w ∧ Recurrence T w := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hz : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  set w := sampled 1 π (1, 0) with hw
  have hstep : ∀ n : ℤ, w (n + 1) = -w n := fun n => by
    simp only [hw, sampled, Int.cast_add, Int.cast_one, add_mul, one_mul,
      add_comm (n * π) π]
    rw [flow_add h1, show π = π / 1 by simp, flow_half_period h1]
  have hne : ∀ n, w n ≠ 0 := fun n h => by
    have e := energy_flow h1 (n * π) (1, 0)
    simp only [hw, sampled] at h
    rw [h] at e
    norm_num [energy] at e
  have hper : Function.Periodic w 2 := fun n => by
    rw [show n + 2 = n + 1 + 1 by ring, hstep, hstep, neg_neg]
  have hrest : NeverAtRest Set.univ w := fun n _ _ h => by
    rw [hstep] at h
    have := hne n
    exact this (by
      have h2 : (2 : ℝ) • w n = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
  refine ⟨Set.univ, w, energy 1, sampled_fixed_force h1 π _,
    sampled_not_finite_arrangements one_pos π hz, fun _ _ => trivial, fun _ _ => trivial,
    sampled_autonomous h1 π _, ⟨0, trivial, trivial, hrest 0 trivial trivial⟩,
    ⟨2, two_pos, fun n _ _ => hper n⟩, fun n _ N => ?_, hrest⟩
  obtain ⟨t', ht', he⟩ := returns_after_of_periodic two_pos hper n N
  exact ⟨t', trivial, ht', he⟩

end EternalRecurrence.Oscillator
