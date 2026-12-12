import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import EternalRecurrence.Tier1

/-!
# Nietzsche's argument, premise by premise

In his notebooks of 1881 (fragments 11[202], on finite force and finitely many states, and 11[190]
and 11[245], on equilibrium) and again in the later notes published as *The Will to Power*,
Nietzsche argues roughly like this: the amount of force in the world is fixed and
finite; so the number of its possible arrangements is finite; time is infinite, behind us as
well as ahead; each arrangement determines the next; and the world has not come to rest, though
it has had forever to do so. Therefore every arrangement returns, again and again.

This file writes each premise as a separate Lean hypothesis, proves the conclusion from exactly
those six, and then drops them **one at a time**, exhibiting each time a world in which the other
five hold and the conclusion fails. So none of the six is idle.

## The model

* Moments are integers, `t : ℤ`, so that "before" can go on forever, not just "after".
* `T : Set ℤ` is the set of moments that actually exist.
* `w : ℤ → S` is the history: `w t` is the state of the world at moment `t`.
* `force : S → ℝ` is how much force a state contains.

## What the model adds

Nietzsche passes from "finite force" to "finitely many states" as if it were obvious. It is not:
a bounded quantity can still be arranged in infinitely many ways. So the inference is listed here
as a premise of its own, `FiniteArrangements`. Time is also taken to move in discrete ticks;
Tiers 2 and 3 look at what happens when it does not.
-/

namespace EternalRecurrence.Argument

open Function

variable {S : Type*}

/-! ## The six premises -/

/-- **Premise 1, finite force.** Some bound `B` is never exceeded by the force in the world. -/
def FiniteForce (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∃ B, ∀ t ∈ T, force (w t) ≤ B

/-- **Premise 2, finitely many arrangements.** A bounded amount of force can be arranged in only
finitely many ways. -/
def FiniteArrangements (force : S → ℝ) : Prop :=
  ∀ B, {s | force s ≤ B}.Finite

/-- **Premise 3, infinite past.** Before every moment there was another. -/
def InfinitePast (T : Set ℤ) : Prop := ∀ t ∈ T, t - 1 ∈ T

/-- **Premise 4, infinite future.** After every moment there is another. -/
def InfiniteFuture (T : Set ℤ) : Prop := ∀ t ∈ T, t + 1 ∈ T

/-- **Premise 5, determinism.** One fixed rule `f` turns each state into the next. -/
def Deterministic (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ f : S → S, ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)

/-- **Premise 6, no equilibrium reached yet.** At some moment ("now") the world still changes. -/
def StillMoving (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ now ∈ T, now + 1 ∈ T ∧ w (now + 1) ≠ w now

/-! ## The conclusion -/

/-- **Every moment returns**: there is a "great year" of `p > 0` ticks after which each moment,
without exception, shows the same state again. -/
def EveryMomentReturns (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ p, 0 < p ∧ ∀ t ∈ T, t + p ∈ T ∧ w (t + p) = w t

/-- **The world never comes to rest**, at any moment, past or future. -/
def NeverAtRest (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∀ t ∈ T, w (t + 1) ≠ w t

/-! ## The proof -/

/-- With an infinite past and an infinite future, every integer moment exists. Uses premises 3
and 4, plus one existing moment. -/
theorem all_of_time {T : Set ℤ} (hpast : InfinitePast T) (hfut : InfiniteFuture T)
    {now : ℤ} (hnow : now ∈ T) (t : ℤ) : t ∈ T := by
  induction t using Int.inductionOn' (b := now) with
  | zero => exact hnow
  | succ k _ ih => exact hfut k ih
  | pred k _ ih => exact hpast k ih

/-- Running the rule `n` times carries the state at `t` to the state at `t + n`. -/
theorem run_rule {w : ℤ → S} {f : S → S} (hf : ∀ t, w (t + 1) = f (w t)) (t : ℤ) (n : ℕ) :
    w (t + n) = f^[n] (w t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ← ih, ← hf]; congr 1; push_cast; ring

/-- If a history with no beginning visits finitely many states under a fixed rule, it is one
endless loop. The infinite past is what removes the "tail" that Tier 1 had to allow for: whatever
happens now has already had forever to fall into the loop. -/
theorem loop_of_finite_range {w : ℤ → S} {f : S → S} (hf : ∀ t, w (t + 1) = f (w t))
    (hfin : (Set.range w).Finite) : ∃ p : ℤ, 0 < p ∧ ∀ t, w (t + p) = w t := by
  -- Two *negative* moments share a state, however far back we look.
  have back : ∀ m : ℤ, ∃ i, i ≤ m ∧ ∃ p : ℕ, 0 < p ∧ f^[p] (w i) = w i := by
    intro m
    have := hfin.to_subtype
    obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨w (m - n), m - n, rfl⟩ : Set.range w))
    have he : w (m - a) = w (m - b) := congrArg Subtype.val he
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨m - b, by omega, b - a, by omega, ?_⟩
      rw [← run_rule hf, ← he]; congr 1; omega
    · refine ⟨m - a, by omega, a - b, by omega, ?_⟩
      rw [← run_rule hf, he]; congr 1; omega
  -- A loop entered at `i` persists at every later moment.
  have persist : ∀ i p, f^[p] (w i) = w i → ∀ t, i ≤ t → w (t + (p : ℕ)) = w t := by
    intro i p hp t ht
    obtain ⟨n, rfl⟩ := Int.le.dest ht
    rw [run_rule hf, run_rule hf, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hp]
  -- Fix the loop length seen before moment 0, then check that it serves every moment `t`.
  obtain ⟨i, -, p, hp, hi⟩ := back 0
  refine ⟨p, by omega, fun t => ?_⟩
  obtain ⟨j, hj, q, hq, hjq⟩ := back (min t i)
  -- `t` and `t + q * n` show the same state; pick `n` so large that `t + q * n ≥ i`.
  have laps : ∀ n : ℕ, ∀ u, j ≤ u → w (u + (q * n : ℕ)) = w u := by
    intro n u hu
    refine persist j (q * n) ?_ u hu
    exact (show IsPeriodicPt f q (w j) from hjq).mul_const n
  have hbig : i ≤ t + (q * (i - t).toNat : ℕ) := by
    have h1 : (i - t).toNat ≤ q * (i - t).toNat := Nat.le_mul_of_pos_left _ hq
    omega
  calc w (t + p) = w (t + p + (q * (i - t).toNat : ℕ)) := (laps _ _ (by omega)).symm
    _ = w (t + (q * (i - t).toNat : ℕ) + p) := by congr 1; ring
    _ = w (t + (q * (i - t).toNat : ℕ)) := persist i p hi _ hbig
    _ = w t := laps _ _ (by omega)

/-- **Nietzsche's argument is valid.**

*Informal claim.* Finite force, finitely many arrangements of it, time without beginning or end,
a fixed law, and a world that is not at rest now: therefore every moment returns, and the world
never was and never will be at rest.

*How the statement matches.* The six hypotheses are the six premises above, and nothing else is
assumed. `EveryMomentReturns` says one fixed period brings back *every* moment, not just those
after some starting time. `NeverAtRest` is his claim that a final state, if it were possible,
would already have been reached.

*Where it is narrower.* Time is a sequence of ticks rather than a continuum, and `S` contains
whatever the modeller counts as a state. Lean checks the step from premises to conclusion. It says
nothing about whether our universe satisfies the premises. -/
theorem nietzsche_argument {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FiniteForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : Deterministic T w) (h_moving : StillMoving T w) :
    EveryMomentReturns T w ∧ NeverAtRest T w := by
  obtain ⟨now, hnow, -, hmove⟩ := h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨f, hf⟩ := h_det
  have hf : ∀ t, w (t + 1) = f (w t) := fun t => hf t (hT t) (hT _)
  obtain ⟨B, hB⟩ := h_force
  have hfin : (Set.range w).Finite :=
    (h_arr B).subset (by rintro _ ⟨t, rfl⟩; exact hB t (hT t))
  obtain ⟨p, hp, hret⟩ := loop_of_finite_range hf hfin
  refine ⟨⟨p, hp, fun t _ => ⟨hT _, hret t⟩⟩, fun t _ hrest => hmove ?_⟩
  -- If the world rests at `t` it rests ever after; but "now" comes round again after `t`.
  have rest : ∀ n : ℕ, w (t + n) = w t := by
    intro n
    rw [run_rule hf]
    exact iterate_fixed (by rw [← hf, hrest]) n
  have laps : ∀ (n : ℕ) u, w (u + n * p) = w u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro u; rw [← ih u, ← hret (u + n * p)]; congr 1; push_cast; ring
  have late : ∀ u : ℤ, w u = w t := by
    intro u
    have h1 : t ≤ u + ((t - u).toNat : ℤ) * p := by
      have : ((t - u).toNat : ℤ) * 1 ≤ ((t - u).toNat : ℤ) * p :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    obtain ⟨n, hn⟩ := Int.le.dest h1
    rw [← laps (t - u).toNat u, ← hn, rest]
  rw [late (now + 1), late now]

/-- "Not once but countless times": under the six premises each moment recurs after every whole
number `r` of great years, forwards (`r > 0`) and backwards (`r < 0`). -/
theorem countless_times {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FiniteForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : Deterministic T w) (h_moving : StillMoving T w) :
    ∃ p, 0 < p ∧ ∀ t r : ℤ, w (t + r * p) = w t := by
  obtain ⟨now, hnow, -⟩ := id h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨⟨p, hp, hret⟩, -⟩ :=
    nietzsche_argument h_force h_arr h_past h_future h_det h_moving
  have hper : Periodic w p := fun t => (hret t (hT t)).2
  exact ⟨p, hp, fun t r => by simpa using hper.int_mul r t⟩

/-! ## Dropping one premise at a time

Each theorem below gives a world where five premises hold and the conclusion fails. -/

/-- **Without finite force.** The world counts `…, -1, 0, 1, 2, …`, holding ever more force.
Any given amount of force still has only finitely many arrangements. Nothing returns. -/
theorem needs_finite_force :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      ¬ FiniteForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ ¬ EveryMomentReturns T w := by
  refine ⟨Set.univ, id, fun s => |(s : ℝ)|, ?_, ?_, fun _ _ => trivial, fun _ _ => trivial,
    ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have := hB n trivial
    simp at this
    linarith
  · intro B
    refine (Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun s hs => ?_
    obtain ⟨h1, h2⟩ := abs_le.mp (show |(s : ℝ)| ≤ B from hs)
    have hB := Int.le_ceil B
    constructor
    · exact_mod_cast (show (-⌈B⌉ : ℝ) ≤ s by linarith)
    · exact_mod_cast h2.trans hB
  · rintro ⟨p, hp, h⟩
    have := (h 0 trivial).2
    simp at this
    omega

/-- **Without finitely many arrangements.** The same counting world, but every state holds the
same, finite, force. Finite force alone does not give recurrence: this is the gap in Nietzsche's
step from "finite force" to "finitely many states". -/
theorem needs_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      FiniteForce T w force ∧ ¬ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ ¬ EveryMomentReturns T w := by
  refine ⟨Set.univ, id, fun _ => 0, ⟨0, fun _ _ => le_rfl⟩, ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩, ?_⟩
  · intro h
    exact Set.infinite_univ (α := ℤ) (by simpa using h 0)
  · rintro ⟨p, hp, h⟩
    have := (h 0 trivial).2
    simp at this
    omega

/-- With only two states, the last two finiteness premises are automatic. -/
private theorem two_states_finite (T : Set ℤ) (w : ℤ → Bool) :
    FiniteForce T w (fun _ => 0) ∧ FiniteArrangements (fun _ : Bool => (0 : ℝ)) :=
  ⟨⟨0, fun _ _ => le_rfl⟩, fun _ => Set.toFinite _⟩

/-- **Without an infinite past.** Time starts at `0` in state `false`, and the rule sends every
state to `true`. The first moment is a preamble that never returns. The world also runs down to
rest, so both halves of the conclusion fail. -/
theorem needs_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FiniteForce T w force ∧ FiniteArrangements force ∧ ¬ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ ¬ EveryMomentReturns T w ∧ ¬ NeverAtRest T w := by
  refine ⟨{t | 0 ≤ t}, fun t => decide (1 ≤ t), fun _ => 0, (two_states_finite _ _).1,
    (two_states_finite {t | 0 ≤ t} fun _ => true).2, ?_, ?_, ⟨fun _ => true, ?_⟩,
    ⟨0, by simp, by simp, by simp⟩, ?_, ?_⟩
  · intro h; simpa using h 0 (by simp)
  · intro t ht; simp only [Set.mem_ofPred_eq] at *; omega
  · intro t ht _; simpa using ht
  · rintro ⟨p, hp, h⟩
    have := (h 0 (by simp)).2
    simp at this
    omega
  · intro h; exact h 1 (by simp) (by simp)

/-- **Without an infinite future.** Time stops at `0`. The world has alternated between two
states forever, but the last moment has nothing after it in which to return. -/
theorem needs_infinite_future :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FiniteForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ ¬ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ ¬ EveryMomentReturns T w := by
  refine ⟨{t | t ≤ 0}, fun t => decide (t % 2 = 0), fun _ => 0, (two_states_finite _ _).1,
    (two_states_finite {t | t ≤ 0} fun _ => true).2, ?_, ?_, ⟨not, ?_⟩,
    ⟨-1, by simp, by simp, by simp⟩, ?_⟩
  · intro t ht; simp only [Set.mem_ofPred_eq] at *; omega
  · intro h; simpa using h 0 (by simp)
  · intro t _ _
    rw [← decide_not, decide_eq_decide]
    omega
  · rintro ⟨p, hp, h⟩
    have := (h 0 (by simp)).1
    simp at this
    omega

/-- **Without determinism.** The world is always `false`, except for a single uncaused flash of
`true` at moment `0`. The flash never returns. -/
theorem needs_determinism :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FiniteForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      ¬ Deterministic T w ∧ StillMoving T w ∧ ¬ EveryMomentReturns T w := by
  refine ⟨Set.univ, fun t => decide (t = 0), fun _ => 0, (two_states_finite _ _).1,
    (two_states_finite Set.univ fun _ => true).2, fun _ _ => trivial, fun _ _ => trivial, ?_,
    ⟨0, trivial, trivial, by simp⟩, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 : true = f false := by simpa using hf (-1) trivial trivial
    have h2 : false = f false := by simpa using hf 1 trivial trivial
    exact Bool.false_ne_true (h2.trans h1.symm)
  · rintro ⟨p, hp, h⟩
    have := (h 0 trivial).2
    simp at this
    omega

/-- **Without "not yet at rest".** A world frozen in one state forever satisfies the other five
premises. Every moment does "return", but only because nothing ever happens. This premise is what
makes the recurrence a genuine cycle. -/
theorem needs_still_moving :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FiniteForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ ¬ StillMoving T w ∧ EveryMomentReturns T w ∧ ¬ NeverAtRest T w := by
  refine ⟨Set.univ, fun _ => true, fun _ => 0, (two_states_finite _ _).1,
    (two_states_finite Set.univ fun _ => true).2, fun _ _ => trivial, fun _ _ => trivial,
    ⟨id, fun _ _ _ => rfl⟩, ?_, ⟨1, one_pos, fun _ _ => ⟨trivial, rfl⟩⟩, ?_⟩
  · rintro ⟨_, _, _, h⟩; exact h rfl
  · intro h; exact h 0 trivial rfl

end EternalRecurrence.Argument
