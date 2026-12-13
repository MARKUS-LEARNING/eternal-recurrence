/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import EternalRecurrence.Tier1

/-!
# Nietzsche's argument, premise by premise

In his notebooks of 1881 (fragments 11[202], on a fixed quantity of force and finitely many states,
and 11[190] and 11[245], on equilibrium; eKGWB `NF-1881,11[202]` and so on), and again in 1885 (note
38[12], eKGWB `NF-1885,38[12]`, published as *The Will to Power* §1066), Nietzsche argues roughly
like this: the quantity of force in the world is fixed; so it has only finitely many arrangements;
time is infinite, behind us as well as ahead; each arrangement determines the next; and the world
has not come to rest, though it has had forever to do so. Therefore every moment returns, again and
again.

This file writes each premise as a separate Lean hypothesis and proves the conclusion from exactly
those six. It then drops them **one at a time**. For each dropped premise it exhibits a world in
which the other five hold, and states exactly which parts of the conclusion survive and which
fail. Finally it tests Nietzsche's stronger claim, that every *possible* arrangement occurs.

## The model

* Moments are integers, `t : ℤ`, so that "before" can go on forever, not just "after".
* `T : Set ℤ` is the set of moments that actually exist. With an infinite past and an infinite
  future, `T` is all of `ℤ` (`all_of_time`). `T` is kept as a parameter so that those two
  premises can be dropped.
* `w : ℤ → S` is the history: `w t` is the state of the world at moment `t`.
* `force : S → ℝ` is how much force a state contains.

## The conclusion, in three parts

* `GreatYear`: one period `p` brings every moment back, wherever the clock runs that far.
* `ReturnsForever`: every moment comes back after any given time, so infinitely often.
* `NeverAtRest`: the world never stands still.

## What the model adds

Nietzsche passes from "fixed force" to "finitely many arrangements" as if it were obvious. It is
not: a fixed quantity can still be arranged in infinitely many ways. So that inference is listed
here as a premise of its own, `FiniteArrangements`.

Time moves in discrete ticks here, as in Tiers 0, 1 and 4. Tiers 2 and 3 keep discrete ticks but
drop the finiteness of the state space.
-/

namespace EternalRecurrence.Argument

open Function

variable {S : Type*}

/-! ## The six premises -/

/-- **Premise 1, fixed force.** The world's total force has one fixed value `c` at every moment.
This is 11[202]'s "the measure of all force is determinate". -/
def FixedForce (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∃ c, ∀ t ∈ T, force (w t) = c

/-- **Premise 2, finitely many arrangements.** A given amount of force can be arranged in only
finitely many ways. -/
def FiniteArrangements (force : S → ℝ) : Prop :=
  ∀ c, {s | force s = c}.Finite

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

/-- **A great year.** There is a period `p > 0` after which each moment shows the same state
again, wherever the clock runs that far. -/
def GreatYear (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ p, 0 < p ∧ ∀ t ∈ T, t + p ∈ T → w (t + p) = w t

/-- **Every moment returns forever.** However late a time `N` you name, each moment's state occurs
again after it. -/
def ReturnsForever (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∀ t ∈ T, ∀ N : ℤ, ∃ t' ∈ T, N < t' ∧ w t' = w t

/-- **The world never comes to rest**, at any moment, past or future. -/
def NeverAtRest (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∀ t ∈ T, t + 1 ∈ T → w (t + 1) ≠ w t

/-- **Eternal recurrence**, the conclusion: all three parts together. -/
def Recurrence (T : Set ℤ) (w : ℤ → S) : Prop :=
  GreatYear T w ∧ ReturnsForever T w ∧ NeverAtRest T w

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
  -- Two moments share a state, however far back we look.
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

/-- A periodic history returns after any time you name. -/
theorem returns_after_of_periodic {w : ℤ → S} {p : ℤ} (hp : 0 < p) (hper : Periodic w p)
    (t N : ℤ) : ∃ t', N < t' ∧ w t' = w t := by
  refine ⟨t + ((N - t).toNat + 1 : ℕ) * p, ?_, hper.nat_mul _ t⟩
  have : (((N - t).toNat + 1 : ℕ) : ℤ) ≤ ((N - t).toNat + 1 : ℕ) * p :=
    le_mul_of_one_le_right (by positivity) hp
  omega

/-- **Nietzsche's argument is valid.**

*Informal claim.* A fixed quantity of force, finitely many arrangements of it, time without
beginning or end, a fixed law, and a world that is not at rest now: therefore every moment returns,
again and again, and the world never was and never will be at rest.

*How the statement matches.* The six hypotheses are the six premises above, and nothing else is
assumed. `GreatYear` says one fixed period brings back *every* moment, not just those after some
starting time. `ReturnsForever` is "not once but countless times". `NeverAtRest` is his claim that
a final state, if it were possible, would already have been reached.

*Where it is narrower.* Time is a sequence of ticks rather than a continuum, and `S` contains
whatever the modeller counts as a state. Lean checks the step from premises to conclusion. It says
nothing about whether our universe satisfies the premises. -/
theorem nietzsche_argument {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : Deterministic T w) (h_moving : StillMoving T w) :
    Recurrence T w := by
  obtain ⟨now, hnow, -, hmove⟩ := h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨f, hf⟩ := h_det
  have hf : ∀ t, w (t + 1) = f (w t) := fun t => hf t (hT t) (hT _)
  obtain ⟨c, hc⟩ := h_force
  have hfin : (Set.range w).Finite :=
    (h_arr c).subset (by rintro _ ⟨t, rfl⟩; exact hc t (hT t))
  obtain ⟨p, hp, hret⟩ := loop_of_finite_range hf hfin
  have hper : Periodic w p := hret
  refine ⟨⟨p, hp, fun t _ _ => hret t⟩, fun t _ N => ?_, fun t _ _ hrest => hmove ?_⟩
  · obtain ⟨t', ht', he⟩ := returns_after_of_periodic hp hper t N
    exact ⟨t', hT t', ht', he⟩
  -- If the world rests at `t` it rests ever after; but "now" comes round again after `t`.
  have rest : ∀ n : ℕ, w (t + n) = w t := by
    intro n
    rw [run_rule hf]
    exact iterate_fixed (by rw [← hf, hrest]) n
  have late : ∀ u : ℤ, w u = w t := by
    intro u
    obtain ⟨t', ht', he⟩ := returns_after_of_periodic hp hper u t
    obtain ⟨n, hn⟩ := Int.le.dest ht'.le
    rw [← he, ← hn, rest]
  rw [late (now + 1), late now]

/-- "Not once but countless times": under the six premises each moment recurs after every whole
number `r` of great years, forwards (`r > 0`) and backwards (`r < 0`). -/
theorem countless_times {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : Deterministic T w) (h_moving : StillMoving T w) :
    ∃ p, 0 < p ∧ ∀ t r : ℤ, w (t + r * p) = w t := by
  obtain ⟨now, hnow, -⟩ := id h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨⟨p, hp, hret⟩, -⟩ :=
    nietzsche_argument h_force h_arr h_past h_future h_det h_moving
  have hper : Periodic w p := fun t => hret t (hT t) (hT _)
  exact ⟨p, hp, fun t r => by simpa using hper.int_mul r t⟩

/-! ## Dropping one premise at a time

Each theorem below gives a world where the other five premises hold, and says which parts of the
conclusion survive. The result, with ✓ for "holds" and ✗ for "fails":

| Premise dropped        | `GreatYear` | `ReturnsForever` | `NeverAtRest` |
|------------------------|:-:|:-:|:-:|
| fixed force            | ✗ | ✗ | ✓ |
| finite arrangements    | ✗ | ✗ | ✓ |
| infinite past          | ✗ | ✗ | ✗ |
| infinite future        | ✓ | ✗ | ✓ |
| determinism            | ✗ | ✗ | ✗ |
| not yet at rest        | ✓ | ✓ | ✗ |

The infinite future does only one job: it gives the returns room to happen infinitely often. -/

/-- In the counting world, nothing returns. -/
private theorem counting_no_return :
    ¬ GreatYear Set.univ (id : ℤ → ℤ) ∧ ¬ ReturnsForever Set.univ (id : ℤ → ℤ) ∧
      NeverAtRest Set.univ (id : ℤ → ℤ) := by
  refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ?_, fun t _ _ => by simp⟩
  · have := h 0 trivial trivial
    simp at this
    omega
  · obtain ⟨t', -, ht', he⟩ := h 0 trivial 0
    simp at he
    omega

/-- **Without fixed force.** The world counts `…, -1, 0, 1, 2, …`, and the force in state `s` is
`s`, so the force keeps changing. Each fixed amount of force has exactly one arrangement. Nothing
returns, though the world never rests. -/
theorem needs_fixed_force :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      ¬ FixedForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ NeverAtRest T w := by
  refine ⟨Set.univ, id, fun s => s, ?_, ?_, fun _ _ => trivial, fun _ _ => trivial,
    ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩, counting_no_return⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 trivial
    have h1 := hc 1 trivial
    simp at h0 h1
    linarith
  · intro c
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    exact_mod_cast (show (a : ℝ) = b from ha.trans hb.symm)

/-- **Without finitely many arrangements.** The same counting world, but every state holds the
same force. A fixed force alone does not give recurrence: this is the gap in Nietzsche's step from
"fixed force" to "finitely many states". -/
theorem needs_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      FixedForce T w force ∧ ¬ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ NeverAtRest T w := by
  refine ⟨Set.univ, id, fun _ => 0, ⟨0, fun _ _ => rfl⟩, ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩,
    counting_no_return⟩
  intro h
  exact Set.infinite_univ (α := ℤ) (by simpa using h 0)

/-- With a single amount of force, the two force premises are automatic for a finite state space. -/
private theorem finite_states_premises {S : Type*} [Finite S] (T : Set ℤ) (w : ℤ → S) :
    FixedForce T w (fun _ => 0) ∧ FiniteArrangements (fun _ : S => (0 : ℝ)) :=
  ⟨⟨0, fun _ _ => rfl⟩, fun _ => Set.toFinite _⟩

/-- **Without an infinite past.** Time starts at `0` in state `false`, and the rule sends every
state to `true`. The first moment is a preamble that never returns, and the world then runs down
to rest. Every part of the conclusion fails. -/
theorem needs_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements force ∧ ¬ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ ¬ NeverAtRest T w := by
  refine ⟨{t | 0 ≤ t}, fun t => decide (1 ≤ t), fun _ => 0, (finite_states_premises _ _).1,
    (finite_states_premises {t | 0 ≤ t} fun _ => true).2, ?_, ?_, ⟨fun _ => true, ?_⟩,
    ⟨0, by simp, by simp, by simp⟩, ?_, ?_, ?_⟩
  · intro h; simpa using h 0 (by simp)
  · intro t ht; simp only [Set.mem_ofPred_eq] at *; omega
  · intro t ht _; simpa using ht
  · rintro ⟨p, hp, h⟩
    have := h 0 (by simp) (by simp; omega)
    simp at this
    omega
  · intro h
    obtain ⟨t', -, ht', he⟩ := h 0 (by simp) 0
    simp at he
    omega
  · intro h; exact h 1 (by simp) (by simp) (by simp)

/-- **Without an infinite future.** Time stops at `0`. The world has alternated between two
states forever, so it has a great year of two ticks and never rests. But a moment near the end
has no time left in which to return. -/
theorem needs_infinite_future :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ ¬ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧
      GreatYear T w ∧ ¬ ReturnsForever T w ∧ NeverAtRest T w := by
  refine ⟨{t | t ≤ 0}, fun t => decide (t % 2 = 0), fun _ => 0, (finite_states_premises _ _).1,
    (finite_states_premises {t | t ≤ 0} fun _ => true).2, ?_, ?_, ⟨not, ?_⟩,
    ⟨-1, by simp, by simp, by simp⟩, ⟨2, two_pos, fun t _ _ => ?_⟩, ?_, fun t _ _ => ?_⟩
  · intro t ht; simp only [Set.mem_ofPred_eq] at *; omega
  · intro h; simpa using h 0 (by simp)
  · intro t _ _
    rw [← decide_not, decide_eq_decide]
    omega
  · simp only [decide_eq_decide]; omega
  · intro h
    obtain ⟨t', ht, ht', -⟩ := h 0 (by simp) 0
    simp only [Set.mem_ofPred_eq] at ht
    omega
  · simp only [ne_eq, decide_eq_decide]; omega

/-- **Without determinism.** The world is always `false`, except for a single uncaused flash of
`true` at moment `0`. The flash never returns. -/
theorem needs_determinism :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      ¬ Deterministic T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ ¬ NeverAtRest T w := by
  refine ⟨Set.univ, fun t => decide (t = 0), fun _ => 0, (finite_states_premises _ _).1,
    (finite_states_premises Set.univ fun _ => true).2, fun _ _ => trivial, fun _ _ => trivial,
    ?_, ⟨0, trivial, trivial, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 : true = f false := by simpa using hf (-1) trivial trivial
    have h2 : false = f false := by simpa using hf 1 trivial trivial
    exact Bool.false_ne_true (h2.trans h1.symm)
  · rintro ⟨p, hp, h⟩
    have := h 0 trivial trivial
    simp at this
    omega
  · intro h
    obtain ⟨t', -, ht', he⟩ := h 0 trivial 0
    simp at he
    omega
  · intro h; exact h 1 trivial trivial (by simp)

/-- **Without "not yet at rest".** A world frozen in one state forever satisfies the other five
premises. Every moment does "return", but only because nothing ever happens. This premise is what
makes the recurrence a genuine cycle. -/
theorem needs_still_moving :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ ¬ StillMoving T w ∧
      GreatYear T w ∧ ReturnsForever T w ∧ ¬ NeverAtRest T w := by
  refine ⟨Set.univ, fun _ => true, fun _ => 0, (finite_states_premises _ _).1,
    (finite_states_premises Set.univ fun _ => true).2, fun _ _ => trivial, fun _ _ => trivial,
    ⟨id, fun _ _ _ => rfl⟩, ?_, ⟨1, one_pos, fun _ _ _ => rfl⟩,
    fun _ _ N => ⟨N + 1, trivial, by omega, rfl⟩, ?_⟩
  · rintro ⟨_, _, _, h⟩; exact h rfl
  · intro h; exact h 0 trivial trivial rfl

/-! ## The stronger claim: every possible arrangement

In the 1885 note (*The Will to Power* §1066) Nietzsche goes further: in infinite time *every
possible* combination of the world's force must be realised, and realised infinitely often. That
does not follow from the six premises. It needs a seventh, which he never states: the law must
lead from each possible arrangement to every other. -/

/-- **Every possible state occurs.** Each arrangement of the world's amount of force is, at some
moment, the actual state of the world. -/
def EveryPossibleStateOccurs (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∀ s, (∃ t ∈ T, force (w t) = force s) → ∃ t ∈ T, w t = s

/-- **A seventh premise, not Nietzsche's.** The world obeys a law `f` that leads from every
arrangement to every other arrangement of the same amount of force. -/
def LawConnectsAllStates (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∃ f : S → S, (∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)) ∧
    ∀ s s', force s = force s' → ∃ n : ℕ, f^[n] s = s'

/-- **The stronger claim does not follow.** All six premises hold in a three-state world that
alternates between two states forever. The third arrangement is possible, holds the same force,
and never occurs. -/
theorem possible_states_need_not_occur :
    ∃ (T : Set ℤ) (w : ℤ → Fin 3) (force : Fin 3 → ℝ),
      FixedForce T w force ∧ FiniteArrangements force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      Deterministic T w ∧ StillMoving T w ∧ ¬ EveryPossibleStateOccurs T w force := by
  refine ⟨Set.univ, fun t => if t % 2 = 0 then 0 else 1, fun _ => 0,
    (finite_states_premises _ _).1, (finite_states_premises (S := Fin 3) Set.univ fun _ => 0).2,
    fun _ _ => trivial, fun _ _ => trivial,
    ⟨fun s => if s = 0 then 1 else 0, fun t _ _ => ?_⟩, ⟨0, trivial, trivial, by decide⟩, ?_⟩
  · by_cases h : t % 2 = 0
    · have : ¬ (t + 1) % 2 = 0 := by omega
      simp [h, this]
    · have : (t + 1) % 2 = 0 := by omega
      simp [h, this]
  · intro h
    obtain ⟨t, -, ht⟩ := h 2 ⟨0, trivial, rfl⟩
    revert ht
    change (if t % 2 = 0 then (0 : Fin 3) else 1) ≠ 2
    split_ifs <;> decide

/-- **With the seventh premise, the stronger claim follows**: every possible arrangement occurs,
and occurs after any time you name, so infinitely often. -/
theorem every_possible_state_recurs {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_moving : StillMoving T w) (h_law : LawConnectsAllStates T w force) :
    ∀ s, (∃ t ∈ T, force (w t) = force s) → ∀ N : ℤ, ∃ t ∈ T, N < t ∧ w t = s := by
  obtain ⟨f, hf, hconn⟩ := h_law
  obtain ⟨now, hnow, -⟩ := id h_moving
  have hT := all_of_time h_past h_future hnow
  have hf' : ∀ t, w (t + 1) = f (w t) := fun t => hf t (hT t) (hT _)
  obtain ⟨-, hret, -⟩ := nietzsche_argument h_force h_arr h_past h_future ⟨f, hf⟩ h_moving
  rintro s ⟨t₀, -, hs⟩ N
  obtain ⟨n, hn⟩ := hconn _ _ hs
  obtain ⟨t', ht', hlate, he⟩ := hret (t₀ + n) (hT _) N
  exact ⟨t', ht', hlate, by rw [he, run_rule hf', hn]⟩

/-- In particular, under all seven premises every possible arrangement occurs. -/
theorem every_possible_state_occurs {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_moving : StillMoving T w) (h_law : LawConnectsAllStates T w force) :
    EveryPossibleStateOccurs T w force := by
  intro s hs
  obtain ⟨t, ht, -, he⟩ :=
    every_possible_state_recurs h_force h_arr h_past h_future h_moving h_law s hs 0
  exact ⟨t, ht, he⟩

end EternalRecurrence.Argument
