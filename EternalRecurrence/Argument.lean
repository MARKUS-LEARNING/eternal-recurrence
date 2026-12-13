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

This file reconstructs the argument for the eternal recurrence in Nietzsche's notebooks: chiefly
fragments 11[202], 11[190] and 11[245] of 1881, and note 14[188] of spring 1888 (*The Will to
Power* §1066). It is the argument of those notes, read alongside his published works. It makes no
claim about whether the recurrence was his settled doctrine. Fragment numbers are those of the
digital critical edition, eKGWB (`NF-1881,11[202]` and so on), and every premise and every part
of the conclusion below quotes the words of his that it formalizes. Translations are this
project's own.

In outline: the quantity of force in the world is fixed; so it has only finitely many
arrangements; time is infinite, behind us as well as ahead; each arrangement gives birth to the
next; and the world has not come to rest, though it has had forever to do so. Therefore every
moment returns, again and again.

This file writes each premise as a separate Lean hypothesis and proves the conclusion from exactly
those six. It then drops them **one at a time**. For each dropped premise it exhibits a world in
which the other five hold and the conclusion fails, and it settles, for most parts of the
conclusion, whether that part still follows from the other five.
Finally it tests Nietzsche's stronger claim, that every *possible* arrangement occurs.

## The model, and the choices it makes

Nietzsche's notes leave some things open that a formal model has to fix. Each choice is listed
with the words of his that support it.

* **A state is a total arrangement.** `w : ℤ → S` is the history: `w t` is the state of the whole
  world at moment `t`. This is his "Gesammtlage aller Kräfte" (11[202]), the total arrangement of
  all forces, not the state of some part of the world.
* **Moments count successive arrangements.** Moments are integers, `t : ℤ`. Read `t` as counting
  total arrangements in their order, not as seconds: in 11[245] "alles Werden" (all becoming)
  moves "in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände" (in the repetition
  of a determinate number of perfectly identical states). With only finitely many arrangements
  there is nothing between one arrangement and the next, so the world passes from one to another.
  How long each arrangement lasts in clock time is treated in `ContinuousTime.lean`. Integers
  rather than natural numbers, so that "before" can go on forever, not just "after".
* **Force is one quantity per state.** `force : S → ℝ` is how much force a state contains.
  Nietzsche does not say what kind of quantity force is. The model uses only that each state has
  an amount of force and that the world's amount stays fixed, and a real number is the simplest
  way to say that.
* **The law is necessity, not a law of nature.** Determinism is one fixed rule `f` taking each
  state to the next. In *The Gay Science* §109 Nietzsche refuses to say "dass es Gesetze in der
  Natur gebe" (that there are laws in nature): "Es giebt nur Nothwendigkeiten" (there are only
  necessities). `f` says no more than that: the present state necessarily fixes the next one.
* `T : Set ℤ` is the set of moments that actually exist. With an infinite past and an infinite
  future, `T` is all of `ℤ` (`all_of_time`). `T` is kept as a parameter so that those two
  premises can be dropped.

## The conclusion, in three parts

* `GreatYear`: one period `p` brings every moment back, wherever the clock runs that far.
* `ReturnsForever`: every moment comes back after any given time, so infinitely often.
* `NeverAtRest`: the world never stands still.

## Where the model departs from his inferences

In 11[202] Nietzsche passes from "fixed force" to "finitely many arrangements" with a "Folglich"
(consequently). That does not follow: a fixed quantity can still be arranged in infinitely many
ways (`needs_finite_arrangements`). So it is a premise of its own here, `FiniteArrangements`,
stated only as strongly as his own words. His further claim that every *possible* arrangement
occurs does not follow either; see the last section.

Time moves in discrete ticks here, as in Tiers 0, 1 and 4. Tiers 2 and 3 keep discrete ticks but
drop the finiteness of the state space.
-/

namespace EternalRecurrence.Argument

open Function

variable {S : Type*}

/-! ## The six premises -/

/-- **Premise 1, fixed force.** The world's total force has one fixed value `c` at every moment.

11[202]: "Das Maaß der All-Kraft ist bestimmt, nichts „Unendliches“" (the measure of the
all-force is determinate, nothing "infinite"), and "die Kraft ist ewig gleich" (the force is
eternally the same). 14[188]: the world as a "bestimmte Größe von Kraft" (a determinate quantity
of force). -/
def FixedForce (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∃ c, ∀ t ∈ T, force (w t) = c

/-! ### Three kinds of state

*Possible* states are all of `S`; nothing is assumed about how many there are. *Admissible* states
at force `c` are those with that amount of force: premise 2 says there are finitely many at the
world's amount. *Actual* states are those the world takes. The three are kept apart:
* finitely many admissible states is **sufficient** for the conclusion, given the other premises
  (`nietzsche_argument`), and **not necessary** (`recurrence_without_finite_arrangements`);
* finitely many actual states is **necessary and sufficient** for a great year, under the
  hypotheses of `great_year_iff_finite_states`: an autonomous law and an infinite past. -/

/-- The arrangements admissible at force `c`: those holding exactly that amount. -/
abbrev Admissible (force : S → ℝ) (c : ℝ) : Set S := {s | force s = c}

/-- The arrangements the world actually takes. -/
abbrev Actual (T : Set ℤ) (w : ℤ → S) : Set S := w '' T

/-- **Premise 2, finitely many arrangements.** Each amount of force the world actually has can be
arranged in only finitely many ways. Amounts of force the world never has are left unconstrained.

11[202]: "die Zahl der Lagen Veränderungen Combinationen und Entwicklungen dieser Kraft" (the
number of positions, changes, combinations and developments of this force) is "bestimmt und nicht
unendlich" (determinate and not infinite). 14[188]: "eine berechenbare Zahl von Combinationen" (a
calculable number of combinations). Nietzsche derives this from premise 1; here it is a premise of
its own, because it does not follow (`needs_finite_arrangements`). -/
def FiniteArrangements (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∀ c, (∃ t ∈ T, force (w t) = c) → (Admissible force c).Finite

/-- The premise as stated before version 0.4.0, for every amount of force, implies the present
one. So every theorem here also holds under the older, stronger premise. -/
theorem finiteArrangements_of_forall {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h : ∀ c, {s | force s = c}.Finite) : FiniteArrangements T w force :=
  fun c _ => h c

/-- **Premise 3, infinite past.** Before every moment there was another.

11[202]: "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen" (up to this moment an
infinity has already elapsed). 14[188] defends this against Dühring as a correct "regressus in
infinitum". -/
def InfinitePast (T : Set ℤ) : Prop := ∀ t ∈ T, t - 1 ∈ T

/-- **Premise 4, infinite future.** After every moment there is another.

11[202]: "die Zeit, in der das All seine Kraft übt, [ist] unendlich" (the time in which the
universe exerts its force is infinite), and the force is "ewig thätig" (eternally active). -/
def InfiniteFuture (T : Set ℤ) : Prop := ∀ t ∈ T, t + 1 ∈ T

/-- **Premise 5, an autonomous law.** One fixed rule `f` turns each state into the next: the
next state is a function of the present state alone, the same function at every moment.

*What it says.* Not merely that the history is determined. Every history is determined by some
law that may depend on the moment (`every_history_has_time_dependent_law`), so determinism in
that broad sense says nothing about a single history. The content of this premise is
*autonomy*: the same state always has the same successor, whenever it occurs.

*Textual status.* Three claims, kept apart.
* Nietzsche describes necessary succession between moments (*direct textual statement*):
  11[148], "dem Augenblick, der diesen gebar … das Kind des jetzigen" (the moment that gave
  birth to this one … the child of the present one); 11[202], "die, welche sie gebar und die,
  welche aus ihr entsteht" (the one that gave birth to it and the one that arises from it);
  *The Gay Science* §109, "Es giebt nur Nothwendigkeiten" (there are only necessities).
* The argument assumes the law is autonomous (*formal assumption*, with those passages as
  motivation). His step from the return of the present to the return of "the one that gave birth
  to it" needs it.
* Whether he meant to exclude every law that depends on time is an *open problem*: 11[202] speaks
  of "die Zeit, in der das All seine Kraft übt" (the time in which the universe exerts its force),
  which leaves room for absolute time as a parameter of the law.

*Why it matters.* Without autonomy, finitely many states need not recur (`needs_autonomy`). What
counts as the complete state decides the matter: with an unbounded clock in the state the law is
autonomous but nothing recurs (`autonomy_by_clock_has_infinitely_many_states`); with a periodic
dependence on time recurrence survives (`great_year_of_periodic_time_dependence`).

Called `Deterministic` before version 0.7.0. -/
def AutonomousLaw (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ f : S → S, ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)

@[deprecated AutonomousLaw (since := "2026-12-13")]
alias Deterministic := AutonomousLaw

/-- **A law that may depend on the moment.** The next state is a function of the present state
and of the time. Not a premise of the argument: every history satisfies it. -/
def TimeDependentLaw (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ F : ℤ → S → S, ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = F t (w t)

/-- **Premise 6, no equilibrium reached yet.** At some moment ("now") the world still changes.

11[245]: "Der augenblickliche Zustand widerspricht der Annahme" (the present state contradicts the
assumption) that an equilibrium of force was ever reached. -/
def StillMoving (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ now ∈ T, now + 1 ∈ T ∧ w (now + 1) ≠ w now

/-! ## The conclusion -/

/-- **A great year.** There is a period `p > 0` after which each moment shows the same state
again, wherever the clock runs that far.

11[202]: "Alles ist unzählige Male dagewesen, insofern die Gesammtlage aller Kräfte immer
wiederkehrt" (everything has been here countless times, insofar as the total arrangement of all
forces always returns). The name is from *Thus Spoke Zarathustra* III, "Der Genesende": "ein
grosses Jahr des Werdens" (a great year of becoming), which turns over like an hourglass. -/
def GreatYear (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∃ p, 0 < p ∧ ∀ t ∈ T, t + p ∈ T → w (t + p) = w t

/-- **Every moment returns forever.** However late a time `N` you name, each moment's state occurs
again after it.

11[245]: the present state will be here "ein zweites drittes Mal" (a second, a third time),
"unzählige Male, vorwärts — und rückwärts" (countless times, forwards and backwards). This is the
forward half; `returns_backward_forever` is the backward half. -/
def ReturnsForever (T : Set ℤ) (w : ℤ → S) : Prop :=
  ∀ t ∈ T, ∀ N : ℤ, ∃ t' ∈ T, N < t' ∧ w t' = w t

/-- **The world never comes to rest**, at any moment, past or future.

11[190]: "Wäre der Stillstand möglich, so wäre er eingetreten!" (if standstill were possible, it
would have occurred!). 11[245]: "Wäre ein Gleichgewicht der Kraft irgendwann einmal erreicht
worden, so dauerte es noch" (had an equilibrium of force ever been reached, it would still last).

Literally: no moment shows the same state as the moment before it. This is Nietzsche's sense of
"rest", a world that has stopped changing. It is not physical equilibrium, where the parts can
keep moving while the whole looks still. `Equilibrium.lean` keeps the two apart, and shows that
this premise alone cannot tell them apart. -/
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
nothing about whether our universe satisfies the premises.

*What it shows.* The six premises imply the whole conclusion.
*What it does not show.* That the premises are true of our world. That every possible state occurs
(`possible_states_need_not_occur`). That anything less than the total arrangement returns.
*Hypotheses.* P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P4 (infinite
future), P5 (autonomous law), P6 (not yet at rest).
*Textual status.* The three parts of the conclusion are direct textual statements (11[202], 11[245],
11[148]); the premises' statuses are in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem nietzsche_argument {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : AutonomousLaw T w) (h_moving : StillMoving T w) :
    Recurrence T w := by
  obtain ⟨now, hnow, -, hmove⟩ := h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨f, hf⟩ := h_det
  have hf : ∀ t, w (t + 1) = f (w t) := fun t => hf t (hT t) (hT _)
  obtain ⟨c, hc⟩ := h_force
  have hfin : (Set.range w).Finite :=
    (h_arr c ⟨now, hnow, hc now hnow⟩).subset (by rintro _ ⟨t, rfl⟩; exact hc t (hT t))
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
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T)
    (h_det : AutonomousLaw T w) (h_moving : StillMoving T w) :
    ∃ p, 0 < p ∧ ∀ t r : ℤ, w (t + r * p) = w t := by
  obtain ⟨now, hnow, -⟩ := id h_moving
  have hT := all_of_time h_past h_future hnow
  obtain ⟨⟨p, hp, hret⟩, -⟩ :=
    nietzsche_argument h_force h_arr h_past h_future h_det h_moving
  have hper : Periodic w p := fun t => hret t (hT t) (hT _)
  exact ⟨p, hp, fun t r => by simpa using hper.int_mul r t⟩

/-! ## Dropping one premise at a time

Each theorem below gives a world where the other five premises hold, and says which parts of the
conclusion hold in that world (✓) and which fail (✗). A ✗ shows that the part does not follow
from the other five. A ✓ says only what happens in that one world; the next section settles which
parts really follow.

| Premise dropped        | `GreatYear` | `ReturnsForever` | `NeverAtRest` |
|------------------------|:-:|:-:|:-:|
| fixed force            | ✗ | ✗ | ✓ |
| finite arrangements    | ✗ | ✗ | ✓ |
| infinite past          | ✗ | ✗ | ✗ |
| infinite future        | ✓ | ✗ | ✓ |
| determinism            | ✗ | ✗ | ✗ |
| not yet at rest        | ✓ | ✓ | ✗ |
-/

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
returns, though the world never rests.

*What it shows.* Premise 1 (fixed force) is needed for part of the conclusion: without it, no great
year and no returns, while the world never rests.
*What it does not show.* That Nietzsche's world lacks fixed force, or how the premise should be
read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P1, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_fixed_force :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      ¬ FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ NeverAtRest T w := by
  refine ⟨Set.univ, id, fun s => s, ?_, ?_, fun _ _ => trivial, fun _ _ => trivial,
    ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩, counting_no_return⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 trivial
    have h1 := hc 1 trivial
    simp at h0 h1
    linarith
  · intro c _
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    exact_mod_cast (show (a : ℝ) = b from ha.trans hb.symm)

/-- **Without finitely many arrangements.** The same counting world, but every state holds the
same force. A fixed force alone does not give recurrence: this is the gap in Nietzsche's step from
"fixed force" to "finitely many states".

*Scope.* This shows premise 2 is needed for *this deduction*: the other five premises do not give
the conclusion. It does not show that recurrence needs finitely many possible arrangements; it
does not (`recurrence_without_finite_arrangements`). What recurrence needs, given the law and the
infinite past, is finitely many *actual* states (`great_year_iff_finite_states`).

*What it shows.* Premise 2 (finitely many arrangements) is needed for part of the conclusion:
without it, no great year and no returns, while the world never rests.
*What it does not show.* That Nietzsche's world lacks finitely many arrangements, or how the premise
should be read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P2, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      FixedForce T w force ∧ ¬ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧
      ¬ GreatYear T w ∧ ¬ ReturnsForever T w ∧ NeverAtRest T w := by
  refine ⟨Set.univ, id, fun _ => 0, ⟨0, fun _ _ => rfl⟩, ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨(· + 1), fun _ _ _ => rfl⟩, ⟨0, trivial, trivial, by simp⟩,
    counting_no_return⟩
  intro h
  exact Set.infinite_univ (α := ℤ) (by simpa [Admissible] using h 0)

/-- **Recurrence without finitely many arrangements.** Premise 2 is sufficient for the
conclusion, given the others, but not necessary. Here every integer is a possible arrangement at
the one amount of force, so premise 2 fails, yet the world alternates between two of them and the
whole conclusion holds.

*How it matches.* A conserved quantity with infinitely many arrangements at its level, and an
exact return: the situation of a harmonic oscillator, whose fixed energy allows a continuum of
positions and momenta and which returns exactly once a period. Nietzsche's route to recurrence
runs through finitely many possible arrangements; it is not the only route.

*What it shows.* Finitely many arrangements is sufficient for the conclusion, given the other
premises, not necessary.
*What it does not show.* That Nietzsche's premise 2 is idle: it is the route his argument takes.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P2 (direct textual statement).
*Physical correspondence.* None claimed. -/
theorem recurrence_without_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      FixedForce T w force ∧ ¬ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧ Recurrence T w := by
  have hper : Periodic (fun t : ℤ => t % 2) 2 := fun t => by simp
  refine ⟨Set.univ, fun t => t % 2, fun _ => 0, ⟨0, fun _ _ => rfl⟩, ?_, fun _ _ => trivial,
    fun _ _ => trivial, ⟨fun s => 1 - s, fun t _ _ => by simp only; omega⟩,
    ⟨0, trivial, trivial, by simp⟩,
    ⟨2, two_pos, fun t _ _ => hper t⟩, fun t _ N => ?_, fun t _ _ => by simp only; omega⟩
  · intro h
    exact Set.infinite_univ (α := ℤ) (by simpa [Admissible] using h 0 ⟨0, trivial, rfl⟩)
  · obtain ⟨t', ht', he⟩ := returns_after_of_periodic two_pos hper t N
    exact ⟨t', trivial, ht', he⟩

/-- With a single amount of force, the two force premises are automatic for a finite state space. -/
private theorem finite_states_premises {S : Type*} [Finite S] (T : Set ℤ) (w : ℤ → S) :
    FixedForce T w (fun _ => 0) ∧ FiniteArrangements T w (fun _ : S => (0 : ℝ)) :=
  ⟨⟨0, fun _ _ => rfl⟩, fun _ _ => Set.toFinite _⟩

/-- **Without an infinite past.** Time starts at `0` in state `false`, and the rule sends every
state to `true`. The first moment is a preamble that never returns, and the world then runs down
to rest. Every part of the conclusion fails.

*What it shows.* Premise 3 (infinite past) is needed for part of the conclusion: without it, no
great year, no returns, and the world comes to rest.
*What it does not show.* That Nietzsche's world lacks infinite past, or how the premise should be
read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P3, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ ¬ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧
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
has no time left in which to return.

*What it shows.* Premise 4 (infinite future) is needed for part of the conclusion: without it, a
great year and a world never at rest, but the returns stop.
*What it does not show.* That Nietzsche's world lacks infinite future, or how the premise should be
read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P4, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_infinite_future :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ ¬ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧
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

/-- **Without an autonomous law.** The world is always `false`, except for a single flash of
`true` at moment `0`, which no rule of the state explains. The flash never returns. Called
`needs_determinism` before version 0.7.0; `needs_autonomy` is the stronger countermodel, which
changes at every step.

*What it shows.* Premise 5 (autonomous law) is needed for part of the conclusion: without it, no
great year, no returns, and the world comes to rest.
*What it does not show.* That Nietzsche's world lacks autonomous law, or how the premise should be
read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P5, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_autonomous_law :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      ¬ AutonomousLaw T w ∧ StillMoving T w ∧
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
makes the recurrence a genuine cycle.

*What it shows.* Premise 6 (not yet at rest) is needed for part of the conclusion: without it, a
great year and returns forever, but the world is at rest.
*What it does not show.* That Nietzsche's world lacks not yet at rest, or how the premise should be
read.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P6, whose status is in `docs/Premises.md`.
*Physical correspondence.* None claimed. -/
theorem needs_still_moving :
    ∃ (T : Set ℤ) (w : ℤ → Bool) (force : Bool → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ ¬ StillMoving T w ∧
      GreatYear T w ∧ ReturnsForever T w ∧ ¬ NeverAtRest T w := by
  refine ⟨Set.univ, fun _ => true, fun _ => 0, (finite_states_premises _ _).1,
    (finite_states_premises Set.univ fun _ => true).2, fun _ _ => trivial, fun _ _ => trivial,
    ⟨id, fun _ _ _ => rfl⟩, ?_, ⟨1, one_pos, fun _ _ _ => rfl⟩,
    fun _ _ N => ⟨N + 1, trivial, by omega, rfl⟩, ?_⟩
  · rintro ⟨_, _, _, h⟩; exact h rfl
  · intro h; exact h 0 trivial trivial rfl

/-! ## What follows from the other five premises

A single world in which a part of the conclusion fails shows that this part does *not* follow from
the other five premises. Showing that a part *does* follow takes a proof about every world. The
worlds above settle every ✗ below. The table in the previous section records what happens *in
those particular worlds*; in two of them the world never rests, yet "never at rest" still does not
follow, as the next two theorems show. The settled table is:

| Premise dropped        | `GreatYear` | `ReturnsForever` | `NeverAtRest` |
|------------------------|:-:|:-:|:-:|
| fixed force            | ✗ | ✗ | ✗ |
| finite arrangements    | ✗ | ✗ | ✗ |
| infinite past          | ✗ | ✗ | ✗ |
| infinite future        | ✓ | ✗ | ✓ |
| determinism            | ✗ | ✗ | ✗ |
| not yet at rest        | ✓ | ✓ | ✗ |

✗: a theorem gives a world with the other five premises in which that part fails. ✓: a theorem
proves that part from the other five.

Each ✗ world satisfies all five other premises, so any set of premises that leaves out a premise
marked ✗ for a conclusion fails to give it. Each conclusion therefore has exactly one smallest set
of premises that gives it, and every set containing it gives it too:

| Conclusion       | Smallest set of premises                             |
|------------------|------------------------------------------------------|
| `GreatYear`      | force, arrangements, past, determinism               |
| `ReturnsForever` | force, arrangements, past, future, determinism       |
| `NeverAtRest`    | force, arrangements, past, determinism, still moving |

Proved by `great_year_without_infinite_future`, `returns_without_still_moving` and
`never_at_rest_without_infinite_future`.

The infinite future is needed only for the "forever"; "not yet at rest" only for "never at rest". -/

/-- A world that counts up to `0` and then stops: `w t = min t 0`. It is still moving at `-1`,
and at rest from `0` on. -/
private theorem count_to_zero_premises :
    InfinitePast (Set.univ : Set ℤ) ∧ InfiniteFuture (Set.univ : Set ℤ) ∧
      AutonomousLaw Set.univ (fun t : ℤ => min t 0) ∧
      StillMoving Set.univ (fun t : ℤ => min t 0) ∧
      ¬ NeverAtRest Set.univ (fun t : ℤ => min t 0) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial,
    ⟨fun s => min (s + 1) 0, fun t _ _ => by simp only; omega⟩,
    ⟨-1, trivial, trivial, by decide⟩, fun h => h 0 trivial trivial (by decide)⟩

/-- **Without fixed force, the world may come to rest.** Count up to `0` and stop, with each
state's force equal to the state itself. Each amount of force has one arrangement, the other
four premises hold, and yet the world rests from `0` on.

*What it shows.* Never at rest needs P1 (fixed force).
*What it does not show.* Anything about which premise Nietzsche relies on for restlessness in the
text.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P1.
*Physical correspondence.* None claimed. -/
theorem rest_without_fixed_force :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      ¬ FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧ ¬ NeverAtRest T w := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := count_to_zero_premises
  refine ⟨Set.univ, fun t => min t 0, fun s => s, ?_, ?_, h3, h4, h5, h6, h7⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 trivial
    have h1 := hc (-1) trivial
    norm_num at h0 h1
    linarith
  · intro c _
    refine (Set.finite_singleton ⌊c⌋).subset ?_
    rintro s (hs : (s : ℝ) = c)
    simp [← hs]

/-- **Without finitely many arrangements, the world may come to rest.** The same counting world,
now with no force at all in any state: force is fixed, but the amount `0` has infinitely many
arrangements.

*What it shows.* Never at rest needs P2 (finitely many arrangements).
*What it does not show.* Anything about which premise Nietzsche relies on for restlessness in the
text.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P2.
*Physical correspondence.* None claimed. -/
theorem rest_without_finite_arrangements :
    ∃ (T : Set ℤ) (w : ℤ → ℤ) (force : ℤ → ℝ),
      FixedForce T w force ∧ ¬ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧ ¬ NeverAtRest T w := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := count_to_zero_premises
  refine ⟨Set.univ, fun t => min t 0, fun _ => 0, ⟨0, fun _ _ => rfl⟩, ?_, h3, h4, h5, h6, h7⟩
  intro h
  exact Set.infinite_univ (by simpa [Admissible] using h 0)

/-- **Without "not yet at rest", the returns still follow.** If the world is still moving, this is
`nietzsche_argument`. If it is not, it never changes, so every moment returns at once. Only "never
at rest" is lost (`needs_still_moving`).

*What it shows.* The great year and the returns do not need P6 (not yet at rest).
*What it does not show.* That the world never rests: that needs P6 (`needs_still_moving`).
*Hypotheses.* P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P4 (infinite
future), P5 (autonomous law).
*Textual status.* 11[245] reasons to the returns from the present state; this shows the returns hold
without its premise about equilibrium.
*Physical correspondence.* None claimed. -/
theorem returns_without_still_moving {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_future : InfiniteFuture T) (h_det : AutonomousLaw T w) :
    GreatYear T w ∧ ReturnsForever T w := by
  by_cases hm : StillMoving T w
  · obtain ⟨hgy, hrf, -⟩ := nietzsche_argument h_force h_arr h_past h_future h_det hm
    exact ⟨hgy, hrf⟩
  have hstill : ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = w t :=
    fun t ht ht1 => by_contra fun h => hm ⟨t, ht, ht1, h⟩
  refine ⟨⟨1, one_pos, hstill⟩, fun t ht N => ?_⟩
  have hT := all_of_time h_past h_future ht
  have hk : ∀ k : ℕ, w (t + k) = w t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, hstill _ (hT _) (hT _), ih]
  refine ⟨t + ((N - t).toNat + 1 : ℕ), hT _, ?_, hk _⟩
  push_cast
  omega

/-! ### Without an infinite future

The two cells left open until version 0.3.0. If time may stop at a last moment, the great year and
"never at rest" still follow; only "returns forever" needs the infinite future. The argument was
worked out by MARKUS-LEARNING and formalized with Claude. It follows Nietzsche's notebooks closely:
in 11[245] (1881) an equilibrium once reached would still last, and since "counted backwards from
every moment an infinity has already elapsed", the present state has already been here "a second,
a third time"; in 36[15] (1885, *The Will to Power* §1062), had the world been able to stand still
"for only one moment", all becoming would long since have ended.

The asymmetry between past and future comes from the law running forward: `AutonomousLaw` makes
each state fix the *next* one. With a law running backward, the roles of the infinite past and the
infinite future would swap. -/

/-- With an infinite past, every moment before an existing moment exists. -/
private theorem mem_of_le_of_infinitePast {T : Set ℤ} (h_past : InfinitePast T) {t : ℤ}
    (ht : t ∈ T) : ∀ u ≤ t, u ∈ T := by
  have hback : ∀ k : ℕ, t - k ∈ T := by
    intro k
    induction k with
    | zero => simpa using ht
    | succ k ih => simpa [sub_add_eq_sub_sub] using h_past _ ih
  intro u hu
  have e : t - ((t - u).toNat : ℤ) = u := by omega
  rw [← e]
  exact hback _

/-- With an infinite past, the law runs forward from any moment: `k` ticks after `a`, the world
shows the law applied `k` times to the state at `a`. -/
private theorem run_of_infinitePast {T : Set ℤ} {w : ℤ → S} {f : S → S}
    (h_past : InfinitePast T) (hf : ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)) (a : ℤ) :
    ∀ k : ℕ, a + k ∈ T → w (a + k) = f^[k] (w a) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : a + k ∈ T := mem_of_le_of_infinitePast h_past hk _ (by push_cast; omega)
    rw [iterate_succ_apply', ← ih hk', Nat.cast_succ, ← add_assoc]
    exact hf _ hk' (by simpa [add_assoc] using hk)

/-- A fixed quantity of force with finitely many arrangements leaves the world only finitely many
states to take. This is the only use the argument makes of premises 1 and 2. -/
theorem finite_states_of_force {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force) : (w '' T).Finite := by
  rcases T.eq_empty_or_nonempty with hT | ⟨now, hnow⟩
  · simp [hT]
  obtain ⟨c, hc⟩ := h_force
  exact (h_arr c ⟨now, hnow, hc now hnow⟩).subset (by rintro _ ⟨t, ht, rfl⟩; exact hc t ht)

/-- The core of the argument without an infinite future: some state `s` occurs before any time
you name, and the law brings `s` back to itself after `p > 0` steps. The first part is the
infinite pigeonhole principle: infinitely many past moments, finitely many states. -/
private theorem recurring_loop {T : Set ℤ} {w : ℤ → S} {f : S → S}
    (hfin : (w '' T).Finite)
    (h_past : InfinitePast T) (hf : ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t))
    (hne : T.Nonempty) :
    ∃ s, (∀ N : ℤ, ∃ a ∈ T, a < N ∧ w a = s) ∧ ∃ p : ℕ, 0 < p ∧ f^[p] s = s := by
  obtain ⟨now, hnow⟩ := hne
  have hback : ∀ k : ℕ, now - k ∈ T :=
    fun k => mem_of_le_of_infinitePast h_past hnow _ (by omega)
  -- Each past moment is a letter, posted to the mailbox of its state.
  have : Finite (w '' T) := hfin.to_subtype
  let letter : ℕ → w '' T := fun k => ⟨w (now - k), ⟨_, hback k, rfl⟩⟩
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber letter
  have hocc : ∀ N : ℤ, ∃ a ∈ T, a < N ∧ w a = s.1 := by
    intro N
    obtain ⟨k, hk, hlt⟩ := (Set.infinite_coe_iff.mp hs).exists_gt (now - N).toNat
    exact ⟨now - k, hback k, by omega, congrArg Subtype.val hk⟩
  refine ⟨s.1, hocc, ?_⟩
  -- Two occurrences `a < b` of `s`: the law carries `s` at `a` to `s` at `b`.
  obtain ⟨b, hb, -, hwb⟩ := hocc 0
  obtain ⟨a, -, hab, hwa⟩ := hocc b
  refine ⟨(b - a).toNat, by omega, ?_⟩
  have e : a + ((b - a).toNat : ℤ) = b := by omega
  have h := run_of_infinitePast h_past hf a (b - a).toNat (by rw [e]; exact hb)
  rw [e, hwb, hwa] at h
  exact h.symm

/-- **Finitely many states give a great year**, with an infinite past and a fixed law. This is
the proof of `great_year_without_infinite_future`, which uses premises 1 and 2 only to know that
the world takes finitely many states. -/
theorem great_year_of_finite_states {T : Set ℤ} {w : ℤ → S} (h_past : InfinitePast T)
    (h_det : AutonomousLaw T w) (hfin : (w '' T).Finite) : GreatYear T w := by
  obtain ⟨f, hf⟩ := h_det
  rcases T.eq_empty_or_nonempty with hT | hne
  · exact ⟨1, one_pos, fun t ht _ => by simp [hT] at ht⟩
  obtain ⟨s, hocc, p, hp, hloop⟩ := recurring_loop hfin h_past hf hne
  refine ⟨p, by exact_mod_cast hp, fun t ht htp => ?_⟩
  -- Reach `t` and `t + p` from an occurrence of `s` before `t`; the extra `p` steps are a loop.
  obtain ⟨a, -, hat, hwa⟩ := hocc t
  obtain ⟨m, e1⟩ : ∃ m : ℕ, a + (m : ℤ) = t := ⟨(t - a).toNat, by omega⟩
  have e2 : a + ((m + p : ℕ) : ℤ) = t + p := by push_cast; omega
  have h1 := run_of_infinitePast h_past hf a m (by rw [e1]; exact ht)
  have h2 := run_of_infinitePast h_past hf a (m + p) (by rw [e2]; exact htp)
  rw [e1] at h1
  rw [e2] at h2
  rw [h2, h1, iterate_add_apply, hwa, hloop]

/-- **Without an infinite future, the great year still follows**, from four premises alone.

*Informal claim.* A fixed quantity of force, finitely many arrangements of it, time without
beginning and a fixed law: therefore one period brings every moment back, even if time stops.

*How the statement matches.* The hypotheses are four of the six premises: neither the infinite
future nor "not yet at rest" is assumed. Some state recurs ever further back in time
(`recurring_loop`), so every moment lies on one loop of the law, and its length is the period.

*Where it is narrower.* If time stops at a last moment, the last moments of the great year look
backwards: they repeat earlier moments rather than later ones (`returns_backward_forever`). With
no moments at all (`T = ∅`) the statement holds trivially.

*What it shows.* The great year needs only four premises: not the infinite future.
*What it does not show.* That the returns go on for ever: that needs P4 (`needs_infinite_future`).
*Hypotheses.* P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P5 (autonomous
law).
*Textual status.* The shape of 11[245] and 36[15], which reason backwards from the present.
*Physical correspondence.* None claimed. -/
theorem great_year_without_infinite_future {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_det : AutonomousLaw T w) : GreatYear T w :=
  great_year_of_finite_states h_past h_det (finite_states_of_force h_force h_arr)

/-- **Without an infinite future, the world still never rests.**

*Informal claim.* A fixed quantity of force, finitely many arrangements, time without beginning,
a fixed law and a world that is not at rest now: therefore the world was never and will never be
at rest, even if time stops.

*How the statement matches.* The hypotheses are the six premises without the infinite future. If
the world rested at one moment, that state would be fixed by the law; the state that recurs ever
further back is carried to it, and comes back to itself, so it is that fixed state; then every
moment shows it, and the world never changed at all. This is Nietzsche's thought in 36[15]: had
the world been able to stand still for one moment, all becoming would long since have ended.

*Where it is narrower.* "At rest" means no change from one moment to the next (`NeverAtRest`),
not physical equilibrium.

*What it shows.* Restlessness needs no infinite future.
*What it does not show.* That the world goes on for ever.
*Hypotheses.* P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P5 (autonomous
law), P6 (not yet at rest).
*Textual status.* As for `great_year_without_infinite_future`.
*Physical correspondence.* None claimed. -/
theorem never_at_rest_without_infinite_future {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_arr : FiniteArrangements T w force)
    (h_past : InfinitePast T) (h_det : AutonomousLaw T w) (h_moving : StillMoving T w) :
    NeverAtRest T w := by
  obtain ⟨f, hf⟩ := h_det
  obtain ⟨now, hnow, hnow1, hmove⟩ := h_moving
  obtain ⟨s, hocc, p, hp, hloop⟩ :=
    recurring_loop (finite_states_of_force h_force h_arr) h_past hf ⟨now, hnow⟩
  -- Every moment is reached from an occurrence of `s` before it.
  have reach : ∀ u ∈ T, ∃ m : ℕ, w u = f^[m] s := by
    intro u hu
    obtain ⟨a, -, hau, hwa⟩ := hocc u
    obtain ⟨m, e⟩ : ∃ m : ℕ, a + (m : ℤ) = u := ⟨(u - a).toNat, by omega⟩
    have h := run_of_infinitePast h_past hf a m (by rw [e]; exact hu)
    rw [e, hwa] at h
    exact ⟨m, h⟩
  intro t ht ht1 hrest
  -- The resting state is fixed by the law.
  have hfix : f (w t) = w t := by rw [← hf t ht ht1]; exact hrest
  -- So `s` is the resting state: going round the loop `m` times passes through it.
  obtain ⟨m, hm⟩ := reach t ht
  have hsr : s = w t := by
    have hpm : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    calc s = f^[p * m] s := by rw [iterate_mul, iterate_fixed hloop]
      _ = f^[p * m - m] (f^[m] s) := by rw [← iterate_add_apply, Nat.sub_add_cancel hpm]
      _ = w t := by rw [← hm, iterate_fixed hfix]
  -- Then every moment shows it, but the world is still moving.
  have hconst : ∀ u ∈ T, w u = w t := by
    intro u hu
    obtain ⟨k, hk⟩ := reach u hu
    rw [hk, hsr, iterate_fixed hfix]
  exact hmove (by rw [hconst _ hnow1, hconst _ hnow])

/-- **With an infinite past, a great year also runs backwards.** Every moment, including the last
ones if time stops, repeats at moments as early as you like. This is the "forwards and backwards"
of 11[245].

*What it shows.* With an infinite past, a great year also runs backwards.
*What it does not show.* That the law runs backwards: the past returns come from the period, not
from reversibility.
*Hypotheses.* P3 (infinite past); a great year (proved consequence of the premises).
*Textual status.* 11[245]: "unzählige Male, vorwärts — und rückwärts" (countless times, forwards and
backwards): direct textual statement.
*Physical correspondence.* None claimed. -/
theorem returns_backward_forever {T : Set ℤ} {w : ℤ → S} (h_past : InfinitePast T)
    (h_gy : GreatYear T w) : ∀ t ∈ T, ∀ N : ℤ, ∃ t' ∈ T, t' < N ∧ w t' = w t := by
  obtain ⟨p, hp, hgy⟩ := h_gy
  intro t ht N
  -- `k` periods back, the world shows the same state.
  have key : ∀ k : ℕ, w (t - k * p) = w t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℤ) ≤ k * p := by positivity
      have hmem : t - ((k + 1 : ℕ) : ℤ) * p ∈ T :=
        mem_of_le_of_infinitePast h_past ht _ (by push_cast; nlinarith)
      have e : t - ((k + 1 : ℕ) : ℤ) * p + p = t - k * p := by push_cast; ring
      have hnext : t - (k : ℤ) * p ∈ T := mem_of_le_of_infinitePast h_past ht _ (by linarith)
      rw [← ih, ← e, hgy _ hmem (by rw [e]; exact hnext)]
  set k : ℕ := (t - N).toNat + 1
  have hkp : (k : ℤ) ≤ k * p := le_mul_of_one_le_right (by positivity) hp
  refine ⟨t - k * p, mem_of_le_of_infinitePast h_past ht _ (by linarith), ?_, key k⟩
  have : t - N < k := by simp only [k]; push_cast; omega
  linarith

/-! ### Given an infinite past and an autonomous law, the great year is exactly a finite world

With an infinite past and a fixed law, the great year holds exactly when the world only ever
takes finitely many states (`great_year_iff_finite_states`). This is Nietzsche's own formulation
in 11[245]: "alles Werden" moves "in der Wiederholung einer bestimmten Zahl vollkommen gleicher
Zustände" (in the repetition of a determinate number of perfectly identical states). It also
locates the dispute: any world with an infinite past and a law that has no great year, Simmel's
wheels among them, must take infinitely many states. The window argument for the new direction
was worked out by MARKUS-LEARNING and formalized with Claude. -/

/-- With an infinite past, a great year carries a state forward any whole number of periods. -/
private theorem walk_periods {T : Set ℤ} {w : ℤ → S} (h_past : InfinitePast T) {p : ℤ}
    (hp : 0 ≤ p) (hgy : ∀ t ∈ T, t + p ∈ T → w (t + p) = w t) (t : ℤ) :
    ∀ n : ℕ, t + n * p ∈ T → w (t + n * p) = w t := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    -- Every step lies before the moment reached, so it exists.
    have hn : t + n * p ∈ T := mem_of_le_of_infinitePast h_past h _ (by push_cast; nlinarith)
    have e : t + n * p + p = t + ((n + 1 : ℕ) : ℤ) * p := by push_cast; ring
    rw [← e, hgy _ hn (by rw [e]; exact h), ih hn]

/-- **A great year leaves only finitely many states**, given an infinite past.

*Informal claim.* If one period brings every moment back, the world can show no more states than
there are moments in one period.

*How the statement matches.* Fix a window of `p` consecutive moments ending at an existing moment
`a`. A moment before the window walks forward into it, a whole number of periods; a moment after it
walks back. Every step exists because it lies before an existing moment, and the great year keeps
the state the same at each step. So every state is the state of a moment in the window. The law is
not needed.

*Where it is narrower.* The bound is at most `p` states, the length of the period. -/
theorem finite_states_of_great_year {T : Set ℤ} {w : ℤ → S} (h_past : InfinitePast T)
    (h_gy : GreatYear T w) : (w '' T).Finite := by
  obtain ⟨p, hp, hgy⟩ := h_gy
  rcases T.eq_empty_or_nonempty with hT | ⟨a, ha⟩
  · simp [hT]
  refine ((Set.finite_Ioc (a - p) a).image w).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  -- The moment of the window `t` walks to: `a - r`, a whole number `q` of periods from `t`.
  have hdiv := Int.mul_ediv_add_emod (a - t) p
  set q := (a - t) / p
  set r := (a - t) % p
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp
  have hu : a - r ∈ T := mem_of_le_of_infinitePast h_past ha _ (by linarith)
  refine ⟨a - r, ⟨by linarith, by linarith⟩, ?_⟩
  rcases le_or_gt 0 q with hq | hq
  · -- Before the window: walk forward from `t`.
    have e : t + (q.toNat : ℤ) * p = a - r := by rw [Int.toNat_of_nonneg hq]; linarith
    rw [← e]
    exact walk_periods h_past hp.le hgy t q.toNat (by rw [e]; exact hu)
  · -- After the window: walk back, that is, forward from `a - r` to `t`.
    have e : a - r + ((-q).toNat : ℤ) * p = t := by
      rw [Int.toNat_of_nonneg (by omega)]; linarith
    have h := walk_periods h_past hp.le hgy (a - r) (-q).toNat (by rw [e]; exact ht)
    rw [e] at h
    exact h.symm

/-- **Given an infinite past and an autonomous law, the great year is exactly a finite world.**
With an infinite past and a fixed law, one period brings every moment back if and only if the
world only ever takes finitely many states.

*Informal claim.* Recurrence and a world of finitely many states are the same thing, given time
without beginning and necessity: Nietzsche's "repetition of a determinate number of perfectly
identical states" (11[245]).

*How the statement matches.* `w '' T` is the set of states the world actually takes. One direction
is `great_year_of_finite_states`; the other, which needs only the infinite past, is
`finite_states_of_great_year`.

*Where it is narrower.* It concerns the great year. For weaker kinds of return the equivalence
fails: with an infinite past, an endless run of new states can lead into a loop, so some states
return while infinitely many occur.

*What it shows.* Given an infinite past and an autonomous law, the great year and finitely many
actual states are the same thing.
*What it does not show.* That finitely many *possible* or *admissible* states are needed: they are
sufficient, not necessary (`recurrence_without_finite_arrangements`).
*Hypotheses.* P3 (infinite past), P5 (autonomous law).
*Textual status.* 11[245] puts recurrence and a determinate number of states in one phrase: "in der
Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände".
*Physical correspondence.* None claimed. -/
theorem great_year_iff_finite_states {T : Set ℤ} {w : ℤ → S} (h_past : InfinitePast T)
    (h_det : AutonomousLaw T w) : GreatYear T w ↔ (w '' T).Finite :=
  ⟨finite_states_of_great_year h_past, great_year_of_finite_states h_past h_det⟩

/-- **Without the law, finitely many states need not give a great year.** Time runs forever in
both directions and the world takes only two states: it is `true` at moment `0` and `false` at
every other moment. No law produces this history, since `false` is followed once by `true` and
otherwise by `false`, and no period brings moment `0` back. So `great_year_iff_finite_states`
needs its law.

*What it shows.* `great_year_iff_finite_states` needs P5 (autonomous law).
*What it does not show.* Anything about laws that depend on time; see `needs_autonomy`.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P5.
*Physical correspondence.* None claimed. -/
theorem finite_states_need_law :
    ∃ (T : Set ℤ) (w : ℤ → Bool), InfinitePast T ∧ ¬ AutonomousLaw T w ∧ (w '' T).Finite ∧
      ¬ GreatYear T w := by
  refine ⟨Set.univ, fun t => decide (t = 0), fun _ _ => trivial, ?_, Set.toFinite _, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf (-1) trivial trivial
    have h2 := hf 1 trivial trivial
    simp_all
  · rintro ⟨p, hp, hgy⟩
    have h := hgy 0 trivial trivial
    simp at h
    omega

/-- **Without an infinite past, finitely many states need not give a great year.** Time starts at
moment `0` in state `0`; the law then moves the world to state `1`, where it stays. Two states
and a law, but the opening moment never comes back. So `great_year_iff_finite_states` needs its
infinite past.

*What it shows.* `great_year_iff_finite_states` needs P3 (infinite past).
*What it does not show.* Anything about how long the past is in clock time.
*Hypotheses.* None; a countermodel.
*Textual status.* Isolates P3.
*Physical correspondence.* None claimed. -/
theorem finite_states_need_infinite_past :
    ∃ (T : Set ℤ) (w : ℤ → ℤ), ¬ InfinitePast T ∧ AutonomousLaw T w ∧ (w '' T).Finite ∧
      ¬ GreatYear T w := by
  refine ⟨{t | 0 ≤ t}, fun t => min t 1, fun h => ?_, ⟨fun s => min (s + 1) 1, fun t _ _ => ?_⟩,
    ?_, ?_⟩
  · have h0 := h 0 (show (0 : ℤ) ≤ 0 from le_rfl)
    change (0 : ℤ) ≤ 0 - 1 at h0
    omega
  · simp only
    omega
  · refine (Set.toFinite ({0, 1} : Set ℤ)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro ⟨p, hp, hgy⟩
    have h := hgy 0 (show (0 : ℤ) ≤ 0 from le_rfl) (show (0 : ℤ) ≤ 0 + p by omega)
    simp only at h
    omega

/-! ## The stronger claim: every possible arrangement

In 11[202] Nietzsche goes further: "alle möglichen Entwicklungen müssen schon dagewesen sein"
(all possible developments must already have been here). The 1888 note 14[188] (*The Will to
Power* §1066) says the same: "In einer unendlichen Zeit würde jede mögliche Combination irgendwann
einmal erreicht sein" (in an infinite time every possible combination would at some point be
reached), and reached infinitely often. That does not follow from the six premises
(`possible_states_need_not_occur`).

His own notes are divided here. In 11[245] he claims only that "alle wirklichen Zustände" (all
actual states) must already have had their like, and since equilibrium is thinkable but never
occurred, "ist die Zahl der Möglichkeiten größer als die der Wirklichkeiten" (the number of
possibilities is greater than that of actualities). That weaker claim is exactly what the six
premises do give.

A premise that does rescue it is a law leading from each possible arrangement to every other
(`LawConnectsAllStates`). But that premise is very strong. Together with a fixed quantity of force
and an infinite future it gives the claim alone (`every_possible_state_recurs`): finitely many
arrangements, an infinite past and "not yet at rest" are not needed, because the law already
forces the world's own amount of force to have finitely many arrangements, all visited in a single
cycle. (To show that every possible arrangement *occurs*, without the "infinitely often", even the
fixed quantity of force is not needed: `every_possible_state_occurs`.) So this
shows only that *some* extra premise suffices. Which is the weakest one, and whether anything in
Nietzsche's text supplies it, is left open here. No 1881 passage states it. In 1888, 14[188]
says that between each combination and its next return "alle überhaupt noch möglichen
Combinationen abgelaufen sein müßten" (all combinations still possible must have run through),
as a consequence rather than a premise: later evidence, which does not settle the 1881 argument
(`docs/TextualFoundations.md`). -/

/-- **Every possible state occurs.** Each arrangement of the world's amount of force is, at some
moment, the actual state of the world. -/
def EveryPossibleStateOccurs (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∀ s, (∃ t ∈ T, force (w t) = force s) → ∃ t ∈ T, w t = s

/-- **An extra premise, not one of Nietzsche's six.** The world obeys a law `f` (so this includes
an autonomous law) that leads from every arrangement to every other arrangement of the same amount
of force. On 14[188], see the note above. -/
def LawConnectsAllStates (T : Set ℤ) (w : ℤ → S) (force : S → ℝ) : Prop :=
  ∃ f : S → S, (∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)) ∧
    ∀ s s', force s = force s' → ∃ n : ℕ, f^[n] s = s'

/-- **The stronger claim does not follow.** All six premises hold in a three-state world that
alternates between two states forever. The third arrangement is possible, holds the same force,
and never occurs.

*What it shows.* The premises do not imply that every possible state occurs.
*What it does not show.* That Nietzsche claimed they do without qualification: his notes differ.
*Hypotheses.* None; a countermodel.
*Textual status.* Contested within notebook 11. 11[202]: "alle möglichen Entwicklungen müssen schon
dagewesen sein" (all possible developments must already have been here). 11[245]: "folglich ist die
Zahl der Möglichkeiten größer als die der Wirklichkeiten" (the number of possibilities is greater
than that of actualities).
*Physical correspondence.* None claimed. -/
theorem possible_states_need_not_occur :
    ∃ (T : Set ℤ) (w : ℤ → Fin 3) (force : Fin 3 → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧ ¬ EveryPossibleStateOccurs T w force := by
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

/-- **The six premises are consistent, and the conclusion is not vacuous.** A world exists in
which all six premises hold together, and in it the conclusion holds. So `nietzsche_argument` is
not true merely because its hypotheses cannot all be met. Each countermodel `needs_…` is likewise
a world in which the other five premises hold. -/
theorem premises_consistent :
    ∃ (T : Set ℤ) (w : ℤ → Fin 3) (force : Fin 3 → ℝ),
      FixedForce T w force ∧ FiniteArrangements T w force ∧ InfinitePast T ∧ InfiniteFuture T ∧
      AutonomousLaw T w ∧ StillMoving T w ∧ Recurrence T w := by
  obtain ⟨T, w, force, h1, h2, h3, h4, h5, h6, -⟩ := possible_states_need_not_occur
  exact ⟨T, w, force, h1, h2, h3, h4, h5, h6, nietzsche_argument h1 h2 h3 h4 h5 h6⟩

/-- **The equivalence is not vacuous, either way round.** Its two hypotheses, an infinite past
and a law, can hold together in a world with a great year and finitely many states, and also in
a world with neither: the counting world, which takes every integer as a state and never
returns. So `great_year_iff_finite_states` relates two conditions that can each be true or
false. -/
theorem great_year_iff_finite_states_nonvacuous :
    (∃ (T : Set ℤ) (w : ℤ → Fin 3), InfinitePast T ∧ AutonomousLaw T w ∧ GreatYear T w ∧
      (w '' T).Finite) ∧
    (∃ (T : Set ℤ) (w : ℤ → ℤ), InfinitePast T ∧ AutonomousLaw T w ∧ ¬ GreatYear T w ∧
      ¬ (w '' T).Finite) := by
  refine ⟨?_, Set.univ, id, fun _ _ => trivial, ⟨(· + 1), fun _ _ _ => rfl⟩,
    counting_no_return.1, ?_⟩
  · obtain ⟨T, w, -, -, -, h3, -, h5, -, hrec⟩ := premises_consistent
    exact ⟨T, w, h3, h5, hrec.1, finite_states_of_great_year h3 hrec.1⟩
  · rw [Set.image_id]
    exact Set.infinite_univ

/-- Under a law, with an infinite future, the history from any moment `t₀` on is the law applied
again and again. -/
private theorem run_forward {T : Set ℤ} {w : ℤ → S} {f : S → S}
    (hf : ∀ t ∈ T, t + 1 ∈ T → w (t + 1) = f (w t)) (h_future : InfiniteFuture T) {t₀ : ℤ}
    (ht₀ : t₀ ∈ T) : ∀ k : ℕ, t₀ + k ∈ T ∧ w (t₀ + k) = f^[k] (w t₀) := by
  intro k
  induction k with
  | zero => simpa using ht₀
  | succ k ih =>
    have hk1 : t₀ + ((k + 1 : ℕ) : ℤ) ∈ T := by simpa [add_assoc] using h_future _ ih.1
    refine ⟨hk1, ?_⟩
    rw [iterate_succ_apply', ← ih.2, Nat.cast_succ, ← add_assoc]
    exact hf _ ih.1 (by simpa [add_assoc] using hk1)

/-- **With the extra premise, the stronger claim follows**, and it needs only two of Nietzsche's six
premises besides: every possible arrangement occurs, and occurs after any time you name, so
infinitely often.

*How the proof goes.* The state after `t₀` has the same force as the state at `t₀`, so the law
leads back from it to the state at `t₀`: the history from `t₀` on is a loop. The law also leads
from the state at `t₀` to any arrangement `s` of the same force. Go round the loop often enough to
pass the time `N`, then on to `s`.

*What it shows.* Some extra premise makes every possible state recur.
*What it does not show.* That it is the weakest such premise, or that it is Nietzsche's.
*Hypotheses.* P1 (fixed force), P4 (infinite future); `LawConnectsAllStates`, a law leading from
every arrangement to every other (formal assumption, not stated in 1881).
*Textual status.* No 1881 passage states `LawConnectsAllStates`. Later evidence: 14[188] (1888) says
that between each combination and its next return "alle überhaupt noch möglichen Combinationen
abgelaufen sein müßten" (all combinations still possible must have run through), presenting it as a
consequence, not a premise.
*Physical correspondence.* None claimed. -/
theorem every_possible_state_recurs {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_force : FixedForce T w force) (h_future : InfiniteFuture T)
    (h_law : LawConnectsAllStates T w force) :
    ∀ s, (∃ t ∈ T, force (w t) = force s) → ∀ N : ℤ, ∃ t ∈ T, N < t ∧ w t = s := by
  obtain ⟨f, hf, hconn⟩ := h_law
  obtain ⟨c, hc⟩ := h_force
  rintro s ⟨t₀, ht₀, hs⟩ N
  have hrun := run_forward hf h_future ht₀
  have hsame : force (f (w t₀)) = force (w t₀) := by
    rw [← iterate_one f, ← (hrun 1).2, hc _ ht₀, hc _ (hrun 1).1]
  obtain ⟨m, hm⟩ := hconn _ _ hsame
  have hloop : f^[m + 1] (w t₀) = w t₀ := by rw [iterate_succ_apply]; exact hm
  obtain ⟨n, hn⟩ := hconn (w t₀) s hs
  set j : ℕ := (N - t₀).toNat + 1
  have hj : N < t₀ + ((n + (m + 1) * j : ℕ) : ℤ) := by
    have h1 : (j : ℤ) ≤ ((m + 1) * j : ℕ) := by push_cast; nlinarith
    have h2 : N - t₀ < (j : ℤ) := by simp only [j]; push_cast; omega
    push_cast at h1 ⊢
    omega
  refine ⟨_, (hrun _).1, hj, ?_⟩
  rw [(hrun _).2, iterate_add_apply, iterate_mul, iterate_fixed hloop, hn]

/-- **Every possible arrangement occurs**, given the law and an infinite future alone: follow the
law from any moment to the arrangement wanted.

*What it shows.* With that extra law and an infinite future alone, every possible state occurs.
*What it does not show.* That it recurs: that needs P1 as well (`every_possible_state_recurs`).
*Hypotheses.* P4 (infinite future); `LawConnectsAllStates` (formal assumption).
*Textual status.* As for `every_possible_state_recurs`.
*Physical correspondence.* None claimed. -/
theorem every_possible_state_occurs {T : Set ℤ} {w : ℤ → S} {force : S → ℝ}
    (h_future : InfiniteFuture T) (h_law : LawConnectsAllStates T w force) :
    EveryPossibleStateOccurs T w force := by
  obtain ⟨f, hf, hconn⟩ := h_law
  rintro s ⟨t₀, ht₀, hs⟩
  obtain ⟨n, hn⟩ := hconn _ _ hs
  have hrun := run_forward hf h_future ht₀ n
  exact ⟨_, hrun.1, hrun.2.trans hn⟩

@[deprecated needs_autonomous_law (since := "2026-12-13")]
alias needs_determinism := needs_autonomous_law

/-! ## Autonomy, the clock, and the kinds of state -/

/-- **Every history has a law that depends on time.** Take the law at moment `t` to be "go to
whatever comes next".

*What it shows.* Determinism in the broad sense, a law allowed to depend on the moment, places no
constraint on a single history. *What it does not show.* Anything about families of histories,
where a time-dependent law can still constrain which histories are possible.
*Hypotheses.* None. *Textual status.* None: a fact about the formal premise.
*Physical correspondence.* None claimed. -/
theorem every_history_has_time_dependent_law (T : Set ℤ) (w : ℤ → S) : TimeDependentLaw T w :=
  ⟨fun t _ => w (t + 1), fun _ _ _ => rfl⟩

/-- **With two states, change at every step forces a period of two.** So three states are the
fewest for `needs_autonomy`. -/
theorem two_states_never_at_rest_period_two {w : ℤ → Bool} (h : NeverAtRest Set.univ w) (t : ℤ) :
    w (t + 2) = w t := by
  have h1 := h t trivial trivial
  have h2 := h (t + 1) trivial trivial
  rw [show t + 1 + 1 = t + 2 by ring] at h2
  revert h1 h2
  cases w t <;> cases w (t + 1) <;> cases w (t + 2) <;> simp

/-- The three-state world of `needs_autonomy`: alternating `0, 1`, except for a single `2` at
moment `0`. -/
private def flashWorld (t : ℤ) : Fin 3 := if t = 0 then 2 else if t % 2 = 0 then 0 else 1

private theorem flashWorld_eq_two {t : ℤ} : flashWorld t = 2 ↔ t = 0 := by
  unfold flashWorld
  split_ifs with h0 h2 <;> simp [h0]

/-- **Without autonomy, finitely many states need not recur, even changing at every step.** A
world with three states, a fixed force, all of time, change at every step and a law that depends
on the moment never returns to the state it shows at moment `0`.

*What it shows.* The argument needs an *autonomous* law, not determinism in general: every
premise holds except autonomy, `NeverAtRest` included, and there is no great year.
*What it does not show.* That Nietzsche allowed laws that depend on time.
*Hypotheses.* None; a countermodel. *Textual status.* The premise it isolates is a formal
assumption (`AutonomousLaw`). *Physical correspondence.* None claimed. -/
theorem needs_autonomy :
    ∃ (w : ℤ → Fin 3) (force : Fin 3 → ℝ),
      FixedForce Set.univ w force ∧ FiniteArrangements Set.univ w force ∧
      InfinitePast Set.univ ∧ InfiniteFuture Set.univ ∧ NeverAtRest Set.univ w ∧
      TimeDependentLaw Set.univ w ∧ ¬ AutonomousLaw Set.univ w ∧
      ¬ GreatYear Set.univ w ∧ ¬ ReturnsForever Set.univ w := by
  refine ⟨flashWorld, fun _ => 0, ⟨0, fun _ _ => rfl⟩, fun _ _ => Set.toFinite _,
    fun _ _ => trivial, fun _ _ => trivial, fun t _ _ => ?_,
    every_history_has_time_dependent_law _ _, ?_, ?_, ?_⟩
  · unfold flashWorld
    split_ifs <;> first | decide | omega
  · rintro ⟨f, hf⟩
    have a : flashWorld 0 = f (flashWorld (-1)) := by simpa using hf (-1) trivial trivial
    have b : flashWorld 2 = f (flashWorld 1) := by simpa using hf 1 trivial trivial
    have e0 : flashWorld 0 = 2 := flashWorld_eq_two.mpr rfl
    have em1 : flashWorld (-1) = 1 := by decide
    have e1 : flashWorld 1 = 1 := by decide
    have e2 : flashWorld 2 = 0 := by decide
    rw [e0, em1] at a
    rw [e2, e1, ← a] at b
    exact absurd b (by decide)
  · rintro ⟨p, hp, hret⟩
    have := hret 0 trivial trivial
    rw [zero_add, flashWorld_eq_two.mpr rfl, flashWorld_eq_two] at this
    omega
  · intro h
    obtain ⟨t', -, ht', he⟩ := h 0 trivial 0
    rw [flashWorld_eq_two.mpr rfl, flashWorld_eq_two] at he
    omega

/-- **An unbounded clock in the state restores autonomy and destroys finitude.** If the complete
state records the moment, `(t, w t)`, the law is autonomous, but no augmented state ever recurs.

*What it shows.* What counts as the complete state decides both autonomy and finitude: this
augmentation makes recurrence impossible by construction, whatever the forces do.
*What it does not show.* That laws depending on time need infinitely many states; a periodic
dependence does not (`great_year_of_periodic_time_dependence`). *Hypotheses.* None.
*Textual status.* None. *Physical correspondence.* None claimed. -/
theorem autonomy_by_clock_has_infinitely_many_states (w : ℤ → S) :
    AutonomousLaw Set.univ (fun t => (t, w t)) ∧ ¬ (Set.range (fun t => (t, w t))).Finite := by
  refine ⟨⟨fun x => (x.1 + 1, w (x.1 + 1)), fun _ _ _ => rfl⟩, ?_⟩
  exact Set.infinite_range_of_injective fun a b h => (Prod.ext_iff.mp h).1

/-- **A law that depends on time periodically still gives a great year.** If the law repeats
every `N` moments and the world takes finitely many states, it has a great year. Put `t mod N` into
the state: the augmented law is autonomous and the augmented states are finitely many.

*What it shows.* For this construction, putting the clock into the state, the boundary in
`autonomy_by_clock_has_infinitely_many_states` is between a clock that cycles and one that does
not. It is not a boundary for every law that depends on time: a law that is not periodic in time
may still be compatible with a great year, by another finite encoding or because the history
never reaches the states on which it varies. *What it does not show.* That Nietzsche's law is
periodic in time. *Hypotheses.* A law periodic in time, finitely many actual states, all of time.
*Textual status.* None. *Physical correspondence.* None claimed. -/
theorem great_year_of_periodic_time_dependence {w : ℤ → S} {F : ℤ → S → S} {N : ℤ}
    (hN : 0 < N) (hF : ∀ t, F (t + N) = F t) (hw : ∀ t, w (t + 1) = F t (w t))
    (hfin : (Set.range w).Finite) : GreatYear Set.univ w := by
  have hFp : Function.Periodic F N := hF
  have hmod : ∀ t, F t = F (t % N) := fun t => by
    have := hFp.sub_int_mul_eq (x := t) (t / N)
    rw [Int.emod_def, mul_comm]
    simpa using this.symm
  let u : ℤ → ℤ × S := fun t => (t % N, w t)
  have hlaw : AutonomousLaw Set.univ u := by
    refine ⟨fun x => ((x.1 + 1) % N, F x.1 x.2), fun t _ _ => ?_⟩
    simp only [u, Prod.mk.injEq]
    exact ⟨(Int.emod_add_emod t N 1).symm, by rw [hw, hmod]⟩
  have hufin : (u '' Set.univ).Finite := by
    refine ((Set.finite_Ico 0 N).prod hfin).subset ?_
    rintro _ ⟨t, -, rfl⟩
    exact ⟨⟨Int.emod_nonneg t hN.ne', Int.emod_lt_of_pos t hN⟩, t, rfl⟩
  obtain ⟨p, hp, hret⟩ := great_year_of_finite_states (fun _ _ => trivial) hlaw hufin
  exact ⟨p, hp, fun t _ _ => (Prod.mk.injEq _ _ _ _ ▸ hret t trivial trivial).2⟩

/-- **The actual states lie among the admissible ones.** With a fixed amount of force `c`, every
state the world takes holds that amount. -/
theorem actual_subset_admissible {T : Set ℤ} {w : ℤ → S} {force : S → ℝ} {c : ℝ}
    (h : ∀ t ∈ T, force (w t) = c) : Actual T w ⊆ Admissible force c := by
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

end EternalRecurrence.Argument
