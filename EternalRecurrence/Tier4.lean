/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic

/-!
# Tier 4. Recurrence by chance

Nietzsche's world runs on necessity: each state fixes the next. Suppose instead that each state
only fixes the *odds* of the next. Such a world is a **Markov chain** (Andrey Markov, 1906). It
is described by a table `P`, where `P i j` is the probability of stepping from `i` to `j`.

If there are finitely many states, and every state can be reached from every other one
(the chain is *irreducible*), then with probability 1 every state is visited infinitely often.
Determinism was not essential. What mattered was finitely many states, with the same table of odds
at every step, letting every state reach every other.

## How the proof goes

Fix a target state `j`.
1. From every state there is *some* chance of hitting `j` soon. With finitely many states there
   is one number of steps `K` and one `c < 1` such that, from anywhere, the chance of missing `j`
   for `K` steps is at most `c`.
2. So the chance of missing `j` for `q * K` steps is at most `c ^ q`, which tends to `0`.
3. So "never `j` again after time `n`" has probability `0`, for every `n`.

Mathlib has no theory of Markov chains as random processes, so steps 1–3 are proved here. It does
have stochastic matrices, irreducible matrices, and the Ionescu-Tulcea theorem, which builds
random histories. The last is used in `markov_chain_exists`, so the theorem is not about nothing.
-/

namespace EternalRecurrence

open MeasureTheory ProbabilityTheory Filter Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## Step 1–2: the chance of avoiding a state dies out -/

/-- `avoid P j k i` is the chance, starting from `i`, that none of the next `k` states is `j`. -/
def avoid (P : Matrix S S ℝ) (j : S) : ℕ → S → ℝ
  | 0, _ => 1
  | k + 1, i => ∑ l, if l = j then 0 else P i l * avoid P j k l

section Avoid

variable {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (j : S)

include hP

theorem avoid_nonneg (k : ℕ) (i : S) : 0 ≤ avoid P j k i := by
  induction k generalizing i with
  | zero => exact zero_le_one
  | succ k ih =>
    refine sum_nonneg fun l _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hP.1 i l) (ih l)

/-- Comparing avoidance chances term by term. -/
theorem avoid_term_le {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, avoid P j k l ≤ c) (i l : S) :
    (if l = j then 0 else P i l * avoid P j k l) ≤ P i l * c := by
  split_ifs
  · exact mul_nonneg (hP.1 i l) hc
  · exact mul_le_mul_of_nonneg_left (h l) (hP.1 i l)

theorem avoid_le_one (k : ℕ) (i : S) : avoid P j k i ≤ 1 := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    calc avoid P j (k + 1) i ≤ ∑ l, P i l * 1 :=
          sum_le_sum fun l _ => avoid_term_le hP j zero_le_one ih i l
      _ = 1 := by simpa using Matrix.sum_row_of_mem_rowStochastic hP i

/-- Avoiding `j` for longer is never more likely. -/
theorem avoid_antitone (i : S) : Antitone (fun k => avoid P j k i) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k generalizing i with
  | zero => exact avoid_le_one hP j 1 i
  | succ k ih =>
    refine sum_le_sum fun l _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (ih l) (hP.1 i l)

/-- If `j` can be reached from `i`, then avoiding it for long enough is not certain. -/
theorem avoid_lt_one_of_reachable (m : ℕ) (i : S) (h : 0 < (P ^ (m + 1)) i j) :
    ∃ k, avoid P j k i < 1 := by
  have hrow := Matrix.sum_row_of_mem_rowStochastic hP
  induction m generalizing i with
  | zero =>
    refine ⟨1, ?_⟩
    rw [zero_add, pow_one] at h
    calc avoid P j 1 i < ∑ l, P i l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨j, mem_univ j, by simpa using h⟩
          simpa using avoid_term_le hP j zero_le_one (avoid_le_one hP j 0) i l
      _ = 1 := hrow i
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using h)
    have hPil : 0 < P i l := (hP.1 i l).lt_of_ne' fun h0 => by simp [h0] at hl
    obtain ⟨k, hk⟩ := ih l (pos_of_mul_pos_right hl hPil.le)
    refine ⟨k + 1, ?_⟩
    calc avoid P j (k + 1) i < ∑ l, P i l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨l, mem_univ l, ?_⟩
          · simpa using avoid_term_le hP j zero_le_one (avoid_le_one hP j k) i l
          · split_ifs
            · exact hPil
            · simpa using mul_lt_mul_of_pos_left hk hPil
      _ = 1 := hrow i

/-- One number of steps `K` and one `c < 1` serve every starting state. Finiteness of the state
space is used here: a maximum is taken over all states. -/
theorem avoid_uniform (hirr : P.IsIrreducible) :
    ∃ K, ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ i, avoid P j K i ≤ c := by
  have hreach : ∀ i, ∃ k, avoid P j k i < 1 := by
    intro i
    obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.1).1 hirr i j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hk)
    exact avoid_lt_one_of_reachable hP j m i hpos
  choose k hk using hreach
  obtain ⟨i₀, -, hmax⟩ := exists_max_image univ (avoid P j (univ.sup k)) ⟨j, mem_univ j⟩
  refine ⟨univ.sup k, avoid P j (univ.sup k) i₀, avoid_nonneg hP j _ _, ?_,
    fun i => hmax i (mem_univ i)⟩
  exact (avoid_antitone hP j i₀ (le_sup (mem_univ i₀))).trans_lt (hk i₀)

/-- The chance of avoiding `j` for `q * K` steps is at most `c ^ q`. -/
theorem avoid_geometric {K : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, avoid P j K i ≤ c) (q : ℕ) :
    ∀ i, avoid P j (q * K) i ≤ c ^ q := by
  have step : ∀ k i, avoid P j (k + K) i ≤ c * avoid P j k i := by
    intro k
    induction k with
    | zero => intro i; simpa [avoid] using h i
    | succ k ih =>
      intro i
      rw [Nat.succ_add]
      simp only [avoid]
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      split_ifs
      · simp
      · calc P i l * avoid P j (k + K) l ≤ P i l * (c * avoid P j k l) :=
              mul_le_mul_of_nonneg_left (ih l) (hP.1 i l)
          _ = c * (P i l * avoid P j k l) := by ring
  induction q with
  | zero => intro i; simp [avoid]
  | succ q ih =>
    intro i
    rw [Nat.succ_mul, pow_succ']
    exact (step _ i).trans (mul_le_mul_of_nonneg_left (ih i) hc)

/-- In an irreducible finite chain, long avoidance has vanishing probability. -/
theorem avoid_small (hirr : P.IsIrreducible) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ∀ i, avoid P j k i < δ := by
  obtain ⟨K, c, hc, hc1, h⟩ := avoid_uniform hP j hirr
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hδ hc1
  exact ⟨q * K, fun i => (avoid_geometric hP j hc h q i).trans_lt hq⟩

end Avoid

/-! ## Markov chains as random histories -/

variable [MeasurableSpace S] [MeasurableSingletonClass S]
  {Ω : Type*} [MeasurableSpace Ω]

/-- The event "the history up to time `n` was exactly `h 0, h 1, …, h n`". -/
def Past (X : ℕ → Ω → S) (n : ℕ) (h : ℕ → S) : Set Ω := {ω | ∀ k ≤ n, X k ω = h k}

/-- **A Markov chain with transition table `P`**: a random sequence of states `X 0, X 1, …` in
which, whatever the history so far, the next state is `j` with probability `P (current) j`.

The textbook form is `Prob(X (n+1) = j | X 0 = h 0, …, X n = h n) = P (h n) j`. Here it is
multiplied out, `Prob(past and next) = Prob(past) * P (h n) j`, which says the same thing and
avoids dividing by zero when the past in question is impossible.

The third field requires `μ` to be a probability measure. Without it, a measure of infinite size
would make `μ.real` read infinite sizes as `0`, and the condition could hold for any table at all.
-/
structure IsMarkovChain (P : Matrix S S ℝ) (X : ℕ → Ω → S) (μ : Measure Ω) : Prop where
  measurable : ∀ n, Measurable (X n)
  step : ∀ n h j, μ.real (Past X n h ∩ {ω | X (n + 1) ω = j}) = μ.real (Past X n h) * P (h n) j
  isProbability : IsProbabilityMeasure μ

variable {P : Matrix S S ℝ} {X : ℕ → Ω → S} {μ : Measure Ω}

omit [Fintype S] [DecidableEq S] in
theorem measurableSet_past (hX : ∀ n, Measurable (X n)) (n : ℕ) (h : ℕ → S) :
    MeasurableSet (Past X n h) := by
  have : Past X n h = ⋂ k, ⋂ _ : k ≤ n, X k ⁻¹' {h k} := by ext; simp [Past]
  rw [this]
  exact .iInter fun k => .iInter fun _ => hX k (measurableSet_singleton _)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
/-- Extending a history by one state. -/
theorem past_succ (n : ℕ) (h : ℕ → S) (l : S) :
    Past X (n + 1) (Function.update h (n + 1) l) = Past X n h ∩ {ω | X (n + 1) ω = l} := by
  ext ω
  simp only [Past, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro H
    refine ⟨fun k hk => ?_, by simpa using H (n + 1) le_rfl⟩
    simpa [Function.update_of_ne (show k ≠ n + 1 by omega)] using H k (by omega)
  · rintro ⟨H, hl⟩ k hk
    rcases eq_or_ne k (n + 1) with rfl | hne
    · simpa using hl
    · simpa [Function.update_of_ne hne] using H k (by omega)

/-- The number `avoid P j k` really is the probability of avoiding `j` for `k` steps, given any
history. -/
theorem prob_avoid (hX : IsMarkovChain P X μ) (j : S) (k : ℕ) : ∀ (n : ℕ) (h : ℕ → S),
    μ.real (Past X n h ∩ {ω | ∀ m < k, X (n + 1 + m) ω ≠ j})
      = μ.real (Past X n h) * avoid P j k (h n) := by
  have := hX.isProbability
  induction k with
  | zero => intro n h; simp [avoid]
  | succ k ih =>
    intro n h
    -- Split according to the next state `l`.
    have hsplit : Past X n h ∩ {ω | ∀ m < k + 1, X (n + 1 + m) ω ≠ j} =
        ⋃ l ∈ (univ.filter (· ≠ j) : Finset S),
          (Past X (n + 1) (Function.update h (n + 1) l) ∩
            {ω | ∀ m < k, X (n + 1 + 1 + m) ω ≠ j}) := by
      ext ω
      simp only [past_succ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_filter,
        mem_univ, true_and]
      constructor
      · rintro ⟨hp, ha⟩
        refine ⟨X (n + 1) ω, by simpa using ha 0 (by omega), ⟨hp, rfl⟩, fun m hm => ?_⟩
        have := ha (m + 1) (by omega)
        rwa [show n + 1 + (m + 1) = n + 1 + 1 + m by omega] at this
      · rintro ⟨l, hl, ⟨hp, hn⟩, ha⟩
        refine ⟨hp, fun m hm => ?_⟩
        rcases m with _ | m
        · simpa [hn] using hl
        · have := ha m (by omega)
          rwa [show n + 1 + (m + 1) = n + 1 + 1 + m by omega]
    have hmeas : ∀ l, MeasurableSet (Past X (n + 1) (Function.update h (n + 1) l) ∩
        {ω | ∀ m < k, X (n + 1 + 1 + m) ω ≠ j}) := by
      intro l
      refine (measurableSet_past hX.measurable _ _).inter ?_
      have : {ω | ∀ m < k, X (n + 1 + 1 + m) ω ≠ j} =
          ⋂ m, ⋂ _ : m < k, (X (n + 1 + 1 + m) ⁻¹' {j})ᶜ := by ext; simp
      rw [this]
      exact .iInter fun m => .iInter fun _ =>
        (hX.measurable _ (measurableSet_singleton j)).compl
    have hdisj : Set.PairwiseDisjoint (↑(univ.filter (· ≠ j) : Finset S))
        (fun l => Past X (n + 1) (Function.update h (n + 1) l) ∩
          {ω | ∀ m < k, X (n + 1 + 1 + m) ω ≠ j}) := by
      intro l _ l' _ hne
      refine Set.disjoint_left.2 fun ω hω hω' => hne ?_
      have h1 := hω.1; have h2 := hω'.1
      rw [past_succ] at h1 h2
      exact h1.2.symm.trans h2.2
    rw [hsplit, measureReal_biUnion_finset hdisj (fun l _ => hmeas l), avoid, mul_sum,
      sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l = j
    · simp [hl]
    · rw [ite_eq_left hl, ite_eq_right hl, ih, past_succ, hX.step]
      simp [mul_assoc]

/-- After any time `n`, the event "`j` is never seen again" has probability `0`. -/
theorem never_again_null (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hX : IsMarkovChain P X μ) (j : S) (n : ℕ) :
    μ {ω | ∀ m, X (n + 1 + m) ω ≠ j} = 0 := by
  have := hX.isProbability
  -- For a fixed history the probability is below every `δ > 0`.
  have hist : ∀ h : ℕ → S, μ (Past X n h ∩ {ω | ∀ m, X (n + 1 + m) ω ≠ j}) = 0 := by
    intro h
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) measureReal_nonneg
    obtain ⟨k, hk⟩ := avoid_small hP j hirr hδ
    calc μ.real (Past X n h ∩ {ω | ∀ m, X (n + 1 + m) ω ≠ j})
        ≤ μ.real (Past X n h ∩ {ω | ∀ m < k, X (n + 1 + m) ω ≠ j}) :=
          measureReal_mono fun ω hω => ⟨hω.1, fun m _ => hω.2 m⟩
      _ = μ.real (Past X n h) * avoid P j k (h n) := prob_avoid hX j k n h
      _ ≤ 1 * avoid P j k (h n) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (avoid_nonneg hP j k _)
      _ < 0 + δ := by simpa using hk (h n)
  -- There are finitely many histories up to time `n`, and one of them happened.
  let ext (g : Fin (n + 1) → S) : ℕ → S := fun k => if hk : k < n + 1 then g ⟨k, hk⟩ else j
  refine measure_mono_null (t := ⋃ g : Fin (n + 1) → S,
    Past X n (ext g) ∩ {ω | ∀ m, X (n + 1 + m) ω ≠ j}) (fun ω hω => ?_)
    (measure_iUnion_null fun g => hist (ext g))
  refine Set.mem_iUnion.2 ⟨fun k => X k ω, fun k hk => ?_, hω⟩
  simp only [ext, dite_eq_left (Nat.lt_succ_of_le hk)]

/-- **Recurrence by chance.**

*Informal claim.* In a world with finitely many states, where each state fixes only the odds of
the next and every state can be reached from every other, every state is visited infinitely often,
with probability 1.

*How the statement matches.* `P ∈ rowStochastic` says the rows of `P` are probabilities.
`IsIrreducible` says every state is reachable from every state. `∀ᵐ ω ∂μ` means "with
probability 1", and `∃ᶠ n in atTop` means "for infinitely many times `n`". The set of exceptional
histories does not depend on the state `j`. The starting state may be random or fixed.

*Where it is narrower.* Single states recur, but the *order* of events need not, so history
need not be periodic. It can be: `swap_chain_periodic` gives an irreducible chain that is.

*What it shows.* Recurrence survives replacing necessity by chance, in a finite world.
*What it does not show.* Exact periodic recurrence: the returns come at random times. That Nietzsche
allowed chance: FW §109 says "Es giebt nur Nothwendigkeiten".
*Hypotheses.* A finite world run by chance: a Markov chain with an irreducible table of odds (formal
assumption, not Nietzsche's).
*Textual status.* None: a different question from Nietzsche's. 11[245] argues that, given an
enormous number of cases, "ist die zufällige Erreichung des gleichen Wurfs wahrscheinlicher als die
absolute Nie-Gleichheit" (the chance attainment of the same throw is more probable than absolute
never-sameness); this theorem is a modern counterpart, not a formalization of that remark.
*Physical correspondence.* None claimed. -/
theorem markov_recurrence (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hX : IsMarkovChain P X μ) :
    ∀ᵐ ω ∂μ, ∀ j, ∃ᶠ n in atTop, X n ω = j := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ ω ∂μ, ∀ n, ¬ ∀ m, X (n + 1 + m) ω ≠ j :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (never_again_null hP hirr hX j n)
  filter_upwards [h] with ω hω
  refine frequently_atTop.2 fun n => ?_
  obtain ⟨m, hm⟩ := not_forall.1 (hω n)
  exact ⟨n + 1 + m, by omega, not_not.1 hm⟩

/-! ## Chance does not rule out a loop

A table of odds may give some transitions probability `1`. Then chance does no work, and the
chain can be exactly periodic, like Nietzsche's world. -/

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- A transition of probability `0` never happens. -/
theorem step_null [Finite S] (hX : IsMarkovChain P X μ) {i j : S} (hij : P i j = 0) (n : ℕ) :
    μ {ω | X n ω = i ∧ X (n + 1) ω = j} = 0 := by
  have := Fintype.ofFinite S
  have := hX.isProbability
  let ext (g : Fin (n + 1) → S) : ℕ → S := fun k => if hk : k < n + 1 then g ⟨k, hk⟩ else i
  have hcover : {ω | X n ω = i ∧ X (n + 1) ω = j} ⊆ ⋃ g : Fin (n + 1) → S,
      (Past X n (ext g) ∩ {ω | X (n + 1) ω = j}) ∩ {ω | X n ω = i} := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨fun k => X k ω, ⟨⟨fun k hk => ?_, hω.2⟩, hω.1⟩⟩
    simp only [ext, dite_eq_left (Nat.lt_succ_of_le hk)]
  refine measure_mono_null hcover (measure_iUnion_null fun g => ?_)
  by_cases hg : ext g n = i
  · refine measure_mono_null Set.inter_subset_left ?_
    rw [← measureReal_eq_zero_iff, hX.step, hg, hij, mul_zero]
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    exact hg ((hω.1.1 n le_rfl).symm.trans hω.2)

/-- The table "always switch": from either of two states, go to the other. -/
def swapTable : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swapTable_mem_rowStochastic : swapTable ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swapTable]
  · fin_cases i <;> simp [swapTable, Fin.sum_univ_two]

theorem swapTable_isIrreducible : swapTable.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos swapTable_mem_rowStochastic.1]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by norm_num, by simp [swapTable, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by norm_num, by simp [swapTable]⟩
  · exact ⟨1, by norm_num, by simp [swapTable]⟩
  · exact ⟨2, by norm_num, by simp [swapTable, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- **An irreducible chain with a perfectly periodic history.** Every chain that follows
`swapTable` repeats with period `2`, with probability `1`. So `markov_recurrence` cannot promise
that history is aperiodic.

*What it shows.* Chance does not rule out an exact loop.
*What it does not show.* That chance makes loops likely.
*Hypotheses.* The swap table (formal assumption).
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem swap_chain_periodic {X : ℕ → Ω → Fin 2} (hX : IsMarkovChain swapTable X μ) :
    ∀ᵐ ω ∂μ, ∀ n, X (n + 2) ω = X n ω := by
  have hmove : ∀ m, ∀ᵐ ω ∂μ, X (m + 1) ω ≠ X m ω := by
    intro m
    have hnull : μ (⋃ i : Fin 2, {ω | X m ω = i ∧ X (m + 1) ω = i}) = 0 :=
      measure_iUnion_null fun i => step_null hX (by fin_cases i <;> rfl) m
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω h
    exact hω (Set.mem_iUnion.2 ⟨X m ω, rfl, h⟩)
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [hmove n, hmove (n + 1)] with ω h1 h2
  have key : ∀ a b c : Fin 2, b ≠ a → c ≠ b → c = a := by decide
  exact key _ _ _ h1 h2

/-! ## Such worlds exist -/

/-- Row `i` of the table, as a probability measure on states. -/
noncomputable def rowMeasure (P : Matrix S S ℝ) (i : S) : Measure S :=
  ∑ l, ENNReal.ofReal (P i l) • Measure.dirac l

omit [DecidableEq S] in
theorem rowMeasure_singleton (P : Matrix S S ℝ) (i j : S) :
    rowMeasure P i {j} = ENNReal.ofReal (P i j) := by
  classical
  simp [rowMeasure, Set.indicator_apply]

omit [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_rowMeasure (hP : P ∈ Matrix.rowStochastic ℝ S) (i : S) :
    IsProbabilityMeasure (rowMeasure P i) := by
  constructor
  have : rowMeasure P i Set.univ = ∑ l, ENNReal.ofReal (P i l) := by simp [rowMeasure]
  rw [this, ← ENNReal.ofReal_sum_of_nonneg fun l _ => hP.1 i l,
    Matrix.sum_row_of_mem_rowStochastic hP i, ENNReal.ofReal_one]

/-- **Every table of odds is realised by an actual random world**, started in any state `i₀`.
Without this, `markov_recurrence` could in principle be a statement about nothing.

*What it shows.* The hypotheses of `markov_recurrence` can be met.
*What it does not show.* Anything about the world.
*Hypotheses.* A table of odds and a starting state.
*Textual status.* None.
*Physical correspondence.* None claimed. -/
theorem markov_chain_exists (hP : P ∈ Matrix.rowStochastic ℝ S) (i₀ : S) :
    ∃ (μ : Measure (ℕ → S)) (_ : IsProbabilityMeasure μ),
      IsMarkovChain P (fun n ω => ω n) μ ∧ ∀ᵐ ω ∂μ, ω 0 = i₀ := by
  have hrow := isProbabilityMeasure_rowMeasure hP
  let base : Kernel S S := Kernel.ofFunOfCountable (rowMeasure P)
  have : IsMarkovKernel base := ⟨hrow⟩
  -- The odds at time `n + 1` depend on the history only through its last entry.
  let κ (n : ℕ) : Kernel (Π _ : Iic n, S) S :=
    base.comap (fun x => x ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)
  let ν := Kernel.trajMeasure (X := fun _ => S) (Measure.dirac i₀) κ
  refine ⟨ν, inferInstance, ⟨fun n => measurable_pi_apply n, fun n h j => ?_, inferInstance⟩, ?_⟩
  · let g : Π _ : Iic n, S := fun k => h k
    have hpast : Past (fun n (ω : ℕ → S) => ω n) n h =
        Preorder.frestrictLe (π := fun _ => S) n ⁻¹' {g} := by
      ext ω
      simp [Past, g, funext_iff]
    have hboth : Past (fun n (ω : ℕ → S) => ω n) n h ∩ {ω | ω (n + 1) = j} =
        (fun x : ℕ → S => (Preorder.frestrictLe (π := fun _ => S) n x, x (n + 1))) ⁻¹'
          ({g} ×ˢ {j}) := by
      rw [hpast]; ext ω; simp
    have key : ν (Past (fun n (ω : ℕ → S) => ω n) n h ∩ {ω | ω (n + 1) = j}) =
        ν (Past (fun n (ω : ℕ → S) => ω n) n h) * ENNReal.ofReal (P (h n) j) := by
      rw [hboth, ← Measure.map_apply (by fun_prop) (by measurability),
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
        lintegral_singleton, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        ← hpast, mul_comm]
      congr 1
      exact rowMeasure_singleton P (h n) j
    rw [measureReal_def, key, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.1 _ _),
      measureReal_def]
  · -- At time `0` the history is the prescribed state `i₀`.
    let e := (MeasurableEquiv.piUnique (fun _ : Iic 0 => S)).symm
    have hν : ν = Kernel.traj (X := fun _ => S) κ 0 (e i₀) := by
      have hd : (Measure.dirac i₀).map e = Measure.dirac (e i₀) :=
        Measure.map_dirac' e.measurable i₀
      change ((Measure.dirac i₀).map e).bind (Kernel.traj (X := fun _ => S) κ 0) = _
      rw [hd, Measure.dirac_bind (Kernel.measurable _)]
    have hmap : ν.map (Preorder.frestrictLe (π := fun _ => S) 0) = Measure.dirac (e i₀) := by
      rw [hν, Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
    have hae : ∀ᵐ x ∂(ν.map (Preorder.frestrictLe (π := fun _ => S) 0)), x = e i₀ := by
      rw [hmap, ae_dirac_eq]
      rfl
    filter_upwards [ae_of_ae_map (by fun_prop) hae] with ω hω
    exact congrFun hω ⟨0, mem_Iic.2 le_rfl⟩

end EternalRecurrence
