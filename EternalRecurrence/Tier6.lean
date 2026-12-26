/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import EternalRecurrence.Argument
import EternalRecurrence.Tier5

/-!
# Tier 6. One theorem under the tiers

Nietzsche's argument asks when "the same state" returns. This file replaces "the same" by any
relation `R` that the law preserves: if two states are `R`-related, so are their successors.

`great_year_of_relation` then says: if time has no beginning, and `N` boxes sort the states so that
any two states in one box are `R`-related, one period `p ≤ N` relates every moment to the one `p`
later. With `R` equality this is the great year of `Argument.lean`. With `R` "closer than `ε`" it
covers Simmel's wheels, finite-dimensional quantum systems and Dirichlet's approximation theorem.

Poincaré's theorem (Tier 3) and Markov chains (Tier 4) are not cases of it: they rest on volume and
probability, not on a preserved relation.

## How the proof goes

If each period `p ≤ N` failed somewhere, the preserved relation would make it fail at every earlier
moment too. Go back before all the failures and look at `N + 1` consecutive moments. Two of them
share a box, so some `p ≤ N` does not fail there: a contradiction. Tier 0's pigeonhole argument,
with the infinite past supplying the room.
-/

namespace EternalRecurrence.OneTheorem

open Function EternalRecurrence.Argument

variable {S : Type*}

/-- With an infinite past, everything before a moment of `T` is in `T`. -/
theorem mem_of_le {T : Set ℤ} (hpast : InfinitePast T) {t : ℤ} (ht : t ∈ T) {s : ℤ}
    (hs : s ≤ t) : s ∈ T := by
  obtain ⟨n, rfl⟩ := Int.le.dest hs
  clear hs
  induction n with
  | zero => simpa using ht
  | succ n ih => exact ih (by have := hpast _ ht; push_cast at this; convert this using 1; ring)

/-- A relation the law preserves, once true, stays true. -/
theorem carry {T : Set ℤ} (hpast : InfinitePast T) {w : ℤ → S} {R : S → S → Prop}
    (hlaw : ∀ s t, s + 1 ∈ T → t + 1 ∈ T → R (w s) (w t) → R (w (s + 1)) (w (t + 1)))
    (n : ℕ) : ∀ s t : ℤ, s + n ∈ T → t + n ∈ T → R (w s) (w t) → R (w (s + n)) (w (t + n)) := by
  induction n with
  | zero => intro s t _ _ h; simpa using h
  | succ n ih =>
    intro s t hs ht h
    have e : ∀ u : ℤ, u + ((n + 1 : ℕ) : ℤ) = u + n + 1 := fun u => by push_cast; ring
    rw [e] at hs ht ⊢
    rw [e]
    exact hlaw _ _ hs ht (ih s t (mem_of_le hpast hs (by omega)) (mem_of_le hpast ht (by omega)) h)

/-- **The great year, for any relation the law preserves.** If time has no beginning, the law
carries `R`-related states to `R`-related states, and `N` boxes sort the states so that two states
in one box are `R`-related, then a single period `p ≤ N` relates every moment to the one `p` later.
No infinite future, topology, distance or symmetry of `R` is used.

*What it shows.* The pigeonhole argument needs a preserved relation, not identity of states, and it
bounds the period.
*What it does not show.* That the relation is worth having: if `R` always holds, so does the
conclusion.
*Hypotheses.* An infinite past; a law that preserves `R`; `N` boxes of `R`-related states (formal
assumptions).
*Textual status.* None as stated. With `R` equality it is the great year of `Argument.lean`.
*Physical correspondence.* None claimed. -/
theorem great_year_of_relation {T : Set ℤ} (hne : T.Nonempty) (hpast : InfinitePast T)
    {w : ℤ → S} {R : S → S → Prop}
    (hlaw : ∀ s t, s + 1 ∈ T → t + 1 ∈ T → R (w s) (w t) → R (w (s + 1)) (w (t + 1)))
    {B : Type*} [Fintype B] (box : S → B)
    (hbox : ∀ s ∈ T, ∀ t ∈ T, box (w s) = box (w t) → R (w s) (w t)) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card B ∧ ∀ t ∈ T, t + p ∈ T → R (w (t + p)) (w t) := by
  by_contra! hcon
  obtain ⟨t₀, ht₀⟩ := hne
  -- For each candidate period there is a moment where it fails, hence it fails ever before.
  have hbad : ∀ p : ℕ, ∃ t ∈ T, 1 ≤ p → p ≤ Fintype.card B →
      t + p ∈ T ∧ ¬ R (w (t + p)) (w t) := by
    intro p
    by_cases h : 1 ≤ p ∧ p ≤ Fintype.card B
    · obtain ⟨t, ht, h1, h2⟩ := hcon p h.1 h.2
      exact ⟨t, ht, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨t₀, ht₀, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose b hbT hb using hbad
  -- One moment `m` before all the failures.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ p ∈ Finset.range (Fintype.card B + 1), m ≤ b p := by
    obtain ⟨m, hm⟩ := ((Finset.range (Fintype.card B + 1)).image b).bddBelow
    exact ⟨m, fun p hp => hm (by simpa using ⟨p, by simpa using hp, rfl⟩)⟩
  have hmT : m ∈ T := mem_of_le hpast (hbT 0) (hm 0 (by simp))
  -- `N + 1` moments, `N` boxes.
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card B + 1) => box (w (m - (i : ℕ)))) (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hlt' : (i : ℕ) < j := hlt
  have hj := j.isLt
  set p : ℕ := j - i with hp
  obtain ⟨hpT, hnot⟩ := hb p (by omega) (by omega)
  have hle := hm p (by simp; omega)
  have hR := hbox _ (mem_of_le hpast hmT (by omega)) _ (mem_of_le hpast hmT (by omega)) he
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m - (j : ℕ) + n = b p := ⟨(b p - (m - (j : ℕ))).toNat, by omega⟩
  have hn' : m - (i : ℕ) + n = b p + p := by omega
  have := carry hpast hlaw n _ _ (hn' ▸ hpT) (hn ▸ hbT p) hR
  rw [hn, hn'] at this
  exact hnot this

/-- **Nietzsche's case**: `R` is equality. The period is at most the number of actual states.

*What it shows.* The great year is no longer than the number of actual states.
*What it does not show.* That the returns go on for ever: that needs P4.
*Hypotheses.* P3 (infinite past); P5 (autonomous law); finitely many actual states (from P1 and P2).
*Textual status.* As `great_year_of_finite_states`; Nietzsche names no bound.
*Physical correspondence.* None claimed. -/
theorem great_year_le_card {T : Set ℤ} (hne : T.Nonempty) (hpast : InfinitePast T) {w : ℤ → S}
    (hdet : AutonomousLaw T w) (hfin : (Actual T w).Finite) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ (Actual T w).ncard ∧ ∀ t ∈ T, t + p ∈ T → w (t + p) = w t := by
  classical
  obtain ⟨f, hf⟩ := hdet
  have := hfin.fintype
  obtain ⟨t₀, ht₀⟩ := hne
  let box : S → Actual T w := fun s => if h : s ∈ Actual T w then ⟨s, h⟩ else ⟨w t₀, t₀, ht₀, rfl⟩
  have hb : ∀ t ∈ T, (box (w t) : S) = w t := fun t ht => by
    have h : w t ∈ Actual T w := ⟨t, ht, rfl⟩
    simp only [box, dite_eq_left h]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine great_year_of_relation ⟨t₀, ht₀⟩ hpast (R := Eq) (fun s t hs ht h => ?_) box
    fun s hs t ht h => by rw [← hb s hs, ← hb t ht, h]
  rw [hf s (mem_of_le hpast hs (by omega)) hs, hf t (mem_of_le hpast ht (by omega)) ht, h]

/-- **Dirichlet's simultaneous approximation theorem (1842)**, as a case of the same theorem: the
wheels with speeds `a i` are a world without beginning, and `M ^ n` boxes sort their positions.

*What it shows.* Dirichlet's theorem and the great year have one proof.
*What it does not show.* A new theorem of number theory: the statement is classical.
*Hypotheses.* Finitely many real numbers and a whole number `M > 0`.
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem dirichlet {ι : Type*} [Fintype ι] (a : ι → ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ^ Fintype.card ι ∧ ∀ i, ∃ k : ℤ, |p * a i - k| < 1 / M := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let w : ℤ → ι → ℝ := fun t i => t * a i
  let box : (ι → ℝ) → ι → Fin M := fun x i =>
    ⟨⌊M * Int.fract (x i)⌋₊, by
      rw [Nat.floor_lt (by positivity)]
      nlinarith [Int.fract_lt_one (x i)]⟩
  obtain ⟨p, h1, h2, h⟩ := great_year_of_relation (T := Set.univ) ⟨0, trivial⟩ (fun _ _ => trivial)
    (w := w) (R := fun x y => ∀ i, ∃ k : ℤ, |x i - y i - k| < 1 / M)
    (fun s t _ _ h i => by
      obtain ⟨k, hk⟩ := h i
      refine ⟨k, ?_⟩
      simp only [w] at hk ⊢
      push_cast
      convert hk using 2
      ring)
    box (fun s _ t _ h i => by
      have h : ⌊M * Int.fract (w s i)⌋₊ = ⌊M * Int.fract (w t i)⌋₊ :=
        congrArg Fin.val (congrFun h i)
      have hs := Nat.floor_le (a := M * Int.fract (w s i)) (by positivity)
      have hs' := Nat.lt_floor_add_one (M * Int.fract (w s i))
      have ht := Nat.floor_le (a := M * Int.fract (w t i)) (by positivity)
      have ht' := Nat.lt_floor_add_one (M * Int.fract (w t i))
      rw [h] at hs hs'
      refine ⟨⌊w s i⌋ - ⌊w t i⌋, ?_⟩
      have e : w s i - w t i - ((⌊w s i⌋ - ⌊w t i⌋ : ℤ) : ℝ) =
          Int.fract (w s i) - Int.fract (w t i) := by
        simp only [Int.fract]; push_cast; ring
      rw [e, abs_lt, neg_lt, lt_div_iff₀ hM', lt_div_iff₀ hM']
      constructor <;> nlinarith)
  refine ⟨p, h1, by simpa using h2, fun i => ?_⟩
  obtain ⟨k, hk⟩ := h 0 trivial trivial i
  exact ⟨k, by simpa [w] using hk⟩

/-! ## Distances -/

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- **A law that never pulls states apart.** For the distance that is `0` between equal states and
`1` between different ones, this is exactly autonomy: equal states have equal successors. -/
def Gentle (w : ℤ → X) : Prop := ∀ s t, dist (w (s + 1)) (w (t + 1)) ≤ dist (w s) (w t)

theorem Gentle.carry {w : ℤ → X} (h : Gentle w) (n : ℕ) (s t : ℤ) :
    dist (w (s + n)) (w (t + n)) ≤ dist (w s) (w t) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [← add_assoc, ← add_assoc]; exact (h _ _).trans ih

theorem exists_boxes {w : ℤ → X} (h : TotallyBounded (Set.range w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (box : X → Fin N), ∀ s t, box (w s) = box (w t) → dist (w s) (w t) < ε := by
  classical
  obtain ⟨c, hc, hcov⟩ := Metric.totallyBounded_iff.1 h (ε / 2) (by positivity)
  have := hc.fintype
  have hin : ∀ t, ∃ y : c, dist (w t) y < ε / 2 := fun t => by
    simpa using hcov (Set.mem_range_self t)
  obtain ⟨y₀, -⟩ := hin 0
  let near : X → c := fun x => if h : ∃ y : c, dist x y < ε / 2 then h.choose else y₀
  have hnear : ∀ t, dist (w t) (near (w t)) < ε / 2 := fun t => by
    simp only [near, dite_eq_left (hin t)]; exact (hin t).choose_spec
  refine ⟨_, fun x => Fintype.equivFin c (near x), fun s t he => ?_⟩
  have he := (Fintype.equivFin c).injective he
  have h1 := hnear s
  have h2 := hnear t
  rw [he] at h1
  linarith [dist_triangle_right (w s) (w t) (near (w t))]

/-- Among more shifts than boxes, two agree to within `ε` at every moment. -/
theorem close_pair {w : ℤ → X} (h : Gentle w) {ε : ℝ} {N : ℕ} (box : X → Fin N)
    (hbox : ∀ s t, box (w s) = box (w t) → dist (w s) (w t) < ε) (P : Finset ℤ)
    (hP : N < P.card) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ∀ t, dist (w (t + p)) (w (t + q)) < ε := by
  by_contra! hcon
  have : ∀ x : ℤ × ℤ, ∃ t, x.1 ∈ P → x.2 ∈ P → x.1 ≠ x.2 →
      ε ≤ dist (w (t + x.1)) (w (t + x.2)) := by
    intro x
    by_cases hx : x.1 ∈ P ∧ x.2 ∈ P ∧ x.1 ≠ x.2
    · obtain ⟨t, ht⟩ := hcon _ hx.1 _ hx.2.1 hx.2.2
      exact ⟨t, fun _ _ _ => ht⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hx⟩
  choose b hb using this
  obtain ⟨m, hm⟩ := ((P ×ˢ P).image b).bddBelow
  obtain ⟨p, hp, q, hq, hpq, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.univ) (f := fun p => box (w (m + p))) (by simpa using hP) (by simp [Set.MapsTo])
  have hle : m ≤ b (p, q) := hm (by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩)
  obtain ⟨n, hn⟩ := Int.le.dest hle
  have h1 := hb (p, q) hp hq hpq
  have h2 := h.carry n (m + p) (m + q)
  rw [show m + p + n = b (p, q) + p by rw [← hn]; ring,
    show m + q + n = b (p, q) + q by rw [← hn]; ring] at h2
  exact absurd (hbox _ _ he) (not_lt.2 (h1.trans h2))

/-- **The approximate great year, and its converse.** For a history without beginning or end under
a gentle law: finitely many boxes suffice at every scale if and only if, at every scale, great
years occur with bounded gaps. This is `great_year_iff_finite_states` with "finite" replaced by
"totally bounded"; it is Bochner's criterion for almost periodic functions in this setting.

*What it shows.* The continuum twin of `great_year_iff_finite_states`.
*What it does not show.* Exact return: an irrational wheel satisfies both sides and never returns.
*Hypotheses.* A history on all of time under a gentle law (formal assumptions).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem great_years_iff_totallyBounded {w : ℤ → X} (h : Gentle w) :
    TotallyBounded (Set.range w) ↔
      ∀ ε > 0, ∃ L : ℕ, ∀ m : ℤ, ∃ p, m ≤ p ∧ p ≤ m + L ∧ ∀ t, dist (w (t + p)) (w t) < ε := by
  classical
  constructor
  · intro htb ε hε
    obtain ⟨N, box, hbox⟩ := exists_boxes htb hε
    -- A largest family of shifts, no two of which agree to within `ε`.
    let Sep (P : Finset ℤ) : Prop :=
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ ∀ t, dist (w (t + p)) (w (t + q)) < ε
    have hbd : ∀ P, Sep P → P.card ≤ N := fun P hP => by
      by_contra! hlt
      obtain ⟨p, hp, q, hq, hne, hc⟩ := close_pair h box hbox P hlt
      exact hP p hp q hq hne hc
    obtain ⟨P, hP, hmax⟩ : ∃ P, Sep P ∧ ∀ Q, Sep Q → Q.card ≤ P.card := by
      have hex : ∃ n, ∃ P, Sep P ∧ P.card = n := ⟨0, ∅, by simp [Sep], rfl⟩
      obtain ⟨P, hP, hc⟩ := Nat.findGreatest_spec (P := fun n => ∃ P, Sep P ∧ P.card = n)
        (Nat.zero_le N) ⟨∅, by simp [Sep], rfl⟩
      exact ⟨P, hP, fun Q hQ => hc ▸ Nat.le_findGreatest (hbd Q hQ) ⟨Q, hQ, rfl⟩⟩
    -- So every shift agrees with one of the family.
    have hnear : ∀ k : ℤ, ∃ q ∈ P, ∀ t, dist (w (t + k)) (w (t + q)) < ε := by
      intro k
      by_cases hk : k ∈ P
      · exact ⟨k, hk, fun t => by simpa using hε⟩
      by_contra! hno
      have hS : Sep (insert k P) := by
        intro p hp q hq hne hc
        rcases Finset.mem_insert.1 hp with rfl | hp' <;>
          rcases Finset.mem_insert.1 hq with rfl | hq'
        · exact hne rfl
        · obtain ⟨t, ht⟩ := hno q hq'; exact absurd (hc t) (not_lt.2 ht)
        · obtain ⟨t, ht⟩ := hno p hp'
          exact absurd (hc t) (not_lt.2 (by rwa [dist_comm]))
        · exact hP p hp' q hq' hne hc
      have := hmax _ hS
      rw [Finset.card_insert_of_notMem hk] at this
      omega
    obtain ⟨lo, hlo⟩ := P.bddBelow
    obtain ⟨hi, hhi⟩ := P.bddAbove
    refine ⟨(hi - lo).toNat, fun m => ?_⟩
    obtain ⟨q, hq, hc⟩ := hnear (m + hi)
    have h1 : lo ≤ q := hlo hq
    have h2 : q ≤ hi := hhi hq
    refine ⟨m + hi - q, by omega, by omega, fun t => ?_⟩
    have := hc (t - q)
    rwa [show t - q + (m + hi) = t + (m + hi - q) by ring, sub_add_cancel] at this
  · intro H
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨L, hL⟩ := H ε hε
    refine ⟨w '' Set.Icc 0 (L : ℤ), (Set.finite_Icc _ _).image _, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, h1, h2, hp⟩ := hL (-t)
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
    exact ⟨w (t + p), ⟨t + p, ⟨by omega, by omega⟩, rfl⟩, by rw [dist_comm]; exact hp t⟩

/-- **The period is at most the number of boxes.**

*What it shows.* One period serves every moment, to within `ε`.
*What it does not show.* Exact return.
*Hypotheses.* A gentle law; `N` boxes of diameter below `ε` (formal assumptions).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem approximate_great_year {w : ℤ → X} (h : Gentle w) {ε : ℝ} {N : ℕ} (box : X → Fin N)
    (hbox : ∀ s t, box (w s) = box (w t) → dist (w s) (w t) < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ ∀ t, dist (w (t + p)) (w t) < ε := by
  obtain ⟨p, h1, h2, hp⟩ := great_year_of_relation (T := Set.univ) ⟨0, trivial⟩ (fun _ _ => trivial)
    (R := fun x y => dist x y < ε) (fun s t _ _ hd => (h s t).trans_lt hd) box
    fun s _ t _ he => hbox s t he
  exact ⟨p, h1, by simpa using h2, fun t => hp t trivial trivial⟩

/-- **An infinite past makes a gentle law lossless.** A law that is allowed to bring states
together never does so along a totally bounded history without beginning.

*What it shows.* Along such a history the law keeps every distance, so it can be run backwards.
*What it does not show.* That the law is lossless off this history.
*Hypotheses.* A gentle law, a history on all of time, a totally bounded range (formal assumptions).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem lossless_of_infinite_past {w : ℤ → X} (h : Gentle w) (htb : TotallyBounded (Set.range w))
    (s t : ℤ) : dist (w (s + 1)) (w (t + 1)) = dist (w s) (w t) := by
  refine le_antisymm (h s t) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, box, hbox⟩ := exists_boxes htb (half_pos hε)
  obtain ⟨p, hp1, -, hp⟩ := approximate_great_year h box hbox
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp1
  have h1 := hp s
  have h2 := hp t
  have h3 := h.carry n (s + 1) (t + 1)
  rw [show s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    show t + 1 + (n : ℤ) = t + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h3
  have h4 := dist_triangle4 (w s) (w (s + ((n + 1 : ℕ) : ℤ))) (w (t + ((n + 1 : ℕ) : ℤ))) (w t)
  rw [dist_comm (w s) (w (s + _))] at h4
  linarith

end Metric

/-! ## Gentleness cannot be dropped -/

/-- **Bounded, lawful, without beginning, and never close to returning.** The history
`w t = (1/2)^(2^t)` follows the continuous rule `x ↦ x²` inside `[0, 1]`, a compact space, and no
period brings it even to within `1/4`. So compactness alone does not replace finiteness.

*What it shows.* Compactness, continuity, autonomy and an infinite past do not give even approximate
recurrence.
*What it does not show.* That laws which pull states apart never recur.
*Hypotheses.* None; a countermodel.
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* None claimed. -/
theorem compact_world_without_recurrence :
    ∃ w : ℤ → ℝ, (∀ t, w (t + 1) = w t ^ 2) ∧ (∀ t, w t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ p : ℕ, 1 ≤ p → ∃ t, 1 / 4 ≤ dist (w (t + p)) (w t) := by
  refine ⟨fun t => (1 / 2 : ℝ) ^ ((2 : ℝ) ^ t), fun t => ?_, fun t => ⟨by positivity, ?_⟩,
    fun p hp => ⟨0, ?_⟩⟩
  · change (1 / 2 : ℝ) ^ ((2 : ℝ) ^ (t + 1)) = ((1 / 2 : ℝ) ^ ((2 : ℝ) ^ t)) ^ 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), zpow_add₀ (by norm_num), zpow_one]
    norm_num
  · exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (p : ℤ) := by
      rw [zpow_natCast]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
    have h3 : (1 / 2 : ℝ) ^ ((2 : ℝ) ^ (p : ℤ)) ≤ 1 / 4 := by
      calc _ ≤ (1 / 2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
        _ = 1 / 4 := by norm_num
    simp only [zero_add, zpow_zero, Real.rpow_one]
    rw [dist_comm, Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)

/-! ## Recurrence defines finiteness -/

/-- **A set is finite exactly when no lawful history without beginning or end can escape recurrence
in it.**

*What it shows.* Recurrence characterises finiteness, without counting.
*What it does not show.* That the choice of axioms is minimal: the proof uses `Classical.choice`.
*Hypotheses.* None.
*Textual status.* None: a statement about sets. It uses P5 and `GreatYear` as defined in
`Argument.lean`.
*Physical correspondence.* None claimed. -/
theorem finite_iff_every_lawful_history_recurs :
    Finite S ↔ ∀ w : ℤ → S, AutonomousLaw Set.univ w → GreatYear Set.univ w := by
  constructor
  · intro _ w hw
    exact great_year_of_finite_states (fun _ _ => trivial) hw (Set.toFinite _)
  · intro H
    by_contra hinf
    have : Infinite S := not_finite_iff_infinite.1 hinf
    let g : ℤ → S := fun t => Infinite.natEmbedding S (Equiv.intEquivNat t)
    have hg : Injective g := (Infinite.natEmbedding S).injective.comp Equiv.intEquivNat.injective
    obtain ⟨p, hp, h⟩ := H g ⟨fun s => g (invFun g s + 1), fun t _ _ => by
      simp only [leftInverse_invFun hg t]⟩
    have := hg (h 0 trivial trivial)
    omega

/-! ## Quantum systems -/

/-- A finite-dimensional space is complete. -/
local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- **Quantum recurrence, uniformly in time**: one period `p` brings *every* moment of the history
back to within `ε`, not only the first.

*What it shows.* `quantum_recurrence` with one period for all moments.
*What it does not show.* Exact return, or a numerical bound on `p`.
*Hypotheses.* A finite-dimensional Hilbert space and a self-adjoint Hamiltonian (formal assumptions,
not Nietzsche's).
*Textual status.* None: a different question from Nietzsche's.
*Physical correspondence.* Established physics: a closed quantum system whose state space is
finite-dimensional evolves by `exp(-iHt)`; this is that evolution. -/
theorem quantum_great_year {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ : E) (τ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ t : ℤ, ‖evolve H ((t + p) * τ) ψ - evolve H (t * τ) ψ‖ < ε := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hnorm : ∀ (t : ℝ) (x : E), ‖evolve H t x‖ = ‖x‖ := fun t x =>
    ContinuousLinearMap.norm_map_of_mem_unitary (evolve_mem_unitary hH t) x
  have hadd : ∀ (s t : ℝ), evolve H (s + t) = evolve H s * evolve H t := fun s t => by
    let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
    rw [evolve, evolve, evolve, ← NormedSpace.exp_add_of_commute]
    · congr 1; rw [← add_smul]; congr 1; push_cast; ring
    · exact (Commute.refl H).smul_left _ |>.smul_right _
  let w : ℤ → E := fun t => evolve H (t * τ) ψ
  have hg : Gentle w := fun s t => by
    have e : ∀ u : ℤ, w (u + 1) = evolve H τ (w u) := fun u => by
      simp only [w]
      rw [show ((u + 1 : ℤ) : ℝ) * τ = τ + u * τ by push_cast; ring, hadd]; rfl
    rw [e, e, dist_eq_norm, ← map_sub, hnorm, dist_eq_norm]
  have htb : TotallyBounded (Set.range w) :=
    (isCompact_closedBall (0 : E) ‖ψ‖).totallyBounded.subset (by
      rintro _ ⟨t, rfl⟩; simp [w, hnorm])
  obtain ⟨N, box, hbox⟩ := exists_boxes htb hε
  obtain ⟨p, h1, -, hp⟩ := approximate_great_year hg box hbox
  refine ⟨p, h1, fun t => ?_⟩
  have := hp t
  simp only [w, dist_eq_norm] at this
  push_cast at this
  exact this

end EternalRecurrence.OneTheorem
