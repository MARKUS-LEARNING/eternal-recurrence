/-
  Eternal recurrence, formalized in core Lean 4 (no Mathlib).

  Nietzsche's notebook argument (c. 1881):
    a finite number of states + a fixed rule + infinite time
    ⟹ every state that has happened returns, forever.

  Simmel's objection (1907):
    wheels turning at speeds with an irrational ratio never realign,
    so with infinitely many states the argument fails.
-/

/-! ## Part 0. Time as repetition of a rule -/

/-- `orbit f s t` is the world at time `t`, starting from state `s`
    and applying the rule `f` once per tick. -/
def orbit {α : Type} (f : α → α) (s : α) : Nat → α
  | 0     => s
  | t + 1 => f (orbit f s t)

/-- Running for `k` ticks, then `m` more, is the same as starting
    over from where you were after `k` ticks. -/
theorem orbit_add {α : Type} (f : α → α) (s : α) (k m : Nat) :
    orbit f s (k + m) = orbit f (orbit f s k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show f (orbit f s (k + m)) = f (orbit f (orbit f s k) m)
    rw [ih]

/-! ## Part 1. The pigeonhole principle, proved from scratch

If you look at `n + 1` moments and each moment shows one of only
`n` possible states, two moments must show the same state. -/

theorem pigeonhole :
    ∀ (n : Nat) (g : Nat → Nat), (∀ i, g i < n) →
      ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  intro n
  induction n with
  | zero =>
    intro g h
    exact absurd (h 0) (Nat.not_lt_zero _)
  | succ n ih =>
    intro g h
    by_cases hc : ∃ i, i < n + 1 ∧ g i = g (n + 1)
    · -- the last moment repeats an earlier one: done
      obtain ⟨i, hi, he⟩ := hc
      exact ⟨i, n + 1, hi, Nat.le_refl _, he⟩
    · -- otherwise the last value `v` is never used earlier,
      -- so "squeeze it out" and use only `n` values
      have hne : ∀ i, i < n + 1 → g i ≠ g (n + 1) :=
        fun i hi he => hc ⟨i, hi, he⟩
      let k : Nat → Nat := fun i => if i ≤ n then i else 0
      have hk : ∀ i, k i ≤ n := by
        intro i; simp only [k]; split <;> omega
      let sq : Nat → Nat := fun i =>
        if g i < g (n + 1) then g i else g i - 1
      have hb : ∀ i, sq (k i) < n := by
        intro i
        have h1 := h (k i)
        have h2 := h (n + 1)
        have h3 := hne (k i) (by have := hk i; omega)
        simp only [sq]
        split <;> omega
      obtain ⟨i, j, hij, hjn, he⟩ := ih (fun i => sq (k i)) hb
      have ki : k i = i := by simp only [k]; split <;> omega
      have kj : k j = j := by simp only [k]; split <;> omega
      simp only [ki, kj] at he
      have hi := hne i (by omega)
      have hj := hne j (by omega)
      refine ⟨i, j, hij, by omega, ?_⟩
      simp only [sq] at he
      split at he <;> split at he <;> omega

/-! ## Part 2. Nietzsche's theorem

A world with `n` possible states (`Fin n`) and a deterministic rule
`f` must, within `n` ticks, revisit a state it has been in before. -/

theorem some_moment_returns (n : Nat) (f : Fin n → Fin n) (s : Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ orbit f s i = orbit f s j := by
  obtain ⟨i, j, hij, hjn, he⟩ :=
    pigeonhole n (fun t => (orbit f s t).val) (fun t => (orbit f s t).isLt)
  exact ⟨i, j, hij, hjn, Fin.ext he⟩

/-- Once one moment returns, the whole stretch of history after it
    repeats with period `p`. -/
theorem repeats_after {α : Type} (f : α → α) (s : α) (i p : Nat)
    (hret : orbit f s i = orbit f s (i + p)) :
    ∀ m, i ≤ m → orbit f s (m + p) = orbit f s m := by
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t, m = i + t := ⟨m - i, by omega⟩
  calc orbit f s (i + t + p)
      = orbit f s ((i + p) + t) := by rw [Nat.add_right_comm]
    _ = orbit f (orbit f s (i + p)) t := orbit_add f s (i + p) t
    _ = orbit f (orbit f s i) t := by rw [← hret]
    _ = orbit f s (i + t) := (orbit_add f s i t).symm

/-- And it repeats forever: every later moment comes back
    after 1, 2, 3, … periods. -/
theorem repeats_forever {α : Type} (f : α → α) (s : α) (i p : Nat)
    (hret : orbit f s i = orbit f s (i + p)) :
    ∀ m, i ≤ m → ∀ r, orbit f s (m + r * p) = orbit f s m := by
  intro m hm r
  induction r with
  | zero => simp
  | succ r ih =>
    have step := repeats_after f s i p hret (m + r * p) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]

/-- **Eternal recurrence.** In any finite, deterministic world, there is
    a time `N` and a period `p > 0` such that every moment from `N` on
    recurs infinitely often, exactly. -/
theorem eternal_recurrence (n : Nat) (f : Fin n → Fin n) (s : Fin n) :
    ∃ N p, 0 < p ∧ ∀ m, N ≤ m → ∀ r, orbit f s (m + r * p) = orbit f s m := by
  obtain ⟨i, j, hij, _, he⟩ := some_moment_returns n f s
  refine ⟨i, j - i, by omega, ?_⟩
  have hret : orbit f s i = orbit f s (i + (j - i)) := by
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]; exact he
  exact repeats_forever f s i (j - i) hret

/-! ## Part 3. The hypothesis that carries the weight: finiteness

Drop "finitely many states" and the conclusion fails. The simplest
infinite world, counting up forever, never repeats a moment. -/

theorem orbit_succ (t : Nat) : orbit Nat.succ 0 t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [orbit, ih]

theorem counting_never_returns :
    ∀ i j, i < j → orbit Nat.succ 0 i ≠ orbit Nat.succ 0 j := by
  intro i j hij
  rw [orbit_succ, orbit_succ]
  omega

/-! ## Part 4. Simmel's wheels (1907)

Wheel A turns once per second. Wheel B turns √2 times per second.
Both are back at their starting mark at time `t > 0` exactly when
`t` is a whole number and `t·√2` is a whole number `k`, which means
`k² = 2·t²`. So "the wheels never realign" is the statement that
`k² = 2t²` has no solution with `t > 0`: the irrationality of √2,
proved here by infinite descent. -/

theorem sq_even_imp_even (k : Nat) (h : (k * k) % 2 = 0) : k % 2 = 0 := by
  have hp : ∃ a, k = 2 * a ∨ k = 2 * a + 1 :=
    ⟨k / 2, by omega⟩
  rcases hp with ⟨a, rfl | rfl⟩
  · omega
  · exfalso
    have : (2 * a + 1) * (2 * a + 1) = 2 * (2 * a * a + 2 * a) + 1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
        Nat.mul_assoc, Nat.mul_left_comm a 2]
      omega
    omega

theorem no_double_square :
    ∀ t k, 0 < t → k * k ≠ 2 * (t * t) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro k ht hk
    -- k² is even, so k is even: k = 2a
    have hk2 : k % 2 = 0 := sq_even_imp_even k (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, k = 2 * a := ⟨k / 2, by omega⟩
    -- 4a² = 2t² ⇒ t² = 2a²
    have h1 : t * t = 2 * (a * a) := by
      have : 2 * a * (2 * a) = 2 * (2 * (a * a)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm a 2]
      omega
    -- so t is even too: t = 2b, with b < t; descend
    have ht2 : t % 2 = 0 := sq_even_imp_even t (by omega)
    obtain ⟨b, rfl⟩ : ∃ b, t = 2 * b := ⟨t / 2, by omega⟩
    have hb : 0 < b := by omega
    have h2 : a * a = 2 * (b * b) := by
      have : 2 * b * (2 * b) = 2 * (2 * (b * b)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm b 2]
      omega
    exact ih b (by omega) a hb h2

/-- **Simmel's wheels never realign.** No positive time `t` puts both
    wheels back on their marks. -/
theorem simmel_wheels_never_realign :
    ¬ ∃ t k, 0 < t ∧ k * k = 2 * (t * t) :=
  fun ⟨t, k, ht, h⟩ => no_double_square t k ht h

/-! ## Summary
* `eternal_recurrence`            — finite + deterministic ⟹ eternal return. ✓
* `counting_never_returns`        — infinite states can avoid repeating. ✓
* `simmel_wheels_never_realign`   — a concrete two-wheel world that never repeats. ✓
-/

#print axioms eternal_recurrence
#print axioms simmel_wheels_never_realign
