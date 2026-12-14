import OMAReductions.R_oeis_a281146_R1
import Mathlib

namespace OMA.A281146H1

open OMA.S_oeis_a281146

def G (n : ℕ) (x y : ℤ) : Bool := decide ((n : ℤ) < |x| + |y| ∨ ((|x| + |y|) % 2 = 0 ∧ |x| + |y| + 2 ≤ n))

theorem rule (c a b d e : Bool) : Nat.testBit 515 (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat))
   = ((!a && !b && !d && !e) || (c && a && b && d && e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

set_option maxHeartbeats 4000000 in
theorem s1 (x y : ℤ) : state 1 x y = decide (|x| + |y| ≠ 1) := by
  rw [state, rule]
  simp only [state]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> simp only [hx, hy] <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)

set_option maxHeartbeats 4000000 in
theorem s2 (x y : ℤ) : state 2 x y = G 2 x y := by
  rw [state, rule]
  simp only [s1, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

set_option maxHeartbeats 4000000 in
theorem step (n : ℕ) (ih : ∀ x y, state n x y = G n x y) (hn : 2 ≤ n) (x y : ℤ) :
    state (n+1) x y = G (n+1) x y := by
  rw [state, rule]
  simp only [ih, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

theorem state_eq (n : ℕ) (hn : 2 ≤ n) : ∀ x y, state n x y = G n x y := by
  induction n, hn using Nat.le_induction with
  | base => exact s2
  | succ k hk ih => exact step k ih hk

def f (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), (if j % 2 = 0 ∧ j + 2 ≤ n then (10:ℤ) ^ (n - j) else 0)

theorem f_rec (n : ℕ) (hn : n % 2 = 0) : f (n + 2) = 100 * f n + 100 := by
  unfold f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ¬ ((n + 1) % 2 = 0 ∧ n + 1 + 2 ≤ n + 2) := by omega
  have h2 : ¬ ((n + 2) % 2 = 0 ∧ n + 2 + 2 ≤ n + 2) := by omega
  have h3 : (n % 2 = 0 ∧ n + 2 ≤ n + 2) := by omega
  have h4 : ¬ (n % 2 = 0 ∧ n + 2 ≤ n) := by omega
  rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]
  have h5 : n + 2 - n = 2 := by omega
  rw [h5]
  have : ∑ j ∈ Finset.range n, (if j % 2 = 0 ∧ j + 2 ≤ n + 2 then (10:ℤ) ^ (n + 2 - j) else 0)
      = ∑ j ∈ Finset.range n, 100 * (if j % 2 = 0 ∧ j + 2 ≤ n then (10:ℤ) ^ (n - j) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj2 : j % 2 = 0
    · have e1 : j % 2 = 0 ∧ j + 2 ≤ n + 2 := by omega
      have e2 : j % 2 = 0 ∧ j + 2 ≤ n := by omega
      rw [if_pos e1, if_pos e2]
      have e3 : n + 2 - j = (n - j) + 2 := by omega
      rw [e3, pow_add]; ring
    · have e1 : ¬ (j % 2 = 0 ∧ j + 2 ≤ n + 2) := by omega
      have e2 : ¬ (j % 2 = 0 ∧ j + 2 ≤ n) := by omega
      rw [if_neg e1, if_neg e2]; ring
  rw [this, ← Finset.mul_sum]; norm_num

theorem f_closed (m : ℕ) : 99 * f (2 * m) = 100 * ((10:ℤ) ^ (2 * m) - 1) := by
  induction m with
  | zero => simp [f]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, f_rec (2 * k) (by omega), pow_add]
    linear_combination 100 * ih


theorem a_eq (n : ℕ) (hn : 2 ≤ n) : a n = f n := by
  unfold a f
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [state_eq n hn]
  have hG : G n (j : ℤ) 0 = decide (j % 2 = 0 ∧ j + 2 ≤ n) := by
    unfold G
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, abs_zero, add_zero, Nat.abs_cast]
    omega
  rw [hG]
  by_cases hc : j % 2 = 0 ∧ j + 2 ≤ n
  · rw [if_pos hc]; simp [hc]
  · rw [if_neg hc]; simp [hc]

end OMA.A281146H1

-- Step oeis-a281146.R1.H1

theorem OMA.solution : OMA.R_oeis_a281146_R1.H1 := by
  unfold OMA.R_oeis_a281146_R1.H1
  intro n hn h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hc := OMA.A281146H1.f_closed m
  rw [← OMA.A281146H1.a_eq (2 * m) (by omega)] at hc
  rw [eq_div_iff (by norm_num)]
  have hq : ((99 * OMA.S_oeis_a281146.a (2 * m) : ℤ) : ℚ) = ((100 * ((10:ℤ) ^ (2 * m) - 1) : ℤ) : ℚ) := by
    rw [hc]
  push_cast at hq
  linarith
