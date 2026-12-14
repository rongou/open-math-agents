import OMAStatements.S_oeis_a205573

namespace A205573Aux
open OMA.S_oeis_a205573

/-- Walks on the half line with a loop at 0. -/
def W : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => (if i = 0 then W k 0 j else W k (i - 1) j) + W k (i + 1) j

lemma W_zero (k i j : ℕ) (h : k + j < i) : W k i j = 0 := by
  induction k generalizing i with
  | zero => simp [W]; omega
  | succ k ih =>
    rw [W]
    rw [if_neg (by omega), ih (i - 1) (by omega), ih (i + 1) (by omega)]

def f (k i : ℕ) : ℕ := if i ≤ k then Nat.choose k ((k - i) / 2) else 0

lemma f_succ (k i : ℕ) : f (k + 1) i = (if i = 0 then f k 0 else f k (i - 1)) + f k (i + 1) := by
  unfold f
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      rw [if_pos (by omega)]
      rw [show (2 * t + 1) / 2 = t by omega, show (2 * t - 1) / 2 = t - 1 by omega,
        show 2 * t / 2 = t by omega]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ', add_comm]
    · rw [if_pos (by omega)]
      rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 - 1) / 2 = t by omega,
        show (2 * t + 1) / 2 = t by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
  · simp only [if_neg (show i ≠ 0 by omega)]
    by_cases hk : i ≤ k + 1
    · rw [if_pos hk, if_pos (show i - 1 ≤ k by omega)]
      by_cases hk2 : i + 1 ≤ k
      · rw [if_pos hk2]
        have e2 : (k - (i - 1)) / 2 = (k + 1 - i) / 2 := by omega
        have e3 : (k - (i + 1)) / 2 = (k + 1 - i) / 2 - 1 := by omega
        obtain ⟨s, hs⟩ : ∃ s, (k + 1 - i) / 2 = s + 1 := ⟨(k + 1 - i) / 2 - 1, by omega⟩
        rw [e2, e3, hs, Nat.add_sub_cancel, Nat.choose_succ_succ', add_comm]
      · rw [if_neg hk2, (show (k + 1 - i) / 2 = 0 by omega), (show (k - (i - 1)) / 2 = 0 by omega)]
        simp
    · rw [if_neg hk, if_neg (show ¬ (i - 1 ≤ k) by omega), if_neg (show ¬ (i + 1 ≤ k) by omega)]

lemma W_f (k : ℕ) : ∀ i, W k i 0 = f k i := by
  induction k with
  | zero =>
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | h <;> simp [W, f]
  | succ k ih =>
    intro i
    rw [f_succ, W]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [ih]
    · rw [if_neg (by omega), if_neg (by omega), ih, ih]

lemma B_mul (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (p q : Fin (n + 1)) :
    (B n * X) p q = (if h : 0 < p.val then X ⟨p.val - 1, by omega⟩ q else 0) +
      (if h : p.val + 1 < n + 1 then X ⟨p.val + 1, h⟩ q else 0) +
      (if p.val = n then X p q else 0) := by
  rw [Matrix.mul_apply]
  have hr : ∀ r : Fin (n + 1), B n p r * X r q =
      (if r.val + 1 = p.val then X r q else 0) + (if p.val + 1 = r.val then X r q else 0) +
      (if r = p ∧ p.val = n then X r q else 0) := by
    intro r
    have := r.isLt
    unfold B
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  simp_rw [hr, Finset.sum_add_distrib]
  congr 1
  congr 1
  all_goals split_ifs with h
  · rw [Fintype.sum_eq_single ⟨p.val - 1, by omega⟩ fun b hb => if_neg fun e => hb (Fin.ext (by simp; omega)), if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  · rw [Fintype.sum_eq_single ⟨p.val + 1, h⟩ fun b hb => if_neg fun e => hb (Fin.ext (by simp; omega)), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by have := b.isLt; omega)
  · rw [Fintype.sum_eq_single p fun b hb => if_neg fun e => hb e.1, if_pos ⟨rfl, h⟩]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h e.2

lemma pow_entry (n : ℕ) (k : ℕ) : ∀ p q : Fin (n + 1), k < p.val + q.val + 2 →
    (B n ^ k) p q = W k (n - p.val) (n - q.val) := by
  induction k with
  | zero =>
    intro p q _
    rw [pow_zero, Matrix.one_apply, W]
    have := p.isLt; have := q.isLt
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.ext (by omega))
  | succ k ih =>
    intro p q hk
    have hp := p.isLt; have hq := q.isLt
    rw [pow_succ', B_mul, W]
    by_cases h0 : 0 < p.val <;> by_cases hpn : p.val = n
    · have z : n - p.val = 0 := by omega
      simp only [dif_pos h0, dif_neg (by omega : ¬ p.val + 1 < n + 1), if_pos hpn, z, if_true,
        add_zero]
      rw [ih _ q (by simp; omega), ih p q (by omega), z, add_comm]
      congr 2
      simp; omega
    · simp only [dif_pos h0, dif_pos (by omega : p.val + 1 < n + 1), if_neg hpn,
        if_neg (by omega : n - p.val ≠ 0), add_zero]
      rw [ih _ q (by simp; omega), ih _ q (by simp; omega)]
      rw [show n - (p.val - 1) = n - p.val + 1 by omega,
        show n - (p.val + 1) = n - p.val - 1 by omega, add_comm]
    · have z : n - p.val = 0 := by omega
      simp only [dif_neg h0, dif_neg (by omega : ¬ p.val + 1 < n + 1), if_pos hpn, z, if_true,
        zero_add]
      rw [ih p q (by omega), z, W_zero k (0 + 1) (n - q.val) (by omega), add_zero]
    · simp only [dif_neg h0, dif_pos (by omega : p.val + 1 < n + 1), if_neg hpn,
        if_neg (by omega : n - p.val ≠ 0), add_zero, zero_add]
      rw [ih _ q (by simp; omega), W_zero k (n - p.val + 1) (n - q.val) (by omega), add_zero]
      congr 1

theorem part1 (n j : ℕ) (h : j ≤ 2 * n + 1) : M n j = Nat.choose j (j / 2) := by
  unfold M
  rw [pow_entry n j _ _ (by simp; omega)]
  simp only [Fin.val_last, Nat.sub_self]
  rw [W_f, f, if_pos (Nat.zero_le _), Nat.sub_zero]

end A205573Aux

open OMA.S_oeis_a205573 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205573.main := by
  refine ⟨A205573Aux.part1, fun j => ⟨j, fun n _ => A205573Aux.part1 n j (by omega)⟩⟩

-- The statement statements/oeis-a205573.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
