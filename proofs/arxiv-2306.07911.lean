import OMAStatements.S_arxiv_2306_07911

open Nat OMA.S_arxiv_2306_07911

private lemma fact_mul_catalan (n : ℕ) :
    (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
      Nat.succ_mul_centralBinom_succ n
    have hc1 : (n + 2) * catalan (n + 1) = (n + 1).centralBinom :=
      succ_mul_catalan_eq_centralBinom (n + 1)
    have hc0 : (n + 1) * catalan n = n.centralBinom :=
      succ_mul_catalan_eq_centralBinom n
    have h2 : (n + 2)! * catalan (n + 1) = 2 * (2 * n + 1) * ((n + 1)! * catalan n) := by
      calc (n + 2)! * catalan (n + 1)
          = n ! * ((n + 1) * ((n + 2) * catalan (n + 1))) := by
            rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
            ring
        _ = n ! * ((n + 1) * (n + 1).centralBinom) := by rw [hc1]
        _ = n ! * (2 * (2 * n + 1) * n.centralBinom) := by rw [h1]
        _ = n ! * (2 * (2 * n + 1) * ((n + 1) * catalan n)) := by rw [hc0]
        _ = 2 * (2 * n + 1) * ((n + 1)! * catalan n) := by
            rw [Nat.factorial_succ n]
            ring
    rw [h2, ih]
    have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      cases n with
      | zero => simp
      | succ m =>
        have ha : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        have hb : (2 * (m + 1) - 1) + 2 = 2 * (m + 1) + 1 := by omega
        rw [ha, Nat.doubleFactorial_add_two, hb]
    rw [hdf, pow_succ]
    ring

private lemma prod_mul_df (k m : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * ((4 * k - 3)‼ * 2 ^ (2 * k - 1)) =
      (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (2 * (4 * k - 1 + 2 * m)), ← mul_assoc, ih]
    have ha : 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 := by omega
    have hb : (4 * k + 2 * m - 3) + 2 = 4 * k - 1 + 2 * m := by omega
    have hc : 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 := by omega
    rw [ha, Nat.doubleFactorial_add_two, hb, hc, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : 1 ≤ m := by omega
    simp only [attachmentCount, ↓reduceIte, mul_zero, zero_add, Nat.zero_sub,
      Nat.factorial_zero, catalan_zero, mul_one, Nat.div_one]
    have h := fact_mul_catalan (m - 1)
    have h1 : m - 1 + 1 = m := by omega
    have h2 : 2 * (m - 1) - 1 = 2 * m - 3 := by omega
    rw [h1, h2] at h
    exact h
  · have hk_ne : k ≠ 0 := hk.ne'
    simp only [attachmentCount, hk_ne, ↓reduceIte]
    have hden : (2 * k)! * catalan (2 * k - 1) = (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
      have h := fact_mul_catalan (2 * k - 1)
      have h1 : 2 * k - 1 + 1 = 2 * k := by omega
      have h2 : 2 * (2 * k - 1) - 1 = 4 * k - 3 := by omega
      rw [h1, h2] at h
      exact h
    have hden_pos : 0 < (4 * k - 3)‼ * 2 ^ (2 * k - 1) :=
      mul_pos (Nat.doubleFactorial_pos _) (pow_pos (by norm_num) _)
    rw [hden, ← prod_mul_df k m hk, Nat.mul_div_cancel _ hden_pos]
