import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1

open Finset

theorem oU (p a : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ range (a + 1), p ^ i) * (p - 1) ≤ p * (p ^ a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := geom_sum_mul_add m (a + 1)
  rw [pow_succ] at h
  rw [Nat.add_sub_cancel]
  nlinarith [h]

theorem oM (p A : ℕ) (hp : 1 ≤ p) : ∀ a, A ≤ a →
    (∑ i ∈ range (A + 1), p ^ i) * (p ^ a + 1) ≤ (∑ i ∈ range (a + 1), p ^ i) * (p ^ A + 1) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih =>
    have hs : ∑ i ∈ range (a + 1 + 1), p ^ i = p * (∑ i ∈ range (a + 1), p ^ i) + 1 := by
      rw [sum_range_succ', mul_sum]
      simp [pow_succ, mul_comm]
    rw [hs, pow_succ]
    nlinarith [ih, Nat.zero_le (∑ i ∈ range (A + 1), p ^ i), Nat.zero_le (p ^ a),
      Nat.zero_le (p ^ A)]

theorem oL {S P T Q α1 α2 β1 β2 : ℕ}
    (heq : 91 * (S * T) = 100 * ((P + 1) * (Q + 1))) (hS : α1 * (P + 1) ≤ S * α2)
    (hT : β1 * (Q + 1) ≤ T * β2) (h : 100 * α2 * β2 < 91 * α1 * β1) : False := by
  have h2 := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < (P + 1) * (Q + 1))
  have h3 : 91 * (S * T) * (α2 * β2) = 100 * ((P + 1) * (Q + 1)) * (α2 * β2) := by rw [heq]
  nlinarith [Nat.mul_le_mul hS hT]

theorem oH {S P T Q α1 α2 β1 β2 : ℕ}
    (heq : 91 * (S * T) = 100 * ((P + 1) * (Q + 1))) (hS : S * α2 ≤ α1 * (P + 1))
    (hT : T * β2 ≤ β1 * (Q + 1)) (h : 91 * α1 * β1 < 100 * α2 * β2) : False := by
  have h2 := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < (P + 1) * (Q + 1))
  have h3 : 91 * (S * T) * (α2 * β2) = 100 * ((P + 1) * (Q + 1)) * (α2 * β2) := by rw [heq]
  nlinarith [Nat.mul_le_mul hS hT]

open ArithmeticFunction in
theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro p q a b hp hq h11 hpq ha hb heq
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq] at heq
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have upp := oU p a hp1
  have upq := oU q b hq1
  have lop := oM p 2 hp1 a ha
  have loq := oM q 2 hq1 b hb
  have : p ≤ 22 := by
    by_contra hcon
    refine oH heq upp upq ?_
    have hp23 : (23 : ℤ) ≤ p := by exact_mod_cast (show 23 ≤ p by omega)
    have hq24 : (24 : ℤ) ≤ q := by exact_mod_cast (show 24 ≤ q by omega)
    zify [hp1, hq1]
    nlinarith [mul_nonneg (sub_nonneg.2 hp23) (sub_nonneg.2 hq24)]
  interval_cases p <;> try norm_num at hp
  · obtain rfl | ha3 : a = 2 ∨ 3 ≤ a := by omega
    · rcases lt_trichotomy q 125 with hq' | rfl | hq'
      · refine oL heq le_rfl loq ?_
        simp only [sum_range_succ, sum_range_zero]
        nlinarith
      · norm_num at hq
      · refine oH heq le_rfl upq ?_
        norm_num [sum_range_succ]
        omega
    · refine oL heq (oM 11 3 (by norm_num) a ha3) loq ?_
      simp only [sum_range_succ, sum_range_zero]
      nlinarith
  all_goals
    obtain hq' | hq' | ⟨hql, hqu⟩ : q ≤ 22 ∨ 71 ≤ q ∨ (23 ≤ q ∧ q ≤ 70) := by omega
    · refine oL heq lop loq ?_
      simp only [sum_range_succ, sum_range_zero]
      nlinarith
    · refine oH heq upp upq ?_
      omega
    interval_cases q <;> try norm_num at hq
    all_goals first
      | (refine oL heq lop loq ?_; norm_num [sum_range_succ]; done)
      | (refine oH heq upp upq ?_; norm_num; done)
      | obtain rfl | rfl | ha4 : a = 2 ∨ a = 3 ∨ 4 ≤ a := (by omega) <;>
        obtain rfl | rfl | hb4 : b = 2 ∨ b = 3 ∨ 4 ≤ b := (by omega) <;>
        first
          | (refine oL heq le_rfl le_rfl ?_; norm_num [sum_range_succ]; done)
          | (refine oH heq le_rfl le_rfl ?_; norm_num [sum_range_succ]; done)
          | (refine oL heq le_rfl (oM _ 4 (by norm_num) _ hb4) ?_; norm_num [sum_range_succ]; done)
          | (refine oL heq (oM _ 4 (by norm_num) _ ha4) le_rfl ?_; norm_num [sum_range_succ]; done)
          | (refine oL heq (oM _ 4 (by norm_num) _ ha4) (oM _ 4 (by norm_num) _ hb4) ?_
             norm_num [sum_range_succ])
          | (refine oH heq le_rfl upq ?_; norm_num [sum_range_succ])
