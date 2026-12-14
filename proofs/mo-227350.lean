import OMAStatements.S_mo_227350
open Finset
open OMA.S_mo_227350
open scoped BigOperators
private lemma pairbound {n : ℕ} (x : Fin n → ℂ) (hz : ∑ i, x i = 0) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), ((x p.1 * star (x p.2)).re) ≤ 0 := by
  let s := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let f := fun p : Fin n × Fin n => (x p.1 * star (x p.2)).re
  have sym (i j : Fin n) : f (i,j) = f (j,i) := by simp [f, Complex.mul_re]; ring
  have tot : ∑ p : Fin n × Fin n, f p = 0 := by
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im] at hr hi
    rw [Fintype.sum_prod_type]; simp [f, Complex.mul_re, sum_add_distrib, ← mul_sum, hr, hi]
  have swap : (∑ p ∈ s, f p) = ∑ p ∈ s, f p.swap := by apply sum_congr rfl; intro p _; exact sym _ _
  have split : ∑ p : Fin n × Fin n, f p = (∑ p ∈ s, f p) + (∑ p ∈ s, f p.swap) + ∑ i, f (i,i) := by
    simp only [s, sum_filter, Fintype.sum_prod_type, Prod.swap_prod_mk]; rw [sum_comm (f := fun i j => if i < j then f (j,i) else 0)]
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    have hd : (∑ j, if i = j then f (i,j) else 0) = f (i,i) := by simp
    rw [← hd, ← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro j _; rcases lt_trichotomy i j with hh|rfl|hh
    · simp [hh, hh.ne, hh.asymm]
    · simp
    · simp [hh, hh.ne', hh.asymm]
  have pos : 0 ≤ ∑ i, f (i,i) := by
    apply sum_nonneg; intro i _
    have hi : f (i,i) = ‖x i‖ ^ 2 := by simp [f, Complex.mul_re, Complex.normSq_apply, Complex.sq_norm]
    rw [hi]; positivity
  change (∑ p ∈ s, f p) ≤ 0; linarith

theorem OMA.solution : type_of% @OMA.S_mo_227350.main := by
  intro n hn x hx hz
  let s := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have hb := pairbound x hz
  change ∑ p ∈ s, (x p.1 * star (x p.2)).re ≤ 0 at hb
  have fac (i j : Fin n) : ‖x i + x j‖ ^ 2 ≤ 2 * Real.exp ((x i * star (x j)).re) := by
    have he := Real.add_one_le_exp ((x i * star (x j)).re)
    rw [Complex.sq_norm, Complex.normSq_add]; simp only [Complex.normSq_eq_norm_sq, hx, one_pow]; change 1 + 1 + 2 * (x i * star (x j)).re ≤ _; linarith
  simp only [staircase, norm_mul, norm_prod, hx, prod_const_one, one_mul]
  change (∏ p ∈ s, ‖x p.1 + x p.2‖) ^ 2 ≤ ∏ _p ∈ s, ‖(1:ℂ) + 1‖
  calc
    (∏ p ∈ s, ‖x p.1 + x p.2‖) ^ 2 = ∏ p ∈ s, ‖x p.1 + x p.2‖ ^ 2 := (prod_pow s 2 (fun p => ‖x p.1 + x p.2‖)).symm
    _ ≤ ∏ p ∈ s, (2 * Real.exp ((x p.1 * star (x p.2)).re)) := prod_le_prod (fun p _ => sq_nonneg ‖x p.1 + x p.2‖) (fun p _ => fac _ _)
    _ = 2 ^ s.card * Real.exp (∑ p ∈ s, (x p.1 * star (x p.2)).re) := by rw [prod_mul_distrib, prod_const, Real.exp_sum]
    _ ≤ 2 ^ s.card := mul_le_of_le_one_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (Real.exp_le_one_iff.mpr hb)
    _ = ∏ _p ∈ s, ‖(1:ℂ) + 1‖ := by norm_num
