import OMAStatements.S_arxiv_2405_02758
import Mathlib

theorem OMA.aux_sum_2405 (d : ℕ) : (∑ i : Fin d, (Finset.Ioi i).card) * 2 = d * (d - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i) d,
    Finset.sum_range_reflect (fun i => i) d, Finset.sum_range_id_mul_two]

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  have hpow : ∀ i, e i α ^ n = ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ n *
      OMA.S_arxiv_2405_02758.angularPart ((n : ℝ) * θ i) := by
    intro i
    rw [hθ i, mul_pow]
    congr 1
    simp only [OMA.S_arxiv_2405_02758.angularPart, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.cos_add_sin_mul_I_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hsq : (((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ n) ^ 2 = (q : ℂ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q),
      Complex.ofReal_natCast]
  have h1 : algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) =
      ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (e i α ^ n - e j α ^ n) ^ 2 := by
    rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hgen, map_pow, map_pow]
    ring
  have hS : (∑ i : Fin pb.dim, (Finset.Ioi i).card) = g * (2 * g - 1) := by
    have h := OMA.aux_sum_2405 pb.dim
    have h' : pb.dim * (pb.dim - 1) = (g * (2 * g - 1)) * 2 := by
      rw [hdim]
      ring
    rw [h'] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h
  have h2 : ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (e i α ^ n - e j α ^ n) ^ 2 =
      (q : ℂ) ^ (n * g * (2 * g - 1)) *
      ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i,
        (OMA.S_arxiv_2405_02758.angularPart ((n : ℝ) * θ i) -
          OMA.S_arxiv_2405_02758.angularPart ((n : ℝ) * θ j)) ^ 2 := by
    have hterm : ∀ i j, (e i α ^ n - e j α ^ n) ^ 2 = (q : ℂ) ^ n *
        (OMA.S_arxiv_2405_02758.angularPart ((n : ℝ) * θ i) -
          OMA.S_arxiv_2405_02758.angularPart ((n : ℝ) * θ j)) ^ 2 := by
      intro i j
      rw [hpow, hpow, ← mul_sub, mul_pow, hsq]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [← pow_mul, hS, mul_assoc]
  exact ⟨h1, h2⟩
