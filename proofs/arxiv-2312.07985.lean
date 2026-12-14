import OMAStatements.S_arxiv_2312_07985

open OMA.S_arxiv_2312_07985

namespace OMA.P_arxiv_2312_07985

lemma int_scale {n m : ℕ} (f : TensorField n m) (k : ℕ) (x ξ : Fin n → ℝ)
    (τ : ℝ) (hτ : τ ≠ 0) (i : Fin m → Fin n) :
    (∫ t : ℝ, t ^ k • f.coeff (x + t • (τ • ξ)) i) =
      ((τ ^ k)⁻¹ * |τ⁻¹|) • ∫ s : ℝ, s ^ k • f.coeff (x + s • ξ) i := by
  have h1 : ∀ t : ℝ, t ^ k • f.coeff (x + t • (τ • ξ)) i =
      (τ ^ k)⁻¹ • ((fun s : ℝ => s ^ k • f.coeff (x + s • ξ) i) (τ * t)) := by
    intro t
    have e : t • (τ • ξ) = (τ * t) • ξ := by rw [smul_smul, mul_comm]
    simp only
    rw [e, smul_smul]
    congr 1
    rw [mul_pow]
    field_simp
  simp_rw [h1]
  have h2 := MeasureTheory.Measure.integral_comp_mul_left
    (fun s : ℝ => s ^ k • f.coeff (x + s • ξ) i) τ
  rw [MeasureTheory.integral_smul, h2, smul_smul]

end OMA.P_arxiv_2312_07985

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985.main := by
  intro n m k f x ξ _ τ hτ
  unfold momentumRay
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [OMA.P_arxiv_2312_07985.int_scale f k x ξ τ hτ i]
  have hp : (∏ j : Fin m, (τ • ξ) (i j)) = τ ^ m * ∏ j : Fin m, ξ (i j) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hp, smul_smul, smul_smul]
  congr 1
  rw [zpow_sub₀ hτ, zpow_natCast, zpow_natCast, abs_inv]
  have : |τ| ≠ 0 := abs_ne_zero.mpr hτ
  field_simp
