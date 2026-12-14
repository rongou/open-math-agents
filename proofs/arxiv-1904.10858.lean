import OMAStatements.S_arxiv_1904_10858

open MeasureTheory OMA.S_arxiv_1904_10858
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hmax ha hb r₁ r₂ c₁ c₂ haNorm hbNorm x
  have bound (g k : E → ℝ≥0∞) (hg : Measurable g) (hk : Measurable k)
      (r : Set.Ioi (0 : ℝ)) (c : ℝ≥0∞)
      (hc : (∫⁻ s, k s ^ q ∂ballAverage μ r) ^ (1 / q) ≤ c) (y : E) :
      (∫⁻ s, g (y - s) * k s ∂ballAverage μ r) ≤ c * maximal μ p g y := by
    have hr : (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p) ≤ maximal μ p g y :=
      le_iSup (fun ρ : Set.Ioi (0 : ℝ) =>
        (∫⁻ s, g (y - s) ^ p ∂ballAverage μ ρ) ^ (1 / p)) r
    rw [mul_comm c]
    calc
      (∫⁻ s, g (y - s) * k s ∂ballAverage μ r) ≤
          (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p) *
            (∫⁻ s, k s ^ q ∂ballAverage μ r) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
          (hg.comp (measurable_const_sub y)).aemeasurable hk.aemeasurable
      _ ≤ maximal μ p g y * c := mul_le_mul' hr hc
  calc
    (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂) ≤
        ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
      apply lintegral_mono
      intro t
      exact (mul_le_mul' (bound f a hf ha r₁ c₁ haNorm (x - t)) (le_refl (b t))).trans_eq
        (mul_assoc c₁ (maximal μ p f (x - t)) (b t))
    _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ :=
      lintegral_const_mul c₁ ((hmax.comp (measurable_const_sub x)).mul hb)
    _ ≤ c₁ * c₂ * maximal μ p (maximal μ p f) x := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (bound (maximal μ p f) b hmax hb r₂ c₂ hbNorm x)
