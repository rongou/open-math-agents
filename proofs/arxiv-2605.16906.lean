import OMAStatements.S_arxiv_2605_16906

open MeasureTheory
open scoped BigOperators ENNReal
open OMA.S_arxiv_2605_16906

namespace OMA.S_arxiv_2605_16906

lemma l1Dist_triangle_for_laplace {d : ℕ} (z m n : Fin d → ℝ) :
    l1Dist z n ≤ l1Dist z m + l1Dist m n := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show z i - n i = (z i - m i) + (m i - n i) by ring]
  exact abs_add_le _ _

lemma laplaceDensity_le_of_l1Dist_le {d : ℕ} {b ε : ℝ}
    (hb : 0 < b) (z m n : Fin d → ℝ) (h : l1Dist m n ≤ ε * b) :
    laplaceDensity b m z ≤ ENNReal.ofReal (Real.exp ε) * laplaceDensity b n z := by
  have hexponent : -l1Dist z m / b ≤ ε + -l1Dist z n / b := by
    apply (div_le_iff₀ hb).2
    rw [add_mul, div_mul_cancel₀ _ hb.ne']
    linarith only [l1Dist_triangle_for_laplace z m n, h]
  unfold laplaceDensity
  rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc, mul_comm (Real.exp ε) _, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)

end OMA.S_arxiv_2605_16906

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbounded x y hxy s hs
  let Δ := sSup (neighborDistances adj f)
  have hΔ : 0 ≤ Δ := le_csSup hbounded (Set.mem_insert _ _)
  have hdist : l1Dist (f x) (f y) ≤ Δ :=
    le_csSup hbounded (Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩)
  by_cases hzero : Δ = 0
  · have hcenters : f x = f y := by
      funext i
      have hcoordinate : |f x i - f y i| ≤ l1Dist (f x) (f y) :=
        Finset.single_le_sum (fun j _ => abs_nonneg (f x j - f y j)) (Finset.mem_univ i)
      have habs : |f x i - f y i| = 0 :=
        le_antisymm (hcoordinate.trans (hdist.trans_eq hzero)) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    rw [hcenters]
    have hfactor : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hε.le)
    exact le_mul_of_one_le_left' hfactor
  · let b := Δ / ε
    have hb : 0 < b := div_pos (lt_of_le_of_ne hΔ (Ne.symm hzero)) hε
    have hscale : ε * b = Δ := by
      dsimp [b]
      rw [mul_comm, div_mul_cancel₀ _ hε.ne']
    change laplaceRelease b (f x) s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease b (f y) s
    simp only [laplaceRelease, if_neg hb.ne', withDensity_apply _ hs]
    rw [← lintegral_const_mul' _ (laplaceDensity b (f y)) ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z =>
      laplaceDensity_le_of_l1Dist_le hb z (f x) (f y) (hdist.trans_eq hscale.symm)
