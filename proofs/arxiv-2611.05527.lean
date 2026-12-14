import OMAStatements.S_arxiv_2611_05527
import Mathlib

theorem conv_div_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ)
    (hG : Differentiable ℝ G) (hc : ConvexOn ℝ Set.univ G) (x y : E) :
    0 ≤ OMA.S_arxiv_2611_05527.divergence G y x := by
  unfold OMA.S_arxiv_2611_05527.divergence
  set φ : ℝ → ℝ := fun t => G (x + t • (y - x)) with hφ
  have hφc : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have : x + (a • s + b • t) • (y - x) = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
      obtain rfl : b = 1 - a := by linarith
      module
    simp only [hφ, this]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hd : HasDerivAt φ (fderiv ℝ G x (y - x)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have h2 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • (y - x)) := by
      simpa using (hG x).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hs := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at hs
  simp only [hφ, sub_zero, div_one, one_smul, zero_smul, add_zero, add_sub_cancel] at hs
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hc x y H
  have hfd : fderiv ℝ H x = fderiv ℝ F x + fderiv ℝ G x + L := by
    have h : HasFDerivAt H (fderiv ℝ F x + fderiv ℝ G x + L) x :=
      ((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)
    exact h.fderiv
  have h1 : OMA.S_arxiv_2611_05527.divergence H y x = OMA.S_arxiv_2611_05527.divergence F y x + OMA.S_arxiv_2611_05527.divergence G y x := by
    unfold OMA.S_arxiv_2611_05527.divergence
    rw [hfd]
    simp only [H, ContinuousLinearMap.add_apply, map_sub]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  linarith [conv_div_nonneg G hG hc x y]
