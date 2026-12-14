import OMAStatements.S_arxiv_1912_06327
import Mathlib
open OMA.S_arxiv_1912_06327
private lemma wave {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (b : ℝ) (hb : 0 < b) : ∃ F ∈ C1plus n, ∀ y, jet1 F x y = b + L (y-x) := by
  let A := b⁻¹ • L
  let g := fun y => A (y-x)
  let F := fun y => b + b * Real.sin (g y)
  have hg (y) : HasFDerivAt g A y := by
    simpa [g,Function.comp_def] using  A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  have hd (y) : HasFDerivAt F (b • (Real.cos (g y) • A)) y := by
    exact (((Real.hasDerivAt_sin _).comp_hasFDerivAt y (hg y)).const_smul b).const_add b
  refine ⟨F, ⟨?_, ⟨2*b, fun y => ?_⟩, ⟨|b| * ‖A‖, fun y => ?_⟩, fun y => ?_⟩, fun y => ?_⟩
  · dsimp [F,g]; fun_prop
  · dsimp [F]; apply abs_le.mpr; constructor <;> nlinarith [Real.neg_one_le_sin (g y), Real.sin_le_one (g y)]
  · rw [(hd y).fderiv, norm_smul, norm_smul]; simp only [Real.norm_eq_abs]; gcongr; simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (g y)) (norm_nonneg A)
  · dsimp [F]; nlinarith [Real.neg_one_le_sin (g y)]
  · unfold jet1; rw [(hd x).fderiv]; simp [F,g,A, smul_smul, hb.ne', ← mul_assoc] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro h; apply Set.Subset.antisymm (fun _ hp => hp.1); intro P hp
    obtain ⟨⟨a,L,hL⟩,hx⟩ := hp
    obtain ⟨F,hF,hj⟩ := wave x L _ h
    refine ⟨⟨⟨a,L,hL⟩,hx⟩,F,hF,funext fun y => ?_⟩
    rw [hj, ← hx,hL x,hL y,map_sub]; ring
  · intro h; ext P; constructor
    · rintro ⟨hp,F,hF,hj⟩
      have hz : F x = 0 := by simpa [← hj,jet1,h] using hp.2
      have hm : IsLocalMin F x := (show IsMinOn F Set.univ x from fun y _ => hz ▸ hF.2.2.2 y).isLocalMin (by simp)
      rw [← hj]; change jet1 F x = 0; funext y; simp [jet1,hz,hm.fderiv_eq_zero]
    · rintro (rfl : P = 0); refine ⟨⟨⟨0,0,by simp⟩,by simp [h]⟩,0,?_,?_⟩
      · refine ⟨contDiff_const,⟨0,by simp⟩,⟨0,by simp⟩,by simp⟩
      · funext y; simp [jet1]
