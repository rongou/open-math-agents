import OMAReductions.R_arxiv_1912_07129_R1

open Set OMA.S_arxiv_1912_07129
open scoped Manifold ContDiff

-- Credit: @bigdegenenergy
-- Take the odd part of the approximant, then interpolate along a straight segment.
theorem OMA.solution : OMA.R_arxiv_1912_07129_R1.H1 := by
  intro n m B F ε hsym hodd hF hnear hε hq
  obtain ⟨q, hqdiff, hqerr⟩ := hq
  let p : V n → V m := fun x => (1 / 2 : ℝ) • (q x - q (-x))
  have hp : Differentiable ℂ p :=
    (hqdiff.sub (hqdiff.comp differentiable_id.neg)).const_smul (1 / 2 : ℝ)
  have hpodd (x : V n) : p (-x) = -p x := by
    simp [p, ← smul_neg, neg_sub]
  have hperr (x : V n) (hx : x ∈ B) : ‖p x - F x‖ < ε := by
    have h₁ := hqerr x hx
    have h₂ := hqerr (-x) (hsym hx)
    rw [dist_eq_norm] at h₁ h₂
    have he : p x - F x = (1 / 2 : ℝ) • ((q x - F x) - (q (-x) - F (-x))) := by
      rw [hodd]
      dsimp [p]
      module
    rw [he, norm_smul_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have ht := norm_sub_le (q x - F x) (q (-x) - F (-x))
    linarith
  let P : C(unitInterval × V n, V m) :=
    ⟨fun a => F a.2 + (a.1 : ℝ) • (p a.2 - F a.2),
      (hF.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
        ((hp.continuous.comp continuous_snd).sub (hF.comp continuous_snd)))⟩
  have hP₁ (x : V n) : P (1, x) = p x := by
    change F x + ((1 : unitInterval) : ℝ) • (p x - F x) = p x
    simp
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x
    change F x + ((0 : unitInterval) : ℝ) • (p x - F x) = F x
    simp
  · intro s x
    change F (-x) + (s : ℝ) • (p (-x) - F (-x)) = -(F x + (s : ℝ) • (p x - F x))
    have hsub : -p x - -F x = -(p x - F x) := by abel
    rw [hodd, hpodd, hsub, smul_neg, neg_add]
  · simpa only [hP₁] using hp
  · intro s
    obtain ⟨U, hU, hBU, hFU⟩ := hnear
    refine ⟨⟨U, hU, hBU, ?_⟩, ?_⟩
    · have hd := mdifferentiableOn_iff_differentiableOn.mp hFU
      apply mdifferentiableOn_iff_differentiableOn.mpr
      exact hd.add ((hp.differentiableOn.sub hd).const_smul (s : ℝ))
    · intro x hx
      rw [dist_eq_norm]
      change ‖F x + (s : ℝ) • (p x - F x) - F x‖ < ε
      rw [add_comm (F x), add_sub_cancel_right, norm_smul_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt (hperr x hx)
