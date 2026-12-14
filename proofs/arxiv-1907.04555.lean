import OMAStatements.S_arxiv_1907_04555

open OMA.S_arxiv_1907_04555
open MeasureTheory Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555.main := by
  intro Ω ε u g lam C hlam hC hε hu hg he hp
  have hpoint (x : EuclideanSpace ℝ (Fin 3)) :
      lam * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ (ε *ᵥ g x) := by
    have h := hε.dotProduct_mulVec_nonneg (g x)
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    exact sub_nonneg.mp h
  have hi := integral_mono (hg.const_mul lam) he hpoint
  rw [integral_const_mul] at hi
  have hpos : 0 < 1 + C := by linarith
  calc
    _ ≤ (lam / (1 + C)) * (C * (∫ x in Ω, g x ⬝ᵥ g x) +
        (∫ x in Ω, g x ⬝ᵥ g x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hp _) (div_nonneg hlam.le hpos.le)
    _ = lam * (∫ x in Ω, g x ⬝ᵥ g x) := by
      field_simp
      <;> ring
    _ ≤ _ := hi
