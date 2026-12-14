import OMAStatements.S_arxiv_2504_20515
import Mathlib
open Matrix OMA.S_arxiv_2504_20515 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m _hm A hA q p I _hI _hq hp qdot pdot t u ht hu
  have hskew : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) = 0 := by
    intro v
    have h1 : v ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : (Aᵀ *ᵥ v) ⬝ᵥ v = -(v ⬝ᵥ (A *ᵥ v)) := by
      rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have hdot : ∀ (f g : ℝ → Fin n → ℝ) (f' g' : Fin n → ℝ) (s : ℝ),
      (∀ i, HasDerivWithinAt (fun r => f r i) (f' i) I s) →
      (∀ i, HasDerivWithinAt (fun r => g r i) (g' i) I s) →
      HasDerivWithinAt (fun r => f r ⬝ᵥ g r) (f' ⬝ᵥ g s + f s ⬝ᵥ g') I s := by
    intro f g f' g' s hf hg
    have h : HasDerivWithinAt (fun r => ∑ i, f r i * g r i)
        (∑ i, (f' i * g s i + f s i * g' i)) I s :=
      HasDerivWithinAt.fun_sum (fun i _ => (hf i).mul (hg i))
    have e : f' ⬝ᵥ g s + f s ⬝ᵥ g' = ∑ i, (f' i * g s i + f s i * g' i) := by
      simp only [dotProduct, Finset.sum_add_distrib]
    rw [e]; exact h
  have hmv : ∀ (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) (s : ℝ),
      (∀ i, HasDerivWithinAt (fun r => f r i) (f' i) I s) →
      ∀ i, HasDerivWithinAt (fun r => (A *ᵥ f r) i) ((A *ᵥ f') i) I s := by
    intro f f' s hf i
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => (hf j).const_mul (A i j))
    simpa [Matrix.mulVec, dotProduct] using h
  have hderiv : ∀ s ∈ I, HasDerivWithinAt (fun r => firstIntegral m A (q r) (p r)) 0 I s := by
    intro s hs
    set μ := multiplier m A (q s) (p s) with hμ
    set p' : Fin n → ℝ := A *ᵥ p s + μ • q s with hp'
    set q' : Fin n → ℝ := m⁻¹ • p s with hq'
    have hP : ∀ i, HasDerivWithinAt (fun r => p r i) (p' i) I s := by
      intro i; simpa [hp', hμ] using pdot s hs i
    have hQ : ∀ i, HasDerivWithinAt (fun r => q r i) (q' i) I s := by
      intro i; simpa [hq'] using qdot s hs i
    have hAP := hmv p p' s hP
    have hAQ := hmv q q' s hQ
    have hM : HasDerivWithinAt (fun r => multiplier m A (q r) (p r))
        ((p' ⬝ᵥ (A *ᵥ q s) + p s ⬝ᵥ (A *ᵥ q')) -
          m⁻¹ * (p' ⬝ᵥ p s + p s ⬝ᵥ p')) I s := by
      unfold multiplier
      exact (hdot p (fun r => A *ᵥ q r) p' (A *ᵥ q') s hP hAQ).sub
        ((hdot p p p' p' s hP hP).const_mul m⁻¹)
    have hF := (hdot (fun r => A *ᵥ p r) (fun r => A *ᵥ p r) (A *ᵥ p') (A *ᵥ p') s hAP hAP).sub
      (hM.pow 2)
    refine hF.congr_deriv ?_
    have e1 := hskew (p s)
    have e2 := hskew (q s)
    have e3 := hskew (A *ᵥ p s)
    have e4 : p s ⬝ᵥ q s = 0 := hp s hs
    simp only [hp', hq', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (q s) (p s), e4, dotProduct_comm (A *ᵥ q s) (A *ᵥ p s)] at *
    simp only [Nat.cast_ofNat]
    rw [dotProduct_comm (p s) (A *ᵥ p s)] at e1 ⊢
    rw [dotProduct_comm (A *ᵥ A *ᵥ p s) (A *ᵥ p s), e3, e1, e2, ← hμ]
    norm_num
    ring
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => firstIntegral m A (q r) (p r)) (C := 0) hderiv (fun _ _ => by simp) _hI ht hu
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact hconst.symm
