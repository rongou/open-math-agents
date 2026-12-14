import OMAStatements.S_arxiv_2002_04804

open OMA.S_arxiv_2002_04804

namespace OMA.P_arxiv_2002_04804

lemma const_of_deriv_zero {a b : ℝ} {g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt g 0 x) :
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, g s = g t := by
  have hc : ContinuousOn g (Set.Icc a b) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have key := constant_of_has_deriv_right_zero hc
    (fun x hx => (h x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
  intro s hs t ht
  rw [key s hs, key t ht]

end OMA.P_arxiv_2002_04804

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04804.main := by
  intro a b N X V₁ V₂ Ψ hΨ hX hV₁ hV₂ s hs t ht
  constructor
  · have h1 : V₁ s ^ 2 + V₂ s ^ 2 = V₁ t ^ 2 + V₂ t ^ 2 :=
      OMA.P_arxiv_2002_04804.const_of_deriv_zero (g := fun r => V₁ r ^ 2 + V₂ r ^ 2)
      (a := a) (b := b) (by
        intro x hx
        refine (((hV₁ x hx).pow 2).add ((hV₂ x hx).pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]
        ring) s hs t ht
    exact h1
  · have h2 : Ψ (N * X s) + V₂ s = Ψ (N * X t) + V₂ t :=
      OMA.P_arxiv_2002_04804.const_of_deriv_zero (g := fun r => Ψ (N * X r) + V₂ r)
      (a := a) (b := b) (by
        intro x hx
        have hNX : HasDerivAt (fun r => N * X r) (N * (V₁ x / gamma (V₁ x) (V₂ x))) x :=
          (hX x hx).const_mul N
        have hcomp := (hΨ x hx).hasDerivAt.comp x hNX
        refine (hcomp.add (hV₂ x hx)).congr_deriv ?_
        ring) s hs t ht
    linarith
