import OMAReductions.R_Irrational_irrational_e_to_e_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Irrational.irrational_e_to_e.R1.H2.R1.H1`

Proves that whenever `w : Fin 2 → ℂ` is `ℚ`-algebraically independent with
`Set.range w ⊆ Set.range z ∪ Set.range (Complex.exp ∘ z)`, the lifted family `w' : Fin 2 → K` into
the Schanuel field `K = IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))`
remains `ℚ`-algebraically independent by `AlgHom.algebraicIndependent_iff`, whence
`AlgebraicIndependent.cardinalMk_le_trdeg` yields `((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K`.
-/

namespace OMA.IrrationalSchanuelTrdegLowerH1

private lemma two_le_trdeg_of_exists_algIndep :
    OMA.R_Irrational_irrational_e_to_e_R1_H2_R1.H1 := by
  rintro z ⟨w, hsub, hw⟩
  let S : Set ℂ := Set.range z ∪ Set.range (Complex.exp ∘ z)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  let w' : Fin 2 → K := fun i => ⟨w i, IntermediateField.subset_adjoin ℚ S (hsub ⟨i, rfl⟩)⟩
  have hcomp : K.val ∘ w' = w := rfl
  have hw' : AlgebraicIndependent ℚ w' :=
    (AlgHom.algebraicIndependent_iff K.val Subtype.val_injective).mp (hcomp ▸ hw)
  simpa only [Cardinal.mk_fin] using hw'.cardinalMk_le_trdeg

end OMA.IrrationalSchanuelTrdegLowerH1

theorem OMA.solution :
    OMA.R_Irrational_irrational_e_to_e_R1_H2_R1.H1 :=
  OMA.IrrationalSchanuelTrdegLowerH1.two_le_trdeg_of_exists_algIndep
