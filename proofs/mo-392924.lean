import OMAStatements.S_mo_392924
import Mathlib

/-!
The splitting field `L` is Galois over `K` (normal, and separable in characteristic zero), so the
adjoined field `K(θ)`, `θ = t(roots)`, is the fixed field of its fixing subgroup. An automorphism `g`
fixing `θ` permutes the roots, by a permutation `σ`, and `g (p(roots)) = (rename σ p)(roots)`.
So `(rename σ t)(roots) = t(roots)`, hence `rename σ t = t`, hence `rename σ y = y`, and `g` fixes
`y(roots)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392924.main := by
  intro K _ _ f t y h1 h2
  have hG : IsGalois K f.SplittingField := ⟨⟩
  rw [← IsGalois.fixedField_fixingSubgroup (K := IntermediateField.adjoin K
    {MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t}),
    IntermediateField.mem_fixedField_iff]
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  have hθ := hg _ (IntermediateField.mem_adjoin_simple_self K _)
  let σ : Equiv.Perm (f.rootSet f.SplittingField) :=
    { toFun := fun r => ⟨g r.val,
        Polynomial.rootSet_mapsTo (g : f.SplittingField →ₐ[K] f.SplittingField) r.2⟩
      invFun := fun r => ⟨g.symm r.val,
        Polynomial.rootSet_mapsTo (g.symm : f.SplittingField →ₐ[K] f.SplittingField) r.2⟩
      left_inv := fun r => Subtype.ext (g.symm_apply_apply r.val)
      right_inv := fun r => Subtype.ext (g.apply_symm_apply r.val) }
  have key : ∀ p : MvPolynomial (f.rootSet f.SplittingField) K,
      g (MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) p) =
        MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val)
          (MvPolynomial.rename σ p) := by
    intro p
    have e := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := K)
      (fun r : f.rootSet f.SplittingField => r.val)
      (g : f.SplittingField →ₐ[K] f.SplittingField))
    rw [MvPolynomial.aeval_rename]
    exact e
  have ht : MvPolynomial.rename σ t = t := h2 σ (by rw [← key]; exact hθ)
  rw [key, h1 σ ht]
