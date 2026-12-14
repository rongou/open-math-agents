import Mathlib

namespace OMA.S_mo_440243

abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

/--
# Finite homology of a homogeneous space

William of Baskerville asked whether a cocompact lattice in SL(2, ℝ) can have
a homogeneous quotient with finite first integral homology.
https://mathoverflow.net/questions/440243

The opening sentence specifies a cocompact lattice Γ in SL(2, ℝ) and the space
X = SL(2, ℝ)/Γ. Here SL(2, ℝ) has the subspace topology from the real
2-by-2 matrices. A cocompact lattice is a subgroup discrete in the induced
topology with compact quotient. The quotient consists of cosets gΓ with the
quotient topology.

The question Can the homology group H₁(X, ℤ) be finite? gives the existential
quantifier over Γ and asks for finiteness of the underlying type of degree-one
singular homology with coefficients in the additive group ℤ.

For the triangle-group examples (2, 3, 7) and (2, 3, 8), an exact integer
calculation of the abelianized Seifert relation determinants gave 1 and 2,
respectively, matching the homology orders from Dehornoy, Remark 2.2.
https://arxiv.org/abs/1501.02909
-/
theorem main :
    ∃ Γ : Subgroup SL2R, DiscreteTopology Γ ∧ CompactSpace (SL2R ⧸ Γ) ∧
      Finite (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 1).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of (SL2R ⧸ Γ))) := by
  sorry

end OMA.S_mo_440243

