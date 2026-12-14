import Mathlib

/-!
# Redundancy of the fifth relation in the Drinfeld J presentation

Source: https://mathoverflow.net/questions/474501
Asker: Saima Samchuck-Schnarch
Credit: @evnsnclr
-/

namespace OMA.S_mo_474501

universe u

section Presentation

variable {G : Type u} [LieRing G] [LieAlgebra ℂ G]

abbrev FreeJ (G : Type u) := FreeLieAlgebra ℂ (G ⊕ G)

noncomputable def degreeZero (a : G) : FreeJ G := FreeLieAlgebra.of ℂ (Sum.inl a)

noncomputable def degreeOne (a : G) : FreeJ G := FreeLieAlgebra.of ℂ (Sum.inr a)

noncomputable def firstFourRelations (G : Type u) [LieRing G] [LieAlgebra ℂ G] : Set (FreeJ G) :=
  Set.range (fun args : G × G × ℂ × ℂ =>
    let (a, b, r, s) := args
    degreeZero (r • a + s • b) - (r • degreeZero a + s • degreeZero b)) ∪
  Set.range (fun args : G × G =>
    let (a, b) := args
    ⁅degreeZero a, degreeZero b⁆ - degreeZero ⁅a, b⁆) ∪
  Set.range (fun args : G × G × ℂ × ℂ =>
    let (a, b, r, s) := args
    degreeOne (r • a + s • b) - (r • degreeOne a + s • degreeOne b)) ∪
  Set.range (fun args : G × G =>
    let (a, b) := args
    ⁅degreeZero a, degreeOne b⁆ - degreeOne ⁅a, b⁆) ∪
  Set.range (fun args : G × G × G =>
    let (a, b, c) := args
    ⁅degreeOne a, degreeOne ⁅b, c⁆⁆ +
    ⁅degreeOne b, degreeOne ⁅c, a⁆⁆ +
    ⁅degreeOne c, degreeOne ⁅a, b⁆⁆)

noncomputable def fifthRelation (a b c d : G) : FreeJ G :=
  ⁅⁅degreeOne a, degreeOne b⁆, degreeOne ⁅c, d⁆⁆ +
  ⁅⁅degreeOne c, degreeOne d⁆, degreeOne ⁅a, b⁆⁆

end Presentation

/--
For a simple complex Lie algebra G other than sl₂, the fifth J relation follows from
the first four. Here a consequence of those relations means that its left-hand side
belongs to the Lie ideal they generate, so it vanishes in the presentation quotient.

The opening sentence uses simple in the nonabelian sense of `LieAlgebra.IsSimple`.
Finite dimensionality is the standing convention of the Yangian J presentation
invoked in the paragraph giving the isomorphism to the current algebra. It is
explicit in the opening sentence of §2.1 of the paper cited in the final paragraph
(https://arxiv.org/abs/1709.08162).
The two copies in `FreeJ` implement the sentence listing the generators as elements
of G and formal symbols J(a). The degree-zero linearity relations encode that the
copy of G is included complex-linearly, as in the stated isomorphism a ↦ a ⊗ 1.
The exception in the final paragraph is expressed by
excluding a complex Lie algebra isomorphism to the trace-zero two-by-two matrices.
The five formulas use the variables and coefficient field of the numbered list.

As a control, exact rational elimination on the matrix-unit and diagonal-difference
bases of sl₃ and sl₂ was performed in degree three of the tensor algebra on the
degree-one generators, with the commutator bracket. All 784 ordered pairs of
increasing sl₃ basis pairs gave fifth relations in the span of the brackets of
fourth relations with degree-one generators. For the excluded sl₂ case that span
was zero and all nine corresponding fifth relations were nonzero.
-/
theorem main :
    ∀ (G : Type u) [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
      [LieAlgebra.IsSimple ℂ G],
      ¬ Nonempty (G ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) →
      ∀ a b c d : G, fifthRelation a b c d ∈
        LieSubmodule.lieSpan ℂ (FreeJ G) (firstFourRelations G) := by
  sorry

end OMA.S_mo_474501
