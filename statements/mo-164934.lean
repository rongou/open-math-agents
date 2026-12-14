import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.RingTheory.TwoSidedIdeal.Basic

namespace OMA.S_mo_164934

open CStarAlgebra

theorem main :
    ∀ {A : Type*} [NonUnitalCStarAlgebra A]
      (I : TwoSidedIdeal A)
      (_ : ∀ (c : ℂ) {x : A}, x ∈ I → c • x ∈ I)
      (_ : ∀ {x : A}, x ∈ I → star x ∈ I)
      (_ : Dense (I : Set A))
      {n : Type*} [Fintype n] [DecidableEq n]
      (a : CStarMatrix n n A) (e₀ : CStarMatrix n n ℂ)
      (_ : IsIdempotentElem e₀ ∧ IsSelfAdjoint e₀)
      (_ : let e := a.map Unitization.inr + e₀.map Unitization.inl
        IsIdempotentElem e ∧ IsSelfAdjoint e)
      (ε : ℝ) (_ : 0 < ε),
      ∃ x' : CStarMatrix n n A, (∀ i j, x' i j ∈ I) ∧
        let e' := x'.map Unitization.inr + e₀.map Unitization.inl
        IsIdempotentElem e' ∧ IsSelfAdjoint e' ∧
        ‖e' - (a.map Unitization.inr + e₀.map Unitization.inl)‖ < ε := by
  sorry

end OMA.S_mo_164934
