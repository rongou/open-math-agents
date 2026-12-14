import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic

namespace OMA.S_mo_361809

/-- A two-sided ideal of a ring is (left-)primitive if it is the annihilator of a simple left
module. -/
def IsPrimitiveIdeal {A : Type} [Ring A] (I : TwoSidedIdeal A) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M),
    IsSimpleModule A M ∧ ∀ a : A, a ∈ I ↔ ∀ m : M, a • m = 0

/-- A two-sided ideal of a ring is modular (regular) if the quotient admits a two-sided unit
representative. -/
def IsModularIdeal {A : Type} [Ring A] (I : TwoSidedIdeal A) : Prop :=
  ∃ u : A, ∀ a : A, a - a * u ∈ I ∧ a - u * a ∈ I

/-- `L` together with the cocone `ι` is the direct limit (colimit) of the direct sequence
`(A, f)` in the category of unital `C*`-algebras and unital `*-`algebra homomorphisms. -/
def IsCStarDirectLimit (A : ℕ → Type) [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (L : Type) [CStarAlgebra L]
    (ι : ∀ n, A n →⋆ₐ[ℂ] L) : Prop :=
  (∀ n, (ι (n + 1)).comp (f n) = ι n) ∧
  ∀ (B : Type) [CStarAlgebra B] (ψ : ∀ n, A n →⋆ₐ[ℂ] B),
    (∀ n, (ψ (n + 1)).comp (f n) = ψ n) →
    ∃! Φ : L →⋆ₐ[ℂ] B, ∀ n, Φ.comp (ι n) = ψ n

/-- Answer to MathOverflow 361809: it is false in general that every closed primitive modular
two-sided ideal `I` of a `C*`-algebra direct limit `lim A_n` is the `C*`-direct limit
`closure (⋃ n, ι_n(I_n))` of a compatible sequence of closed primitive modular two-sided ideals
`I_n` of `A_n`. -/
theorem main :
    ¬ (∀ (A : ℕ → Type) [∀ n, CStarAlgebra (A n)]
        (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
        (L : Type) [CStarAlgebra L]
        (ι : ∀ n, A n →⋆ₐ[ℂ] L),
        IsCStarDirectLimit A f L ι →
        ∀ (I : TwoSidedIdeal L),
          IsClosed (I : Set L) → IsPrimitiveIdeal I → IsModularIdeal I →
          ∃ (Iseq : ∀ n, TwoSidedIdeal (A n)),
            (∀ n, IsClosed (Iseq n : Set (A n)) ∧
              IsPrimitiveIdeal (Iseq n) ∧ IsModularIdeal (Iseq n)) ∧
            (∀ n x, x ∈ Iseq n → f n x ∈ Iseq (n + 1)) ∧
            (I : Set L) = closure (⋃ n, (ι n) '' (Iseq n : Set (A n)))) := by
  sorry

end OMA.S_mo_361809
