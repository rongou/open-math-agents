import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Upper bound on the number of isomorphism classes of bilinear forms on ℤⁿ

Source: https://mathoverflow.net/questions/178956

In the standard basis, symmetric positive definite integral bilinear forms are positive definite
integer Gram matrices. Real positive definiteness is equivalent to positivity on nonzero integral
vectors here. Clearing denominators gives positivity on nonzero rational vectors, continuity gives
real positive semidefiniteness, and invertibility excludes a kernel. The condition that every integral linear functional be represented uniquely
in each argument says that the Gram matrix is invertible over ℤ, equivalently that its determinant
is a unit. Isomorphism of forms is congruence by an invertible integer matrix.

The question asks for good upper bounds without specifying a target. We give the explicit bound
`(8 * n^2 + 1)^(n^2)` in every rank, so the logarithm of the upper bound is of order (n^2 \log n).
-/

namespace OMA.S_mo_178956

open Matrix

/-- Gram matrices of the forms in the question. -/
def Gram (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) ℤ // (A.map (Int.castRingHom ℝ)).PosDef ∧ IsUnit A.det}

/-- Integral congruence implements the isomorphism of bilinear forms. -/
def Isometry {n : ℕ} (A B : Gram n) : Prop :=
  ∃ U : (Matrix (Fin n) (Fin n) ℤ)ˣ, (U : Matrix (Fin n) (Fin n) ℤ)ᵀ * A.val * U = B.val

/-- Integral congruence is an equivalence relation. -/
def gramSetoid (n : ℕ) : Setoid (Gram n) where
  r := Isometry
  iseqv := by
    constructor
    · intro A
      exact ⟨1, by simp⟩
    · rintro A B ⟨U, h⟩
      refine ⟨U⁻¹, ?_⟩
      rw [← h]
      calc
        _ = (((U : Matrix (Fin n) (Fin n) ℤ) * ↑(U⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ))ᵀ) *
            A.val * ((U : Matrix (Fin n) (Fin n) ℤ) * ↑(U⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ)) := by
          simp only [transpose_mul, mul_assoc]
        _ = _ := by simp
    · rintro A B C ⟨U, h⟩ ⟨V, k⟩
      refine ⟨U * V, ?_⟩
      rw [← k, ← h]
      simp only [Units.val_mul, transpose_mul, mul_assoc]

/-- Isomorphism classes of the forms in the question. -/
def Classes (n : ℕ) := Quotient (gramSetoid n)

theorem main : ∀ n : ℕ, Finite (Classes n) ∧ Nat.card (Classes n) ≤ (8 * n ^ 2 + 1) ^ (n ^ 2) := by
  sorry

end OMA.S_mo_178956
