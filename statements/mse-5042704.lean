import Mathlib

/-!
# Correctness of the Young-symmetrizer representation algorithm for U(n)

Source: https://math.stackexchange.com/questions/5042704

The central mathematical question asks whether the proposed Schur functor
algorithm works. We index the tensor factors by the boxes of the diagram
(rather than numbering them in row-major order). The matrix of the Young
symmetrizer is the column antisymmetrizer times the row symmetrizer.
The columns of Q are the orthonormal basis obtained from its image.
The requested matrix coefficients are exactly the compression Qᴴ T(U) Q.
Schur polynomials are evaluated using their semistandard-tableau formula.
The character of a unitary representation is determined by its values
on diagonal unitary matrices. Finite block sums with the nonnegative
multiplicities of the input character then give the requested representation.
-/

namespace OMA.S_mse_5042704

open scoped BigOperators Matrix

abbrev Box (μ : YoungDiagram) := ↥μ.cells
abbrev Word (n : ℕ) (μ : YoungDiagram) := Box μ → Fin n

/-- Matrix of the action by permutation of the tensor factors. -/
noncomputable def permMatrix (n : ℕ) (μ : YoungDiagram) (σ : Equiv.Perm (Box μ)) :
    Matrix (Word n μ) (Word n μ) ℂ := by
  classical
  exact fun x y => if x = y ∘ σ.symm then 1 else 0

noncomputable def rowPerms (μ : YoungDiagram) : Finset (Equiv.Perm (Box μ)) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ b : Box μ, (σ b).1.1 = b.1.1)

noncomputable def colPerms (μ : YoungDiagram) : Finset (Equiv.Perm (Box μ)) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ b : Box μ, (σ b).1.2 = b.1.2)

/-- The operator b_μ a_μ in step 2 of the algorithm. -/
noncomputable def youngMatrix (n : ℕ) (μ : YoungDiagram) :
    Matrix (Word n μ) (Word n μ) ℂ := by
  classical
  exact
    (∑ σ ∈ colPerms μ, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • permMatrix n μ σ) *
    (∑ σ ∈ rowPerms μ, permMatrix n μ σ)

/-- Matrix of the tensor power U^{⊗ |μ|}. -/
noncomputable def tensorMatrix (n : ℕ) (μ : YoungDiagram) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Word n μ) (Word n μ) ℂ :=
  fun x y => ∏ b : Box μ, U (x b) (y b)

/-- Sum of the operators which apply X in one factor and the identity in the others. -/
noncomputable def tensorDifferential (n : ℕ) (μ : YoungDiagram)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Word n μ) (Word n μ) ℂ := by
  classical
  exact fun x y => ∑ b : Box μ, X (x b) (y b) *
    ∏ c ∈ Finset.univ.erase b, (if x c = y c then (1 : ℂ) else 0)

/-- Semistandard fillings of μ by 0,...,n-1. -/
def isSemistandard (n : ℕ) (μ : YoungDiagram) (x : Word n μ) : Prop :=
  (∀ b c : Box μ, b.1.1 = c.1.1 → b.1.2 < c.1.2 → x b ≤ x c) ∧
  (∀ b c : Box μ, b.1.2 = c.1.2 → b.1.1 < c.1.1 → x b < x c)

noncomputable def schur (n : ℕ) (μ : YoungDiagram) (z : Fin n → ℂ) : ℂ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (isSemistandard n μ), ∏ b : Box μ, z (x b)

/-- The matrix coefficients in the orthonormal image basis from step 3. -/
noncomputable def compress (n d : ℕ) (μ : YoungDiagram)
    (Q : Matrix (Word n μ) (Fin d) ℂ) (A : Matrix (Word n μ) (Word n μ) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Q.conjTranspose * A) * Q

/-- The algorithm yields a representation with the required Schur character,
and the stated Lie algebra formula is the derivative of its polynomial extension. -/
theorem main :
    ∀ (n : ℕ) (μ : YoungDiagram), (∀ b : Box μ, b.1.1 < n) →
      ∃ (d : ℕ) (Q : Matrix (Word n μ) (Fin d) ℂ),
        Q.conjTranspose * Q = 1 ∧
        Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec ∧
        (d : ℂ) = schur n μ (fun _ => 1) ∧
        (let ρ := fun U : Matrix (Fin n) (Fin n) ℂ =>
          compress n d μ Q (tensorMatrix n μ U)
         ρ 1 = 1 ∧
         (∀ U V : Matrix.unitaryGroup (Fin n) ℂ,
           ρ ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
           ρ (U : Matrix (Fin n) (Fin n) ℂ) * ρ (V : Matrix (Fin n) (Fin n) ℂ)) ∧
         (∀ z : Fin n → ℂ, Matrix.trace (ρ (Matrix.diagonal z)) = schur n μ z) ∧
         (∀ X : Matrix (Fin n) (Fin n) ℂ,
           HasDerivAt (fun t : ℂ => ρ (1 + t • X))
             (compress n d μ Q (tensorDifferential n μ X)) 0)) := by
  sorry

end OMA.S_mse_5042704
