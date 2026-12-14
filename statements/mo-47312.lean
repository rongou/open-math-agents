import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Positive block matrices over tensor algebras

Source: https://mathoverflow.net/questions/47312

Write $p=a\otimes 1$, $r=1\otimes c$, $q=b\otimes 1$, and $s=1\otimes d$.
The decomposition splits the off-diagonal entry of $T$ into four entries,
one for each pairing of a top and a bottom diagonal contribution. These
entries form a positive $4$-by-$4$ matrix with the original four diagonal
contributions. Its upper-left and lower-right $2$-by-$2$ blocks are diagonal.

Compressing by the map $(u,v)\mapsto(u,u,v,v)$ recovers $T$. Equivalently,
sum the four principal cross-pair blocks and subtract the block diagonal
with entries $p+r$ and $q+s$. The equality states this decomposition in
the original matrix algebra.

Positivity is expressed by the Hermitian quadratic form on all vectors
with entries in the ambient C*-algebra.

The star algebra homomorphism `ι` represents the algebraic tensor product
in its ambient C*-algebra. In particular it can be the canonical map into any
C*-tensor product completion. The theorem covers singular diagonal entries.
-/

open scoped TensorProduct Matrix

namespace OMA.S_mo_47312

/-- Positivity of a matrix over a C*-algebra, expressed by its quadratic form. -/
def isPositive {B : Type*} [Ring B] [StarRing B] [LE B] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) B) : Prop :=
  M.IsHermitian ∧ ∀ v : Fin n → B, 0 ≤ ∑ i, star (v i) * ∑ j, M i j * v j

/-- A two-by-two block with its lower off-diagonal entry determined by its upper one. -/
def blockMatrix {B : Type*} [Star B] (p q y : B) : Matrix (Fin 2) (Fin 2) B :=
  ![![p, y], ![star y, q]]

/-- A positive lift with diagonal $p,r,q,s$ and the four cross entries shown. -/
def liftMatrix {B : Type*} [Zero B] [Star B]
    (p r q s y₀₀ y₀₁ y₁₀ y₁₁ : B) : Matrix (Fin 4) (Fin 4) B :=
  ![![p, 0, y₀₀, y₀₁],
      ![0, r, y₁₀, y₁₁],
      ![star y₀₀, star y₁₀, q, 0],
      ![star y₀₁, star y₁₁, 0, s]]

/-- Split the off-diagonal entry of $T$ while keeping the diagonal contributions
separate in a single positive block matrix. -/
theorem main :
    ∀ {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (ι : (A ⊗[ℂ] A) →⋆ₐ[ℂ] B)
      (a b c d : A) (x : B),
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → ‖x‖ ≤ 1 →
      let p := ι (a ⊗ₜ[ℂ] 1)
      let r := ι (1 ⊗ₜ[ℂ] c)
      let q := ι (b ⊗ₜ[ℂ] 1)
      let s := ι (1 ⊗ₜ[ℂ] d)
      let T := blockMatrix (p + r) (q + s) (CFC.sqrt (p + r) * x * CFC.sqrt (q + s))
      isPositive T →
      ∃ y₀₀ y₀₁ y₁₀ y₁₁ : B,
        isPositive (liftMatrix p r q s y₀₀ y₀₁ y₁₀ y₁₁) ∧
        T = blockMatrix p q y₀₀ + blockMatrix p s y₀₁ +
          blockMatrix r q y₁₀ + blockMatrix r s y₁₁ - blockMatrix (p + r) (q + s) 0 := by
  sorry

end OMA.S_mo_47312
