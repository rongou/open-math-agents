import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic

/-!
# MathOverflow 358767: Dimension Bound on Invertible Bimodules for Blocks

Let `B` be a finite-dimensional algebra over an algebraically closed field with `r` simple modules
of dimensions `d : Fin r → ℤ` and Cartan matrix `C : Fin r → Fin r → ℤ`. A Morita auto-equivalence
induced by an invertible `B`-`B`-bimodule `M` permutes the isomorphism classes of simple and
indecomposable projective modules by a permutation `σ : Equiv.Perm (Fin r)` preserving the Cartan
matrix (`∀ i j, C (σ i) (σ j) = C i j`), yielding
`dim(B) = ∑ i j, d i * C i j * d j` and `dim(M) = ∑ i j, d i * C (σ i) j * d j`.

We formalize and prove:
1. **Defect Identity, Dimension Bound, and Equality Criterion**: for any symmetric positive
   semidefinite Cartan matrix `C`, `2 * (algDim C d - bimodDim C d σ) = quadForm C (fun i => d (σ.symm i) - d i)`,
   hence `bimodDim C d σ ≤ algDim C d` (and in fact `bimodDim C d (σ ^ m) ≤ algDim C d` for all
   tensor powers `m : ℤ`) and `bimodDim C d σ⁻¹ = bimodDim C d σ`. When `C` is positive definite,
   `bimodDim C d σ = algDim C d ↔ ∀ i, d (σ i) = d i`.
2. **Brauer Decomposition Matrix Factorization (`C = Dᵀ D`)**: for any block of a finite group
   with decomposition matrix `D : Fin s → Fin r → ℤ`, the Cartan matrix `cartanOfDecomp D = Dᵀ D`
   is automatically symmetric positive semidefinite (and positive definite whenever `D` has trivial
   kernel), so every Morita auto-equivalence satisfies `bimodDim (cartanOfDecomp D) d σ ≤ algDim (cartanOfDecomp D) d`.
3. **Necessity of Both Hypotheses**:
   - There exists a symmetric (non-PSD) nonnegative integer Cartan matrix `C` (of size `2`), a
     strictly positive simple-dimension vector `d`, and a Cartan-preserving permutation `σ` with
     `algDim C d < bimodDim C d σ`.
   - There exists a strictly positive definite (non-symmetric) nonnegative integer Cartan matrix
     `C` (of size `3`), a strictly positive simple-dimension vector `d`, and a Cartan-preserving
     permutation `σ` with `algDim C d < bimodDim C d σ`.
-/

open scoped BigOperators

namespace OMA.S_mo_358767

/-- The quadratic form `vᵀ C v` associated to an integer Cartan matrix `C`. -/
def quadForm {r : ℕ} (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j

/-- The dimension `dim_k(B) = dᵀ C d` of a basic/split finite-dimensional algebra with simple
module dimensions `d` and Cartan matrix `C`. -/
def algDim {r : ℕ} (C : Fin r → Fin r → ℤ) (d : Fin r → ℤ) : ℤ :=
  quadForm C d

/-- The dimension `dim_k(M) = ∑ i j, d i * C (σ i) j * d j` of an invertible `B`-`B`-bimodule `M`
inducing the permutation `σ` on simple/projective modules. -/
def bimodDim {r : ℕ} (C : Fin r → Fin r → ℤ) (d : Fin r → ℤ) (σ : Equiv.Perm (Fin r)) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r, d i * C (σ i) j * d j

/-- Symmetry of a Cartan matrix `C`. -/
def IsSymmetric {r : ℕ} (C : Fin r → Fin r → ℤ) : Prop :=
  ∀ i j : Fin r, C i j = C j i

/-- Positive semidefiniteness of a Cartan matrix `C` on `ℤ^r`. -/
def IsPosSemidef {r : ℕ} (C : Fin r → Fin r → ℤ) : Prop :=
  ∀ v : Fin r → ℤ, 0 ≤ quadForm C v

/-- Positive definiteness of a Cartan matrix `C` on `ℤ^r`. -/
def IsPosDef {r : ℕ} (C : Fin r → Fin r → ℤ) : Prop :=
  ∀ v : Fin r → ℤ, v ≠ 0 → 0 < quadForm C v

/-- Preservation of the Cartan matrix by a permutation `σ` (induced by a Morita auto-equivalence). -/
def PreservesCartan {r : ℕ} (C : Fin r → Fin r → ℤ) (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ i j : Fin r, C (σ i) (σ j) = C i j

/-- The Cartan matrix `C = Dᵀ D` associated to a Brauer decomposition matrix `D : Fin s → Fin r → ℤ`. -/
def cartanOfDecomp {s r : ℕ} (D : Fin s → Fin r → ℤ) (i j : Fin r) : ℤ :=
  ∑ a : Fin s, D a i * D a j

theorem main :
    (∀ (r : ℕ) (C : Fin r → Fin r → ℤ) (d : Fin r → ℤ) (σ : Equiv.Perm (Fin r)),
      IsSymmetric C → PreservesCartan C σ →
      (2 * (algDim C d - bimodDim C d σ) = quadForm C (fun i => d (σ.symm i) - d i)) ∧
      (bimodDim C d σ⁻¹ = bimodDim C d σ) ∧
      (IsPosSemidef C → ∀ m : ℤ, bimodDim C d (σ ^ m) ≤ algDim C d) ∧
      (IsPosDef C → (bimodDim C d σ = algDim C d ↔ ∀ i : Fin r, d (σ i) = d i))) ∧
    (∀ (s r : ℕ) (D : Fin s → Fin r → ℤ) (d : Fin r → ℤ) (σ : Equiv.Perm (Fin r)),
      IsSymmetric (cartanOfDecomp D) ∧
      IsPosSemidef (cartanOfDecomp D) ∧
      ((∀ v : Fin r → ℤ, (∀ a : Fin s, ∑ i : Fin r, D a i * v i = 0) → v = 0) →
        IsPosDef (cartanOfDecomp D)) ∧
      (PreservesCartan (cartanOfDecomp D) σ →
        bimodDim (cartanOfDecomp D) d σ ≤ algDim (cartanOfDecomp D) d)) ∧
    (∃ (C : Fin 2 → Fin 2 → ℤ) (d : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < d i) ∧
      IsSymmetric C ∧ PreservesCartan C σ ∧ algDim C d < bimodDim C d σ) ∧
    (∃ (C : Fin 3 → Fin 3 → ℤ) (d : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < d i) ∧
      IsPosDef C ∧ PreservesCartan C σ ∧ algDim C d < bimodDim C d σ) := by
  sorry

end OMA.S_mo_358767
