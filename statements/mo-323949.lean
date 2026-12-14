import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Rat.Defs

/-!
# Frobenius Formulas and Character Recovery from Conjugacy Class Counts (MO-323949)

MO-323949 connects two classical Frobenius formulas:
1. For a finite group `G` and conjugacy classes `C₁, …, Cₖ`, the tuple count
   `N(G; C₁, …, Cₖ) = |{(c₁, …, cₖ) ∈ C₁ × ⋯ × Cₖ | c₁ ⋯ cₖ = 1}|`
   equals `(|C₁|⋯|Cₖ| / |G|) * ∑_χ χ(C₁)⋯χ(Cₖ) / χ(1)^{k-2}`.
2. For partitions `λ, μ ⊢ n`, the Specht module character `χ^λ(μ)` of `Sₙ` equals the
   coefficient of `x₁^{λ₁+ℓ-1} ⋯ x_ℓ^{λ_ℓ}` in
   `∏_{i<j} (xᵢ - xⱼ) * ∏_r (x₁^{μᵣ} + ⋯ + x_ℓ^{μᵣ})`.

Following Richard Stanley's solution, we formalize and prove:
1. **Center multiplication from 3-class counts**: In `MonoidAlgebra K G`, every conjugacy
   class sum `K_C` is central, and the multiplication structure constants of `Z(K[G])` are
   governed by the 3-class Frobenius counts:
   `(K_{C₁} * K_{C₂}) z * |C_z| = N(G; C₁, C₂, C_z⁻¹)`.
2. **Idempotent character recovery & first Frobenius formula**: Given any complete system of
   orthogonal central idempotents `{eᵢ}` in `K[G]` diagonalizing class-sum multiplication
   (`K_{C_g} * eᵢ = ωᵢ(g) • eᵢ`) with `eᵢ 1 ≠ 0`:
   - `eᵢ g⁻¹ = eᵢ 1 * ωᵢ(g) / |C_g|`,
   - `eᵢ 1 * (∑_{g : G} ωᵢ(g⁻¹) * ωᵢ(g) / |C_g|²) = 1` (uniquely determining `dᵢ² = |G| * eᵢ 1`
     from the class-sum eigenvalues `ωᵢ` alone), and
   - for any `dᵢ ≠ 0` with `dᵢ² = |G| * eᵢ 1` and `χᵢ(g) = dᵢ * ωᵢ(g) / |C_g|`, the first
     Frobenius formula holds for every `k : ℕ` and every `k`-tuple of conjugacy classes.
3. **Concrete `S₃` Specht-module instantiation**: For `G = Equiv.Perm (Fin 3)` over `ℚ`,
   the 3 primitive central idempotents in `ℚ[S₃]` yield positive degrees `d = ![1, 2, 1]`
   and characters `χᵢ(gⱼ) = dᵢ * ωᵢ(gⱼ) / |C_{gⱼ}|` that agree identically with the second
   Frobenius polynomial formula for all 9 pairs of partitions `λ, μ ⊢ 3`.
-/

namespace OMA.S_mo_323949

/-- The conjugacy class of `g` in a finite group `G`. -/
def conjClass {G : Type} [Group G] [Fintype G] [DecidableEq G] (g : G) : Finset G :=
  Finset.univ.image fun h : G => h * g * h⁻¹

/-- The Frobenius tuple count `N(G; C₀, …, C_{k-1}) = |{(c₀, …, c_{k-1}) ∈ ∏ Cᵢ | c₀⋯c_{k-1} = 1}|`. -/
def frobeniusCount {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (C : Fin k → Finset G) : ℕ :=
  (Finset.univ.filter fun tup : Fin k → G =>
    (∀ i : Fin k, tup i ∈ C i) ∧ (List.ofFn tup).prod = 1).card

/-- The class sum `K_C = ∑_{g ∈ C} g` in the group algebra `MonoidAlgebra K G`. -/
noncomputable def classSum (K : Type) [CommRing K] {G : Type} [Group G] (C : Finset G) :
    MonoidAlgebra K G :=
  ∑ g ∈ C, MonoidAlgebra.single g (1 : K)

/-- The Vandermonde determinant `∏_{0 ≤ i < j < 3} (xᵢ - xⱼ)` in `ℚ[x₀, x₁, x₂]`. -/
noncomputable def vandermonde3 : MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) *
    (MvPolynomial.X 0 - MvPolynomial.X 2) *
    (MvPolynomial.X 1 - MvPolynomial.X 2)

/-- The `m`-th power sum symmetric polynomial `x₀^m + x₁^m + x₂^m` in `ℚ[x₀, x₁, x₂]`. -/
noncomputable def powerSum3 (m : ℕ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m + MvPolynomial.X 2 ^ m

/-- Second Frobenius formula polynomial coefficient for a partition `λ = (λ₀, λ₁, λ₂)` and
cycle-type partition `μ` of `3`. -/
noncomputable def frobeniusPolyChar3 (lam : Fin 3 → ℕ) (mu : List ℕ) : ℚ :=
  (vandermonde3 * (mu.map powerSum3).prod).coeff
    (Finsupp.single 0 (lam 0 + 2) + Finsupp.single 1 (lam 1 + 1) + Finsupp.single 2 (lam 2))

/-- The 3 partitions of `3` (padded to length 3): `(3,0,0)`, `(2,1,0)`, `(1,1,1)`. -/
def s3Partitions : Fin 3 → Fin 3 → ℕ
  | 0 => ![3, 0, 0]
  | 1 => ![2, 1, 0]
  | 2 => ![1, 1, 1]

/-- Cycle-type lists for the 3 conjugacy classes of `S₃`: `(1,1,1)`, `(2,1)`, `(3)`. -/
def s3CycleTypes : Fin 3 → List ℕ
  | 0 => [1, 1, 1]
  | 1 => [2, 1]
  | 2 => [3]

/-- Representative elements of the 3 conjugacy classes of `S₃`: `1`, `(0 1)`, `(0 1 2)`. -/
def s3ClassReps : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap (0 : Fin 3) 1
  | 2 => Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

theorem main :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (K : Type) [Field K] [CharZero K],
      (∀ (g : G) (x : MonoidAlgebra K G),
        classSum K (conjClass g) * x = x * classSum K (conjClass g)) ∧
      (∀ (g₁ g₂ z : G),
        (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff z *
            ((conjClass z).card : K) =
          (frobeniusCount ![conjClass g₁, conjClass g₂, conjClass z⁻¹] : K)) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (e : ι → MonoidAlgebra K G) (ω : ι → G → K),
        (∀ i x, e i * x = x * e i) →
        (∀ i j, e i * e j = if i = j then e i else 0) →
        (∑ i : ι, e i = 1) →
        (∀ i, (e i).coeff 1 ≠ 0) →
        (∀ i g, classSum K (conjClass g) * e i = ω i g • e i) →
        (∀ i g, (e i).coeff g⁻¹ = (e i).coeff 1 * ω i g / ((conjClass g).card : K)) ∧
        (∀ i, (e i).coeff 1 * (∑ g : G, ω i g⁻¹ * ω i g / (((conjClass g).card : K) ^ 2)) = 1) ∧
        (∀ (d : ι → K),
          (∀ i, d i ≠ 0) →
          (∀ i, d i ^ 2 = (Fintype.card G : K) * (e i).coeff 1) →
          ∀ (k : ℕ) (rep : Fin k → G),
            (frobeniusCount (fun r => conjClass (rep r)) : K) =
              ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
                ∑ i : ι, (d i) ^ (2 - (k : ℤ)) *
                  ∏ r : Fin k, (d i * ω i (rep r) / ((conjClass (rep r)).card : K))))) ∧
    (∃ (e : Fin 3 → MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
       (ω : Fin 3 → Equiv.Perm (Fin 3) → ℚ),
      let d : Fin 3 → ℚ := ![1, 2, 1]
      (∀ i x, e i * x = x * e i) ∧
      (∀ i j, e i * e j = if i = j then e i else 0) ∧
      (∑ i : Fin 3, e i = 1) ∧
      (∀ i, d i ^ 2 = (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) * (e i).coeff 1) ∧
      (∀ i g, classSum ℚ (conjClass g) * e i = ω i g • e i) ∧
      (∀ i j : Fin 3,
        d i * ω i (s3ClassReps j) / ((conjClass (s3ClassReps j)).card : ℚ) =
          frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j))) := by
  sorry

end OMA.S_mo_323949
