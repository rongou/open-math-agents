import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Formula for the Weil Pairing on a Complex Torus (MO 196453)

Formalization of Oda's general definition of the Weil pairing
`⟨·, ·⟩_{[n]} : Ker([n]) × Ker([n]*) → ℂ×` on a complex elliptic curve
`E_τ = ℂ / (ℤ + ℤ·τ)` with `τ = x + i·y`, `y > 0`, via the Appell–Humbert
description of line bundles, the Abel–Jacobi isomorphism
`P ↦ O_E(P - O) = T_{-P}* L_0 ⊗ L_0⁻¹`, and the resulting explicit formula
`e_n(a/n, (b/n)·τ) = exp(-2πi·a·b / n)` (together with sign diagnosis,
bilinearity, alternating property, well-definedness, and nondegeneracy).
-/

namespace OMA.S_mo_196453

noncomputable section

/-- Lattice point `m + k * τ` in `Λ_τ = ℤ + ℤ·τ ⊂ ℂ`. -/
def latticePt (τ : ℂ) (m k : ℤ) : ℂ :=
  (m : ℂ) + (k : ℂ) * τ

/-- Membership in the lattice `Λ_τ = ℤ + ℤ·τ`. -/
def IsLattice (τ z : ℂ) : Prop :=
  ∃ m k : ℤ, z = latticePt τ m k

/-- Membership in the `n`-torsion preimage `(1/n) Λ_τ ⊂ ℂ`. -/
def IsNTorsion (τ : ℂ) (n : ℕ) (z : ℂ) : Prop :=
  IsLattice τ ((n : ℂ) * z)

/-- The `1`-cocycle condition for a factor of automorphy `a(ω, z)` on `Λ_τ`. -/
def IsCocycle (τ : ℂ) (a : ℂ → ℂ → ℂ) : Prop :=
  ∀ ω₁ ω₂ z : ℂ, IsLattice τ ω₁ → IsLattice τ ω₂ →
    a (ω₁ + ω₂) z = a ω₁ (z + ω₂) * a ω₂ z

/-- Cohomologous factors of automorphy (isomorphic holomorphic line bundles on `ℂ/Λ_τ`). -/
def IsCohomologous (τ : ℂ) (a b : ℂ → ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ z, g z ≠ 0) ∧
    ∀ ω z, IsLattice τ ω → b ω z = (g (z + ω) / g z) * a ω z

/-- Positive-definite Hermitian form `H(z, w) = z · conj(w) / y` of the principal
polarization `L_0 = O_E(O)` on `E_τ = ℂ / (ℤ + ℤ·τ)` with `y = Im(τ) > 0`. -/
def hermForm (y : ℝ) (z w : ℂ) : ℂ :=
  z * starRingEnd ℂ w / (y : ℂ)

/-- Alternating Riemann form `E(z, w) = Im(H(z, w))`. -/
def riemannForm (y : ℝ) (z w : ℂ) : ℝ :=
  (hermForm y z w).im

/-- Appell–Humbert semicharacter condition on `Λ_τ` for `E = riemannForm τ.im`. -/
def IsSemicharacter (τ : ℂ) (χ₀ : ℂ → ℂ) : Prop :=
  (∀ ω, IsLattice τ ω → χ₀ ω ≠ 0) ∧
  ∀ ω₁ ω₂, IsLattice τ ω₁ → IsLattice τ ω₂ →
    χ₀ (ω₁ + ω₂) = χ₀ ω₁ * χ₀ ω₂ *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (riemannForm τ.im ω₁ ω₂ : ℂ))

/-- Canonical Appell–Humbert factor of automorphy for `L_0 = L(H, χ₀)`. -/
def ahFactor (τ : ℂ) (χ₀ : ℂ → ℂ) (ω z : ℂ) : ℂ :=
  χ₀ ω * Complex.exp
    ((Real.pi : ℂ) * hermForm τ.im z ω + ((Real.pi : ℂ) / 2) * hermForm τ.im ω ω)

/-- Factor of automorphy of `T_{-P}* L_0 ⊗ L_0⁻¹ ≅ O_E(P - O)`. -/
def ajFactor (τ P ω _z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * hermForm τ.im P ω)

/-- Unitary Appell–Humbert character `χ_P(ω) = exp(-2πi · E(P, ω))` representing
`O_E(P - O) = T_{-P}* L_0 ⊗ L_0⁻¹ ∈ Pic⁰(E_τ)`. -/
def ajChar (τ P ω : ℂ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (riemannForm τ.im P ω : ℂ))

/-- Oda's composite automorphism
`O_A →[α⁻¹] [n]* L(χ) = T_x* [n]* L(χ) →[T_x* α] T_x* O_A = O_A`
on fiber coordinate `s`, for trivialization scalar `c ∈ ℂ×`. -/
def odaComposite (χ : ℂ → ℂ) (n : ℕ) (x c s : ℂ) : ℂ :=
  c * (χ ((n : ℂ) * x) * (c⁻¹ * s))

/-- Scalar extracted from Oda's composite isomorphism for `L(χ) ∈ Ker([n]*)`. -/
def odaPairing (χ : ℂ → ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  χ ((n : ℂ) * x)

/-- The Weil pairing `e_n(P₁, P₂) = ⟨P₁, O_E(P₂ - O)⟩_{[n]}` on `E_τ[n] × E_τ[n]`. -/
def weilPairing (τ : ℂ) (n : ℕ) (P₁ P₂ : ℂ) : ℂ :=
  odaPairing (ajChar τ P₂) n P₁

/-- Part 1: Positive-definite Hermitian form, integer-valued Riemann form,
Appell–Humbert cocycle for `L_0`, and Abel–Jacobi cohomology to the unitary
character `ajChar τ P`. -/
def Part1 : Prop :=
  ∀ (x y : ℝ), 0 < y →
    let τ : ℂ := ⟨x, y⟩
    (∀ z : ℂ, z ≠ 0 → 0 < (hermForm y z z).re) ∧
    (∀ m₁ k₁ m₂ k₂ : ℤ,
      riemannForm y (latticePt τ m₁ k₁) (latticePt τ m₂ k₂) =
        ((k₁ * m₂ - m₁ * k₂ : ℤ) : ℝ)) ∧
    riemannForm y 1 τ = -1 ∧
    riemannForm y τ 1 = 1 ∧
    (∀ χ₀ : ℂ → ℂ, IsSemicharacter τ χ₀ →
      IsCocycle τ (ahFactor τ χ₀) ∧
      ∀ P ω z : ℂ, IsLattice τ ω →
        ahFactor τ χ₀ ω (z - P) / ahFactor τ χ₀ ω z = ajFactor τ P ω z) ∧
    (∀ P : ℂ, IsCohomologous τ (ajFactor τ P) (fun ω _ => ajChar τ P ω)) ∧
    (∀ P P' ω : ℂ, IsLattice τ (P - P') → IsLattice τ ω →
      ajChar τ P ω = ajChar τ P' ω) ∧
    (∀ (n : ℕ) (P ω : ℂ), IsNTorsion τ n P → IsLattice τ ω →
      (ajChar τ P ω) ^ n = 1)

/-- Part 2: Oda's general Weil pairing on `Ker([n]) × Ker([n]*)` is independent
of the trivialization `α`, independent of the lattice lift of `x`, multiplicative
in `x`, and lands in `μ_n`. -/
def Part2 : Prop :=
  ∀ (τ : ℂ) (n : ℕ) (χ : ℂ → ℂ),
    (∀ w₁ w₂ : ℂ, χ (w₁ + w₂) = χ w₁ * χ w₂) →
    (∀ ω : ℂ, IsLattice τ ω → χ ((n : ℂ) * ω) = 1) →
    (∀ x c s : ℂ, c ≠ 0 → odaComposite χ n x c s = odaPairing χ n x * s) ∧
    (∀ x x' : ℂ, IsLattice τ (x - x') → odaPairing χ n x = odaPairing χ n x') ∧
    (∀ x₁ x₂ : ℂ, odaPairing χ n (x₁ + x₂) = odaPairing χ n x₁ * odaPairing χ n x₂) ∧
    (∀ x : ℂ, IsNTorsion τ n x → (odaPairing χ n x) ^ n = 1)

/-- Part 3: Explicit formula for the Weil pairing on `E_τ = ℂ / (ℤ + ℤ·(x + iy))`,
yielding `e_n(a/n, (b/n)·τ) = exp(-2πi·a·b / n)` and diagnosing the complex
conjugate sign from `T_{+P}* L_0 ⊗ L_0⁻¹ = O_E(-P + O)`. -/
def Part3 : Prop :=
  ∀ (x y : ℝ), 0 < y →
    let τ : ℂ := ⟨x, y⟩
    ∀ (n : ℕ), 0 < n →
      (∀ a₁ b₁ a₂ b₂ : ℤ,
        weilPairing τ n
          (((a₁ : ℂ) + (b₁ : ℂ) * τ) / (n : ℂ))
          (((a₂ : ℂ) + (b₂ : ℂ) * τ) / (n : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((a₁ * b₂ - a₂ * b₁ : ℤ) : ℂ) / (n : ℂ)))) ∧
      (∀ a b : ℤ,
        weilPairing τ n ((a : ℂ) / (n : ℂ)) (((b : ℂ) / (n : ℂ)) * τ) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((a * b : ℤ) : ℂ) / (n : ℂ)))) ∧
      (∀ a b : ℤ,
        odaPairing (ajChar τ (-(((b : ℂ) / (n : ℂ)) * τ))) n ((a : ℂ) / (n : ℂ)) =
        starRingEnd ℂ
          (weilPairing τ n ((a : ℂ) / (n : ℂ)) (((b : ℂ) / (n : ℂ)) * τ)))

/-- Part 4: Fundamental properties of the Weil pairing on `E_τ[n] × E_τ[n]`:
bilinearity, alternating and skew-symmetry, well-definedness on `E_τ[n] × E_τ[n]`,
`n`-th root of unity values, and nondegeneracy. -/
def Part4 : Prop :=
  ∀ (x y : ℝ), 0 < y →
    let τ : ℂ := ⟨x, y⟩
    ∀ (n : ℕ), 0 < n →
      (∀ P₁ P₁' P₂ : ℂ,
        weilPairing τ n (P₁ + P₁') P₂ =
          weilPairing τ n P₁ P₂ * weilPairing τ n P₁' P₂) ∧
      (∀ P₁ P₂ P₂' : ℂ,
        weilPairing τ n P₁ (P₂ + P₂') =
          weilPairing τ n P₁ P₂ * weilPairing τ n P₁ P₂') ∧
      (∀ P : ℂ, weilPairing τ n P P = 1) ∧
      (∀ P₁ P₂ : ℂ, weilPairing τ n P₁ P₂ * weilPairing τ n P₂ P₁ = 1) ∧
      (∀ P₁ P₁' P₂ P₂' : ℂ,
        IsNTorsion τ n P₁ → IsNTorsion τ n P₂ →
        IsLattice τ (P₁ - P₁') → IsLattice τ (P₂ - P₂') →
        weilPairing τ n P₁ P₂ = weilPairing τ n P₁' P₂') ∧
      (∀ P₁ P₂ : ℂ, IsNTorsion τ n P₁ → IsNTorsion τ n P₂ →
        (weilPairing τ n P₁ P₂) ^ n = 1) ∧
      (∀ a b : ℤ,
        (∀ Q : ℂ, IsNTorsion τ n Q →
          weilPairing τ n (((a : ℂ) + (b : ℂ) * τ) / (n : ℂ)) Q = 1) →
        IsLattice τ (((a : ℂ) + (b : ℂ) * τ) / (n : ℂ)))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end

end OMA.S_mo_196453
