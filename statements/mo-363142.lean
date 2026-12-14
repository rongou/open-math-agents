import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Honda–Tate Weil `q`-Polynomials and Prescribing Roots of `L`-Functions (`mo-363142`)

Formalization of MathOverflow 363142 (*Honda–Tate theorem and prescribing roots of `L`-functions*):

Establishes from first principles the polynomial-level Honda–Tate conditions (Weil `q`-polynomials:
monic integer polynomials of even degree `2g` satisfying the Riemann Hypothesis `‖α‖² = q` and
functional equation `z^(2g) P(q/z) = q^g P(z)`) together with the exact multiplicity obstructions
and explicit constructions for prescribing roots of the form `√q` and `√q · exp(2πi/3)`:

1. **Multiplicative Closure & Constant Term**: Weil `q`-polynomials are closed under products
   (with additive genus `g₁ + g₂`), and every Weil `q`-polynomial (`q ≥ 1`) satisfies `P(0) = q^g`.
2. **Real-Root Parity Obstruction**: In every Weil `q`-polynomial (`q ≥ 1`), both `√q` and `-√q`
   must occur with **even** multiplicity (reflecting the real-place Brauer obstruction in
   Honda–Tate theory); when `q` is not a perfect square, `√q` and `-√q` must moreover occur with
   equal multiplicity in every `P ∈ ℤ[T]`.
3. **Exact Prescription of `√q` and `√q · exp(2πi/3)`**:
   - When `q = m²` (`m ≥ 1`), for every `k₁, k₂ ∈ ℕ` there exists a Weil `q`-polynomial of degree
     `2(k₁ + k₂)` with exact root multiplicities `2k₁` at `m = √q`, `k₂` at `m · exp(2πi/3)`, and
     `0` at `-m`.
   - For every `q ≥ 1` (including non-square `q`), for every `k₁, k₂ ∈ ℕ` there exists a Weil
     `q`-polynomial of degree `2(2k₁ + 2k₂)` with exact root multiplicities `2k₁` at `√q` and
     `k₂` at `√q · exp(2πi/3)`.
   - When `q ≥ 1` is not a perfect square, `√q · exp(2πi/3)` and `-√q · exp(2πi/3)` must occur
     with equal multiplicity in every `P ∈ ℤ[T]`.
-/

namespace OMA.S_mo_363142

/-- Monic integer polynomial of degree `2g` satisfying the Weil `q`-Riemann Hypothesis
(`‖α‖² = q` for every complex root `α`) and the functional equation `z^(2g) P(q/z) = q^g P(z)`. -/
def IsWeilQPoly (q g : ℕ) (P : Polynomial ℤ) : Prop :=
  P.Monic ∧ P.natDegree = 2 * g ∧
  (∀ α : ℂ, (P.map (Int.castRingHom ℂ)).eval α = 0 → ‖α‖ ^ 2 = (q : ℝ)) ∧
  (∀ z : ℂ, z ≠ 0 →
    z ^ (2 * g) * (P.map (Int.castRingHom ℂ)).eval ((q : ℂ) / z) =
      (q : ℂ) ^ g * (P.map (Int.castRingHom ℂ)).eval z)

/-- Honda–Tate Weil `q`-polynomial properties, real-root parity obstruction, and exact root
prescription for `√q` and `√q · exp(2πi/3)`. -/
theorem main :
    ((∀ q g₁ g₂ : ℕ, ∀ P₁ P₂ : Polynomial ℤ,
        IsWeilQPoly q g₁ P₁ → IsWeilQPoly q g₂ P₂ → IsWeilQPoly q (g₁ + g₂) (P₁ * P₂)) ∧
      (∀ q g : ℕ, 1 ≤ q → ∀ P : Polynomial ℤ,
        IsWeilQPoly q g P → P.eval 0 = (q : ℤ) ^ g)) ∧
    ((∀ q g : ℕ, 1 ≤ q → ∀ P : Polynomial ℤ, IsWeilQPoly q g P →
        Even ((P.map (Int.castRingHom ℂ)).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ)) ∧
        Even ((P.map (Int.castRingHom ℂ)).rootMultiplicity (-((Real.sqrt q : ℝ) : ℂ)))) ∧
      (∀ q : ℕ, (∀ m : ℕ, m ^ 2 ≠ q) → ∀ P : Polynomial ℤ,
        (P.map (Int.castRingHom ℂ)).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) =
          (P.map (Int.castRingHom ℂ)).rootMultiplicity (-((Real.sqrt q : ℝ) : ℂ)))) ∧
    ((∀ m k₁ k₂ : ℕ, 1 ≤ m →
        ∃ P : Polynomial ℤ,
          IsWeilQPoly (m ^ 2) (k₁ + k₂) P ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity (m : ℂ) = 2 * k₁ ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity
            ((m : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) = k₂ ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity (-(m : ℂ)) = 0) ∧
      (∀ q k₁ k₂ : ℕ, 1 ≤ q →
        ∃ P : Polynomial ℤ,
          IsWeilQPoly q (2 * k₁ + 2 * k₂) P ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) = 2 * k₁ ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity
            (((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) = k₂) ∧
      (∀ q : ℕ, 1 ≤ q → (∀ m : ℕ, m ^ 2 ≠ q) → ∀ P : Polynomial ℤ,
        (P.map (Int.castRingHom ℂ)).rootMultiplicity
            (((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) =
          (P.map (Int.castRingHom ℂ)).rootMultiplicity
            (-(((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))))) := by
  sorry

end OMA.S_mo_363142
