import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic

/-!
# MathOverflow 69822: Rational maps whose complex conjugate equals a PGL conjugate

Following Joseph Silverman's question on rational maps `f ∈ ℂ(z)` whose complex conjugate `f̄`
equals a `PGL₂(ℂ)`-conjugate `L ∘ f ∘ L⁻¹` while `f` is not `PGL₂(ℂ)`-conjugate to any map in
`ℝ(z)` (field of moduli `ℝ`, not a field of definition), we formalize:
1. **Linear fractional (`PGL₂(ℂ)`) action and the antipodal Brauer obstruction**:
   - `mobius A z = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)` satisfies identity, composition,
     and scalar invariance.
   - The antipodal involution `antipodalMat = !![0, -1; 1, 0]` (`J(z) = -1/z`) admits no real
     descent coboundary: there is no invertible `A : Units (Matrix (Fin 2) (Fin 2) ℂ)` and
     scalar `c : ℂ` with `A.1 = c • (A.1.map (starRingEnd ℂ) * antipodalMat)`.
2. **Silverman's polynomial descent theorem (all degrees `d ≥ 1`)**:
   - For every polynomial `P : Polynomial ℂ` of degree `≥ 1`, if `conjPoly P = affineConj a b P`
     for some `a ≠ 0, b : ℂ`, then there exist `α ≠ 0, β : ℂ` such that `affineConj α β P` has
     all real coefficients (`∀ k, ((affineConj α β P).coeff k).im = 0`).
3. **Exact odd-degree dichotomy for antipodal (`J`-equivariant) rational maps (all degrees `d`)**:
   - For every odd degree `d` (`d % 2 = 1`) and every `P : Polynomial ℂ` with `P.natDegree ≤ d`,
     setting `Q := antipodalPartner d P` yields `conjPoly Q = revNeg d P`,
     `conjPoly P = -revNeg d Q`, and pointwise
     `(conjPoly P).eval z / (conjPoly Q).eval z = mobius antipodalMat (P.eval (-z⁻¹) / Q.eval (-z⁻¹))`
     whenever `z ≠ 0`, `P.eval (-z⁻¹) ≠ 0`, and `Q.eval (-z⁻¹) ≠ 0`.
   - For every even degree `d` (`d % 2 = 0`), the antipodal equivariance system
     `conjPoly Q = Polynomial.C λ * revNeg d P` and `conjPoly P = Polynomial.C (-λ) * revNeg d Q`
     has no nonzero solution `(P, Q)`.
-/

namespace OMA.S_mo_69822

/-- Complex conjugation applied coefficientwise to a complex polynomial. -/
noncomputable def conjPoly (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

/-- Affine conjugation `L ∘ P ∘ L⁻¹` of a polynomial `P` by `L(z) = a * z + b`. -/
noncomputable def affineConj (a b : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C a * P.comp (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)) + Polynomial.C b

/-- Linear fractional (Möbius) transformation associated to a `2 × 2` complex matrix. -/
noncomputable def mobius (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)

/-- The antipodal involution matrix `J = !![0, -1; 1, 0]` representing `z ↦ -1/z`. -/
def antipodalMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

/-- The degree-`d` reciprocal-negation polynomial representing `z^d * P(-1/z)`. -/
noncomputable def revNeg (d : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (d + 1), ((-1 : ℂ) ^ (d - m) * P.coeff (d - m)) • Polynomial.X ^ m

/-- The antipodal partner polynomial `Q` pairing with `P` in degree `d`. -/
noncomputable def antipodalPartner (d : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (d + 1),
    ((-1 : ℂ) ^ (m + 1) * starRingEnd ℂ (P.coeff (d - m))) • Polynomial.X ^ m

theorem main :
    ((∀ z : ℂ, mobius 1 z = z) ∧
      (∀ (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ),
        c ≠ 0 → mobius (c • A) z = mobius A z) ∧
      (∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ),
        B 1 0 * z + B 1 1 ≠ 0 → mobius (A * B) z = mobius A (mobius B z)) ∧
      (∀ (A : Units (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℂ),
        A.1 ≠ c • (A.1.map (starRingEnd ℂ) * antipodalMat))) ∧
    (∀ (P : Polynomial ℂ) (a b : ℂ),
      1 ≤ P.natDegree → a ≠ 0 → conjPoly P = affineConj a b P →
      ∃ (α β : ℂ), α ≠ 0 ∧ ∀ k : ℕ, ((affineConj α β P).coeff k).im = 0) ∧
    (∀ (d : ℕ) (P : Polynomial ℂ),
      d % 2 = 1 → P.natDegree ≤ d →
      let Q := antipodalPartner d P
      conjPoly Q = revNeg d P ∧
      conjPoly P = -revNeg d Q ∧
      ∀ z : ℂ, z ≠ 0 → P.eval (-z⁻¹) ≠ 0 → Q.eval (-z⁻¹) ≠ 0 →
        (conjPoly P).eval z / (conjPoly Q).eval z =
          mobius antipodalMat (P.eval (-z⁻¹) / Q.eval (-z⁻¹))) ∧
    (∀ (d : ℕ) (P Q : Polynomial ℂ) (lam : ℂ),
      d % 2 = 0 →
      conjPoly Q = Polynomial.C lam * revNeg d P →
      conjPoly P = Polynomial.C (-lam) * revNeg d Q →
      P = 0 ∧ Q = 0) := by
  sorry

end OMA.S_mo_69822
