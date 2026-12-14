import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Deciding Positivity of Real Cyclotomic Numbers via Sturm-Tarski Sequences (mo-303763)

Given a fixed root of unity `zeta n = exp (2 * pi * I / n)` and a rational polynomial `f : ℚ[X]`
whose value `x = aeval (zeta n) f` is real, we formalize the exact algebraic decision procedure
(Basu-Pollack-Roy / Michel Coste, Theorem 1.5) reducing positivity of `x` to rational evaluation
of a modified Sturm-Tarski remainder sequence at the endpoints of a rational isolating interval
for `psi n = zeta n + (zeta n)⁻¹ = 2 * cos (2 * pi / n)`.
-/

open scoped Polynomial

namespace OMA.S_mo_303763

/-- Auxiliary Euclidean negative-remainder sequence with structural fuel. -/
noncomputable def sturmAux {F : Type*} [Field F] [DecidableEq F] :
    ℕ → F[X] → F[X] → List F[X]
  | 0, P, _ => [P]
  | fuel + 1, P, Q =>
      if Q = 0 then [P]
      else P :: sturmAux fuel Q (-(P % Q))

/-- The negative-remainder Sturm sequence starting from `(P, Q)`. -/
noncomputable def sturmSeq {F : Type*} [Field F] [DecidableEq F] (P Q : F[X]) : List F[X] :=
  sturmAux (Q.natDegree + 2) P Q

/-- Helper counting sign changes after a known nonzero element `prev`. -/
def signVariationsAux {F : Type*} [LinearOrder F] [Zero F] : F → List F → ℕ
  | _, [] => 0
  | prev, x :: xs =>
      if x = 0 then signVariationsAux prev xs
      else (if (prev < 0 ∧ 0 < x) ∨ (0 < prev ∧ x < 0) then 1 else 0) +
        signVariationsAux x xs

/-- Number of sign variations in a list of elements of a linearly ordered type with `0`
(ignoring zeros). -/
def signVariations {F : Type*} [LinearOrder F] [Zero F] : List F → ℕ
  | [] => 0
  | x :: xs =>
      if x = 0 then signVariations xs
      else signVariationsAux x xs

/-- Number of sign variations of the Sturm-Tarski sequence of `(P, P' * Q)` evaluated at `x`. -/
noncomputable def sturmVariations {F : Type*} [Field F] [LinearOrder F]
    (P Q : F[X]) (x : F) : ℕ :=
  signVariations ((sturmSeq P (Polynomial.derivative P * Q)).map fun f => f.eval x)

/-- The Sturm-Tarski index `v_{P,Q}(a) - v_{P,Q}(b)` in `ℤ`. -/
noncomputable def sturmTarskiIndex {F : Type*} [Field F] [LinearOrder F]
    (P Q : F[X]) (a b : F) : ℤ :=
  (sturmVariations P Q a : ℤ) - (sturmVariations P Q b : ℤ)

/-- The standard primitive `n`-th root of unity `exp (2 * pi * I / n)` in `ℂ`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- The maximal real cyclotomic generator `2 * cos (2 * pi / n)` in `ℝ`. -/
noncomputable def psi (n : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi / (n : ℝ))

/-- Explicit rational polynomial in `psi n` representing the real part of `aeval (zeta n) f`
via Chebyshev polynomials `T_k(t / 2)`. -/
noncomputable def realCyclotomicPoly (f : ℚ[X]) : ℚ[X] :=
  f.sum fun k c =>
    Polynomial.C c *
      (Polynomial.Chebyshev.T ℚ (k : ℤ)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)

/-- Predicate asserting that `α : ℝ` is the unique real root of `P : ℚ[X]` in the open interval
`(a, b)` with rational endpoints `a < b` that are not roots of `P`. -/
def IsIsolatingInterval (P : ℚ[X]) (a b : ℚ) (α : ℝ) : Prop :=
  a < b ∧
  P.eval a ≠ 0 ∧
  P.eval b ≠ 0 ∧
  (a : ℝ) < α ∧
  α < (b : ℝ) ∧
  Polynomial.aeval α P = 0 ∧
  ∀ r : ℝ, (a : ℝ) < r → r < (b : ℝ) → Polynomial.aeval r P = 0 → r = α

theorem main :
    -- Part 1: General Sturm-Tarski Theorem (Basu-Pollack-Roy / Coste Theorem 1.5) over ℝ
    (∀ (P Q : ℝ[X]) (a b : ℝ),
      P ≠ 0 → a < b → P.eval a ≠ 0 → P.eval b ≠ 0 →
      sturmTarskiIndex P Q a b =
        ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ 0 < Q.eval c).card : ℤ) -
        ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ Q.eval c < 0).card : ℤ)) ∧
    -- Part 2: Exact rational sign decision for any isolated real algebraic number
    (∀ (P Q : ℚ[X]) (a b : ℚ) (α : ℝ),
      P ≠ 0 → IsIsolatingInterval P a b α →
      (0 < Polynomial.aeval α Q ↔ sturmTarskiIndex P Q a b = 1) ∧
      (Polynomial.aeval α Q < 0 ↔ sturmTarskiIndex P Q a b = -1) ∧
      (Polynomial.aeval α Q = 0 ↔ sturmTarskiIndex P Q a b = 0)) ∧
    -- Part 3: Constructive Chebyshev reduction of real cyclotomic numbers to ℚ[psi n]
    (∀ n : ℕ, 1 ≤ n →
      zeta n + (zeta n)⁻¹ = (psi n : ℂ) ∧
      ∀ f : ℚ[X],
        (Polynomial.aeval (zeta n) f).re = Polynomial.aeval (psi n) (realCyclotomicPoly f) ∧
        ((Polynomial.aeval (zeta n) f).im = 0 →
          Polynomial.aeval (zeta n) f = (Polynomial.aeval (psi n) (realCyclotomicPoly f) : ℂ))) ∧
    -- Part 4: Algebraic isolation and exact Sturm-Tarski positivity decision for all ℚ[zeta n]
    (∀ n : ℕ, 1 ≤ n →
      minpoly ℚ (psi n) ≠ 0 ∧
      (∃ a b : ℚ, IsIsolatingInterval (minpoly ℚ (psi n)) a b (psi n)) ∧
      ∀ (a b : ℚ), IsIsolatingInterval (minpoly ℚ (psi n)) a b (psi n) →
        ∀ f : ℚ[X], (Polynomial.aeval (zeta n) f).im = 0 →
          (0 < (Polynomial.aeval (zeta n) f).re ↔
            sturmTarskiIndex (minpoly ℚ (psi n)) (realCyclotomicPoly f) a b = 1)) ∧
    -- Part 5: Explicit cyclotomic witnesses in ℚ[zeta 5] and ℚ[zeta 7]
    (let P5 : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X - 1
     let f5pos : ℚ[X] := Polynomial.X + Polynomial.X ^ 4 - Polynomial.C (1 / 2)
     let f5neg : ℚ[X] := Polynomial.X + Polynomial.X ^ 4 - 1
     let P7 : ℚ[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1
     let f7pos : ℚ[X] := Polynomial.X + Polynomial.X ^ 6 - Polynomial.C (6 / 5)
     IsIsolatingInterval P5 0 1 (psi 5) ∧
     (Polynomial.aeval (zeta 5) f5pos).im = 0 ∧
     sturmTarskiIndex P5 (realCyclotomicPoly f5pos) 0 1 = 1 ∧
     0 < (Polynomial.aeval (zeta 5) f5pos).re ∧
     (Polynomial.aeval (zeta 5) f5neg).im = 0 ∧
     sturmTarskiIndex P5 (realCyclotomicPoly f5neg) 0 1 = -1 ∧
     (Polynomial.aeval (zeta 5) f5neg).re < 0 ∧
     IsIsolatingInterval P7 1 2 (psi 7) ∧
     (Polynomial.aeval (zeta 7) f7pos).im = 0 ∧
     sturmTarskiIndex P7 (realCyclotomicPoly f7pos) 1 2 = 1 ∧
     0 < (Polynomial.aeval (zeta 7) f7pos).re) := by
  sorry

end OMA.S_mo_303763
