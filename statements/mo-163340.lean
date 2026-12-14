import Mathlib.Init

namespace OMA.S_mo_163340

/-- Bivariate integer polynomials `P(x, y) = ∑_{a, b} P a b · x^a y^b` encoding
weighted urn-history distributions. -/
abbrev BivarPoly := Nat → Nat → Int

/-- Finite sum `∑_{i = 0}^{m - 1} h i`. -/
def sumRange (m : Nat) (h : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k h + h k

/-- A two-color urn replacement matrix `M = [[α, β], [γ, δ]]` with `α, δ ≥ -1` and
`β, γ ≥ 0`, parameterized by non-negative entries `αp1 = α + 1`, `β`, `γ`, `δp1 = δ + 1`. -/
structure UrnMatrix where
  αp1 : Nat
  β : Nat
  γ : Nat
  δp1 : Nat

/-- Balance condition with step increment `s : Nat`:
`α + β = s` and `γ + δ = s`, i.e., `αp1 + β = s + 1` and `γ + δp1 = s + 1`. -/
def isBalanced (M : UrnMatrix) (s : Nat) : Prop :=
  M.αp1 + M.β = s + 1 ∧ M.γ + M.δp1 = s + 1

/-- Flajolet's homogeneous linear differential operator
`D_M(P) = x^{α+1} y^β ∂_x P + x^γ y^{δ+1} ∂_y P` acting on `BivarPoly`. -/
def urnStep (M : UrnMatrix) (P : BivarPoly) : BivarPoly :=
  fun a b =>
    (if M.αp1 ≤ a + 1 ∧ M.β ≤ b then
      ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (b - M.β)
     else 0) +
    (if M.γ ≤ a ∧ M.δp1 ≤ b + 1 then
      ((b + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (b + 1 - M.δp1)
     else 0)

/-- Initial monomial `x^{a0} y^{b0}` representing an urn starting with `(a0, b0)` balls. -/
def initUrn (a0 b0 : Nat) : BivarPoly :=
  fun a b => if a = a0 ∧ b = b0 then 1 else 0

/-- `n`-step urn history polynomial `D_M^n(x^{a0} y^{b0})`. -/
def urnHist (M : UrnMatrix) (a0 b0 : Nat) : Nat → BivarPoly
  | 0 => initUrn a0 b0
  | n + 1 => urnStep M (urnHist M a0 b0 n)

/-- Homogeneity of total degree `d`: `P a b = 0` whenever `a + b ≠ d`. -/
def isHomog (d : Nat) (P : BivarPoly) : Prop :=
  ∀ a b : Nat, a + b ≠ d → P a b = 0

/-- Total number of histories of a degree-`d` homogeneous polynomial: `∑_{a = 0}^d P(a, d - a)`. -/
def totalMass (d : Nat) (P : BivarPoly) : Int :=
  sumRange (d + 1) (fun a => P a (d - a))

/-- First red-ball moment of a degree-`d` homogeneous polynomial: `∑_{a = 0}^d a · P(a, d - a)`. -/
def redMoment (d : Nat) (P : BivarPoly) : Int :=
  sumRange (d + 1) (fun a => (a : Int) * P a (d - a))

/-- Generalized rising factorial `∏_{j = 0}^{n - 1} (t0 + j · s)`. -/
def risingStep (t0 s : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => ((t0 + n * s : Nat) : Int) * risingStep t0 s n

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Standard Pólya–Eggenberger urn `M = [[1, 0], [0, 1]]` (`s = 1`). -/
def polyaUrn : UrnMatrix := { αp1 := 2, β := 0, γ := 0, δp1 := 2 }

/-- Ehrenfest diffusion urn `M = [[-1, 1], [1, -1]]` (`s = 0`). -/
def ehrenfestUrn : UrnMatrix := { αp1 := 0, β := 1, γ := 1, δp1 := 0 }

/-- Friedman urn `M = [[0, 1], [1, 0]]` (`s = 1`). -/
def friedmanUrn : UrnMatrix := { αp1 := 1, β := 1, γ := 1, δp1 := 1 }

/-- Flajolet's analytic urn theory for balanced two-color urn models:
1. Homogeneity and total-history law: for any balanced urn `M` of balance `s`,
   `urnHist M a0 b0 n` is homogeneous of degree `a0 + b0 + n * s`, and its total history count
   equals the exact rising factorial `∏_{j = 0}^{n - 1} (a0 + b0 + j * s)`.
2. Exact first-moment dynamics: for any balanced urn `M` of balance `s` and any degree-`d`
   homogeneous `P`,
   `redMoment (d + s) (urnStep M P) = (d + α - γ) * redMoment d P + γ * d * totalMass d P`,
   where `α = (M.αp1 : Int) - 1`.
3. Exact closed-form solution for the Pólya–Eggenberger urn: for all `a0, b0, n` and `k ≤ n`,
   `urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) = binom n k * risingStep a0 1 k * risingStep b0 1 (n - k)`;
   in particular, starting from `(1, 1)` yields the exact uniform distribution `n!` on all `0 ≤ k ≤ n`.
4. Exact closed-form mean decay for the Ehrenfest diffusion urn (`s = 0`, `d = a0 + b0`):
   `totalMass d (urnHist ehrenfestUrn a0 b0 n) = (d : Int) ^ n` and
   `2 * redMoment d (urnHist ehrenfestUrn a0 b0 n) - (d : Int) * totalMass d (urnHist ehrenfestUrn a0 b0 n) =
     ((d : Int) - 2) ^ n * (2 * (a0 : Int) - (d : Int))`.
5. Concrete Friedman urn witness starting from `(1, 0)`: exact step-3 and step-4 history
   polynomial coefficients, total mass `6` and `24`, and first red-ball moments. -/
theorem main :
    (∀ (M : UrnMatrix) (s a0 b0 n : Nat),
      isBalanced M s →
      isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) ∧
      totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n)
    ∧ (∀ (M : UrnMatrix) (s d : Nat) (P : BivarPoly),
        isBalanced M s → isHomog d P →
        redMoment (d + s) (urnStep M P) =
          ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
            (M.γ : Int) * (d : Int) * totalMass d P)
    ∧ (∀ (a0 b0 n k : Nat), k ≤ n →
        urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) =
          binom n k * risingStep a0 1 k * risingStep b0 1 (n - k))
    ∧ (∀ (n k : Nat), k ≤ n →
        urnHist polyaUrn 1 1 n (1 + k) (1 + (n - k)) = risingStep 1 1 n)
    ∧ (∀ (a0 b0 n : Nat),
        let d := a0 + b0
        let P := urnHist ehrenfestUrn a0 b0 n
        totalMass d P = (d : Int) ^ n ∧
        2 * redMoment d P - (d : Int) * totalMass d P =
          ((d : Int) - 2) ^ n * (2 * (a0 : Int) - (d : Int)))
    ∧ (totalMass 4 (urnHist friedmanUrn 1 0 3) = 6 ∧
       urnHist friedmanUrn 1 0 3 1 3 = 1 ∧
       urnHist friedmanUrn 1 0 3 2 2 = 4 ∧
       urnHist friedmanUrn 1 0 3 3 1 = 1 ∧
       redMoment 4 (urnHist friedmanUrn 1 0 3) = 12 ∧
       totalMass 5 (urnHist friedmanUrn 1 0 4) = 24 ∧
       redMoment 5 (urnHist friedmanUrn 1 0 4) = 60) := by
  sorry

end OMA.S_mo_163340
