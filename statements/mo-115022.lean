import Mathlib

/-!
# An extension of the Selberg class

Source: https://mathoverflow.net/questions/115022
Credit: MathOverflow user rlo

The question modifies the gamma-factor part of the Selberg-class axioms by allowing rational,
possibly negative, powers of the gamma factors. It asks whether every function satisfying these
apparently weaker axioms is nevertheless in the ordinary Selberg class.

## Conventions

The post invokes the standard Selberg-class axioms without repeating all of them. The definitions
below give a self-contained interpretation:

* a Dirichlet series is represented by coefficients `a : ℕ → ℂ` with `a 0 = 0`, normalized by
  `a 1 = 1`, absolutely summable for `1 < Re s`, and satisfying the Ramanujan bound
  `a n = O_ε(n^ε)`;
* the Euler-product axiom is stated in its standard logarithmic form: `log L` has a Dirichlet
  series supported on prime powers whose coefficients have power-saving growth;
* the completed function is `Λ(s) = L(s) Q^s ∏ Γ(λⱼs + μⱼ)^(aⱼ)`. Since non-integral powers are
  multivalued, the data include a branch of each powered gamma factor; if `aⱼ = num/den` in lowest
  terms, the branch satisfies `powerⱼ(s)^den = Γ(λⱼs + μⱼ)^num` and is analytic on the slit domain;
* the horizontal cut at height `y` is `{s | Im s = y ∧ Re s ≤ 1/2}`. A possible simple pole at
  `1` is expressed by analyticity of `(s - 1)L(s)` on the slit domain;
* following the functional equation displayed in the post, `overline{Λ}(s)` is interpreted as
  the Schwarz-reflected function `star (Λ(star s))`;
* the ordinary Selberg class means the same package with all gamma exponents equal to positive
  natural numbers, no branch cuts, and finite-order growth after multiplication by `(s - 1)`.
  Splitting repeated integer powers into separate factors shows that the integer-power formulation
  is equivalent to the usual formulation.
-/

namespace OMA.S_mo_115022

/-- Data for the archimedean and gamma-factor part of a functional equation. -/
structure GammaFactorData where
  /-- The number of gamma factors. -/
  length : ℕ
  /-- The rational power attached to each gamma factor. -/
  exponent : Fin length → ℚ
  /-- The positive real dilation parameter in each gamma factor. -/
  lambda : Fin length → ℝ
  /-- The additive complex parameter in each gamma factor. -/
  mu : Fin length → ℂ
  /-- A chosen branch of the corresponding rational power of each gamma factor. -/
  gammaPower : Fin length → ℂ → ℂ
  /-- The positive real exponential factor `Q^s`. -/
  Q : ℝ
  /-- The root of unity occurring in the functional equation. -/
  epsilon : ℂ

namespace GammaFactorData

/-- Positivity and normalization hypotheses on the scalar gamma-factor parameters. -/
def scalarWellFormed (data : GammaFactorData) : Prop :=
  0 < data.Q ∧ (∀ j, 0 < data.lambda j) ∧ (∀ j, 0 ≤ (data.mu j).re) ∧ ‖data.epsilon‖ = 1

/-- The completed `L`-function attached to gamma-factor data. -/
noncomputable def completed (data : GammaFactorData) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  L s * ((data.Q : ℂ) ^ s) * ∏ j : Fin data.length, data.gammaPower j s

/-- The horizontal branch cut ending at `1/2 + I*y`. -/
def branchCut (y : ℝ) : Set ℂ :=
  {s | s.im = y ∧ s.re ≤ 1 / 2}

/-- The plane slit along the horizontal cuts determined by the imaginary parts of the `μⱼ`. -/
def slitDomain (data : GammaFactorData) : Set ℂ :=
  (Set.univ : Set ℂ) \ (⋃ j : Fin data.length, branchCut ((data.mu j).im))

/-- The region of analyticity of `L`: the slit domain except for the possible pole at `1`. -/
def analyticRegion (data : GammaFactorData) : Set ℂ :=
  slitDomain data \ {1}

/-- The pole set of the `j`th gamma factor. -/
def gammaPoleSet (data : GammaFactorData) (j : Fin data.length) : Set ℂ :=
  {s | ∃ n : ℕ, (data.lambda j : ℂ) * s + data.mu j = -(n : ℂ)}

/-- The power functions are analytic branches of the stated rational powers of the gamma factors.
If `aⱼ = num/den` in lowest terms, the branch is constrained by
`(powerⱼ(s))^den = Γ(λⱼs + μⱼ)^num` away from the poles of the gamma factor. -/
def powerBranchesCorrect (data : GammaFactorData) : Prop :=
  (∀ j : Fin data.length,
      AnalyticOn ℂ (data.gammaPower j) (slitDomain data \ gammaPoleSet data j)) ∧
    ∀ j : Fin data.length, ∀ s : ℂ,
      Complex.Gamma ((data.lambda j : ℂ) * s + data.mu j) ≠ 0 →
        (data.gammaPower j s) ^ (data.exponent j).den =
          (Complex.Gamma ((data.lambda j : ℂ) * s + data.mu j)) ^ (data.exponent j).num

/-- All well-formedness hypotheses on gamma-factor data. -/
def wellFormed (data : GammaFactorData) : Prop :=
  scalarWellFormed data ∧ powerBranchesCorrect data

end GammaFactorData

open GammaFactorData

/-- The analytic and growth properties of the Dirichlet-series part of the package. -/
def DirichletSeriesAxioms (L : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
    (∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ L s = LSeries a s) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      ‖a n‖ ≤ C * Real.rpow (n : ℝ) ε)

/-- The Selberg-class Euler-product axiom in logarithmic form: the logarithmic coefficients are
supported on prime powers and have power-saving growth. -/
def EulerProductAxiom (L : ℂ → ℂ) : Prop :=
  ∃ b : ℕ → ℂ,
    (∀ n : ℕ, ¬ IsPrimePow n → b n = 0) ∧
      (∃ θ : ℝ, θ < 1 / 2 ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        ‖b n‖ ≤ C * Real.rpow (n : ℝ) θ) ∧
      ∀ s : ℂ, 1 < s.re →
        LSeriesSummable b s ∧ Complex.exp (LSeries b s) = L s

/-- Analytic continuation with at most a simple pole at `1`, together with the functional
equation displayed in the question. -/
def FunctionalEquationAxioms (data : GammaFactorData) (L : ℂ → ℂ) : Prop :=
  AnalyticOn ℂ L (analyticRegion data) ∧
    AnalyticOn ℂ (fun s : ℂ => (s - 1) * L s) (slitDomain data) ∧
    ∀ s : ℂ, s ∈ analyticRegion data → 1 - s ∈ analyticRegion data →
      completed data L (1 - s) =
        data.epsilon * star (completed data L (star s))

/-- A package satisfying the extended Selberg-type axioms with rational gamma powers. -/
def IsExtendedSelbergElement (L : ℂ → ℂ) (a : ℕ → ℂ) (data : GammaFactorData) : Prop :=
  data.wellFormed ∧ DirichletSeriesAxioms L a ∧ EulerProductAxiom L ∧
    FunctionalEquationAxioms data L

/-- Every rational gamma exponent is in fact a positive integer. -/
def HasPositiveIntegralExponents (data : GammaFactorData) : Prop :=
  ∀ j : Fin data.length, ∃ m : ℕ, 0 < m ∧ data.exponent j = (m : ℚ)

/-- Finite-order growth for an entire complex function, in the elementary form
`‖f z‖ ≤ A exp(B ‖z‖^ρ)`. -/
def FiniteOrderGrowth (f : ℂ → ℂ) : Prop :=
  ∃ ρ A B : ℝ, 0 ≤ ρ ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.rpow ‖z‖ ρ)

/-- A package satisfying the ordinary Selberg-class gamma-factor condition. The final analytic
conjuncts record that no branch cuts remain and that multiplication by `(s - 1)` gives an entire
function of finite order. -/
def IsSelbergElement (L : ℂ → ℂ) (a : ℕ → ℂ) (data : GammaFactorData) : Prop :=
  IsExtendedSelbergElement L a data ∧ HasPositiveIntegralExponents data ∧
    AnalyticOn ℂ L (Set.univ \ {1}) ∧
    AnalyticOn ℂ (fun s : ℂ => (s - 1) * L s) Set.univ ∧
    FiniteOrderGrowth (fun s : ℂ => (s - 1) * L s)

/-- The triviality assertion asked about in the question: every extended object admits ordinary
Selberg-class gamma-factor data. The Dirichlet coefficients are kept fixed, as they are
determined by the Dirichlet series of `L` in the half-plane of absolute convergence. -/
def ExtendedSelbergClassIsTrivial : Prop :=
  ∀ L : ℂ → ℂ, ∀ a : ℕ → ℂ, ∀ data : GammaFactorData,
    IsExtendedSelbergElement L a data →
      ∃ standardData : GammaFactorData, IsSelbergElement L a standardData

/-- Must every function in the rationally extended class actually lie in the Selberg class? -/
theorem main : ExtendedSelbergClassIsTrivial := by
  sorry

end OMA.S_mo_115022
