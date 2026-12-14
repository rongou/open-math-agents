import Mathlib

/-!
# Approximation in fractional Sobolev space

Source: https://mathoverflow.net/questions/365847
Credit: @Eloitor

We use the integral in the question throughout its stated range. For 0 < s < 1
this includes the critical case s p = 1 with p > 1. See Dyda and Kijaczko,
arXiv:2104.08953, Theorem 2 and Example 14, for bounded Lipschitz domains.
The question imposes no boundedness or connectedness assumption.

The range also includes p = s = 1. On a ball, finiteness of the displayed
double integral then forces a function to be constant almost everywhere
(Brezis, How to recognize constant functions, Proposition 1). Thus only the
zero test function has finite energy there, and it cannot approximate 1.
The equivalence below puts the universal quantifier over open sets inside
the left side, so failure at this endpoint only requires a counterexample.
-/

namespace OMA.S_mo_365847

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- At each boundary point the open set is locally above a Lipschitz graph.
The unit vector v is vertical. The argument of g is the orthogonal projection
of x - a onto the horizontal hyperplane, so only values there matter. -/
def HasLipschitzBoundary (Ω : Opens (Space d)) : Prop :=
  ∀ a ∈ frontier (Ω : Set (Space d)),
    ∃ (v : Space d) (r : ℝ) (L : ℝ≥0) (g : Space d → ℝ),
      ‖v‖ = 1 ∧ 0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      ∀ x ∈ Metric.ball a r,
        x ∈ Ω ↔ g (x - a - ⟪x - a, v⟫ • v) < ⟪x - a, v⟫

/-- The p-th power of the Gagliardo seminorm, allowing infinite values.
The integrand is zero on the diagonal by the convention for 0 / 0. -/
noncomputable def seminormPow (Ω : Opens (Space d)) (s p : ℝ) (u : Space d → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x in (Ω : Set (Space d)), ∫⁻ y in (Ω : Set (Space d)),
    ENNReal.ofReal (|u x - u y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p))

/-- Representatives are defined on the ambient space and measured only on Ω. -/
def MemW (Ω : Opens (Space d)) (s p : ℝ) (u : Space d → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space d))) ∧
    seminormPow Ω s p u < ⊤

/-- We compare the p-th power of the full norm with an arbitrary positive
tolerance. TestFunction at order ⊤ gives smooth functions supported compactly in Ω. -/
def TestFunctionsDense (Ω : Opens (Space d)) (s p : ℝ) : Prop :=
  ∀ u : Space d → ℝ, MemW Ω s p u →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ φ : TestFunction Ω ℝ ⊤, MemW Ω s p φ ∧
        (∫⁻ x in (Ω : Set (Space d)), ENNReal.ofReal (|u x - φ x| ^ p)) +
          seminormPow Ω s p (fun x => u x - φ x) < ε

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (p s : ℝ), 1 ≤ p → 0 < s → s ≤ 1 / p →
      ((∀ Ω : Opens (Space d), HasLipschitzBoundary Ω → TestFunctionsDense Ω s p) ↔
        s < 1) := by
  sorry

end OMA.S_mo_365847

