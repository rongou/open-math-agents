import Mathlib

/-!
# Invariant Analytic Jordan Curves of Rational Functions Intersecting the Julia Set

Problem: `mo-116040`
Reference: https://mathoverflow.net/questions/116040

Question: Can a rational function `f` of degree at least `2` on the Riemann sphere map an
invariant real-analytic Jordan curve `γ`, which intersects the Julia set `J(f)` and is not
a circle, onto itself homeomorphically?
-/

namespace OMA.S_mo_116040

/-- The chordal metric on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def chordalDist : OnePoint ℂ → OnePoint ℂ → ℝ
  | some z, some w =>
      2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))
  | some z, none => 2 / Real.sqrt (1 + ‖z‖ ^ 2)
  | none, some w => 2 / Real.sqrt (1 + ‖w‖ ^ 2)
  | none, none => 0

/-- Evaluation of the rational function `P / Q` on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def evalRat (P Q : Polynomial ℂ) : OnePoint ℂ → OnePoint ℂ
  | some z => if Q.eval z = 0 then none else some (P.eval z / Q.eval z)
  | none =>
      if Q.natDegree < P.natDegree then none
      else if P.natDegree = Q.natDegree then some (P.leadingCoeff / Q.leadingCoeff)
      else some 0

/-- A point `z` lies in the Fatou set of `f : OnePoint ℂ → OnePoint ℂ` if the family of
iterates `{f^[n]}` is equicontinuous at `z` with respect to the chordal metric. -/
def InFatouSet (f : OnePoint ℂ → OnePoint ℂ) (z : OnePoint ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w : OnePoint ℂ,
    chordalDist z w < δ → ∀ n : ℕ, chordalDist (f^[n] z) (f^[n] w) < ε

/-- The Julia set `J(f)` is the complement of the Fatou set on the Riemann sphere. -/
def InJuliaSet (f : OnePoint ℂ → OnePoint ℂ) (z : OnePoint ℂ) : Prop :=
  ¬ InFatouSet f z

/-- A `1`-periodic regular real-analytic Jordan curve `γ : ℝ → ℂ` (after moving a point
omitted by the curve to `∞` via a Möbius transformation). -/
def IsAnalyticJordanCurve (γ : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ γ Set.univ ∧
  (∀ t : ℝ, γ (t + 1) = γ t) ∧
  Set.InjOn γ (Set.Ico 0 1) ∧
  (∀ t : ℝ, deriv γ t ≠ 0)

/-- A subset of `ℂ` is a Euclidean circle. -/
def IsCircle (S : Set ℂ) : Prop :=
  ∃ (c : ℂ) (r : ℝ), 0 < r ∧ S = {z : ℂ | ‖z - c‖ = r}

theorem main :
    ∃ (P Q : Polynomial ℂ) (γ : ℝ → ℂ),
      IsCoprime P Q ∧
      2 ≤ max P.natDegree Q.natDegree ∧
      IsAnalyticJordanCurve γ ∧
      ¬ IsCircle (Set.range γ) ∧
      Set.BijOn (evalRat P Q) (some '' Set.range γ) (some '' Set.range γ) ∧
      ∃ t : ℝ, InJuliaSet (evalRat P Q) (some (γ t)) := by
  sorry

end OMA.S_mo_116040
