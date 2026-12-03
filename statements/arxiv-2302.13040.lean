import Mathlib

/-!
# Spectral optimization for Dirac right triangles

Source: https://arxiv.org/html/2302.13040, Conjecture 2.

Equation (4) expresses the square of the eigenvalue by a Rayleigh quotient.
Lemma 1 allows the infimum to be taken over smooth compactly supported
spinors away from the vertices satisfying the three edge conditions in (5).
-/

namespace OMA.S_arxiv_2302_13040

open MeasureTheory

abbrev Plane := ℝ × ℝ
abbrev Component := Plane → ℂ

def triangle (a b : ℝ) : Set Plane :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 / a + x.2 / b < 1}

def Core (a b : ℝ) (u v : Component) : Prop :=
  ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ HasCompactSupport u ∧ HasCompactSupport v ∧
    Disjoint (tsupport u ∪ tsupport v) ({(0, 0), (a, 0), (0, b)} : Set Plane) ∧
    (∀ x ∈ Set.Ioo 0 a, v (x, 0) = u (x, 0)) ∧
    (∀ y ∈ Set.Ioo 0 b, v (0, y) = -Complex.I * u (0, y)) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      let x := (a * (1 - t), b * t)
      v x = (((-a : ℝ) : ℂ) + (b : ℂ) * Complex.I) /
        (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) * u x

noncomputable def massNormSq (a b : ℝ) (u v : Component) : ℝ :=
  ∫ x in triangle a b, ‖u x‖ ^ 2 + ‖v x‖ ^ 2

noncomputable def diracNormSq (m a b : ℝ) (u v : Component) : ℝ :=
  ∫ x in triangle a b,
    ‖(m : ℂ) * u x - Complex.I *
      (fderiv ℝ v x (1, 0) - Complex.I * fderiv ℝ v x (0, 1))‖ ^ 2 +
    ‖-(m : ℂ) * v x - Complex.I *
      (fderiv ℝ u x (1, 0) + Complex.I * fderiv ℝ u x (0, 1))‖ ^ 2

noncomputable def eigenvalueSq (m a b : ℝ) : ℝ :=
  sInf {r | ∃ u v : Component, Core a b u v ∧ 0 < massNormSq a b u v ∧
    r = diracNormSq m a b u v / massNormSq a b u v}

theorem main :
    ∀ m a b k : ℝ, 0 ≤ m → 0 < a → 0 < b → 0 < k →
      (a * b = k ^ 2 → eigenvalueSq m k k ≤ eigenvalueSq m a b) ∧
      (a + b + Real.sqrt (a ^ 2 + b ^ 2) = (2 + Real.sqrt 2) * k →
        eigenvalueSq m k k ≤ eigenvalueSq m a b) := by
  sorry

end OMA.S_arxiv_2302_13040
