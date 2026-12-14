import Mathlib

/-!
# Inclusion in Hardy-Smirnov spaces for the analytic continuation of a Cauchy-Type integral with a continuous boundary function

Source: https://mathoverflow.net/questions/476585
Credit: @bufoproover

Let `D` be a bounded simply connected plane domain with rectifiable Jordan
boundary `C = ∂D`. Take distinct points `P₁` and `P₂` on `C`. An oriented
analytic crosscut `Γ` joins them: it is the image of `(0, 1)` under an injective
continuous path `γ : [0, 1] → ℂ` from `P₁` to `P₂`, real analytic with nonzero
derivative on `(0, 1)`. Write `K = Γ ∪ {P₁, P₂}`. The complement `D \ Γ` is the
disjoint union of bounded simply connected domains `A` and `B`, both with `Γ`
in their boundaries. At each interior parameter, sufficiently small steps
from `γ(t)` in the direction `i γ'(t)` lie in `A`, and steps in the opposite
direction lie in `B`.

For a complex function `g` continuous on `K`, let `F_B(z)` for `z ∈ B` be
`(2πi)⁻¹ ∫_Γ g(ζ)/(ζ - z) dζ`, integrated from `P₁` toward `P₂`. The integral
on the open arc is read as the limit of the integrals over the subpaths
with `0 < a < b < 1`, as `a` tends to `0` and `b` tends to `1` independently.
Only the restrictions of `g` to `K` and `F_B` to `B` matter.

For real `p > 0`, a holomorphic function `H` on a bounded simply connected
domain `Ω` belongs to `E^p(Ω)` if, for a conformal bijection `φ` from the open
unit disk onto `Ω`, the function `(H ∘ φ) (φ')^(1/p)` is in `H^p` of the disk.
Equivalently, the normalized angular means of `|H(φ(w))|^p |φ'(w)|` over
`|w| = r` are bounded uniformly for `0 < r < 1`. This uses the modulus of
the holomorphic power and does not depend on its branch.

Suppose `F_B ∈ E^p(B)` for every real `0 < p < 1`. Let `A₀` be a bounded
simply connected subdomain of `A` with Jordan boundary, with `K ⊆ ∂A₀`
and `∂A₀ \ K ⊆ A`. A Jordan curve is a continuous injective image of the
unit circle; rectifiability means finite total variation over one turn.
No rectifiability is required of `∂A₀`. If `F` is holomorphic on `D` and
agrees with `F_B` on `B`, the conjectured conclusion is that its restriction
to `A₀` belongs to `E^p(A₀)` for every real `0 < p < 1`.
-/

namespace OMA.S_mo_476585

open Set MeasureTheory

def IsBoundedSimplyConnectedDomain (U : Set ℂ) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ SimplyConnectedSpace ↥U

def IsJordanCurve (C : Set ℂ) : Prop :=
  ∃ c : Circle → ℂ, Continuous c ∧ Function.Injective c ∧ Set.range c = C

def IsRectifiableJordanCurve (C : Set ℂ) : Prop :=
  ∃ c : Circle → ℂ,
    Continuous c ∧ Function.Injective c ∧ Set.range c = C ∧
      BoundedVariationOn (fun θ : ℝ => c (Circle.exp θ)) (Icc 0 (2 * Real.pi))

def HasCauchyIntegral {P₁ P₂ : ℂ} (γ : Path P₁ P₂) (g : ℂ → ℂ)
    (z value : ℂ) : Prop :=
  Filter.Tendsto
    (fun ab : ℝ × ℝ =>
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)⁻¹ *
        curveIntegral
          (fun ζ : ℂ => (g ζ / (ζ - z)) • ContinuousLinearMap.id ℂ ℂ)
          ((Path.segment ab.1 ab.2).map γ.extend.continuous))
    (nhdsWithin ((0 : ℝ), (1 : ℝ))
      {ab : ℝ × ℝ | 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < 1})
    (nhds value)

def HardySmirnov (p : ℝ) (U : Set ℂ) (H : ℂ → ℂ) : Prop :=
  let disk : Set ℂ := Metric.ball (0 : ℂ) 1
  0 < p ∧ DifferentiableOn ℂ H U ∧
    ∃ φ : ℂ → ℂ,
      Set.BijOn φ disk U ∧ DifferentiableOn ℂ φ disk ∧
      (∀ w ∈ disk, deriv φ w ≠ 0) ∧
      ∃ M : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
        Real.circleAverage (fun w : ℂ => Real.rpow ‖H (φ w)‖ p * ‖deriv φ w‖) 0 r ≤ M

theorem main :
    ∀ (D A B : Set ℂ) (P₁ P₂ : ℂ) (γ : Path P₁ P₂),
      let Γ : Set ℂ := (γ.extend : ℝ → ℂ) '' Ioo (0 : ℝ) 1
      let K : Set ℂ := Γ ∪ {P₁, P₂}
      IsBoundedSimplyConnectedDomain D →
      IsRectifiableJordanCurve (frontier D) →
      P₁ ∈ frontier D → P₂ ∈ frontier D → P₁ ≠ P₂ →
      Set.InjOn (γ.extend : ℝ → ℂ) (Icc (0 : ℝ) 1) →
      AnalyticOnNhd ℝ (γ.extend : ℝ → ℂ) (Ioo (0 : ℝ) 1) →
      Γ ⊆ D →
      IsBoundedSimplyConnectedDomain A →
      IsBoundedSimplyConnectedDomain B →
      Disjoint A B → D \ Γ = A ∪ B →
      Γ ⊆ frontier A → Γ ⊆ frontier B →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        let n := Complex.I * deriv (γ.extend : ℝ → ℂ) t
        n ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (0 : ℝ) ε,
          γ.extend t + (s : ℂ) * n ∈ A ∧ γ.extend t - (s : ℂ) * n ∈ B) →
      ∀ (g F_B : ℂ → ℂ),
        ContinuousOn g K →
        (∀ z ∈ B, HasCauchyIntegral γ g z (F_B z)) →
        (∀ p : ℝ, 0 < p → p < 1 → HardySmirnov p B F_B) →
        ∀ A₀ : Set ℂ,
          A₀ ⊆ A →
          IsBoundedSimplyConnectedDomain A₀ →
          IsJordanCurve (frontier A₀) →
          K ⊆ frontier A₀ →
          frontier A₀ \ K ⊆ A →
          ∀ F : ℂ → ℂ,
            DifferentiableOn ℂ F D →
            Set.EqOn F F_B B →
            ∀ p : ℝ, 0 < p → p < 1 → HardySmirnov p A₀ F := by
  sorry

end OMA.S_mo_476585
