import Mathlib

/-!
# The weighted homogeneous negative Sobolev norm on the real line

Source: Titouan Vayer, https://mathoverflow.net/questions/393272 (CC BY-SA 4.0).
Related weighted CDF formulas: Y. Mroueh, C.-L. Li, T. Sercu, A. Raj and
Y. Cheng, https://arxiv.org/abs/1711.04894. For the negative Sobolev
interpretation see Y. Mroueh, https://arxiv.org/abs/1805.06441.
Formalization: @thomasharvey94.

We use the ordinary signed-measure pairing and all locally absolutely continuous
potentials on ℝ of weighted derivative energy at most one. The tail formula
below applies to compactly supported equal-mass measures. Translation of dipoles
rules out a scalar ordinary Fourier multiplier for every positive continuous
nonconstant density. These statements concern dimension one.
-/

namespace OMA.S_mo_393272
open MeasureTheory Set Filter
open scoped Interval Topology

def sobolevValues (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : Set ℝ :=
  {z | ∃ h : ℝ → ℝ, (∀ a b, AbsolutelyContinuousOnInterval h a b) ∧
    Integrable (fun x => ρ x*(deriv h x)^2) ∧ (∫ x, ρ x*(deriv h x)^2)≤1 ∧ z=(L h)^2}

noncomputable def squaredDual (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : ℝ := sSup (sobolevValues ρ L)

def DipoleInvariant (ρ : ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, a<b → squaredDual ρ (fun h => h (b+c)-h (a+c))=squaredDual ρ (fun h => h b-h a)

noncomputable def character (x ξ : ℝ) : ℂ :=
  Complex.exp ((-(2*Real.pi*x*ξ):ℝ) * Complex.I)

noncomputable def gaussianWeight (c x : ℝ) : ℝ := c*Real.exp (-x^2/2)

noncomputable def tailDiff (μ ν : Measure ℝ) (t : ℝ) : ℝ := μ.real (Ici t)-ν.real (Ici t)

theorem main : (∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ}, a≤b →
    (∀ᵐ x ∂μ,x∈Icc a b) → (∀ᵐ x ∂ν,x∈Icc a b) → μ.real univ=ν.real univ →
    ∀ ρ k : ℝ→ℝ, (∀ x,0≤ρ x) → IntervalIntegrable k volume a b →
    (∀ x ∈ Ioc a b, ρ x*k x=1) →
    IsGreatest (sobolevValues ρ (fun h => (∫ x,h x ∂μ)-∫ x,h x ∂ν))
      (∫ t in a..b, (tailDiff μ ν t)^2*k t)) ∧
  (∀ l r a b : ℝ, l≤a → a<b → b≤r →
    squaredDual ((Icc l r).indicator (fun _ => (1:ℝ))) (fun h => h b-h a)=b-a) ∧
  (∀ ρ : ℝ→ℝ, Continuous ρ → (∀ x,0<ρ x) → (DipoleInvariant ρ ↔ ∀ x, ρ x=ρ 1)) ∧
  (∀ ρ w : ℝ→ℝ, Continuous ρ → (∀ x,0<ρ x) →
    (∀ a b : ℝ, a<b → squaredDual ρ (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2) → ∀ x,ρ x=ρ 1) ∧
  ∀ {c:ℝ}, 0<c → (∀ a b:ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
    ∫ x in a..b, Real.exp (x^2/2)/c) ∧
    ¬∃ w : ℝ→ℝ, ∀ a b : ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2 := by
  sorry

end OMA.S_mo_393272
