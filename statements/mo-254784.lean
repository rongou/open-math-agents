import Mathlib
/-! # Metric dependence of the rolled-up kernel
https://mathoverflow.net/questions/254784

Use Fourier coordinates on the circle of period 2π. Smooth complex sections of the trivial line are rapidly decreasing sequences. The operators are f ↦ (∂f,f) and (u,v) ↦ (1+∂)v. The inverse middle bundle metric has diagonal entries 1 and off-diagonal entries b, the outer metrics and density being standard.
-/
namespace OMA.S_mo_254784
abbrev Seq := ℤ → ℂ
def Smooth (f : Seq) : Prop := ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℤ, (1 + ‖(n : ℝ)‖)^k * ‖f n‖ ≤ C
noncomputable def freq (n : ℤ) : ℂ := (n : ℂ) * Complex.I
noncomputable def roll (b : ℝ) (f g : Seq) (n : ℤ) : ℂ × ℂ :=
  (freq n * f n + b * (1 - freq n) * g n, f n + (1 - freq n) * g n)
def Null (b : ℝ) (f g : Seq) : Prop := Smooth f ∧ Smooth g ∧ ∀ n, roll b f g n = 0
theorem main :
    (∀ ξ : ℝ, ξ ≠ 0 → Function.Injective (fun z : ℂ => ((ξ : ℂ)*z,(0 : ℂ))) ∧
      (∀ u v : ℂ, (ξ : ℂ)*v = 0 ↔ ∃ z : ℂ, (u,v) = ((ξ : ℂ)*z,0)) ∧ Function.Surjective (fun p : ℂ × ℂ => (ξ : ℂ)*p.2)) ∧
    (∃ f g, Null 0 f g ∧ f ≠ 0) ∧ (∀ f g, Null (1/2) f g → f = 0 ∧ g = 0) := by sorry
end OMA.S_mo_254784
