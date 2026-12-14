import Mathlib
/-! # Estimate in vanishing viscosity for the difference of two solutions
https://mathoverflow.net/questions/371718 -/
namespace OMA.S_mo_371718
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev H (n : ℕ) := Lp ℝ 2 (volume : Measure (X n))
noncomputable def D {n : ℕ} (p : X n → ℝ) (i : Fin n) (x : X n) :=
  fderiv ℝ p x (EuclideanSpace.single i 1)
/-- Weak gradient, paired against compactly supported smooth test functions. -/
def Grad {n : ℕ} (v : H n) (g : Fin n → H n) : Prop :=
  ∀ (p : X n → ℝ), ContDiff ℝ ⊤ p → HasCompactSupport p → ∀ (i : Fin n) (q r : H n),
    (q =ᵐ[volume] p) → (r =ᵐ[volume] D p i) → ⟪g i,q⟫_ℝ = -⟪v,r⟫_ℝ
/-- Divergence form of the equation with H¹ tests. -/
def Sol {n : ℕ} (a T : ℝ) (F : Fin n → H n → H n) (u du : ℝ → H n)
    (g : ℝ → Fin n → H n) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t ∧ Grad (u t) (g t) ∧
    ∀ (v : H n) (h : Fin n → H n), Grad v h →
      ⟪du t, v⟫_ℝ = ∑ i, (⟪F i (u t), h i⟫_ℝ - a * ⟪g t i, h i⟫_ℝ)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (ε η T L M : ℝ), 0 < ε → 0 < η → 0 < T → 0 ≤ L → 0 ≤ M →
    ∀ (f : Fin n → ℝ → ℝ) (F : Fin n → H n → H n),
    (∀ i v, ∀ᵐ x ∂volume, F i v x = f i (v x)) →
    (∀ i v w, ‖F i v - F i w‖ ≤ L * ‖v - w‖) →
    ∀ (u du v dv : ℝ → H n) (g h : ℝ → Fin n → H n),
    Sol ε T F u du g → Sol η T F v dv h → u 0 = v 0 →
    (∀ t ∈ Icc 0 T, ∀ i, ‖h t i‖ ≤ M) → ∀ t ∈ Icc 0 T,
    ‖u t - v t‖ ^ 2 ≤ t * Real.exp ((n : ℝ) * L ^ 2 / ε * t) *
      ((n : ℝ) * (ε - η) ^ 2 * M ^ 2 / ε) := by sorry
end OMA.S_mo_371718
