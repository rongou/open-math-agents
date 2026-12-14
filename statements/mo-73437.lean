import Mathlib

/-! # Decay for spatially discrete parabolic equations with non-constant non-self-adjoint right hand side
https://mathoverflow.net/questions/73437

The bounded-data question, with approach to a spatial constant in the pointwise sense.
A failure even pointwise also rules out convergence to a constant in sup norm.
-/
namespace OMA.S_mo_73437

def UniformBounds (α β γ δ : ℤ → ℤ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n m : ℤ,
    c ≤ α n m ∧ α n m ≤ C ∧ c ≤ β n m ∧ β n m ≤ C ∧
    c ≤ γ n m ∧ γ n m ≤ C ∧ c ≤ δ n m ∧ δ n m ≤ C

def IsSolution (α β γ δ : ℤ → ℤ → ℝ) (u : ℤ → ℤ → ℝ → ℝ) : Prop :=
  ∀ n m : ℤ, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (u n m)
      (α n m * (u (n + 1) m t - u n m t) +
       β n m * (u (n - 1) m t - u n m t) +
       γ n m * (u n (m + 1) t - u n m t) +
       δ n m * (u n (m - 1) t - u n m t)) (Set.Ici 0) t

theorem main : ∀ α β γ δ : ℤ → ℤ → ℝ, UniformBounds α β γ δ →
    ∀ u : ℤ → ℤ → ℝ → ℝ, (∃ M : ℝ, ∀ n m, ‖u n m 0‖ ≤ M) →
    IsSolution α β γ δ u → ∃ k : ℝ, ∀ n m : ℤ,
      Filter.Tendsto (u n m) Filter.atTop (nhds k) := by sorry
end OMA.S_mo_73437
