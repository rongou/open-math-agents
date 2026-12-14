import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/210693 -/

namespace OMA.S_mo_210693
variable {n : ℕ}

abbrev Strategy (d : Fin n → ℕ) (i : Fin n) := Fin (d i) → ℝ
abbrev Profile (d : Fin n → ℕ) := (i : Fin n) → Strategy d i

/-- A profile is Nash when every unilateral feasible deviation fails to improve payoff. -/
def Nash {d : Fin n → ℕ} (S : (i : Fin n) → Set (Strategy d i))
    (u : Fin n → Profile d → ℝ) (x : Profile d) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i t, t ∈ S i → u i (Function.update x i t) ≤ u i x

/-- Diagonal strict concavity would imply eventual boundedness around the unique Nash
equilibrium for all sufficiently small fixed steps of simultaneous gradient ascent. -/
theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ) (S : (i : Fin n) → Set (Strategy d i))
      (u : Fin n → Profile d → ℝ) (g : Profile d → Profile d)
      (w : Fin n → ℝ) (e : Profile d),
      (∀ i, 0 < w i) →
      (∀ x i, ConcaveOn ℝ (S i) (fun t => u i (Function.update x i t))) →
      (∀ x i j, HasDerivAt (fun t : ℝ => u i (Function.update x i
        (Function.update (x i) j t))) (g x i j) (x i j)) →
      (∀ x y : Profile d, (∀ i, x i ∈ S i) → (∀ i, y i ∈ S i) → x ≠ y →
        ∑ i, w i * (∑ j, (x i j - y i j) * (g x i j - g y i j)) < 0) →
      Nash S u e → (∀ x, Nash S u x → x = e) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ x : ℕ → Profile d, (∀ k i, x k i ∈ S i) →
          (∀ k i j, x (k + 1) i j = x k i j + h * g (x k) i j) →
          ∃ C : ℝ, ∃ N : ℕ, ∀ k ≥ N, ‖x k - e‖ ≤ C := by sorry

end OMA.S_mo_210693
