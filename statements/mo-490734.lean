import Mathlib

/-! Generalization of the "# of zeros cannot increase with time" theorem to parabolic PDEs with inhomogenous term.
https://mathoverflow.net/questions/490734 -/
namespace OMA.S_mo_490734

/-- At least `n` crossings, measured by alternating nonzero signs. -/
def Crossings (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧
    ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0

def NonIncreasingCrossings (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ n, Crossings (u t) n → Crossings (u s) n

def Bounded (f : ℝ → ℝ → ℝ) : Prop := ∃ M : ℝ, ∀ t x, |f t x| ≤ M

def ClassicalDerivs (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s => u s x) t ∧
    DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (deriv (u t)) x

def Equation (σ : ℝ) (u a b c : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, deriv (fun s => u s x) t = σ ^ 2 / 2 * deriv (deriv (u t)) x +
    a t x * deriv (u t) x + b t x * u t x + c t x

/-- The unrestricted assertion fails even for an odd divergence-form solution. A sufficient
condition to inherit the homogeneous zero-number theorem is a uniform bound on the forcing
relative to the solution, including at its zeros. The reduction is stated with the homogeneous
zero-number principle as a premise, so it applies whenever that principle is available for
the bounded zeroth-order coefficients of the solution class in question. -/
theorem main :
    (∃ (σ : ℝ) (u a b v c : ℝ → ℝ → ℝ),
      0 < σ ∧ Bounded u ∧ Bounded a ∧ Bounded b ∧ Bounded v ∧ Bounded c ∧
      ClassicalDerivs u ∧ Equation σ u a b c ∧
      (∀ t x, u t (-x) = -u t x ∧ v t (-x) = -v t x ∧ c t (-x) = -c t x) ∧
      (∀ t x, DifferentiableAt ℝ (v t) x ∧
        deriv (fun s => u s x) t = σ ^ 2 / 2 * deriv (deriv (u t)) x +
        deriv (fun y => v t y * u t y) x + c t x) ∧
      ¬ NonIncreasingCrossings u) ∧
    (∀ (σ : ℝ) (u a b c : ℝ → ℝ → ℝ),
      0 < σ → Bounded a → Bounded b → ClassicalDerivs u → Equation σ u a b c →
      (∃ K : ℝ, ∀ t x, |c t x| ≤ K * |u t x|) →
      (∀ B : ℝ → ℝ → ℝ, Bounded B → Equation σ u a B (fun _ _ => 0) →
        NonIncreasingCrossings u) → NonIncreasingCrossings u) := by sorry

end OMA.S_mo_490734
