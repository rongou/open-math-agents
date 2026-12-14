import Mathlib

/-!
# The proposed uniform kernel expansion
Source: https://mathoverflow.net/questions/441816

Identify the Euclidean plane with ℂ, with dot product Re(z * conj ξ).
N = 2^k and the radial multiplier is φ(r/N). Even for one fixed smooth
time function the displayed remainder cannot be uniform on the unit ball.
The profile ψ in the leading term may be φ itself, its square, or any
profile vanishing above the upper cutoff. Only positive time differences
are used to witness failure.

The author's proposed error O(N / r) does hold for standard smooth cutoffs.
In fact C¹ suffices. We prove it for every real N > 0, every displacement
z = x - y ≠ 0 and every nonzero time difference τ = t(x) - t(y), of either
sign. The kernel itself satisfies the same bound, even at τ = 0. Thus this
error size does not single out a principal term or determine its phase.
-/

open MeasureTheory Complex Metric
open scoped ComplexConjugate
noncomputable section
namespace OMA.S_mo_441816

def kernel (φ : ℝ → ℝ) (N : ℝ) (z : ℂ) (τ : ℝ) : ℂ :=
  ∫ ξ : ℂ, Complex.exp (((z * conj ξ).re + τ * ‖ξ‖ ^ 2 : ℝ) * I) *
    (φ (‖ξ‖ / N) : ℂ) ^ 2

def leading (ψ : ℝ → ℝ) (N r τ : ℝ) : ℂ :=
  (Real.sqrt N : ℂ) * ψ (r / (2 * τ) / N) *
    Complex.exp ((r ^ 2 / (4 * τ) : ℝ) * I) /
    ((Real.sqrt r : ℂ) * Real.sqrt |τ|)

def time (x : ℂ) : ℝ := 1 / 4 + ‖x‖ ^ 2 / 2

def originalFailure : Prop :=
    (∀ x ∈ ball (0 : ℂ) 1, time x ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) →
      (∃ r, φ r ≠ 0) →
    ∀ ψ : ℝ → ℝ, (∀ r, 2 < r → ψ r = 0) →
    ∀ C : ℝ, 0 < C → ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1,
        x ≠ y ∧ time y < time x ∧
        C * Real.sqrt (2 ^ k) / ‖x - y‖ <
          ‖kernel φ (2 ^ k) (x - y) (time x - time y) -
            leading ψ (2 ^ k) ‖x - y‖ (time x - time y)‖

theorem main : originalFailure ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      (∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) →
    ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ r, 2 < |r| → ψ r = 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ z : ℂ, z ≠ 0 → ∀ τ : ℝ,
      ‖kernel φ N z τ‖ ≤ C * N / ‖z‖ ∧
      (τ ≠ 0 → ‖kernel φ N z τ - leading ψ N ‖z‖ τ‖ ≤ C * N / ‖z‖) := by
  sorry

end OMA.S_mo_441816
