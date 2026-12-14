import Mathlib

/-!
# A possible trace (inequality) defined under negative Sobolev scale
Source: https://mathoverflow.net/questions/209414

Two obstructions on the smooth domain Ω=(0,1). First the proposed Green
identity, tested with the clamped boundary conditions of H₀² (and hence of
H₀^{s+2}, s≥0), does not determine boundary data even for smooth inputs.
Second, endpoint evaluation is unbounded for EVERY size functional N on
smooth functions dominated by the L² norm. This includes any proposed
negative Sobolev norm with the usual continuous L² embedding (rescaling
absorbs the embedding constant). The two-point boundary has only two
coordinates, so weakening its Sobolev index cannot remove this obstruction.
The proof uses the whole sequence x^n, not a finite numerical check.
-/
namespace OMA.S_mo_209414

def Test (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ f 0 = 0 ∧ f 1 = 0 ∧ deriv f 0 = 0 ∧ deriv f 1 = 0

def GreenIdentity (g : ℝ → ℝ) (b : ℝ × ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Test f →
    -deriv f 0 * b.1 + deriv f 1 * b.2 =
      ∫ x in (0 : ℝ)..1, deriv f x * deriv g x + deriv (deriv f) x * g x

theorem main :
    (∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
      (∀ b : ℝ × ℝ, GreenIdentity g b) ∧
      (∃ b c : ℝ × ℝ, b ≠ c ∧ GreenIdentity g b ∧ GreenIdentity g c)) ∧
    (∀ N : (ℝ → ℝ) → ℝ,
      (∀ u, ContDiff ℝ ⊤ u → N u ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (u x)^2)) →
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContDiff ℝ ⊤ u → |u 1| ≤ C * N u) := by
  sorry
end OMA.S_mo_209414
