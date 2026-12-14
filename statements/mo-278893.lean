import Mathlib

/-!
# Results that are easier in a metric space

Source: https://mathoverflow.net/questions/278893

A concrete fixed-point-theory example: the real metric and its truncation
are uniformly equivalent (expressed by the two epsilon-delta implications),
but the contraction hypothesis is not invariant under this equivalence.
-/
namespace OMA.S_mo_278893

theorem main :
  ∃ (d t : ℝ → ℝ → ℝ) (f : ℝ → ℝ),
    d = (fun x y => |x - y|) ∧
    t = (fun x y => min |x - y| 1) ∧
    f = (fun x => x / 2) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, d x y < δ → t x y < ε) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, t x y < δ → d x y < ε)) ∧
    (∀ x y : ℝ, d (f x) (f y) = (1 / 2 : ℝ) * d x y) ∧
    ¬ (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : ℝ, t (f x) (f y) ≤ c * t x y) := by sorry

end OMA.S_mo_278893
