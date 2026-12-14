import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The space of rearrangements of a plane curve

Source: https://mathoverflow.net/questions/364448
Credit: @yhay81

For a plane curve parameterized by arc length with continuous curvature `κ : ℝ → ℝ`
partitioned into `m` sub-arcs `[x_i, x_{i+1}]` (`i : Fin m`) and rearranged by any
permutation `σ : Equiv.Perm (Fin m)` with matching endpoint tangents:
1. The total arc length, total turning angle `∫ κ(s) ds`, and total curvature variation
   `∫ |κ(s)| ds` are all invariant under every finite rearrangement `σ`.
2. When `κ(s) ≡ c` is constant (straight line segment `c = 0` or circular arc `c ≠ 0`),
   every rearranged piece has turning angle `c * (x_{σ(i)+1} - x_{σ(i)})` and the
   total turning angle equals `c * (x_m - x_0)`.
-/

open MeasureTheory

namespace OMA.S_mo_364448

/-- Invariance of arc length, total turning angle, and total curvature variation under
finite arc rearrangements `σ : Equiv.Perm (Fin m)`, plus the constant-curvature case. -/
theorem main :
    (∀ (m : ℕ) (x : Fin (m + 1) → ℝ) (κ : ℝ → ℝ) (σ : Equiv.Perm (Fin m)),
      Continuous κ →
      (∑ i : Fin m, (x (σ i).succ - x (σ i).castSucc) = x (Fin.last m) - x 0) ∧
      (∑ i : Fin m, ∫ s in x (σ i).castSucc..x (σ i).succ, κ s =
        ∫ s in x 0..x (Fin.last m), κ s) ∧
      (∑ i : Fin m, ∫ s in x (σ i).castSucc..x (σ i).succ, |κ s| =
        ∫ s in x 0..x (Fin.last m), |κ s|)) ∧
    (∀ (m : ℕ) (x : Fin (m + 1) → ℝ) (c : ℝ) (σ : Equiv.Perm (Fin m)),
      (∀ i : Fin m,
        ∫ _s in x (σ i).castSucc..x (σ i).succ, c =
          c * (x (σ i).succ - x (σ i).castSucc)) ∧
      (∑ i : Fin m, ∫ _s in x (σ i).castSucc..x (σ i).succ, c =
        c * (x (Fin.last m) - x 0))) := by
  sorry

end OMA.S_mo_364448
