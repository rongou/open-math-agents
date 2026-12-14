import Mathlib.Data.Real.Basic

/-!
MathOverflow 424258. Computation of a scalar initial value problem on
the unit interval from rational approximations. The solution condition
is the epsilon-delta form of the differential equation, one-sided at
the endpoints. The iteration itself uses only rational arithmetic.
-/
namespace OMA.S_mo_424258

def solves (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |u-t| < δ →
      |y u - y t - (u-t)*F t (y t)| ≤ ε*|u-t|

def euler (h z : ℚ) (f : ℚ → ℚ → ℚ) : ℕ → ℚ
  | 0 => z
  | i+1 => let w := euler h z f i; w + h*f (i*h) w

theorem main : ∀ (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (L B : ℕ), solves F y →
    (∀ t, 0 ≤ t → t ≤ 1 → |F t (y t)| ≤ (B : ℝ)) →
    (∀ t u x v : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      |F t x - F u v| ≤ (L : ℝ) * (|t-u| + |x-v|)) →
    ∀ (n : ℕ) (h z : ℚ) (f : ℚ → ℚ → ℚ), 0 < h → (n : ℚ)*h = 1 →
    |y 0 - (z : ℝ)| ≤ (h : ℝ) →
    (∀ t w : ℚ, 0 ≤ t → t ≤ 1 → |F t w - (f t w : ℝ)| ≤ (h : ℝ)) →
    ∀ i ≤ n, |y ((i : ℝ)*h) - (euler h z f i : ℝ)| ≤
      ((L : ℝ)*(B+2)+2) * (2 : ℝ)^(2*(L+1)) * h := by sorry

end OMA.S_mo_424258
