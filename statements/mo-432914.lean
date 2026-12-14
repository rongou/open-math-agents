import Mathlib.Analysis.MellinTransform

/-!
# Optimizing a Smoothing Function for the Prime Number Theorem (MO-432914)

Formalization of the multiplicative finite-difference smoothing family
  f_{y,k}(x) = (log y)^{-k} / k! * (Delta_{1/y}^.)^k g_k(x)
where g_k(x) = (log(1/x))^k for 0 < x <= 1 and 0 otherwise, and
(Delta_{1/y}^. h)(x) = h(x / y) - h(x).

We establish:
1. Exact support [0, y^k], unit value on (0, 1], range [0, 1], and antitonicity
   on (0, infty) for all y > 1 and k >= 1.
2. Exact closed-form Mellin transform on {Re(s) > 0}:
     (M f_{y,k})(s) = (1 / s) * ((y^s - 1) / (s * log y))^k.
3. Exact L^1 error formula:
     int_0^infty |f_{y,k}(x) - 1_{(0,1]}(x)| dx = ((y - 1) / log y)^k - 1.
4. Explicit pointwise upper bound on |(M f_{y,k})'(1 + i t)| for t > 0.
5. Explicit closed-form upper bound on the PNT smoothing objective functional
     ||f_{y,k} - 1_{(0,1]}||_1 + c * int_T^infty |(M f_{y,k})'(1 + i t)| (t - T) dt
   for all y > 1, k >= 2, c > 0, and T > 0.
-/

namespace OMA.S_mo_432914

/-- The base logarithmic power g_k(x) = (log(1/x))^k on (0, 1] and 0 elsewhere. -/
noncomputable def gPow (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then (Real.log (1 / x)) ^ k else 0

/-- The multiplicative finite-difference operator (Delta_{1/y}^. h)(x) = h(x/y) - h(x). -/
noncomputable def mulDiff (y : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h (x / y) - h x

/-- The k-fold multiplicative finite-difference smoothing function f_{y,k}. -/
noncomputable def smoothF (y : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((Real.log y) ^ k * (Nat.factorial k : ℝ))⁻¹ * ((mulDiff y)^[k] (gPow k) x)

/-- The indicator function of (0, 1]. -/
noncomputable def unitInd (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then 1 else 0

/-- The Mellin transform of the smoothing function f_{y,k}. -/
noncomputable def mellinSmooth (y : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  mellin (fun x : ℝ => (smoothF y k x : ℂ)) s

/-- The closed-form Mellin transform expression (1/s) * ((y^s - 1)/(s log y))^k. -/
noncomputable def mellinFormula (y : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  (1 / s) * (((y : ℂ) ^ s - 1) / (s * (Real.log y : ℂ))) ^ k

theorem main :
    (∀ (y : ℝ) (k : ℕ), 1 < y → 1 ≤ k →
      (∀ x : ℝ, 0 < x → x ≤ 1 → smoothF y k x = 1) ∧
      (∀ x : ℝ, y ^ k ≤ x → smoothF y k x = 0) ∧
      (∀ x : ℝ, 0 < x → 0 ≤ smoothF y k x ∧ smoothF y k x ≤ 1) ∧
      (∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ ≤ x₂ → smoothF y k x₂ ≤ smoothF y k x₁)) ∧
    (∀ (y : ℝ) (k : ℕ) (s : ℂ), 1 < y → 1 ≤ k → 0 < s.re →
      mellinSmooth y k s = mellinFormula y k s) ∧
    (∀ (y : ℝ) (k : ℕ), 1 < y → 1 ≤ k →
      ∫ x in Set.Ioi (0 : ℝ), |smoothF y k x - unitInd x| =
        ((y - 1) / Real.log y) ^ k - 1) ∧
    (∀ (y : ℝ) (k : ℕ) (t : ℝ), 1 < y → 1 ≤ k → 0 < t →
      ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ ≤
        ((Real.log y) ^ k)⁻¹ *
          (((k : ℝ) + 1) * (y + 1) ^ k / t ^ (k + 2) +
           (k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y / t ^ (k + 1))) ∧
    (∀ (y : ℝ) (k : ℕ) (c T : ℝ), 1 < y → 2 ≤ k → 0 < c → 0 < T →
      (∫ x in Set.Ioi (0 : ℝ), |smoothF y k x - unitInd x|) +
        c * (∫ t in Set.Ioi T,
          ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T)) ≤
      (((y - 1) / Real.log y) ^ k - 1) +
        c * ((y + 1) / Real.log y) ^ (k - 1) *
          ((y + 1) / ((k : ℝ) * Real.log y * T ^ k) +
           y / (((k : ℝ) - 1) * T ^ (k - 1)))) := by
  sorry

end OMA.S_mo_432914
