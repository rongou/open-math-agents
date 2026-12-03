import Mathlib

/-!
# Optimal truncation of a double series under bounded coefficients

Source: https://mathoverflow.net/questions/411866
Credit: @marcusbuffett
-/

namespace OMA.S_mo_411866

/-- The ordered pair (m−1,n−1) encodes the positive indices (m,n). -/
noncomputable def weight (p : ℕ × ℕ) : ℝ :=
  1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
    max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1))

noncomputable def tail (U : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) : ℝ :=
  ∑' p : {p // p ∉ U}, a p * weight p

/-- The worst possible truncation error is attained by all coefficients equal
to one. A threshold on the original denominator minimizes this worst-case
error among all truncations with at most the same number of terms. -/
theorem main :
    (∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) →
      Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1)) ∧
    (∀ (U : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c →
      (∀ p, p ∈ U ↔ c ≤ weight p) →
      ∀ V : Finset (ℕ × ℕ), V.card ≤ U.card →
        tail U (fun _ => 1) ≤ tail V (fun _ => 1)) ∧
    (∀ c : ℝ, 0 < c → ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p) := by
  sorry

end OMA.S_mo_411866
