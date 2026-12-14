import Mathlib.Analysis.Normed.Operator.Basic

/-! # Lower bound on projection norms and basis constants in normed spaces
Source: https://mathoverflow.net/questions/177149
Credit: @yhay81

From the basis constant (supremum of operator norms of partial-sum projections)
in MO 177149:
1. For any nonzero continuous linear projection `P : E →L[ℝ] E` on a normed
   real vector space `E` (`P.comp P = P` and `P ≠ 0`), we have `1 ≤ ‖P‖`.
2. For any continuous linear projection `P : E →L[ℝ] E`, the complementary
   operator `Q = id - P` is also a continuous linear projection, and if
   `P ≠ id` then `1 ≤ ‖Q‖`.
3. Consequently, if `P : ℕ → (E →L[ℝ] E)` is a family of continuous linear
   projections with `∃ m, P m ≠ 0` and uniform norm bound `∀ m, ‖P m‖ ≤ B`,
   then `1 ≤ B`.
-/
namespace OMA.S_mo_177149

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      (∀ (P : E →L[ℝ] E), P.comp P = P → P ≠ 0 → (1 : ℝ) ≤ ‖P‖) ∧
      (∀ (P : E →L[ℝ] E), P.comp P = P →
        let Q := ContinuousLinearMap.id ℝ E - P
        Q.comp Q = Q ∧ (P ≠ ContinuousLinearMap.id ℝ E → (1 : ℝ) ≤ ‖Q‖)) ∧
      (∀ (P : ℕ → (E →L[ℝ] E)) (B : ℝ),
        (∀ m, (P m).comp (P m) = P m) →
        (∃ m, P m ≠ 0) →
        (∀ m, ‖P m‖ ≤ B) →
        (1 : ℝ) ≤ B) := by
  sorry

end OMA.S_mo_177149
