import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Selecting strongest interval lot-sizing cuts at a fixed relaxation point

Source: https://mathoverflow.net/questions/263389

Index by prefix boundaries i and j. The demand in periods i+1 through j is
the difference of demand prefixes. Y is the prefix of the current fractional
setup variables. The question's displayed product has a missing demand
summand, so we model the cumulative-demand product and the actual Wolsey
inequality separately. The latter weights each period's demand by its own
setup-prefix slack, as in Wolsey's linked Lot-Sizing and Mixed Integer
Programming slides, printed page 16.
https://www.dcc.fc.up.pt/~jpp/WOW/Wolsey-LS2.pdf#page=16

For a fixed relaxation point, one strongest endpoint per start suffices
to test the interval family. Rightmost product maximizers are monotone.
For the Wolsey form, the largest endpoint whose setup sum is at most one
maximizes the right-hand side, including zero-demand and equality cases.
-/

namespace OMA.S_mo_263389

noncomputable def demandPrefix (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ t ∈ Finset.range j, d t

noncomputable def productRhs (d Y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (demandPrefix d j - demandPrefix d i) * (1 - (Y j - Y i))

noncomputable def wolseyRhs (d Y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico i j, d t * (1 - (Y (t + 1) - Y i))

def RowMax (R : ℕ → ℕ → ℝ) (N i j : ℕ) : Prop :=
  i < j ∧ j ≤ N ∧ ∀ l, i < l → l ≤ N → R i l ≤ R i j

def Rightmost (R : ℕ → ℕ → ℝ) (N i j : ℕ) : Prop :=
  RowMax R N i j ∧ ∀ l, i < l → l ≤ N → R i l = R i j → l ≤ j

def ThresholdEnd (Y : ℕ → ℝ) (N i j : ℕ) : Prop :=
  i < j ∧ j ≤ N ∧ Y j ≤ Y i + 1 ∧
    ∀ l, i < l → l ≤ N → Y l ≤ Y i + 1 → l ≤ j

def AllCuts (R : ℕ → ℕ → ℝ) (stock : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ N → R i j ≤ stock i

theorem main : ∀ (d Y : ℕ → ℝ) (N : ℕ),
    (∀ i, 0 ≤ d i) → Monotone Y → (∀ i, Y (i + 1) ≤ Y i + 1) →
    (∀ i j, i ≤ j → productRhs d Y i j ≤ wolseyRhs d Y i j) ∧
    (∀ i k j l, i ≤ k → j ≤ l →
      productRhs d Y i l + productRhs d Y k j ≤
        productRhs d Y i j + productRhs d Y k l) ∧
    ∃ productEnd cumulativeEnd : ℕ → ℕ,
      (∀ i, i < N → Rightmost (productRhs d Y) N i (productEnd i)) ∧
      (∀ i, i < N → ThresholdEnd Y N i (cumulativeEnd i) ∧
        RowMax (wolseyRhs d Y) N i (cumulativeEnd i)) ∧
      (∀ i k, i ≤ k → k < N → productEnd i ≤ productEnd k ∧
        cumulativeEnd i ≤ cumulativeEnd k) ∧
      (∀ stock : ℕ → ℝ,
        (AllCuts (productRhs d Y) stock N ↔
          ∀ i, i < N → productRhs d Y i (productEnd i) ≤ stock i) ∧
        (AllCuts (wolseyRhs d Y) stock N ↔
          ∀ i, i < N → wolseyRhs d Y i (cumulativeEnd i) ≤ stock i)) := by
  sorry

end OMA.S_mo_263389
