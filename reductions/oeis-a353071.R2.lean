import OMAStatements.S_oeis_a353071

/-! Reduce the formulas to size classification and radius formulas for four
groups of board sizes. The families with a balanced active code or a 4 × 4
base are grouped with the 9 × 9 family. The 16 × 16 and 29 × 29 base codes
give independent hypotheses. -/

namespace OMA.R_oeis_a353071_R2

open OMA.S_oeis_a353071

def H1 : Prop := ∀ n, 0 < n →
  (nullity n = 2 → ∃ k, Odd k ∧ n + 1 = 6 * k) ∧
  (nullity n = 4 → ∃ k, Odd k ∧ n + 1 = 5 * k) ∧
  (nullity n = 6 → ∃ k, Odd k ∧ n + 1 = 12 * k) ∧
  (nullity n = 8 → (∃ k, Odd k ∧ n + 1 = 10 * k ∧ ¬ 17 ∣ n + 1) ∨
    (∃ k, Odd k ∧ n + 1 = 17 * k ∧ ¬ 10 ∣ n + 1)) ∧
  (nullity n = 10 → ∃ k, Odd k ∧ n + 1 = 30 * k)

def H2 : Prop :=
  (∀ n k, Odd k → n + 1 = 6 * k → nullity n = 2 →
    worstCost n = 26 * k^2 - 12 * k + 1) ∧
  (∀ n k, Odd k → n + 1 = 5 * k → nullity n = 4 →
    worstCost n = 17 * k^2 - 10 * k) ∧
  (∀ n k, Odd k → n + 1 = 12 * k → nullity n = 6 →
    worstCost n = 88 * k^2 - 24 * k + 1) ∧
  (∀ n k, Odd k → n + 1 = 10 * k → nullity n = 8 →
    worstCost n = 60 * k^2 - 20 * k - 3)

def H3 : Prop := ∀ n k, Odd k → n + 1 = 17 * k → nullity n = 8 →
  worstCost n = 161 * k^2 - 34 * k - 3

def H4 : Prop := ∀ n k, Odd k → n + 1 = 30 * k → nullity n = 10 →
  worstCost n = 506 * k^2 - 60 * k - 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a353071.main := by
  rintro classify ⟨case6, case5, case12, case10⟩ case17 case30 n hn
  obtain ⟨h2, h4, h6, h8, h10⟩ := classify n hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dim
    obtain ⟨k, odd, size⟩ := h2 dim
    exact ⟨k, size, case6 n k odd size dim⟩
  · intro dim
    obtain ⟨k, odd, size⟩ := h4 dim
    exact ⟨k, size, case5 n k odd size dim⟩
  · intro dim
    obtain ⟨k, odd, size⟩ := h6 dim
    exact ⟨k, size, case12 n k odd size dim⟩
  · intro dim
    rcases h8 dim with ⟨k, odd, size, other⟩ | ⟨k, odd, size, other⟩
    · refine ⟨Or.inl ⟨k, size⟩, ?_, ?_⟩
      · intro j hj
        have : j = k := by omega
        subst j
        exact case10 n k odd size dim
      · intro j hj
        exact False.elim (other ⟨j, hj⟩)
    · refine ⟨Or.inr ⟨k, size⟩, ?_, ?_⟩
      · intro j hj
        exact False.elim (other ⟨j, hj⟩)
      · intro j hj
        have : j = k := by omega
        subst j
        exact case17 n k odd size dim
  · intro dim
    obtain ⟨k, odd, size⟩ := h10 dim
    exact ⟨k, size, case30 n k odd size dim⟩

end OMA.R_oeis_a353071_R2
