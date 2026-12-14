import OMAStatements.S_arxiv_1812_08384

open scoped BigOperators

namespace OMA.S_arxiv_1812_08384

theorem sum_even (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), (i + 2) / 2) = (m + 1)^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have a : (2 * m + 1 + 2) / 2 = m + 1 := by omega
      have b : (2 * m + 1 + 1 + 2) / 2 = m + 2 := by omega
      rw [a, b]
      ring

theorem sum_odd (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1 + 1), (i + 2) / 2) = (m + 1) * (m + 2) := by
  rw [Finset.sum_range_succ, sum_even]
  have a : (2 * m + 1 + 2) / 2 = m + 1 := by omega
  rw [a]
  ring

end OMA.S_arxiv_1812_08384

open OMA.S_arxiv_1812_08384 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main := by
  constructor
  · intro n _
    let m := n / 2
    by_cases he : n % 2 = 0
    · have hn : n = 2 * m := by dsimp [m]; omega
      have hd : (n + 1) / 2 = m := by omega
      have hs : (∑ i ∈ Finset.range (n + 1), (i + 2) / 2) = (m + 1)^2 := by
        rw [hn]
        exact sum_even m
      rw [if_pos he, hs, hd, hn]
      nlinarith [Nat.sub_add_cancel (show m ≤ (m + 1)^2 by nlinarith)]
    · have hn : n = 2 * m + 1 := by dsimp [m]; omega
      have hd : (n + 1) / 2 = m + 1 := by omega
      have hs : (∑ i ∈ Finset.range (n + 1), (i + 2) / 2) = (m + 1) * (m + 2) := by
        rw [hn]
        exact sum_odd m
      rw [if_neg he, hs, hd, hn]
      nlinarith [Nat.sub_add_cancel (show m + 1 ≤ (m + 1) * (m + 2) by nlinarith)]
  · intro t r s ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold j
      push_cast
      ring
    · unfold h
      push_cast
      field_simp
      ring
    · unfold j
      push_cast
      ring
    · unfold h
      push_cast
      congr 1
      ring

