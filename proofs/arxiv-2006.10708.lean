import OMAStatements.S_arxiv_2006_10708
open Finset

open OMA.S_arxiv_2006_10708

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10708.main := by
  intro m x hx hp t ht0 ht1
  have key : ∀ k < 2 * m, f (t - x k) = ((if x k ≤ t then 1 else 0) - t) + (x k - 1 / 2) := by
    intro k hk
    obtain ⟨h0, h1⟩ := hx k hk
    unfold f
    split_ifs with h
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      ring
    · have e : Int.fract (t - x k) = t - x k + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      rw [e]
      ring
  have pair : ∀ m', m' ≤ m → ∑ k ∈ range (2 * m'), (x k - 1 / 2) = 0 := by
    intro m' hm'
    induction m' with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        ih (by omega), hp n (by omega)]
      ring
  rw [sum_congr rfl (fun k hk => key k (mem_range.mp hk)), sum_add_distrib,
    pair m le_rfl, card_filter, sum_sub_distrib]
  push_cast
  simp
