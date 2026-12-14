import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1
import Mathlib

/-!
Step `Erdos104.erdos_104.R2.H3.R1.H1`

Double counting around a fixed point `p`. Every unit circle `c` through `p` carries at least
`K` further points of `P`, and every other point `q` lies on at most two of the unit circles
through `p`. Counting incident pairs `(c, q)` with `q ≠ p` gives
`deg(p) * K ≤ 2 * (|P| - 1) ≤ 2 * |P|`.
-/

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R1.H1 := by
  intro P D K hpair hbig p hp
  set Dp := D.filter (fun c => dist p c = 1) with hDp
  calc Dp.card * K = ∑ c ∈ Dp, K := by simp
    _ ≤ ∑ c ∈ Dp, ((P.erase p).filter (fun q => dist q c = 1)).card :=
      Finset.sum_le_sum fun c hc => by
        have := hbig c (Finset.mem_filter.mp hc).1
        have := Finset.pred_card_le_card_erase (s := P.filter (fun q => dist q c = 1)) (a := p)
        rw [← Finset.filter_erase] at this
        omega
    _ = ∑ q ∈ P.erase p, (Dp.filter (fun c => dist q c = 1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ q ∈ P.erase p, 2 := Finset.sum_le_sum fun q hq => by
      rw [Finset.mem_erase] at hq
      rw [hDp, Finset.filter_filter]
      exact hpair p hp q hq.2 (Ne.symm hq.1)
    _ = (P.erase p).card * 2 := by simp
    _ ≤ P.card * 2 := Nat.mul_le_mul_right _ Finset.card_erase_le
