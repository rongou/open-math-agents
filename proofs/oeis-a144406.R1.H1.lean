import OMAReductions.R_oeis_a144406_R1
import Mathlib

open OMA.S_oeis_a144406

namespace OMA.P_a144406H1

theorem key : ∀ k n : ℕ, k ≤ n → boundedComps (n + 1) k = boundedComps n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hk
    cases k with
    | zero => simp [boundedComps]
    | succ k =>
      rw [boundedComps, boundedComps]
      have hmin1 : min (n + 1) (k + 1) = k + 1 := by omega
      have hmin2 : min n (k + 1) = k + 1 := by omega
      rw [hmin1, hmin2]
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [Finset.mem_Icc] at hp
      split_ifs with h
      · rw [ih (k + 1 - p) (by omega) n (by omega)]
      · rfl

end OMA.P_a144406H1

theorem OMA.solution : OMA.R_oeis_a144406_R1.H1 := by
  intro n k _ hk
  unfold a144406Array
  rw [OMA.P_a144406H1.key k n hk]
