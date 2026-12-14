import OMAReductions.R_oeis_a001013_R1_H2_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_oeis_a001013_R1_H2_R2.H1 states the same proposition as OMA.R_oeis_a001013_R2.H1,
-- solved in proofs/oeis-a001013.R2.H1.lean (LTS 061b5b8). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061b5b8d8dbbd3f7caf95d2529a95dc41fc285c4/proofs/oeis-a001013.R2.H1.lean (via LTS Wiki)

/-! If `k - 1 ∈ s` then `s = (k - 1) ::ₘ t`, and cancelling `(k - 1)!` from `k! = (k-1)! * ∏ t!`
gives `k = ∏ t!`, so `k` is Jordan-Polya with witness `t`. -/

open scoped Nat

theorem OMA.solution : OMA.R_oeis_a001013_R1_H2_R2.H1 := by
  intro k s hk hs hprod hmem
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
  refine ⟨t, fun j hj => (hs j (Multiset.mem_cons_of_mem hj)).1, ?_⟩
  rw [Multiset.map_cons, Multiset.prod_cons] at hprod
  have hk' : k ! = (k - 1) ! * k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.factorial_succ, show k - 1 + 1 = k by omega, mul_comm]
  rw [hk'] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hprod
