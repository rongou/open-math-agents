import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2

/-!
# Step Erdos396.erdos_396.R2.H2.R2.H1

Kummer: `v_p (centralBinom n)` counts the indices `i ≥ 1` (below any bound past `log_p (2n)`) with
`p ^ i ≤ n % p ^ i + n % p ^ i`. The hypothesis says exactly that `i = j` is such an index, so the
valuation is positive and `p ∣ centralBinom n`.
-/

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2
-- Credit: @SulkBash

-- Shorter proof adapted from upstream merged proofs/Erdos396.erdos_396.R2.H2.R2.H1.lean.
-- Credit: @dogaozden
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2.H1 := by
  intro n p j hp hj hc
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (b := j + Nat.log p (n + n) + 1) (by omega)]
  exact Finset.card_pos.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_Ico]; omega⟩
