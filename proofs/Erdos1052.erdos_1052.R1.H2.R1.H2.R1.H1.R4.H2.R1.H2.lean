import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4_H2_R1
import Mathlib.Order.Interval.Finset.Nat

/-! # Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R4.H2.R1.H2

The finite half of the split: for `n < N₁` the filtered prime set has at most `N₁` elements. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4_H2_R1.H2 := by
  intro N₁
  refine ⟨N₁, ?_⟩
  intro n hn hunit hnsq S hS hsz hprod h4 h3 h5 h7 h19 hN
  dsimp only
  have hpf : (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)).card ≤ n := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hsub2 : n.primeFactors ⊆ Finset.Icc 1 n := by
        intro p hp
        rw [Finset.mem_Icc]
        exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)⟩
      have hcard := Finset.card_le_card hsub2
      have hIcc : (Finset.Icc 1 n).card = n := by simp
      omega
  exact le_trans (Finset.card_filter_le _ _) (le_trans hpf (Nat.le_of_lt hn))
