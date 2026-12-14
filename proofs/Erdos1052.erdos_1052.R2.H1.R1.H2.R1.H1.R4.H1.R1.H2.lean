import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R4.H1.R1.H2

The finite half of the split: `n < N₁` bounds the prime product, so its gcd with the
twisted cofactor product is at most `N₁`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4_H1_R1.H2 := by
  intro N₁
  refine ⟨0, N₁, ?_⟩
  intro n hn hunit S R c h4 h3 hK
  have hc_eq : c = ∏ p ∈ R, p ^ n.factorization p := rfl
  have hRsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hcbound : c ≤ n := by
    rw [hc_eq]
    rcases eq_or_ne n 0 with hn0 | hn0
    · subst hn0
      exfalso
      simp [S] at h4
    · calc (∏ p ∈ R, p ^ n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
            refine Finset.prod_le_prod_of_subset_of_one_le' hRsub ?_
            intro x hx _
            exact one_le_pow₀ (Nat.prime_of_mem_primeFactors hx).one_lt.le
        _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hcpos : 0 < c := by
    rw [hc_eq]
    refine Finset.prod_pos ?_
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (hRsub hp)).pos _
  refine le_trans ?_ (le_trans hcbound (Nat.le_of_lt hn))
  exact Nat.le_of_dvd hcpos (Nat.gcd_dvd_left c _)
