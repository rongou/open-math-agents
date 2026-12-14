import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H3,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H3.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H3.lean (via LTS Wiki)

-- adapted from proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean by @parker-spec
import Mathlib

private lemma r2_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by

  intro n hn
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have hab : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have hprod_div : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
        (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      field_simp [hp0]
      ring
    have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast hself
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hprod_div, hnum, hden, mul_div_cancel_right₀ _ hn0]
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hcore : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have hstep1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod
      · intro q _; positivity
      · intro q hq
        have hqf := Finset.mem_filter.mp hq
        have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
        have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp.one_lt.le
        have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q := pow_le_pow_right₀ hq1 hqf.2.2
        have hqpos : (0 : ℚ) < (q : ℚ) ^ 2 := by have := hp.pos; positivity
        linarith [inv_anti₀ hqpos hpow]
    have hstep2 : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 1 + (2 * (3 : ℚ) - 3)⁻¹ :=
      OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail R 3 (le_refl 3) fun q hq => by
        have hqf := Finset.mem_filter.mp hq
        have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
        exact ⟨by have := hp.two_le; have := hqf.2.1; omega, hp.odd_of_ne_two hqf.2.1⟩
    have hnum : (1 : ℚ) + (2 * (3 : ℚ) - 3)⁻¹ = 4 / 3 := by norm_num
    linarith
  exact ⟨hab, hcore⟩
