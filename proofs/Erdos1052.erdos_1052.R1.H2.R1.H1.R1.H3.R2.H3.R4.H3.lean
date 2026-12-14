import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4
-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H3 states the same proposition as OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H3,
-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1.H3.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1.H3.lean (via LTS Wiki)

-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3.H3.lean by @shtorin

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3
-- Credit: @shtorin
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →     (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →       2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧     (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +       (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod of
-- reduction Erdos1052.erdos_1052.R1 (credit: adammcarter).

namespace OMA.Shtorin1052H3

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

/-- A prime `q ∣ 1 + 2 ^ a` satisfies `2 ^ (v₂ a + 1) ∣ q - 1`. -/
theorem two_pow_dvd_sub_one {a q : ℕ} (hq : q.Prime) (hdvd : q ∣ 1 + 2 ^ a) (hq2 : q ≠ 2) :
    2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
  haveI := Fact.mk hq
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have h0 : (2 : ZMod q) ^ a = -1 := by
    have : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    linear_combination this
  set s := a.factorization 2
  set m := a / 2 ^ s
  have ha : 2 ^ s * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  set z : ZMod q := 2 ^ m
  have hz : z ^ 2 ^ s = -1 := by
    simp only [z, ← pow_mul, mul_comm m, ha, h0]
  have hord : orderOf z = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hz]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hz]; norm_num
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hz0

end OMA.Shtorin1052H3

open OMA.Shtorin1052H3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H3 := by
  intro n hn ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr ha, hn0⟩
  have hprod := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hprod
  have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 := by
    intro p _; omega
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega))]
    norm_num
  refine ⟨fun q hq hdvd => ?_, ?_⟩
  · have hq2 : q ≠ 2 := by rintro rfl; exact hodd hdvd
    refine ⟨two_pow_dvd_sub_one hq hdvd hq2, Finset.mem_erase.mpr ⟨hq2, ?_⟩⟩
    have h2n : q ∣ 2 * n := hdvd.trans (hprod ▸ Dvd.intro _ rfl)
    have hqn : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hq).mp h2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
      · exact h
    exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  · -- 3-adic valuation of the product identity.
    have hv := congrArg (fun m => m.factorization 3) hprod
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
      Nat.factorization_prod hne, Nat.factorization_mul (by norm_num) hn0] at hv
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply] at hv
    have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    rw [h23] at hv
    have hle : ((n.primeFactors.erase 2).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hc
      · obtain ⟨hp3, k, hk⟩ := hc
        have hmod : p ^ n.factorization p % 3 = 2 := by
          have h2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
          rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow, hp3]
          norm_num
        have hd : 3 ^ 1 ∣ 1 + p ^ n.factorization p := by
          norm_num; omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hd
      · exact Nat.zero_le _
    omega
