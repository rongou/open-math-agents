import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1
import Mathlib.NumberTheory.PowModTotient

/-! Count prime-power factors contributing to the valuation of the unitary divisor sum. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H1 := by
  intro n hn p hp hp2
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  let S := n.primeFactors.filter (fun q => q ≠ p ∧
    p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  change S.card ≤ n.factorization p
  calc
    S.card = ∑ _q ∈ S, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ q ∈ S, (1 + q ^ n.factorization q).factorization p := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hmem, hne, hd⟩ := Finset.mem_filter.mp hq
      have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hmem) hp).mpr hne
      have hpow : q ^ n.factorization q ≡ q ^ (n.factorization q % (p - 1)) [MOD p] := by
        simpa only [Nat.ModEq, Nat.totient_prime hp] using
          (Nat.pow_totient_mod (k := n.factorization q) hp.one_lt hcop)
      apply (hp.dvd_iff_one_le_factorization (by positivity)).mp
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization p := by
      have hval := congrArg (fun m : ℕ => m.factorization p) hprod
      change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
        (2 * n).factorization p at hval
      rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply] at hval
      simpa only [Nat.factorization_mul (by decide : 2 ≠ 0) hnpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hp2, if_false,
        zero_add] using hval
