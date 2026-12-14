import OMAStatements.S_mo_402657
import Mathlib

/-!
Each summand vanishes in parts 1 and 2: if `p ^ 3 ∣ n = d * e` then `d` or `e` is not
squarefree (factorization count), and if `d * e = k ^ 2` with `d, e, k` squarefree then
`d = e` (compare factorizations), so the logarithm is `log 1 = 0`. Part 3 is a direct
computation over the divisors `{1, p}`.
-/

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p hp h3
    unfold OMA.S_mo_402657.f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdn, hn⟩ := hd
    have hde : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hde
      exact hn hde.symm
    have he0 : n / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hde
      exact hn hde.symm
    have key : moebius d = 0 ∨ moebius (n / d) = 0 := by
      by_contra hc
      rw [not_or] at hc
      have h1 := (moebius_ne_zero_iff_squarefree.mp hc.1).natFactorization_le_one p
      have h2 := (moebius_ne_zero_iff_squarefree.mp hc.2).natFactorization_le_one p
      have h3' := (hp.pow_dvd_iff_le_factorization hn).mp h3
      rw [← hde, Nat.factorization_mul hd0 he0, Finsupp.add_apply] at h3'
      omega
    rcases key with h | h <;> simp [h]
  · intro k hk
    unfold OMA.S_mo_402657.f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdn, hn⟩ := hd
    have hde : d * (k ^ 2 / d) = k ^ 2 := Nat.mul_div_cancel' hdn
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hde
      exact hn hde.symm
    have he0 : k ^ 2 / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hde
      exact hn hde.symm
    by_cases hc : moebius d = 0 ∨ moebius (k ^ 2 / d) = 0
    · rcases hc with h | h <;> simp [h]
    · rw [not_or] at hc
      have hfac := Nat.factorization_mul hd0 he0
      rw [hde, Nat.factorization_pow] at hfac
      have heq : d = k ^ 2 / d := Nat.eq_of_factorization_eq hd0 he0 (fun q => by
        have h1 := (moebius_ne_zero_iff_squarefree.mp hc.1).natFactorization_le_one q
        have h2 := (moebius_ne_zero_iff_squarefree.mp hc.2).natFactorization_le_one q
        have h4 := hk.natFactorization_le_one q
        have h5 := DFunLike.congr_fun hfac q
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h5
        omega)
      rw [← heq, div_self (Nat.cast_ne_zero.mpr hd0), Real.log_one, abs_zero, mul_zero]
  · intro p hp
    unfold OMA.S_mo_402657.f
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
      moebius_apply_one, moebius_apply_prime hp, Nat.cast_one, div_one, one_div (p : ℝ), Real.log_inv,
      abs_neg, abs_of_nonneg (Real.log_natCast_nonneg p)]
    push_cast
    ring
