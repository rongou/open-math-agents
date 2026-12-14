import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @cole-dexter and GPT-6 via Codex. Earlier submission with Fable 5.2.

-- Expand the gcd over the primes of c and recombine the filtered products
-- before comparing their factors. Only the primes dividing F require LTE.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H3 := by
  intro a c ha hc F
  let x : ℕ := 2 ^ (2 ^ a.factorization 2)
  let m := ordCompl[2] a
  have hodd : Odd m := (Nat.coprime_ordCompl Nat.prime_two ha.ne').odd_of_left
  have hpow : 2 ^ a + 1 = x ^ m + 1 ^ m := by
    unfold x m
    rw [one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hd : F ∣ 2 ^ a + 1 := by
    rw [hpow]
    exact Odd.nat_add_dvd_pow_add_pow x 1 hodd
  have hpos : 0 < (2 ^ a + 1) / F :=
    Nat.div_pos (Nat.le_of_dvd (by positivity) hd) (Nat.succ_pos _)
  have hsub := Nat.primeFactors_mono
    (Nat.gcd_dvd_left c ((2 ^ a + 1) / F)) hc.ne'
  refine (Nat.prod_factorization_pow_eq_self (Nat.gcd_ne_zero_left hc.ne')).symm.trans ?_
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun p _ => pow_zero p),
    Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [Nat.factorization_gcd hc.ne' hpos.ne', Finsupp.inf_apply,
    Nat.factorization_div hd, Finsupp.tsub_apply]
  by_cases h : p ∣ F
  · have prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨prime⟩
    have hx : ¬ p ∣ x := fun t => prime.not_dvd_one ((Nat.dvd_add_right t).mp h)
    have hne : p ≠ 2 := by
      rintro rfl
      exact hx (dvd_pow_self _ (by positivity))
    have lift := padicValNat.pow_add_pow (prime.odd_of_ne_two hne)
      (x := x) (y := 1) h hx hodd
    rw [← hpow, show x + 1 = F from rfl] at lift
    simp only [← Nat.factorization_def _ prime] at lift
    simp [h, lift, m]
  · simp [h, Nat.factorization_eq_zero_of_not_dvd h]
