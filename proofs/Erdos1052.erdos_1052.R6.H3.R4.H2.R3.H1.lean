import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

/-! The unitary divisor product modulo three determines the parity of the odd-prime count. -/
open OMA.R_Erdos1052_erdos_1052_R6_H3_R4

private lemma prod_mod_three {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, f p % 3 = 2) :
    (∏ p ∈ s, f p) % 3 = 2 ^ s.card % 3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
      Nat.mul_mod, h a (Finset.mem_insert_self a s),
      ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
    conv_rhs => rw [Nat.mul_mod]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H1 := by
  intro n hn he ha hodd
  have hfac := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]
    omega
  have htwo : 2 ^ n.factorization 2 % 3 = 1 := by
    rw [hfac]
    exact pow_mod3_of_mod3_eq2_even (by decide) he
  have hres (p) (hp : p ∈ n.primeFactors.erase 2) :
      p ^ n.factorization p % 3 = 1 := by
    have := hodd p hp
    omega
  have hnprod := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  rw [← Finset.mul_prod_erase _ _ hmem] at hnprod
  have hnmod : n % 3 = 1 := by
    rw [hnprod, Nat.mul_mod, htwo, prod_mod3_eq1 hres]
  by_contra h
  have hk := pow_mod3_of_mod3_eq2_odd (p := 2) (by decide) (Nat.not_even_iff_odd.mp h)
  have hplus (p) (hp : p ∈ n.primeFactors.erase 2) :
      (1 + p ^ n.factorization p) % 3 = 2 := by
    have := hres p hp
    omega
  have hbal := upc_formula hn
  rw [← Finset.mul_prod_erase _ _ hmem] at hbal
  have hm := congrArg (fun x : ℕ => x % 3) hbal
  rw [Nat.mul_mod, Nat.add_mod, htwo, prod_mod_three hplus, hk,
    Nat.mul_mod 2 n, hnmod] at hm
  contradiction
