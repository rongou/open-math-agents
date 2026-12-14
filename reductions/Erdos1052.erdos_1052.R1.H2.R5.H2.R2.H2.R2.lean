import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1

/-- Factor the seed modulo three. Some prime congruent to two has odd
multiplicity. Its multiplicative order at base two divides twice the
exponent but does not divide the exponent, giving the stated two-part. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → 4 ∣ a →
    ∃ r ∈ (1 + 2 ^ a).primeFactors, r % 3 = 2 ∧
      Odd ((1 + 2 ^ a).factorization r) ∧
      2 ^ (padicValNat 2 a + 1) ∣ r - 1

/-- Bound the support when the seed shares a prime with an odd component.
The shared prime has even multiplicity in the number but odd multiplicity
in the seed, and its residue class is restricted by the exponent at two. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    n.primeFactors.card ≤ K

lemma even_at_two_mod_three {q e : ℕ} (hq : q % 3 = 2)
    (h : ¬ 3 ∣ 1 + q ^ e) : Even e := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  apply h
  exact (show 3 ∣ 1 + q by omega).trans (by simpa using ho.nat_add_dvd_pow_add_pow 1 q)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H2 := by
  rintro hseed ⟨K, hK⟩
  have hfin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n p c hn hsq hp hp7 hmin he hc hc3 hodd hca h4 h3 h5 hall => ?_⟩
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  let a := padicValNat 2 n
  have ha : 0 < a := by dsimp [a]; omega
  have htwo : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ht : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, htwo]
    omega
  obtain ⟨r, hrseed, hr3, hrOdd, hrOrder⟩ := hseed a ha h4
  have hr := Nat.prime_of_mem_primeFactors hrseed
  have hd := Nat.dvd_of_mem_primeFactors hrseed
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have htseed : f 2 = 1 + 2 ^ a := by simp [f, htwo]
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n := prod_eq_two_mul hn
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hk, pow_succ] at hd
    omega
  have hfull : r ∣ 2 * n := by
    rw [← hprod]
    exact (htseed ▸ hd : r ∣ f 2).trans (Finset.dvd_prod_of_mem f ht)
  have hrn := (hr.dvd_mul.mp hfull).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hrEven := even_at_two_mod_three hr3 (hall r hrmem).1
  have hrp : r ≠ p := by
    rintro rfl
    rw [he] at hrEven
    exact (by decide : ¬ Even 1) hrEven
  let S := n.primeFactors.erase 2
  have hsplit : (∏ q ∈ S, f q) * f 2 = 2 * n :=
    (Finset.prod_erase_mul _ f ht).trans hprod
  have hpos (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hv := congrArg (fun m : ℕ => m.factorization r) hsplit
  change ((∏ q ∈ S, f q) * f 2).factorization r = (2 * n).factorization r at hv
  rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun q _ => hpos q) (hpos 2),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg hr2.symm, zero_add, htseed] at hv
  have hdiv : r ∣ ∏ q ∈ S, f q := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, zero_add] at hv
    exact (Nat.not_even_iff_odd.mpr hrOdd) (hv ▸ hrEven)
  obtain ⟨s, hs, hds⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdiv
  obtain ⟨hs2, hsmem⟩ := Finset.mem_erase.mp hs
  have hsp : s ≠ p := by
    rintro rfl
    change r ∣ 1 + s ^ n.factorization s at hds
    rw [he, pow_one, add_comm, hc] at hds
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hds))
  have hsr : s ≠ r := by
    rintro rfl
    have hvpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
    have hdPow := dvd_pow_self s (by omega : n.factorization s ≠ 0)
    exact hr.not_dvd_one ((Nat.dvd_add_left hdPow).mp hds)
  exact hK n p c r s hn hsq hp hp7 hmin he hc hc3 hodd hca h4 h3 h5 hall hrmem
    (lt_of_le_of_ne (hmin r hrmem hr2) hrp.symm) hr3 hrOrder hrOdd hrEven hsmem
    (lt_of_le_of_ne (hmin s hsmem hs2) hsp.symm) hsr hds

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2
