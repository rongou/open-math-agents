import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2.H1 := by
  classical
  intro n hn r hr hodd hone
  have prime := Nat.prime_of_mem_primeFactors hr
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  let f := fun p : ℕ => p ^ n.factorization p + 1
  have prod_eq : ∏ p ∈ n.primeFactors, f p = 2 * n := by
    simpa only [f, Nat.add_comm] using hprod
  have hd : r ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [prod_eq]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) 2
  obtain ⟨p, hp, hdp⟩ := prime.prime.exists_mem_finset_dvd hd
  refine ⟨p, ⟨hp, hdp⟩, ?_⟩
  rintro q ⟨hq, hdq⟩
  by_contra hne
  let v := fun i => (f i).factorization r
  have nz (i : ℕ) : f i ≠ 0 := Nat.succ_ne_zero _
  have total := congrArg (fun m : ℕ => m.factorization r) prod_eq
  change (∏ i ∈ n.primeFactors, f i).factorization r = (2 * n).factorization r at total
  rw [Nat.factorization_prod (fun i _ => nz i), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply, hone,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hodd)] at total
  have split := sum_erase_add n.primeFactors v hp
  have bound := single_le_sum (f := v) (fun i _ => Nat.zero_le (v i))
    (mem_erase.mpr ⟨hne, hq⟩ : q ∈ n.primeFactors.erase p)
  have vp : 0 < v p := prime.factorization_pos_of_dvd (nz p) hdp
  have vq : 0 < v q := prime.factorization_pos_of_dvd (nz q) hdq
  change ∑ i ∈ n.primeFactors, v i = 0 + 1 at total
  omega
