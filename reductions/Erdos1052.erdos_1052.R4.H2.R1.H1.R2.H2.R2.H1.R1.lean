import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2_H1_R1

/-- Total incoming multiplicity from components with even exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 4 = 1 →
    ∑ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q).factorization p ≤ A

/-- Total incoming multiplicity from components with odd exponent. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 4 = 1 →
    ∑ q ∈ n.primeFactors.filter (fun q => ¬ Even (n.factorization q)),
      (1 + q ^ n.factorization q).factorization p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨2 * (A + C), ?_⟩
  intro n hn p hp hm r hr _ hd
  have h := congrArg (fun m : ℕ => m.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
    (2 * n).factorization p at h
  have hnd : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at h
  have he := add_le_add (hA n hn p hp hm) (hC n hn p hp hm)
  rw [Finset.sum_filter_add_sum_filter_not, h] at he
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hmone : (p : ZMod r) ^ n.factorization p = -1 := by linear_combination hz
  have hpow : (p : ZMod r) ^ (n.factorization p * 2) = 1 := by
    rw [pow_mul, hmone]
    ring
  obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hpos := (hpp.dvd_iff_one_le_factorization hn0).mp hpn
  have ho := Nat.le_of_dvd (by omega : 0 < n.factorization p * 2)
    (orderOf_dvd_of_pow_eq_one hpow)
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2_H1_R1
