import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1

-- Count linear shifted divisors, independently of the exponent of q.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => 5 ∣ q + 1 ∧ q + 1 ∣ 2 * n)).card ≤ A

-- Count quadratic shifted divisors under the same residue restriction.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => 5 ∣ q ^ 2 + 1 ∧ q ^ 2 + 1 ∣ 2 * n)).card ≤ B

lemma shifted_dvd {n q d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q = d * k) (hk : Odd k) :
    q ^ d + 1 ∣ 2 * n := by
  have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, he, pow_mul, add_comm] at h
  apply dvd_trans _ h
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (q ^ d) 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn => ?_⟩
  apply le_trans _ (Nat.add_le_add (hA n hn) (hB n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hcond⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_union.mpr
  rcases hcond with ⟨hr, he⟩ | ⟨hr, he⟩
  · left
    refine Finset.mem_filter.mpr ⟨hq, by omega, ?_⟩
    simpa using shifted_dvd (d := 1) hn hq (one_mul _).symm he
  · right
    apply Finset.mem_filter.mpr
    refine ⟨hq, ?_, shifted_dvd (d := 2) (k := n.factorization q / 2) hn hq
      (by omega) ⟨n.factorization q / 4, by omega⟩⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hr with hr | hr <;> rw [hr] <;> decide

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1
