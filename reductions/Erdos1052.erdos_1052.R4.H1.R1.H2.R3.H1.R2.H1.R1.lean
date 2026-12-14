import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2

/-! Count local prime factors using two overlapping dyadic intervals. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1

/-- Polynomial control of the part shared by the central binomial coefficient,
the unitary perfect number, and the successor of its prime factor. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ∀ m : ℕ, 0 < m →
        (n.gcd (1 + q)).gcd ((2 * m).choose m) ≤ (m + 1) ^ C

/-- Every prime strictly between m and 2m divides the central binomial
coefficient. Their product detects the number of such divisors of d,
with one extra place for the lower endpoint. -/
def H2 : Prop :=
  ∀ d m C : ℕ, 0 < d → 0 < m →
    d.gcd ((2 * m).choose m) ≤ (m + 1) ^ C →
    (d.primeFactors.filter (fun p => m ≤ p ∧ p ≤ 2 * m)).card ≤ C + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2.H1 := by
  classical
  rintro ⟨C, hC⟩ hcount
  refine ⟨(C + 1) + (C + 1), ?_⟩
  intro n hn q hq hodd hone
  intro S
  intro x hx
  change x ∈ S at hx
  have hxpos := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).pos
  let d := n.gcd (1 + q)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn.2
  let band := fun m : ℕ => d.primeFactors.filter (fun p => m ≤ p ∧ p ≤ 2 * m)
  have bound (m : ℕ) (hm : 0 < m) : (band m).card ≤ C + 1 :=
    hcount d m C hd hm (hC n hn q hq hodd hone m hm)
  let m := (x + 1) / 2
  have hm : 0 < m := by dsimp [m]; omega
  have cover : S.filter (fun p => p ≤ 2 * x ∧ x ≤ 2 * p) ⊆ band m ∪ band x := by
    intro p hp
    obtain ⟨hpS, hpupper, hplower⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpq, -, hpow⟩ := Finset.mem_filter.mp hpS
    have hpn : p ∣ n := by
      by_contra h
      have := Nat.factorization_eq_zero_of_not_dvd h
      omega
    have hpd : p ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq,
        Nat.dvd_gcd hpn (Nat.dvd_of_mem_primeFactors hpq), hd.ne'⟩
    by_cases hpx : p < x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpd, by dsimp [m]; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpd, by omega⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (bound m hm) (bound x hxpos)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1
