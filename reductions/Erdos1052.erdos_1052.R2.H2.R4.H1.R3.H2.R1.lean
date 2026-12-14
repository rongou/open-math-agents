import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3

/-! Strip the squarefree Fermat factor before bounding the possible indices. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R1

/- Strip the forced prime factors of an odd numerator. Coprimality
with the right coefficient and denominator makes their multiplicities
at most one. The remaining support avoids every stripped factor. -/
def H1 : Prop :=
  ∀ (P Q x d : ℕ) (S : Finset ℕ), 0 < P → 0 < Q → 0 < d →
    x.Coprime Q → x.Coprime d → (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
    P * x * (∏ p ∈ S, (1+p)) = Q * d * ∏ p ∈ S, p →
    Squarefree x ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) ∧
      P * (∏ r ∈ x.primeFactors, (1+r)) * (∏ p ∈ T, (1+p)) =
        Q * d * ∏ p ∈ T, p

/- For squarefree Fermat numbers, study the shifted product of their
prime factors as a new source. Test completions using only primes
outside the Fermat number. -/
def H2 : Prop :=
  ∀ P Q : ℕ, 0 < P → 0 < Q →
    {k : ℕ | let x := Nat.fermatNumber k
      Squarefree x ∧ ∃ T : Finset ℕ,
        (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) ∧
        P * (∏ r ∈ x.primeFactors, (1+r)) * (∏ p ∈ T, (1+p)) =
          Q * 2^(2^k : ℕ) * ∏ p ∈ T, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3.H2 := by
  intro strip finite P Q hp hq
  obtain ⟨M,hM⟩ := (finite P Q hp hq).bddAbove
  refine ⟨0, max Q (Nat.fermatNumber M), ?_⟩
  intro k S _ primes balance
  let x := Nat.fermatNumber k
  by_cases cop : x.Coprime Q
  · have adj : x.Coprime (2^(2^k : ℕ)) := by
      simp [x, Nat.fermatNumber, Nat.coprime_comm]
    have good := strip P Q x _ S hp hq (by positivity) cop adj primes balance
    have le : k ≤ M := hM good
    have size : x ≤ Nat.fermatNumber M := by
      unfold x Nat.fermatNumber
      gcongr <;> norm_num
    exact ⟨x.minFac, (Nat.minFac_le (by have := Nat.two_pow_pos (2^k)
                                        change 0 < 2^(2^k : ℕ)+1
                                        omega)).trans (size.trans (Nat.le_max_right ..)),
      Nat.minFac_prime (by have := Nat.two_pow_pos (2^k)
                           change 2^(2^k : ℕ)+1 ≠ 1
                           omega), Nat.minFac_dvd x⟩
  · obtain ⟨r,hr,hd,hdiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    exact ⟨r, (Nat.le_of_dvd hq hdiv).trans (Nat.le_max_left ..), hr, hd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R1
