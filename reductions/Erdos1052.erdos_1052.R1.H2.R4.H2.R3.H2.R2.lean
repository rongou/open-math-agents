import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2

/-- Bound the number of distinct pairwise gcd values of shifted prime powers. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let f := fun p => 1 + p ^ n.factorization p
    (n.primeFactors.offDiag.image fun u => Nat.gcd (f u.1) (f u.2)).card ≤ A

/-- Bound the number of distinct primes shared by any one pair. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      (Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r)).primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn hs => ?_⟩
  let f := fun p => 1 + p ^ n.factorization p
  let G := n.primeFactors.offDiag.image fun u => Nat.gcd (f u.1) (f u.2)
  apply (Finset.card_le_card (t := G.biUnion Nat.primeFactors) ?_).trans
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _g ∈ G, B := by
        apply Finset.sum_le_sum
        intro g hg
        obtain ⟨⟨p,r⟩, hpr, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hp, hr, hne⟩ := Finset.mem_offDiag.mp hpr
        exact hB n hn hs p hp r hr hne
      _ = G.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right B (hA n hn hs)
  · intro q hq
    obtain ⟨hqbase, hcount, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, r, hr, hne⟩ := Finset.one_lt_card.mp hcount
    obtain ⟨hp, hvp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, hvr⟩ := Finset.mem_filter.mp hr
    have hd (x : ℕ) (hv : Odd ((f x).factorization q)) : q ∣ f x := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hv
      exact (by simpa using hv : False)
    have hpair : (p,r) ∈ n.primeFactors.offDiag := Finset.mem_offDiag.mpr ⟨hp, hr, hne⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨Nat.gcd (f p) (f r), Finset.mem_image.mpr ⟨(p,r), hpair, rfl⟩, ?_⟩
    apply (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqbase).2).mem_primeFactors
    · exact Nat.dvd_gcd (hd p hvp) (hd r hvr)
    · exact (Nat.gcd_pos_of_pos_left _ (by dsimp [f]; positivity)).ne'

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2
