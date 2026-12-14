import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H3_R1

/-- Control common prime divisors of two shifted prime bases. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    q ∣ Nat.gcd (1 + p) (1 + r) → (1 + q).factorization 2 ≤ A

/-- Control common primes in two residual factors after removing the gcd
with the shifted base. For odd exponents this removes the full linear factor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    let residual := fun p : ℕ =>
      let x := 1 + p ^ n.factorization p
      x / Nat.gcd x (1 + p)
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    q ∣ Nat.gcd (residual p) (residual r) → (1 + q).factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns q hq hne ho hthree
  let x := fun p : ℕ => 1 + p ^ n.factorization p
  let S := n.primeFactors.filter (fun p => q ∣ x p)
  change 3 ≤ S.card at hthree
  let linear := fun p : ℕ => q ∣ 1 + p
  have partition := Finset.card_filter_add_card_filter_not (s := S) linear
  by_cases h : 1 < (S.filter linear).card
  · obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp h
    obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrS, hrL⟩ := Finset.mem_filter.mp hr
    exact (hA n hn hns q hq hne ho p (Finset.mem_filter.mp hpS).1
      r (Finset.mem_filter.mp hrS).1 hpr (Nat.dvd_gcd hpL hrL)).trans (le_max_left _ _)
  · have hpair : 1 < (S.filter (fun p => ¬ linear p)).card := by omega
    obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hpair
    have extract (t : ℕ) (ht : t ∈ S.filter (fun t => ¬ linear t)) :
        t ∈ n.primeFactors ∧ q ∣ x t / Nat.gcd (x t) (1 + t) := by
      obtain ⟨htS, hnl⟩ := Finset.mem_filter.mp ht
      obtain ⟨htn, htq⟩ := Finset.mem_filter.mp htS
      refine ⟨htn, ?_⟩
      have hd := Nat.gcd_dvd_left (x t) (1 + t)
      rw [← Nat.div_mul_cancel hd] at htq
      exact ((Nat.prime_of_mem_primeFactors hq).dvd_mul.mp htq).resolve_right
        (fun hg => hnl (hg.trans (Nat.gcd_dvd_right _ _)))
    exact (hB n hn hns q hq hne ho p (extract p hp).1 r (extract r hr).1
      hpr (Nat.dvd_gcd (extract p hp).2 (extract r hr).2)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H3_R1
