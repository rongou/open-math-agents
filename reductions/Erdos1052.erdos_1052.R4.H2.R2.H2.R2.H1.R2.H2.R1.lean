import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2

/-! Count shared primes by covering pairs of components whose shifts share an odd prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2_H2_R1

open Finset

/-- Removing boundedly many components leaves shifts with pairwise disjoint odd support. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ t ⊆ n.primeFactors, t.card ≤ K ∧
      ∀ q ∈ n.primeFactors \ t, ∀ r ∈ n.primeFactors \ t, q ≠ r →
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q ^ n.factorization q + 1 →
          ¬ p ∣ r ^ n.factorization r + 1

/-- A single shift has boundedly many odd primes recurring in other shifts. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (((q ^ n.factorization q + 1).primeFactors.erase 2).filter
      (fun p => ∃ r ∈ n.primeFactors.erase q, p ∣ r ^ n.factorization r + 1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K * D, fun n hn u hu => ?_⟩
  obtain ⟨t, ht, hsize, hsep⟩ := hK n hn
  let f := fun q : ℕ => q ^ n.factorization q + 1
  let S := fun q : ℕ => ((f q).primeFactors.erase 2).filter
    (fun p => ∃ r ∈ n.primeFactors.erase q, p ∣ f r)
  apply le_trans (card_le_card (t := t.biUnion S) ?_)
  · calc
      (t.biUnion S).card ≤ ∑ q ∈ t, (S q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ t, D := sum_le_sum fun q hq => hD n hn q (ht hq)
      _ ≤ K * D := by simpa using Nat.mul_le_mul_right D hsize
  · intro p h
    obtain ⟨hp2, hpg⟩ := mem_erase.mp h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpg
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff (S := u) f).mp
      (dvd_trans hd (Nat.gcd_dvd_left _ _))
    obtain ⟨r, hr, hdr⟩ := (hp.prime.dvd_finsetProd_iff (S := n.primeFactors \ u) f).mp
      (dvd_trans hd (Nat.gcd_dvd_right _ _))
    obtain ⟨hrs, hru⟩ := mem_sdiff.mp hr
    have hne : q ≠ r := fun e => hru (e ▸ hq)
    have pack (a b : ℕ) (ha : a ∈ t) (hb : b ∈ n.primeFactors) (hab : b ≠ a)
        (hpa : p ∣ f a) (hpb : p ∣ f b) : p ∈ t.biUnion S :=
      mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_erase.mpr ⟨hp2,
        Nat.mem_primeFactors.mpr ⟨hp, hpa, Nat.succ_ne_zero _⟩⟩,
        b, mem_erase.mpr ⟨hab, hb⟩, hpb⟩⟩
    by_cases hqt : q ∈ t
    · exact pack q r hqt hrs hne.symm hdq hdr
    by_cases hrt : r ∈ t
    · exact pack r q hrt (hu hq) hne hdr hdq
    exact (hsep q (mem_sdiff.mpr ⟨hu hq, hqt⟩) r (mem_sdiff.mpr ⟨hrs, hrt⟩)
      hne p hp hp2 hdq hdr).elim

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2_H2_R1
