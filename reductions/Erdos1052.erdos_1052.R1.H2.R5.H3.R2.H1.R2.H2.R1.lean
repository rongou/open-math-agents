import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2

/-! Extract two bounded simple odd primes by truncating the abundancy product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2_H2_R1

open Finset

/-- Uniform cutoff for the tail of the exponent-one abundancy product. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    32 * (∏ p ∈ S, p) ≤ 25 * (∏ p ∈ S, (1 + p)) →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ B < p)
    15 * (∏ p ∈ T, (1 + p)) < 16 * ∏ p ∈ T, p

/-- Control the two-adic exponent after prescribing two distinct simple odd components. -/
def H2 : Prop :=
  ∀ p q : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    p ∈ S → q ∈ S → p ≠ q →
    32 * (∏ r ∈ S, r) ≤ 25 * (∏ r ∈ S, (1 + r)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2.H2 := by
  rintro ⟨B, hB⟩ hpair
  choose A hA using hpair
  let I := range (B + 1)
  refine ⟨I.sup (fun p => I.sup (A p)) + 2, ?_⟩
  intro n hn h9
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change 32 * (∏ p ∈ S, p) ≤ 25 * (∏ p ∈ S, (1 + p)) → _
  intro hratio
  let C := S.filter (fun p => p ≤ B)
  let T := S.filter (fun p => ¬ p ≤ B)
  have ht := hB n hn h9 hratio
  dsimp only at ht
  have heq : T = n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ B < p) := by
    ext p
    simp [T, S, and_assoc]
  rw [← heq] at ht
  have split (f : ℕ → ℕ) : (∏ p ∈ C, f p) * (∏ p ∈ T, f p) = ∏ p ∈ S, f p :=
    prod_filter_mul_prod_filter_not S _ f
  have hfull := hratio
  rw [← split, ← split (fun p => 1 + p)] at hratio
  have hlarge : 1 < C.card := by
    by_contra! hsmall
    have hc : 5 * (∏ p ∈ C, (1 + p)) ≤ 6 * ∏ p ∈ C, p := by
      rcases C.eq_empty_or_nonempty with hem | ⟨p, hp⟩
      · simp [hem]
      have hsing := eq_singleton_iff_unique_mem.mpr
        ⟨hp, fun q hq => Finset.card_le_one.mp hsmall q hq p hp⟩
      obtain ⟨hm, h2, hv⟩ := mem_filter.mp (mem_filter.mp hp).1
      have pr := Nat.prime_of_mem_primeFactors hm
      have h3 : 2 ≤ n.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h9
      have hp5 : 5 ≤ p := by
        by_contra! h
        have := pr.two_le
        have hne4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ pr)
        have hne3 : p ≠ 3 := by rintro rfl; omega
        omega
      simp only [hsing, prod_singleton]
      omega
    have hpos : 0 < ∏ p ∈ C, p := prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).pos
    have h₁ := Nat.mul_le_mul_right (5 * ∏ p ∈ T, (1 + p)) hc
    have h₂ := Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos (by decide : 0 < 2) hpos)
    nlinarith only [h₁, h₂, hratio]
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlarge
  obtain ⟨hpS, hpB⟩ := mem_filter.mp hp
  obtain ⟨hqS, hqB⟩ := mem_filter.mp hq
  have hb := hA p q n hn h9 hpS hqS hpq hfull
  have hu : A p q ≤ I.sup (A p) := le_sup (f := A p) (mem_range.mpr (by omega : q < B+1))
  have hw : I.sup (A p) ≤ I.sup (fun r => I.sup (A r)) :=
    le_sup (f := fun r => I.sup (A r)) (mem_range.mpr (by omega : p < B+1))
  have := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2_H2_R1
