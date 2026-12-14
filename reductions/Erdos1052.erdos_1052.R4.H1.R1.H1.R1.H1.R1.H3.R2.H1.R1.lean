import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2

/-! Count contributing bases by assigning each residual cyclotomic factor a prime divisor. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

-- For p = 3k + 2, the sixth cyclotomic factor is 3 times
-- 3k(k+1) + 1. Removing the forced factor 3 leaves a nonunit for p > 2.
-- A bounded set of primes meets all these residual factors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ t : Finset ℕ, t.card ≤ A ∧ ∀ p ∈ n.primeFactors,
      p ≠ 2 → p % 3 = 2 → Odd (n.factorization p) → 3 ∣ n.factorization p →
      ∃ q ∈ t, q.Prime ∧ q ∣ 3 * (p / 3) * (p / 3 + 1) + 1

-- Bound the number of residual factors incident to a single prime.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime →
    (n.primeFactors.filter fun p => p % 3 = 2 ∧ Odd (n.factorization p) ∧
      3 ∣ n.factorization p ∧ q ∣ 3 * (p / 3) * (p / 3 + 1) + 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2.H1 := by
  classical
  rintro ⟨A, cover⟩ ⟨B, incidence⟩
  refine ⟨B * A + 1, fun n hn => ?_⟩
  obtain ⟨t, ht, hit⟩ := cover n hn
  let s := n.primeFactors.filter fun p =>
    p % 3 = 2 ∧ Odd (n.factorization p) ∧ 3 ∣ n.factorization p
  change s.card ≤ _
  have existsPrime (p : ℕ) (hp : p ∈ s.erase 2) :
      ∃ q ∈ t, q.Prime ∧ q ∣ 3 * (p / 3) * (p / 3 + 1) + 1 := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
    obtain ⟨hmem, hmod, hodd, hdiv⟩ := Finset.mem_filter.mp hs
    exact hit p hmem hne hmod hodd hdiv
  let f (p : ℕ) := if hp : p ∈ s.erase 2 then (existsPrime p hp).choose else 1
  have spec (p : ℕ) (hp : p ∈ s.erase 2) :
      f p ∈ t ∧ (f p).Prime ∧ f p ∣ 3 * (p / 3) * (p / 3 + 1) + 1 := by
    simpa only [f, dif_pos hp] using (existsPrime p hp).choose_spec
  have hb : (s.erase 2).card ≤ B * t.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := f) (fun p hp => (spec p hp).1)
    intro q hq
    by_cases prime : q.Prime
    · apply le_trans _ (incidence n hn q prime)
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hmod, hodd, hd⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)
      exact Finset.mem_filter.mpr ⟨hm, hmod, hodd, hd, he ▸ (spec p hs).2.2⟩
    · have empty : ((s.erase 2).filter fun p => f p = q) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
        exact prime (he ▸ (spec p hs).2.1)
      simp [empty]
  have bound := hb.trans (Nat.mul_le_mul_left B ht)
  by_cases h : 2 ∈ s
  · have := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at bound
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1
