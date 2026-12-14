import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2

/-! Count boundary predecessors using the two divisibility relations with the least odd prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2_H1_R1

/-- Bound residual primes occurring with multiplicity greater than one. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    (S.filter fun q => n.factorization q ≠ 1).card ≤ B

open scoped Classical in
/-- Bound residual primes of multiplicity one whose successor integer q+1
is not twice a prime. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    (S.filter fun q => n.factorization q = 1 ∧ ¬ ∃ r : ℕ, r.Prime ∧ q + 1 = 2 * r).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2.H1 := by
  classical
  intro h₁ h₂ e
  obtain ⟨A, ha⟩ := h₁ e
  obtain ⟨B, hb⟩ := h₂ e
  refine ⟨A + B + (1 + e + e), fun n p hn hp hp2 hmin he hpe => ?_⟩
  let S := (n.primeFactors.erase 2).filter fun q =>
    ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
  let U := S.filter fun q => n.factorization q ≠ 1
  let V := S.filter fun q => n.factorization q = 1 ∧ ¬ ∃ r : ℕ, r.Prime ∧ q + 1 = 2 * r
  let I := n.primeFactors.filter fun r => p ∣ 1 + r ^ n.factorization r
  let O := (n.primeFactors.erase 2).filter fun r => r ∣ 1 + p ^ e
  let D := ({2} ∪ I) ∪ O
  have hsub : (S.filter fun q => ¬ ∃ r ∈ S, q = 2 * r - 1) ⊆
      (U ∪ V) ∪ D.image (fun r => 2 * r - 1) := by
    intro q hq
    obtain ⟨hs, hstart⟩ := Finset.mem_filter.mp hq
    by_cases hq1 : n.factorization q = 1
    · by_cases h : ∃ r : ℕ, r.Prime ∧ q + 1 = 2 * r
      · obtain ⟨r, hr, hqr⟩ := h
        have hqf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1
        have hd : 1 + q ^ n.factorization q ∣ 2 * n := by
          rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
          exact Finset.dvd_prod_of_mem _ hqf
        have hd' : r ∣ 2 * n := dvd_trans (by
          simp [hq1, Nat.add_comm 1 q, hqr]) hd
        have hrd : r ∈ D := by
          by_cases hr2 : r = 2
          · simp [D, hr2]
          · have hrn : r ∣ n := (hr.dvd_mul.mp hd').resolve_left
                (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
            have hf := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
            have her := Finset.mem_erase.mpr ⟨hr2, hf⟩
            by_cases hi : p ∣ 1 + r ^ n.factorization r
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hi⟩))
            · by_cases ho : r ∣ 1 + p ^ e
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨her, ho⟩)
              · exact (hstart ⟨r, Finset.mem_filter.mpr ⟨her, hi, ho⟩, by omega⟩).elim
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hrd, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hq1, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hq1⟩))
  have hu : U.card ≤ A := ha n p hn hp hp2 hmin he hpe
  have hv : V.card ≤ B := hb n p hn hp hp2 hmin he hpe
  have hi : I.card ≤ e := hpe ▸ OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3.incoming_card hn
    (Nat.prime_of_mem_primeFactors hp) hp2
  have ho : O.card < e := OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3.outgoing_card
    (Nat.prime_of_mem_primeFactors hp) hp2 (by omega) hmin
  have hd : D.card ≤ 1 + e + e := calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (({2} : Finset ℕ).card + I.card) + O.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := by simp only [Finset.card_singleton]; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hu hv))
      (Finset.card_image_le.trans hd)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2_H1_R1
