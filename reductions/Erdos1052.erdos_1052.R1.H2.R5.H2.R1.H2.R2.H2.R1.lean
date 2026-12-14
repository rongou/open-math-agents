import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    let S := n.primeFactors.filter (fun r => r % 3 = 2 ∧ Even (n.factorization r))
    let f := fun r : ℕ => (1 + r ^ n.factorization r).primeFactors.sup id
    (S.image f).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    let S := n.primeFactors.filter (fun r => r % 3 = 2 ∧ Even (n.factorization r))
    let f := fun r : ℕ => (1 + r ^ n.factorization r).primeFactors.sup id
    ∀ b ∈ S.image f, (2 * n).factorization b ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hA n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hB n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  let S := n.primeFactors.filter (fun r => r % 3 = 2 ∧ Even (n.factorization r))
  let g := fun r : ℕ => 1 + r ^ n.factorization r
  let f := fun r : ℕ => (g r).primeFactors.sup id
  change (S.image f).card ≤ A at hA
  change ∀ b ∈ S.image f, (2 * n).factorization b ≤ B at hB
  change S.card ≤ B * A
  apply le_trans (Finset.card_le_mul_card_image (f := f) S B ?_) (Nat.mul_le_mul_left B hA)
  intro b hb
  let T := S.filter (fun r => f r = b)
  have hsub : T ⊆ n.primeFactors := fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have positive (r : ℕ) (hr : r ∈ T) : 1 ≤ (g r).factorization b := by
    have hpos := (Nat.prime_of_mem_primeFactors (hsub hr)).pos
    have hg : 1 < g r := by dsimp [g]; have := pow_pos hpos (n.factorization r); omega
    have hne : (g r).primeFactors.Nonempty :=
      ⟨(g r).minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
    have hmem : f r ∈ (g r).primeFactors := by
      simpa [f] using (Finset.sup_mem_of_nonempty (f := id) hne)
    rw [(Finset.mem_filter.mp hr).2] at hmem
    obtain ⟨hprime, hd, hnz⟩ := Nat.mem_primeFactors.mp hmem
    exact hprime.factorization_pos_of_dvd hnz hd
  calc
    T.card = ∑ _ ∈ T, 1 := by simp
    _ ≤ ∑ r ∈ T, (g r).factorization b := Finset.sum_le_sum positive
    _ ≤ ∑ r ∈ n.primeFactors, (g r).factorization b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ = (n.primeFactors.prod g).factorization b :=
      (Nat.factorization_prod_apply (fun r _ => by dsimp [g]; omega)).symm
    _ = (2 * n).factorization b := by rw [show n.primeFactors.prod g = 2 * n from
        OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    _ ≤ B := hB b hb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2_H2_R1
