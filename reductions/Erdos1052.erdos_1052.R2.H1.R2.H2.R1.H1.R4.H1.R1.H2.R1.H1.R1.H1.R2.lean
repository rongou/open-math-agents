import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2

-- Count represented exponent values, with each value counted once.
def H1 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ((n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧
        K < n.factorization q)).image (fun q => n.factorization q)).card ≤ B

-- Bound the number of roots coming from prime factors of one prescribed exponent.
def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ e : ℕ, K < e →
        (n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
          n.factorization q = e)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨K, A, ha⟩ ⟨L, C, hc⟩
  refine ⟨max K L, A + C + A * C, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge
  let f := fun q : ℕ => n.factorization q
  let S := n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ f q) ∧ max K L < f q)
  change S.card ≤ _
  have hi : (S.image f).card ≤ A := by
    apply le_trans (Finset.card_le_card (Finset.image_subset_image ?_))
      (ha n hn hfour p hp hodd hmod (by omega))
    intro q hq
    obtain ⟨hm, hd, he⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm, hd, lt_of_le_of_lt (le_max_left K L) he⟩
  have hf (e : ℕ) (he : e ∈ S.image f) : (S.filter (fun q => f q = e)).card ≤ C := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
    have hL := lt_of_le_of_lt (le_max_right K L) (Finset.mem_filter.mp hr).2.2
    apply le_trans (Finset.card_le_card ?_) (hc n hn hfour p hp hodd hmod (by omega) _ hL)
    intro q hq
    obtain ⟨hm, eq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm, ⟨hne, hd⟩, _⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm, hne, eq ▸ hd, eq⟩
  calc
    S.card = ∑ e ∈ S.image f, (S.filter (fun q => f q = e)).card :=
      Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem f hq)
    _ ≤ ∑ _e ∈ S.image f, C := Finset.sum_le_sum hf
    _ = (S.image f).card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C hi
    _ ≤ _ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2
