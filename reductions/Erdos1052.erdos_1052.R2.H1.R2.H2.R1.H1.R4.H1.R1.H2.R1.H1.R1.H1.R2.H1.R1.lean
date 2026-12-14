import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

-- Count the occupied dyadic intervals above the cutoff.
def H1 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      (((n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧
        K < n.factorization q)).image (fun q => n.factorization q)).image Nat.log2).card ≤ B

-- Bound the number of distinct exponents inside any one dyadic interval.
def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ j : ℕ, (((n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧
        K < n.factorization q)).image (fun q => n.factorization q)).filter (fun e => Nat.log2 e = j)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨K, A, ha⟩ ⟨L, C, hc⟩
  refine ⟨max K L, A + C + A * C, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge
  let E (t : ℕ) := (n.primeFactors.filter (fun q =>
    (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧ t < n.factorization q)).image
      (fun q => n.factorization q)
  have sub {t u : ℕ} (htu : t ≤ u) : E u ⊆ E t := by
    apply Finset.image_subset_image
    intro q hq
    obtain ⟨hm, hd, he⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm, hd, lt_of_le_of_lt htu he⟩
  let S := E (max K L)
  have hi : (S.image Nat.log2).card ≤ A :=
    (Finset.card_le_card (Finset.image_subset_image (sub (le_max_left K L)))).trans
      (ha n hn hfour p hp hodd hmod (by omega))
  have hf (j : ℕ) : (S.filter (fun e => Nat.log2 e = j)).card ≤ C := by
    apply le_trans (Finset.card_le_card ?_) (hc n hn hfour p hp hodd hmod (by omega) j)
    intro e he
    obtain ⟨hm, hj⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨sub (le_max_right K L) hm, hj⟩
  change S.card ≤ _
  calc
    S.card = ∑ j ∈ S.image Nat.log2, (S.filter (fun e => Nat.log2 e = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem Nat.log2 he)
    _ ≤ ∑ _j ∈ S.image Nat.log2, C := Finset.sum_le_sum (fun j _ => hf j)
    _ = (S.image Nat.log2).card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C hi
    _ ≤ _ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
