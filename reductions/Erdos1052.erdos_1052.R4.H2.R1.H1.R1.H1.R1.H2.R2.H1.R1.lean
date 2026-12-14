import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (2 * n).factorization 5 ≤ a

def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => Even (n.factorization q) ∧
      5 ∣ q + 1 ∧ q + 1 ∣ 2 * n)).card ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => Odd (n.factorization q) ∧ 5 ∣ q + 1)
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hS : S.card ≤ (2 * n).factorization 5 := by
    calc
      S.card = ∑ q ∈ S, 1 := by simp
      _ ≤ ∑ q ∈ S, (f q).factorization 5 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨ho, hd⟩ := (Finset.mem_filter.mp hq).2
        apply Nat.Prime.factorization_pos_of_dvd (by decide) (by dsimp [f]; omega)
        apply dvd_trans hd
        simpa [f, add_comm] using ho.nat_add_dvd_pow_add_pow q 1
      _ ≤ ∑ q ∈ n.primeFactors, (f q).factorization 5 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
      _ = (2 * n).factorization 5 := by
        rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn,
          Nat.factorization_prod_apply (fun q _ => by omega)]
  apply le_trans _ (Nat.add_le_add (hS.trans (ha n hn)) (hb n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hm, hd, ht⟩ := Finset.mem_filter.mp hq
  rcases Nat.even_or_odd (n.factorization q) with he | ho
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, he, hd, ht⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, ho, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1
