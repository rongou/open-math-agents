import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1

-- Only a bounded number of contributors lie above a fixed exponent cutoff.
def H1 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      (n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧
        K < n.factorization q)).card ≤ B

-- Small positive exponents force their orders into a short interval.
def H2 : Prop :=
  ∀ p q e K : ℕ, p.Prime → p ≠ 2 → 0 < e → e ≤ K → p ∣ 1 + q ^ e →
    orderOf (q : ZMod p) < 2 * K + 1

lemma small_orders : H2 := by
  intro p q e K hp ho he hk hd
  have h := (OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1.order_constraints hp ho hd).1
  have := Nat.le_of_dvd (by omega : 0 < e + e) h
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1.H1 := by
  rintro ⟨K, B, hB⟩ hK
  refine ⟨2 * K + 1 + B, ?_⟩
  intro n hn hc p hp ho hm he
  let s := n.primeFactors.filter (fun q => (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧
    K < n.factorization q)
  let f := fun q : ℕ => orderOf (q : ZMod p)
  have hs : s.card ≤ B := hB n hn hc p hp ho hm (by omega)
  apply le_trans (Finset.card_le_card (t := Finset.range (2 * K + 1) ∪ s.image f) ?_)
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (by simp) (Finset.card_image_le.trans hs))
  intro d hd
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hq, hne, hdvd⟩ := Finset.mem_filter.mp hq
  by_cases h : K < n.factorization q
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
      ⟨hq, ⟨hne, hdvd⟩, h⟩, rfl⟩)
  · apply Finset.mem_union_left _ (Finset.mem_range.mpr _)
    exact hK p q _ K hp ho (Nat.pos_of_ne_zero (by
      simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mp
        (show q ∈ n.factorization.support from by simpa using hq)))) (by omega) hdvd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1
