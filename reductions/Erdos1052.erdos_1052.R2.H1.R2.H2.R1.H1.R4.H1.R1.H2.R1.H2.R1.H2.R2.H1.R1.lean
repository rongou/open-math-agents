import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Bound the length of a divisibility chain of represented exponents.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ),
    (∀ e ∈ T, ∃ q ∈ n.primeFactors, q ≠ p ∧ (q : ZMod p) = a ∧
      n.factorization q = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → x ∣ y) → T.card ≤ B

-- Bound the size of a divisibility antichain of represented exponents.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ),
    (∀ e ∈ T, ∃ q ∈ n.primeFactors, q ≠ p ∧ (q : ZMod p) = a ∧
      n.factorization q = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → ¬ x ∣ y) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + B * (A + 1), ?_⟩
  intro n hn hc p hp ho hm he a
  let S := (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧
    orderOf a ∣ n.factorization q + n.factorization q ∧
    ¬ orderOf a ∣ n.factorization q)).image (fun q => n.factorization q)
  have witness (T : Finset ℕ) (ht : T ⊆ S) (e) (het : e ∈ T) :
      ∃ q ∈ n.primeFactors, q ≠ p ∧ (q : ZMod p) = a ∧
        n.factorization q = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (ht het)
    obtain ⟨hq, hne, ha, hd, hnd⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hq, hne, ha, rfl, hd, hnd⟩
  let chains (x : ℕ) := S.powerset.filter (fun T =>
    (∀ t ∈ T, t < x ∧ t ∣ x) ∧ (∀ t ∈ T, ∀ u ∈ T, t < u → t ∣ u))
  have nonempty (x) : (chains x).Nonempty := ⟨∅, by simp [chains]⟩
  choose C hC hmax using fun x => (chains x).exists_max_image Finset.card (nonempty x)
  let rank := fun x => (C x).card
  have incr (x y : ℕ) (hx : x ∈ S) (hlt : x < y) (hd : x ∣ y) : rank x < rank y := by
    obtain ⟨hs, hall, hchain⟩ := Finset.mem_filter.mp (hC x)
    have hnew : insert x (C x) ∈ chains y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hlt, hd⟩
        · exact ⟨lt_trans (hall t ht).1 hlt, dvd_trans (hall t ht).2 hd⟩
      · intro t ht u hu htu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · exact dvd_refl _
          · exact (hall t ht).2
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · exact False.elim ((asymm htu) (hall u hu).1)
          · exact hchain t ht u hu htu
    have h := hmax y _ hnew
    have hx' : x ∉ C x := fun hx' => (lt_irrefl x) (hall x hx').1
    simpa [rank, Finset.card_insert_of_notMem hx', Nat.succ_le_iff] using h
  have ranks : S.image rank ⊆ Finset.range (A + 1) := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, _, hchain⟩ := Finset.mem_filter.mp (hC x)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hA n hn hc p hp ho hm (by omega) a
      (C x) (witness _ (Finset.mem_powerset.mp hs)) hchain))
  have fibers (k) (_ : k ∈ S.image rank) : (S.filter (fun x => rank x = k)).card ≤ B := by
    apply hB n hn hc p hp ho hm (by omega) a _ (witness _ (Finset.filter_subset _ _))
    intro x hx y hy hlt hd
    have h := incr x y (Finset.mem_filter.mp hx).1 hlt hd
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at h
    exact (lt_irrefl _) h
  have hb := Finset.card_le_mul_card_image S B fibers
  have hr := Finset.card_le_card ranks
  rw [Finset.card_range] at hr
  exact (hb.trans (Nat.mul_le_mul_left B hr)).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
