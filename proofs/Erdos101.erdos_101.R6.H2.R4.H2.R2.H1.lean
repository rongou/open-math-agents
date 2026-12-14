import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R2

-- Step Erdos101.erdos_101.R6.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R4.H2.R2
-- Credit: @josusanmartin
-- Double counting: each b in B gives at least D squared ordered pairs of distinct neighbours on two distinct lines through b, since a point and b determine the line, so some pair is shared by an average share of B.

open Finset EuclideanGeometry

lemma oma_uniq (inc : ℝ² → ℝ² → Prop) (hinc : ∀ a q, inc a q ↔ q 1 = a 0 * q 0 - a 1)
    {a b q q' : ℝ²} (hab : a ≠ b) (h1 : inc a q) (h2 : inc b q) (h3 : inc a q') (h4 : inc b q') :
    q = q' := by
  rw [hinc] at h1 h2 h3 h4
  have h0 : a 0 ≠ b 0 := by
    intro e
    apply hab
    ext i
    fin_cases i
    · exact e
    · simp only [Fin.mk_one, Fin.isValue]
      rw [e] at h1
      linarith
  have hs : a 0 - b 0 ≠ 0 := sub_ne_zero.2 h0
  have e0 : q 0 = q' 0 := by
    have k1 : (a 0 - b 0) * q 0 = a 1 - b 1 := by linarith
    have k2 : (a 0 - b 0) * q' 0 = a 1 - b 1 := by linarith
    exact mul_left_cancel₀ hs (k1.trans k2.symm)
  ext i
  fin_cases i
  · exact e0
  · simp only [Fin.mk_one, Fin.isValue]
    rw [h1, h3, e0]

lemma oma_main (inc : ℝ² → ℝ² → Prop) (hinc : ∀ a q, inc a q ↔ q 1 = a 0 * q 0 - a 1)
    (η c : ℝ) (hη : 0 < η) (hc : 0 < c) (A Q B : Finset ℝ²) (D : ℕ)
    (FA : ℝ² → Finset ℝ²) (FQ : ℝ² → Finset ℝ²) (F : ℝ² → ℝ² → Finset ℝ²)
    (hn : 2 ≤ η * A.card) (hBA : B ⊆ A) (hQ : ∀ q ∈ Q, (FA q).card = 4)
    (hB : c * (A.card : ℝ) ≤ (B.card : ℝ)) (hD : η * (A.card : ℝ) ≤ (D : ℝ))
    (hDb : ∀ b ∈ B, D ≤ (FQ b).card)
    (hFA : ∀ q a, a ∈ FA q ↔ a ∈ A ∧ inc a q)
    (hFQ : ∀ a q, q ∈ FQ a ↔ q ∈ Q ∧ inc a q)
    (hF : ∀ a1 a2 b, b ∈ F a1 a2 ↔ b ∈ B ∧ (b ≠ a1 ∧ b ≠ a2 ∧ ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
      inc a1 q1 ∧ inc b q1 ∧ inc a2 q2 ∧ inc b q2)) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ c * η ^ 2 * (A.card : ℝ) ≤ ((F a1 a2).card : ℝ) := by
  have hD2 : (2 : ℝ) ≤ D := hn.trans hD
  have hD2n : 2 ≤ D := by exact_mod_cast hD2
  -- per b lower bound
  have hPb : ∀ b ∈ B, D * D ≤ ((A ×ˢ A).filter (fun p => b ∈ F p.1 p.2)).card := by
    intro b hb
    have hbA := hBA hb
    set W := ((FQ b).offDiag).biUnion
      (fun qq => ((FA qq.1).erase b) ×ˢ ((FA qq.2).erase b)) with hW
    have h3 : ∀ q ∈ FQ b, ((FA q).erase b).card = 3 := by
      intro q hq
      obtain ⟨hqQ, hbq⟩ := (hFQ b q).1 hq
      rw [card_erase_of_mem ((hFA q b).2 ⟨hbA, hbq⟩), hQ q hqQ]
    have hdisj : ((FQ b).offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint
        (fun qq => ((FA qq.1).erase b) ×ˢ ((FA qq.2).erase b)) := by
      intro qq hqq qq' hqq' hne
      simp only [mem_coe, mem_offDiag] at hqq hqq'
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      rw [mem_product] at hx hx'
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hx1', hx2'⟩ := hx'
      obtain ⟨hxb1, hxF1⟩ := mem_erase.1 hx1
      obtain ⟨_, hxF2⟩ := mem_erase.1 hx2
      obtain ⟨_, hxF1'⟩ := mem_erase.1 hx1'
      obtain ⟨hxb2, hxF2'⟩ := mem_erase.1 hx2'
      have e1 : qq.1 = qq'.1 := oma_uniq inc hinc hxb1 ((hFA _ _).1 hxF1).2
        ((hFQ b _).1 hqq.1).2 ((hFA _ _).1 hxF1').2 ((hFQ b _).1 hqq'.1).2
      have e2 : qq.2 = qq'.2 := oma_uniq inc hinc hxb2 ((hFA _ _).1 hxF2).2
        ((hFQ b _).1 hqq.2.1).2 ((hFA _ _).1 hxF2').2 ((hFQ b _).1 hqq'.2.1).2
      exact hne (Prod.ext e1 e2)
    have hWc : W.card = 9 * ((FQ b).card * (FQ b).card - (FQ b).card) := by
      rw [hW, card_biUnion hdisj]
      rw [sum_congr rfl (g := fun _ => 9)]
      · rw [sum_const, smul_eq_mul, offDiag_card, mul_comm]
      · intro qq hqq
        rw [mem_offDiag] at hqq
        rw [card_product, h3 _ hqq.1, h3 _ hqq.2.1]
    have hsub : W ⊆ (A ×ˢ A).filter (fun p => b ∈ F p.1 p.2) := by
      intro x hx
      rw [hW, mem_biUnion] at hx
      obtain ⟨qq, hqq, hx⟩ := hx
      rw [mem_offDiag] at hqq
      rw [mem_product] at hx
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hxb1, hxF1⟩ := mem_erase.1 hx1
      obtain ⟨hxb2, hxF2⟩ := mem_erase.1 hx2
      obtain ⟨hA1, hi1⟩ := (hFA _ _).1 hxF1
      obtain ⟨hA2, hi2⟩ := (hFA _ _).1 hxF2
      obtain ⟨hQ1, hb1⟩ := (hFQ b _).1 hqq.1
      obtain ⟨hQ2, hb2⟩ := (hFQ b _).1 hqq.2.1
      refine mem_filter.2 ⟨mem_product.2 ⟨hA1, hA2⟩, ?_⟩
      exact (hF _ _ _).2 ⟨hb, Ne.symm hxb1, Ne.symm hxb2, qq.1, hQ1, qq.2, hQ2, hqq.2.2,
        hi1, hb1, hi2, hb2⟩
    have hle := card_le_card hsub
    rw [hWc] at hle
    have hm := hDb b hb
    have k1 : D * D ≤ (FQ b).card * (FQ b).card := Nat.mul_le_mul hm hm
    have k2 : 2 * (FQ b).card ≤ (FQ b).card * (FQ b).card :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- double counting
  have hsum : B.card * (D * D) ≤ ∑ p ∈ A ×ˢ A, (F p.1 p.2).card := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A ×ˢ A) (t := B)
      (r := fun p b => b ∈ F p.1 p.2)
    have l1 : ∑ p ∈ A ×ˢ A, (B.bipartiteAbove (fun p b => b ∈ F p.1 p.2) p).card ≤
        ∑ p ∈ A ×ˢ A, (F p.1 p.2).card := by
      apply sum_le_sum
      intro p _
      apply card_le_card
      intro x hx
      exact (mem_filter.1 hx).2
    have l2 : B.card * (D * D) ≤ ∑ b ∈ B, ((A ×ˢ A).bipartiteBelow (fun p b => b ∈ F p.1 p.2) b).card := by
      have e2 : B.card * (D * D) = ∑ b ∈ B, D * D := by rw [sum_const, smul_eq_mul]
      rw [e2]
      apply sum_le_sum
      intro b hb
      exact hPb b hb
    rw [e] at l1
    exact l2.trans l1
  have hsumR : (B.card : ℝ) * ((D : ℝ) * D) ≤ ∑ p ∈ A ×ˢ A, ((F p.1 p.2).card : ℝ) := by
    exact_mod_cast hsum
  -- pigeonhole
  by_contra hcon
  push_neg at hcon
  have hn0 : (0 : ℝ) < A.card := by
    by_contra h0
    push_neg at h0
    nlinarith
  have hne : (A ×ˢ A).Nonempty := by
    have : 0 < A.card := by exact_mod_cast hn0
    obtain ⟨a, ha⟩ := card_pos.1 this
    exact ⟨(a, a), mem_product.2 ⟨ha, ha⟩⟩
  have ht : 0 < c * η ^ 2 * (A.card : ℝ) := by positivity
  have hlt : ∑ p ∈ A ×ˢ A, ((F p.1 p.2).card : ℝ) < ∑ p ∈ A ×ˢ A, c * η ^ 2 * (A.card : ℝ) := by
    apply sum_lt_sum_of_nonempty hne
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    by_cases hpp : p.1 = p.2
    · have hempty : F p.1 p.2 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨_, hb1, _, q1, _, q2, _, hq, i1, i2, i3, i4⟩ := (hF _ _ _).1 hb
        rw [← hpp] at i3
        exact hq (oma_uniq inc hinc (Ne.symm hb1) i1 i2 i3 i4)
      rw [hempty]
      simpa using ht
    · exact hcon p.1 h1 p.2 h2 hpp
  rw [sum_const, card_product, nsmul_eq_mul] at hlt
  push_cast at hlt
  have hB0 : 0 ≤ c * (A.card : ℝ) := by positivity
  have hDD : (η * A.card) * (η * A.card) ≤ (D : ℝ) * D :=
    mul_le_mul hD hD (by positivity) (by positivity)
  have hfin : c * (A.card : ℝ) * ((η * A.card) * (η * A.card)) ≤ (B.card : ℝ) * ((D : ℝ) * D) :=
    mul_le_mul hB hDD (by positivity) (by positivity)
  nlinarith


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2.H1 := by
  intro η c hη _ hc _
  set inc : ℝ² → ℝ² → Prop := fun a q => q 1 = a 0 * q 0 - a 1 with hinc
  refine ⟨⌈2 / η⌉₊, ?_⟩
  intro A Q B D hN hBA hQ hB hD hDb
  have hn : 2 ≤ η * A.card := by
    have h1 : 2 / η ≤ (A.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at h2
    exact h2
  exact oma_main inc (fun _ _ => Iff.rfl) η c hη hc A Q B D _ _ _ hn hBA hQ hB hD hDb
    (fun _ _ => mem_filter) (fun _ _ => mem_filter) (fun _ _ _ => mem_filter)
