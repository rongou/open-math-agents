import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R2.H1.R1.H2.R1
-- Credit: @MatEE404
-- H1 := (number of pairs a < b in A with 2b - a in A)^2 <= |A| * E(A), E = additive energy.
-- Proof: the pairs with second entry b inject into F_b = {(x, y) in A x A : x + y = 2b}
-- via (a, b) -> (a, 2b - a); Cauchy-Schwarz over b in A; the sets F_b x F_b are disjoint
-- subsets of the energy set.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1.H1 := by
  intro A
  classical
  set T := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    with hT
  set P := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A) with hP
  let F : ℕ → Finset (ℕ × ℕ) := fun b => (A ×ˢ A).filter (fun p => p.1 + p.2 = 2 * b)
  have h1 : P.card = ∑ b ∈ A, (P.filter (fun p => p.2 = b)).card := by
    apply card_eq_sum_card_fiberwise
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  have h2 : ∀ b ∈ A, (P.filter (fun p => p.2 = b)).card ≤ (F b).card := by
    intro b _
    apply card_le_card_of_injOn (fun p => (p.1, 2 * b - p.1))
    · intro p hp
      have hp' := mem_filter.mp hp
      have hq := mem_filter.mp hp'.1
      have hA := mem_product.mp hq.1
      have hpb : p.2 = b := hp'.2
      simp only [F, coe_filter, Set.mem_setOf_eq, mem_filter, mem_product]
      refine ⟨⟨hA.1, ?_⟩, ?_⟩
      · rw [← hpb]; exact hq.2.2
      · have := hq.2.1; omega
    · intro p hp p' hp' he
      have hpb : p.2 = b := (mem_filter.mp hp).2
      have hpb' : p'.2 = b := (mem_filter.mp hp').2
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (hpb.trans hpb'.symm)
  have h3 : P.card ≤ ∑ b ∈ A, (F b).card := h1 ▸ sum_le_sum h2
  have h4 : (∑ b ∈ A, (F b).card) ^ 2 ≤ A.card * ∑ b ∈ A, (F b).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h5 : ∑ b ∈ A, (F b).card ^ 2 ≤ T.card := by
    have hdisj : (A : Set ℕ).PairwiseDisjoint
        (fun b => T.filter (fun q => q.1.1 + q.1.2 = 2 * b)) := by
      intro b _ b' _ hbb'
      simp only [Function.onFun]
      rw [disjoint_filter]
      intro q _ hq hq'
      apply hbb'
      omega
    calc ∑ b ∈ A, (F b).card ^ 2 = ∑ b ∈ A, ((F b) ×ˢ (F b)).card := by
          simp [card_product, sq]
      _ ≤ ∑ b ∈ A, (T.filter (fun q => q.1.1 + q.1.2 = 2 * b)).card := by
          apply sum_le_sum
          intro b _
          apply card_le_card
          intro q hq
          obtain ⟨hq1, hq2⟩ := mem_product.mp hq
          have e1 := mem_filter.mp hq1
          have e2 := mem_filter.mp hq2
          rw [mem_filter, hT, mem_filter]
          exact ⟨⟨mem_product.mpr ⟨e1.1, e2.1⟩, e1.2.trans e2.2.symm⟩, e1.2⟩
      _ = (A.biUnion (fun b => T.filter (fun q => q.1.1 + q.1.2 = 2 * b))).card :=
          (card_biUnion hdisj).symm
      _ ≤ T.card := by
          apply card_le_card
          intro q hq
          obtain ⟨b, _, hb⟩ := mem_biUnion.mp hq
          exact (mem_filter.mp hb).1
  calc P.card ^ 2 ≤ (∑ b ∈ A, (F b).card) ^ 2 := Nat.pow_le_pow_left h3 2
    _ ≤ A.card * ∑ b ∈ A, (F b).card ^ 2 := h4
    _ ≤ A.card * T.card := Nat.mul_le_mul_left _ h5
