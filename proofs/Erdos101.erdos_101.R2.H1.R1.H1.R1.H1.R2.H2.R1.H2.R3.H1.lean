import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3

/-! Four-cycle supersaturation. The double-counting argument is adapted from
@dogaozden’s proof of Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H1. -/

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3.H1
  intro μ hμ
  refine ⟨μ ^ 4 / 2, by positivity, ⌈4 / μ ^ 4⌉₊, ?_⟩
  intro X _ hN E hE
  classical
  let C : X × X → Finset X := fun q => Finset.univ.filter (fun b => (q.1, b) ∈ E ∧ (q.2, b) ∈ E)
  let M : X → Finset X := fun b => Finset.univ.filter (fun a => (a, b) ∈ E)
  have h1 : E.card = ∑ b, (M b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.card_nbij' Prod.fst (fun a => (a, b))
    · intro p hp
      obtain ⟨hpE, hpb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← hpb]
      exact hpE
    · intro a ha
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨this, rfl⟩)
    · intro p hp
      obtain ⟨_, hpb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      exact Prod.ext rfl hpb.symm
    · intro a _
      rfl
  let Tr : Finset (X × X × X) :=
    Finset.univ.filter (fun t => (t.1, t.2.2) ∈ E ∧ (t.2.1, t.2.2) ∈ E)
  have h2a : Tr.card = ∑ q : X × X, (C q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.1)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.card_nbij' (fun t => t.2.2) (fun b => (q.1, q.2, b))
    · intro t ht
      obtain ⟨htT, htq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · rw [← htq]; exact h1
      · rw [← htq]; exact h2
    · intro b hb
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    · intro t ht
      obtain ⟨_, htq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      rw [← htq]
    · intro b _
      rfl
  have h2b : Tr.card = ∑ b, (M b).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro b _
    rw [sq, ← Finset.card_product]
    apply Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun q => (q.1, q.2, b))
    · intro t ht
      obtain ⟨htT, htb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← htb]; exact h1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← htb]; exact h2
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq1).2,
          (Finset.mem_filter.mp hq2).2⟩, rfl⟩)
    · intro t ht
      obtain ⟨_, htb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      rw [← htb]
    · intro q _
      rfl
  -- the C4 lower bound by explicit construction
  let D : Finset (X × X) := Finset.univ.filter (fun q : X × X => q.1 ≠ q.2)
  have h3 : ∑ q ∈ D, ((C q).card * (C q).card - (C q).card) ≤
      ((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card := by
    have hsub : D.biUnion (fun q => (C q).offDiag.image (fun bb => ((q.1, bb.1), (q.2, bb.2)))) ⊆
        (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
          (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E) := by
      intro p hp
      obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨bb, hbb, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hb1, hb2, hne⟩ := Finset.mem_offDiag.mp hbb
      obtain ⟨_, e11, e21⟩ := Finset.mem_filter.mp hb1
      obtain ⟨_, e12, e22⟩ := Finset.mem_filter.mp hb2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e11, e22⟩,
        (Finset.mem_filter.mp hq).2, hne, e12, e21⟩
    have hdisj : (D : Set (X × X)).PairwiseDisjoint
        (fun q => (C q).offDiag.image (fun bb => ((q.1, bb.1), (q.2, bb.2)))) := by
      intro q _ q' _ hqq
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨bb, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨bb', _, h⟩ := Finset.mem_image.mp hp'
      apply hqq
      have e1 := congrArg (fun p : (X × X) × (X × X) => p.1.1) h
      have e2 := congrArg (fun p : (X × X) × (X × X) => p.2.1) h
      exact Prod.ext e1.symm e2.symm
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    refine le_trans (le_of_eq ?_) hc
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.card_image_of_injective, Finset.offDiag_card]
    intro bb bb' h
    have e1 := congrArg (fun p : (X × X) × (X × X) => p.1.2) h
    have e2 := congrArg (fun p : (X × X) × (X × X) => p.2.2) h
    exact Prod.ext e1 e2
  -- real arithmetic
  have hcle : ∀ q, (C q).card ≤ Fintype.card X := fun q => Finset.card_le_univ _
  set n : ℕ := Fintype.card X with hn
  have hnR : (4 / μ ^ 4 : ℝ) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hμ4 : 0 < μ ^ 4 := by positivity
  have hn4 : 4 ≤ μ ^ 4 * (n : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hμ4).mp hnR
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push_neg at h
    nlinarith
  -- Cauchy–Schwarz twice
  have cs1 : ((∑ b, ((M b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b, ((M b).card : ℝ) ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun b => ((M b).card : ℝ))
    rwa [Finset.card_univ] at this
  have cs2 : ((∑ q : X × X, ((C q).card : ℝ)) ^ 2 ≤
      ((n : ℝ) * n) * ∑ q : X × X, ((C q).card : ℝ) ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (X × X)))
      (f := fun q => ((C q).card : ℝ))
    rw [Finset.card_univ, Fintype.card_prod] at this
    exact_mod_cast this
  have hE1 : (E.card : ℝ) = ∑ b, ((M b).card : ℝ) := by exact_mod_cast h1
  have hE2 : (∑ q : X × X, ((C q).card : ℝ)) = ∑ b, ((M b).card : ℝ) ^ 2 := by
    have := h2a.symm.trans h2b
    exact_mod_cast this
  set S1 := ∑ b, ((M b).card : ℝ) ^ 2
  set S2 := ∑ q : X × X, ((C q).card : ℝ) ^ 2
  have hEn : μ * (n : ℝ) ^ 2 ≤ ∑ b, ((M b).card : ℝ) := by rw [← hE1]; exact hE
  have hS1 : μ ^ 2 * (n : ℝ) ^ 3 ≤ S1 := by
    have hsq : (μ * (n : ℝ) ^ 2) ^ 2 ≤ (∑ b, ((M b).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEn 2
    have : (n : ℝ) * (μ ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * S1 := by nlinarith
    exact le_of_mul_le_mul_left this hnpos
  have hS2 : μ ^ 4 * (n : ℝ) ^ 4 ≤ S2 := by
    have hsq : (μ ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (∑ q : X × X, ((C q).card : ℝ)) ^ 2 := by
      rw [hE2]; exact pow_le_pow_left₀ (by positivity) hS1 2
    have : ((n : ℝ) * n) * (μ ^ 4 * (n : ℝ) ^ 4) ≤ ((n : ℝ) * n) * S2 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- error terms
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (X × X))
    (fun q : X × X => q.1 ≠ q.2) (fun q => ((C q).card : ℝ) ^ 2)
  have hdiag : ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2),
      ((C q).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have hcard : ((Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset X).card := by
            apply Finset.card_le_card_of_injOn Prod.fst
            · intro q _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
            · intro q hq q' hq' h
              have a := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
              have a' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
              push_neg at a a'
              exact Prod.ext h (by rw [← a, ← a', h])
        _ = n := Finset.card_univ
    calc _ ≤ ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2),
          (n : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro q _
          have := hcle q
          have h0 : ((C q).card : ℝ) ≤ n := by exact_mod_cast this
          exact pow_le_pow_left₀ (by positivity) h0 2
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (((Finset.univ : Finset (X × X)).filter (fun q : X × X => ¬ q.1 ≠ q.2)).card : ℝ) ≤ n := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hlin : ∑ q ∈ D, ((C q).card : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc _ ≤ ∑ q ∈ D, (n : ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          exact_mod_cast hcle q
      _ ≤ ∑ q : X × X, (n : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; positivity
      _ = (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast; ring
  have h3R : ∑ q ∈ D, (((C q).card : ℝ) ^ 2 - (C q).card) ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by
    have := h3
    have hc : ((∑ q ∈ D, ((C q).card * (C q).card - (C q).card) : ℕ) : ℝ) ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by exact_mod_cast this
    refine le_trans (le_of_eq ?_) hc
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
  rw [Finset.sum_sub_distrib] at h3R
  have hD : ∑ q ∈ D, ((C q).card : ℝ) ^ 2 =
      ∑ q ∈ (Finset.univ : Finset (X × X)).filter (fun q : X × X => q.1 ≠ q.2),
        ((C q).card : ℝ) ^ 2 := rfl
  have hfin : μ ^ 4 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 ≤
      (((E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by
    linarith
  have hgap : μ ^ 4 / 2 * (n : ℝ) ^ 4 ≤ μ ^ 4 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 := by
    have h3pos : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn4 h3pos]
  linarith
