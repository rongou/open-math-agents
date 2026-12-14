import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
open Finset

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2
-- Credit: @josusanmartin
-- Two applications of Cauchy-Schwarz give at least mu^4 n^4 quadruples x, x2, y, y2 spanning a full rectangle of E, and those with x = x2 or y = y2 number at most 2 n^3.

lemma oma_w31_c4 {X : Type*} [Fintype X] (E : Finset (X × X)) (G : Finset ((X × X) × (X × X)))
    (hG : ∀ q, q ∈ G ↔ q ∈ E ×ˢ E ∧ (q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)) :
    E.card ^ 4 ≤ (Fintype.card X) ^ 4 * (G.card + 2 * (Fintype.card X) ^ 3) := by
  classical
  set n := Fintype.card X with hn
  let d : X → ℕ := fun y => (univ.filter (fun x => (x, y) ∈ E)).card
  let cod : X × X → ℕ := fun c => (univ.filter (fun y => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card
  let W := (E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
  have hEn : E.card ≤ n * n := by
    have := card_le_univ E
    rwa [Fintype.card_prod] at this
  -- step 1
  have h1 : ∑ y : X, d y = E.card := by
    rw [card_eq_sum_card_fiberwise (f := fun e => e.2) (t := univ)
      (fun e _ => mem_univ _)]
    apply sum_congr rfl
    intro t _
    apply card_nbij' (fun x => (x, t)) (fun e => e.1)
    · intro x hx
      try simp only [mem_coe] at hx ⊢
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
    · intro e he
      try simp only [mem_coe] at he ⊢
      have he' := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have : (e.1, t) = e := Prod.ext rfl he'.2.symm
      rw [this]
      exact he'.1
    · intro x _
      rfl
    · intro e he
      try simp only [mem_coe] at he
      exact Prod.ext rfl (mem_filter.mp he).2.symm
  -- step 2
  have h2 : ∑ y : X, d y ^ 2 = ∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X), cod c := by
    have e1 : ∀ t, d t ^ 2 = ∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X),
        if (c.1, t) ∈ E ∧ (c.2, t) ∈ E then 1 else 0 := by
      intro t
      rw [← card_filter, filter_product (fun x => (x, t) ∈ E) (fun x => (x, t) ∈ E),
        card_product, sq]
    have e2 : ∀ c, cod c = ∑ t : X, if (c.1, t) ∈ E ∧ (c.2, t) ∈ E then 1 else 0 := by
      intro c
      rw [← card_filter]
    rw [sum_congr rfl (fun t _ => e1 t), sum_comm]
    exact sum_congr rfl (fun c _ => (e2 c).symm)
  -- step 3
  have h3 : E.card ^ 2 ≤ n * ∑ y : X, d y ^ 2 := by
    rw [← h1]
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X)) (f := d)
    simpa [hn] using this
  have h4 : (∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X), cod c) ^ 2 ≤
      (n * n) * ∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X), cod c ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X) ×ˢ (univ : Finset X)) (f := cod)
    rwa [card_product, card_univ] at this
  -- step 5
  have h5 : W.card = ∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X), cod c ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun q => (q.1.1, q.2.1))
      (t := (univ : Finset X) ×ˢ (univ : Finset X)) (fun q _ => by simp)]
    apply sum_congr rfl
    intro c _
    rw [sq, ← card_product]
    apply card_nbij' (fun q => (q.1.2, q.2.2)) (fun yy => ((c.1, yy.1), (c.2, yy.2)))
    · intro q hq
      try simp only [mem_coe] at hq ⊢
      obtain ⟨hqW, hqc⟩ := mem_filter.mp hq
      obtain ⟨hq1, hq2, hq3⟩ := mem_filter.mp hqW
      obtain ⟨ha, hb⟩ := mem_product.mp hq1
      have hc1 : q.1.1 = c.1 := by rw [← hqc]
      have hc2 : q.2.1 = c.2 := by rw [← hqc]
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · rw [← hc1]; exact ha
      · rw [← hc2]; exact hq3
      · rw [← hc1]; exact hq2
      · rw [← hc2]; exact hb
    · intro yy hyy
      try simp only [mem_coe] at hyy ⊢
      obtain ⟨h1', h2'⟩ := mem_product.mp hyy
      obtain ⟨_, a1, a2⟩ := mem_filter.mp h1'
      obtain ⟨_, b1, b2⟩ := mem_filter.mp h2'
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a1, b2⟩, b1, a2⟩, rfl⟩
    · intro q hq
      try simp only [mem_coe] at hq
      have hqc := (mem_filter.mp hq).2
      have hc1 : q.1.1 = c.1 := by rw [← hqc]
      have hc2 : q.2.1 = c.2 := by rw [← hqc]
      simp only
      rw [← hc1, ← hc2]
    · intro yy _
      rfl
  -- step 6
  have h6 : W.card ≤ G.card + 2 * n ^ 3 := by
    let A := W.filter (fun q => q.1.1 = q.2.1)
    let B := W.filter (fun q => q.1.2 = q.2.2)
    have hsub : W ⊆ G ∪ A ∪ B := by
      intro q hq
      by_cases ha : q.1.1 = q.2.1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, ha⟩))
      by_cases hb : q.1.2 = q.2.2
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, hb⟩)
      obtain ⟨hq1, hq2, hq3⟩ := mem_filter.mp hq
      exact mem_union_left _ (mem_union_left _ ((hG q).mpr ⟨hq1, ha, hb, hq2, hq3⟩))
    have hA : A.card ≤ n ^ 3 := by
      have : A.card ≤ (E ×ˢ (univ : Finset X)).card := by
        apply card_le_card_of_injOn (fun q => (q.1, q.2.2))
        · intro q hq
          try simp only [mem_coe] at hq ⊢
          have := mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1
          exact mem_product.mpr ⟨this.1, mem_univ _⟩
        · intro q hq q' hq' hqq
          have e1 := (mem_filter.mp hq).2
          have e2 := (mem_filter.mp hq').2
          have hh : (q.1, q.2.2) = (q'.1, q'.2.2) := hqq
          have k1 := (Prod.mk.inj hh).1
          have k2 := (Prod.mk.inj hh).2
          refine Prod.ext k1 (Prod.ext ?_ k2)
          rw [← e1, ← e2, k1]
      rw [card_product, card_univ] at this
      calc A.card ≤ E.card * n := this
        _ ≤ n * n * n := Nat.mul_le_mul_right _ hEn
        _ = n ^ 3 := by ring
    have hB : B.card ≤ n ^ 3 := by
      have : B.card ≤ (E ×ˢ (univ : Finset X)).card := by
        apply card_le_card_of_injOn (fun q => (q.1, q.2.1))
        · intro q hq
          try simp only [mem_coe] at hq ⊢
          have := mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1
          exact mem_product.mpr ⟨this.1, mem_univ _⟩
        · intro q hq q' hq' hqq
          have e1 := (mem_filter.mp hq).2
          have e2 := (mem_filter.mp hq').2
          have hh : (q.1, q.2.1) = (q'.1, q'.2.1) := hqq
          have k1 := (Prod.mk.inj hh).1
          have k2 := (Prod.mk.inj hh).2
          refine Prod.ext k1 (Prod.ext k2 ?_)
          rw [← e1, ← e2, k1]
      rw [card_product, card_univ] at this
      calc B.card ≤ E.card * n := this
        _ ≤ n * n * n := Nat.mul_le_mul_right _ hEn
        _ = n ^ 3 := by ring
    have := card_le_card hsub
    have h' := card_union_le (G ∪ A) B
    have h'' := card_union_le G A
    omega
  -- combine
  set S1 := ∑ c ∈ (univ : Finset X) ×ˢ (univ : Finset X), cod c
  rw [h2] at h3
  rw [← h5] at h4
  calc E.card ^ 4 = (E.card ^ 2) ^ 2 := by ring
    _ ≤ (n * S1) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = n ^ 2 * S1 ^ 2 := by ring
    _ ≤ n ^ 2 * ((n * n) * W.card) := Nat.mul_le_mul_left _ h4
    _ ≤ n ^ 2 * ((n * n) * (G.card + 2 * n ^ 3)) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; exact h6
    _ = n ^ 4 * (G.card + 2 * n ^ 3) := by ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H1 := by
  classical
  intro μ hμ
  refine ⟨μ ^ 4 / 2, by positivity, ⌈4 / μ ^ 4⌉₊ + 1, ?_⟩
  intro X _ hN E hE _
  suffices hs : ∀ G : Finset ((X × X) × (X × X)), (∀ q, q ∈ G ↔ q ∈ E ×ˢ E ∧
      (q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)) →
      μ ^ 4 / 2 * (Fintype.card X : ℝ) ^ 4 ≤ (G.card : ℝ) from
    hs _ (fun q => mem_filter)
  intro G hG
  have key := oma_w31_c4 E G hG
  set n := Fintype.card X
  have keyR : (E.card : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * (G.card + 2 * (n : ℝ) ^ 3) := by exact_mod_cast key
  have hμ4 : 0 < μ ^ 4 := by positivity
  have hn4 : 4 / μ ^ 4 < n := by
    have := Nat.le_ceil (4 / μ ^ 4)
    have h' : ((⌈4 / μ ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h'
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn4
  have hbig : 4 < μ ^ 4 * n := by
    rw [div_lt_iff₀ hμ4] at hn4; linarith
  have hE4 : (μ * (n : ℝ) ^ 2) ^ 4 ≤ (E.card : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hE 4
  have hmain : (n : ℝ) ^ 4 * (μ ^ 4 * n ^ 4) ≤ (n : ℝ) ^ 4 * (G.card + 2 * (n : ℝ) ^ 3) := by
    calc (n : ℝ) ^ 4 * (μ ^ 4 * n ^ 4) = (μ * (n : ℝ) ^ 2) ^ 4 := by ring
      _ ≤ _ := hE4
      _ ≤ _ := keyR
  have h2 : μ ^ 4 * (n : ℝ) ^ 4 ≤ G.card + 2 * (n : ℝ) ^ 3 :=
    le_of_mul_le_mul_left hmain (by positivity)
  have h3 : 4 * (n : ℝ) ^ 3 ≤ μ ^ 4 * n * n ^ 3 := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  nlinarith
