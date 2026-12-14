import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1.H2 := by
  intro P E hsub δ hδ hE
  classical
  set e : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y => if (x, y) ∈ E then 1 else 0 with he_def
  have hcardE : (E.card : ℝ) = ∑ a ∈ P, ∑ b ∈ P, e a b := by
    have h1 : E = (P ×ˢ P).filter (fun x => x ∈ E) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · intro hx; exact ⟨hsub hx, hx⟩
      · intro hx; exact hx.2
    rw [h1, Finset.natCast_card_filter, Finset.sum_product]
  have hQ : ((((E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ))
      = ∑ a ∈ P, ∑ c ∈ P, (∑ b ∈ P, e a b * e c b) ^ 2 := by
    have h1 : (E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
        = ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun q => q.1 ∈ E ∧ q.2 ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_product]; constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨Finset.mem_product.mp (hsub h1), Finset.mem_product.mp (hsub h2)⟩, h1, h2, h3, h4⟩
      · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    rw [h1, Finset.natCast_card_filter, Finset.sum_product, Finset.sum_product]
    have h2 : ∀ a b c d : ℝ × ℝ, (if ((a, b) ∈ E ∧ (c, d) ∈ E ∧ (a, d) ∈ E ∧ (c, b) ∈ E)
        then (1 : ℝ) else 0) = e a b * e c b * (e a d * e c d) := by
      intro a b c d
      simp only [he_def]
      by_cases h1 : (a, b) ∈ E <;> by_cases h2 : (c, d) ∈ E <;> by_cases h3 : (a, d) ∈ E <;>
        by_cases h4 : (c, b) ∈ E <;> simp [h1, h2, h3, h4]
    simp only [Finset.sum_product]
    simp only [h2, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  set n : ℝ := (P.card : ℝ) with hn
  set X : ℝ := ∑ a ∈ P, ∑ c ∈ P, ∑ b ∈ P, e a b * e c b with hX
  have hm : (E.card : ℝ) ^ 2 ≤ n * X := by
    have h1 : (E.card : ℝ) = ∑ b ∈ P, ∑ a ∈ P, e a b := by rw [hcardE, Finset.sum_comm]
    have h2 : X = ∑ b ∈ P, (∑ a ∈ P, e a b) ^ 2 := by
      simp only [sq, Finset.sum_mul_sum]
      rw [hX]
      calc ∑ a ∈ P, ∑ c ∈ P, ∑ b ∈ P, e a b * e c b
          = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, e a b * e c b := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ b ∈ P, ∑ a ∈ P, ∑ c ∈ P, e a b * e c b := Finset.sum_comm
    rw [h1, h2]
    exact sq_sum_le_card_mul_sum_sq
  have hX2 : X ^ 2 ≤ n ^ 2 * ∑ a ∈ P, ∑ c ∈ P, (∑ b ∈ P, e a b * e c b) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := P ×ˢ P)
      (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => ∑ b ∈ P, e x.1 b * e x.2 b)
    rw [Finset.sum_product, Finset.sum_product, Finset.card_product] at h
    rw [hX, hn]; push_cast at h ⊢; nlinarith [h]
  rw [hQ]
  have hX0 : 0 ≤ X := by
    rw [hX]; apply Finset.sum_nonneg; intro a _; apply Finset.sum_nonneg; intro c _
    apply Finset.sum_nonneg; intro b _; simp only [he_def]; split_ifs <;> norm_num
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hdn : 0 ≤ δ * n ^ 2 := by positivity
  rcases hn0.lt_or_eq with hpos | hzero
  · have h4 : (δ * n ^ 2) ^ 4 ≤ n ^ 4 * ∑ a ∈ P, ∑ c ∈ P, (∑ b ∈ P, e a b * e c b) ^ 2 := by
      have a1 : (δ * n ^ 2) ^ 2 ≤ n * X := le_trans (pow_le_pow_left₀ hdn hE 2) hm
      have a2 : ((δ * n ^ 2) ^ 2) ^ 2 ≤ (n * X) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
      calc (δ * n ^ 2) ^ 4 = ((δ * n ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (n * X) ^ 2 := a2
        _ = n ^ 2 * X ^ 2 := by ring
        _ ≤ n ^ 2 * (n ^ 2 * _) := mul_le_mul_of_nonneg_left hX2 (by positivity)
        _ = _ := by ring
    have h5 : n ^ 4 * (δ ^ 4 * n ^ 4) ≤ n ^ 4 * ∑ a ∈ P, ∑ c ∈ P, (∑ b ∈ P, e a b * e c b) ^ 2 := by
      calc n ^ 4 * (δ ^ 4 * n ^ 4) = (δ * n ^ 2) ^ 4 := by ring
        _ ≤ _ := h4
    exact le_of_mul_le_mul_left h5 (by positivity)
  · rw [← hzero]
    have : 0 ≤ ∑ a ∈ P, ∑ c ∈ P, (∑ b ∈ P, e a b * e c b) ^ 2 := by positivity
    simpa using this
