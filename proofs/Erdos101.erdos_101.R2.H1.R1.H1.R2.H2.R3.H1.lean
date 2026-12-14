import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3

/-!
Middle-coordinate fibers. For a fixed middle point `y`, two triples of the fiber with the same
first point have the same line, so by line-injectivity they are equal: the first coordinate is
injective on the fiber, which therefore has at most `|S|` elements. The fiber sizes add up to
`|T| ≥ δ |S|²`, and Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) gives
`|S| ∑ d_y² ≥ (∑ d_y)² ≥ δ² |S|⁴`.
-/

open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro δ hδ S T hinj hT
  have hfib : ∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card := by
    intro y
    calc (T.filter (fun e => e.2.1 = y)).card ≤ (univ : Finset S).card := by
          refine card_le_card_of_injOn (fun e => e.1) (fun _ _ => mem_coe.2
            (mem_univ _)) ?_
          intro e1 he1 e2 he2 h
          simp only [coe_filter, Set.mem_ofPred_eq] at he1 he2
          apply hinj he1.1 he2.1
          simp only at h ⊢
          rw [h, he1.2, he2.2]
      _ = S.card := by simp
  refine ⟨hfib, ?_⟩
  have hsum : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) = T.card := by
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := fun e => e.2.1)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset S))
    (f := fun y => ((T.filter (fun e => e.2.1 = y)).card : ℝ))
  rw [hsum, card_univ, Fintype.card_coe] at hcs
  set D := ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg (fun _ _ => sq_nonneg _)
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  have hT0 : (0 : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by positivity
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; simp [hD0]
  · have h1 : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    have h2 : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤ (S.card : ℝ) * D := by nlinarith
    exact le_of_mul_le_mul_left h2 hpos
