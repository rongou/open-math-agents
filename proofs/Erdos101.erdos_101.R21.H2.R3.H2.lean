import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3

/-! Count the admissible quintuples by their ordered endpoint pairs. -/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3.H2 := by
  classical
  intro S t d ht hd hs
  let E := S ×ˢ S
  let F (e : ℝ² × ℝ²) := S.filter fun b =>
    e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
    line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, e.1, b] ≠ line[ℝ, b, e.2]
  let n : ℝ := S.card
  let large (e : ℝ² × ℝ²) := t * n ≤ ((F e).card : ℝ)
  change ((E.filter large).card : ℝ) ≤ d * n ^ 2 at hs
  let T := E.sigma fun e => F e ×ˢ S ×ˢ S
  apply le_trans (b := (T.card : ℝ))
  · exact_mod_cast Finset.card_le_card_of_injOn
      (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        (⟨(q.1, q.2.1), q.2.2⟩ : Sigma fun _ : ℝ² × ℝ² => ℝ² × ℝ² × ℝ²))
      (by
        rintro ⟨a,c,b,u,v⟩ h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
        simp only [T, E, F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_filter]
        tauto)
      (by
        rintro ⟨a,c,b,u,v⟩ _ ⟨a',c',b',u',v'⟩ _ h
        cases h
        rfl)
  · have hn : 0 ≤ n := Nat.cast_nonneg _
    have he : (E.card : ℝ) = n ^ 2 := by simp [E, n, pow_two]
    have hf (e) : ((F e).card : ℝ) ≤ n := by
      dsimp only [n, F]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    have hb (e) : ((F e).card : ℝ) ≤ t * n + (if large e then n else 0) := by
      by_cases h : large e
      · simp only [if_pos h]
        linarith [hf e, mul_nonneg ht.le hn]
      · simpa [h] using (le_of_lt (lt_of_not_ge h) : ((F e).card : ℝ) ≤ t * n)
    have hsum := Finset.sum_le_sum (s := E) (fun e _ => hb e)
    simp only [Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
    change (T.card : ℝ) ≤ (t + d) * n ^ 5
    calc
      _ = (∑ e ∈ E, ((F e).card : ℝ)) * n ^ 2 := by
        simp [T, Finset.card_sigma, Finset.card_product, n, Finset.sum_mul, pow_two]
      _ ≤ (↑E.card * (t * n) + ↑(E.filter large).card * n) * n ^ 2 :=
        mul_le_mul_of_nonneg_right hsum (sq_nonneg n)
      _ ≤ (n ^ 2 * (t * n) + (d * n ^ 2) * n) * n ^ 2 := by
        rw [he]
        gcongr
      _ = _ := by ring
