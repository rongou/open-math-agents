import OMAStatements.S_arxiv_2610_30139
open OMA.S_arxiv_2610_30139
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30139.main := by
  intro P E K V _ _ _ _ _ commodity roads transit d W f c C hC hc x hx
  dsimp only
  have hroad :
      (∑ e, c e * (edgeLoad roads x e / C)) =
        ∑ p, x p * ((∑ e ∈ roads p, c e) / C) := by
    calc
      _ = ∑ e, ∑ p, if e ∈ roads p then c e * (x p / C) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        unfold edgeLoad
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ p, ∑ e, if e ∈ roads p then c e * (x p / C) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
        have hfilter : Finset.univ.filter (fun e => e ∈ roads p) = roads p := by
          ext e
          simp
        rw [hfilter]
        apply Finset.sum_congr rfl
        intro e _
        ring
  have hcost :
      (∑ e, c e * (edgeLoad roads x e / C)) +
        (∑ p, x p * (∑ v ∈ transit p, f v)) =
          ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v) := by
    simp only [mul_add, Finset.sum_add_distrib, hroad]
  refine ⟨?_, hcost, ?_⟩
  · intro e
    refine ⟨div_nonneg ?_ hC.le, ?_⟩
    · exact Finset.sum_nonneg fun p _ => hx.1 p
    · rw [mul_comm C, div_mul_cancel₀ _ (ne_of_gt hC)]
  · intro y hy
    rw [← hcost]
    apply add_le_add _ le_rfl
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (hc e)
    exact (div_le_iff₀ hC).2 (by simpa only [mul_comm C] using hy e)
