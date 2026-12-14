import OMAReductions.R_oeis_a058914_R1

/-!
For the classical five-point lower bound, the functional equations give a sign change
between 2/5 and 3/7. The other fixed k follow from symmetry and the endpoint values.
The previous proof used 5/12 for the negative sign. Using 2/5 removes three evaluations.
-/

open Set

theorem OMA.solution : OMA.R_oeis_a058914_R1.H1 := by
  intro f n L S
  have a := L 0 (by norm_num)
  have b := S 0 (by norm_num)
  have c := S (1/2) (by norm_num)
  have d := L (1/2) (by norm_num)
  have e := S (1/3) (by norm_num)
  have o := L (2/3) (by norm_num)
  have g := L (1/3) (by norm_num)
  have h := S (1/4) (by norm_num)
  have i := L (3/4) (by norm_num)
  norm_num at a b c d e o g h i
  obtain ⟨x, ⟨hx, hy⟩, he⟩ := intermediate_value_Icc (by norm_num : (2/5 : ℝ) ≤ 3/7)
    ((n.mono (Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (f (2/5) - 2/5) (f (3/7) - 3/7) by constructor <;> linarith)
  change f x - x = 0 at he
  have j := S x ⟨by linarith, by linarith⟩
  let k : Finset ℝ := {0, x, 1/2, 1-x, 1}
  have l : k.card = 5 := by
    unfold k
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' constructor
    all_goals linarith
  have m : (k : Set ℝ) ⊆ {y ∈ Icc (0 : ℝ) 1 | f y = y} := by
    intro y hy
    simp only [k, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  simpa [Set.encard_coe_eq_coe_finsetCard, l] using Set.encard_mono m

