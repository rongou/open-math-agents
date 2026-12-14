import OMAStatements.S_arxiv_2606_21532
open OMA.S_arxiv_2606_21532

private theorem one_game {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (if j < i then 1 else 0) + (if i < j then 1 else 0) = 1 := by grind
/-- The first game follows the ordinary order. The second follows the
order of the players' images under the permutation. -/
private def fromPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) : TwoTournament n where
  wins i j := (if j < i then 1 else 0) + (if p j < p i then 1 else 0)
  no_self_games i := by simp
  two_games i j hij := by
    have := one_game hij
    have := one_game (p.injective.ne hij)
    omega

private theorem wins_below {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if j < i then (1 : ℕ) else 0) = i.val := by
  simp [Finset.filter_gt_eq_Iio]
private theorem score_formula {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ j : Fin n, (fromPermutation p).wins i j) = i.val + (p i).val := by
  have hPerm : (∑ j : Fin n, if p j < p i then 1 else 0) =
      ∑ j : Fin n, if j < p i then 1 else 0 := Fintype.sum_equiv p _ _ fun _ => rfl
  simp only [fromPermutation, Finset.sum_add_distrib, hPerm, wins_below]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_21532.main := by
  intro n _
  exact ⟨fromPermutation, fun p => by simp [scores, characteristic, score_formula]⟩
