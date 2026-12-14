import OMAStatements.S_mo_481587

open OMA.S_mo_481587

private theorem r : ∀ σ : Fin 2 → Fin 4, Function.Injective σ →
    ∑ τ : Fin 2 → Fin 4, (if Function.Injective τ then (-1 / 10 : ℚ) ^ hammingDist σ τ else 0)
      = 67 / 100 := by
  decide +kernel

private theorem e : (67 / 100 : ℝ) ∈ eigs 4 2 (-1 / 10) := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Fin.castLEEmb (by simp))), ?_⟩
  funext s
  have h := r s s.2
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := Function.Injective) (by simp)] at h
  have c := congrArg (Rat.castHom ℝ)
    ((Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ (fun _ => rfl)).trans h)
  simpa [map_sum, Matrix.mulVec, dotProduct, kernel, div_eq_mul_inv,
    Equiv.subtypeInjectiveEquivEmbedding] using c

theorem OMA.solution : type_of% @OMA.S_mo_481587.main := by
  constructor
  · intro h
    have b := (h 4 2 (by simp) (by simp) (-1 / 10) (by norm_num) (by norm_num)).2 e
    norm_num at b
  · intro h
    have l := (h 4 3 (by simp) (by simp) (-1 / 10) (by norm_num) (by norm_num)).2
    unfold f at l
    by_cases b : BddBelow (eigs 4 2 (-1 / 10))
    · exact (csInf_le b e).not_gt (lt_trans (by norm_num) l)
    · rw [Real.sInf_of_not_bddBelow b] at l
      norm_num at l
