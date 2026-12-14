import OMAStatements.S_mo_211338

-- Original proof: @FrancoisCharroin. Inline the resultant calculation and its degree facts.
open Polynomial OMA.S_mo_211338 Finset

theorem OMA.solution : type_of% @OMA.S_mo_211338.main := by
  intro R _ _ n x A B _ _ _
  have deg (S : Finset (Fin n)) : (node x S).natDegree = S.card := by
    simp [node, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
  have hd : (crossMatrix x A B).det = ∏ i ∈ A, ∏ j ∈ B, (x j - x i) := by
    change (node x B).resultant (node x A) B.card A.card = _
    rw [← deg B, node, resultant_prod_left B _ _ _ (by simp) (deg A).le]
    simp_rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (deg A).le]
    simpa [node, eval_prod] using prod_comm
  refine ⟨hd, ?_⟩
  rw [hd]
  simp only [prod_ne_zero_iff, sub_ne_zero]
  aesop

