import OMAStatements.S_arxiv_2605_05557

open OMA.S_arxiv_2605_05557

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05557.main := by
  intro X Y S T F forward ε η scale scale_pos scale_finite forwardBudget forwardArea a x y
  refine ⟨?_, ?_⟩
  · unfold sweptDistance
    rw [ENNReal.mul_iInf_of_ne scale_pos scale_finite, ENNReal.iInf_add]
    refine le_iInf fun p => ?_
    refine iInf_le_of_le ⟨forward p.1, ?_⟩ (forwardArea p.1)
    exact (forwardBudget p.1).trans (add_le_add_left p.2 _)
  · intro G backward η' scale' scale'_pos scale'_finite backwardBudget backwardArea resource ax ay
      κx κy px py bx by' cx cy
    unfold sweptDistance
    rw [ENNReal.mul_iInf_of_ne scale'_pos scale'_finite, ENNReal.iInf_add, ENNReal.iInf_add,
      ENNReal.iInf_add]
    refine le_iInf fun q => ?_
    have hb : S.budget (backward q.1) ≤ a + 2 * ε := by
      calc S.budget (backward q.1) ≤ T.budget q.1 + ε := backwardBudget q.1
        _ ≤ a + ε + ε := add_le_add_left q.2 _
        _ = a + 2 * ε := by rw [two_mul, add_assoc]
    refine iInf_le_of_le ⟨S.concat px (S.concat (backward q.1) py), ?_⟩ ?_
    · rw [S.concat_budget, S.concat_budget]
      refine max_le (bx.trans (add_le_add_left ax _)) (max_le hb (by'.trans (add_le_add_left ay _)))
    · rw [S.concat_area, S.concat_area]
      calc S.area px + (S.area (backward q.1) + S.area py)
          ≤ κx + ((scale' * T.area q.1 + η') + κy) :=
            add_le_add cx (add_le_add (backwardArea q.1) cy)
        _ = scale' * T.area q.1 + η' + κx + κy := by ring
