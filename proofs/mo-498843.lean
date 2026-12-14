import OMAStatements.S_mo_498843

open Finset Polynomial OMA.S_mo_498843 SimpleGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  classical
  intro h
  have h2 := congrArg (Polynomial.eval 1) (h 2).2
  have hR : (overlapPolynomial 2).eval 1 = 0 := by
    unfold overlapPolynomial
    rw [eval_finset_sum]
    apply Finset.sum_eq_zero
    intro F hF
    have hne : F.card ≠ 0 := by
      rw [Ne, card_eq_zero]; exact (mem_erase.1 hF).1
    simp [zero_pow hne]
  have hL : (distributionPolynomial 2).eval 1 = ((connectedGraphs 2).card : ℤ) - 1 := by
    unfold distributionPolynomial
    simp [eval_finset_sum]
  have hcard : 1 < (connectedGraphs 2).card := by
    rw [Finset.one_lt_card]
    refine ⟨⊤, ?_, pathGraph 3, ?_, ?_⟩
    · simp [connectedGraphs, connected_top]
    · simp [connectedGraphs, pathGraph_connected]
    · intro heq
      have : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
      rw [heq, pathGraph_adj] at this
      simp at this
  rw [hL, hR] at h2
  omega
