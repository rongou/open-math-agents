import OMAStatements.S_mo_257015
import Mathlib

theorem OMA.srgTransfer {n k l μ : ℕ} {G G' : SimpleGraph (Fin n)} [i1 : DecidableRel G.Adj]
    [i2 : DecidableRel G'.Adj] (h : G = G') (hG : G.IsSRGWith n k l μ) :
    G'.IsSRGWith n k l μ := by
  subst h
  convert hG

open OMA.S_mo_257015 in
theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨graph m, inferInstance, ?_⟩
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro i
      convert h1 i
    · intro i j hij
      convert h2 i j hij
    · intro i j hij hn
      convert h3 i j hij hn
  · rintro ⟨G, inst, hG⟩
    refine ⟨fun i j => decide (G.Adj i j), ?_⟩
    have hg : graph (fun i j => decide (G.Adj i j)) = G := by
      ext i j
      simp only [SimpleGraph.fromRel_adj, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h
        · exact h.symm
      · intro h
        exact ⟨G.ne_of_adj h, Or.inl h⟩
    have hG' := @OMA.srgTransfer _ _ _ _ _ _ inst inferInstance hg.symm hG
    refine ⟨?_, ?_, ?_⟩
    · intro i
      convert hG'.regular i
    · intro i j hij
      convert hG'.of_adj i j hij
    · intro i j hij hn
      convert hG'.of_not_adj hij hn
