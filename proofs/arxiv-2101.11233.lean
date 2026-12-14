import OMAStatements.S_arxiv_2101_11233

-- Problem: balanced edge-colourings of K_n and acyclic subgraphs
-- n = 4, c(e) = +1 if 0 is on e and -1 otherwise (three of each, so the sum is 0). Take F a
-- single edge (acyclic, maximum degree 1, so the bound is (1-1)/2 = 0). Every copy of F has
-- exactly one edge, so its sum is +-1, not 0.

def F1 : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun a h => by omega⟩

instance : DecidableRel F1.Adj := fun a b => by unfold F1; infer_instance

open SimpleGraph in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_11233.main) := by
  intro h
  let c : Sym2 (Fin 4) → ℤ := fun e => if 0 ∈ e then 1 else -1
  obtain ⟨F', _, ⟨iso⟩, hle⟩ := h 4 (by decide) c
    (fun e _ => by unfold c; split_ifs <;> simp) (by decide) F1
    ((isAcyclic_starGraph (0 : Fin 4)).anti (by
      intro a b h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [starGraph_adj])) (by decide)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by rw [← iso.card_edgeFinset_eq]; decide : F'.edgeFinset.card = 1)
  rw [he, Finset.sum_singleton] at hle
  rw [show F1.maxDegree = 1 by decide] at hle
  unfold c at hle
  split_ifs at hle <;> norm_num at hle
