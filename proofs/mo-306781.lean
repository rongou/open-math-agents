import OMAStatements.S_mo_306781

open OMA.S_mo_306781

private theorem gray_of_checks (n k : ℕ) (l : List (Finset (Fin n)))
    (hn : l.Nodup) (hc : l.all (fun s => decide (s.card = k)) = true)
    (hl : l.length = n.choose k)
    (hg : l.IsChain (fun s t => (s \ t).card = 1)) : IsGrayCode n k l := by
  have hcard (s : Finset (Fin n)) (hs : s ∈ l) : s.card = k :=
    of_decide_eq_true (List.all_eq_true.mp hc s hs)
  have he : l.toFinset = (Finset.univ : Finset (Fin n)).powersetCard k := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard s (List.mem_toFinset.mp hs)⟩
    · rw [List.toFinset_card_of_nodup hn, hl, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨hn, fun s => ?_, hg⟩
  rw [← List.mem_toFinset, he, Finset.mem_powersetCard]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_306781.main := by
  intro n hn k hk
  interval_cases n <;> interval_cases k
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}, {3}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}, {2,3}, {1,3}, {0,3}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}, {0,2,3}, {1,2,3}, {0,1,3}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}, {3}, {4}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}, {2,3}, {1,3}, {0,3}, {3,4}, {2,4}, {1,4}, {0,4}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}, {0,2,3}, {1,2,3}, {0,1,3}, {0,3,4}, {1,3,4}, {2,3,4}, {0,2,4}, {1,2,4}, {0,1,4}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3}, {0,1,3,4}, {1,2,3,4}, {0,2,3,4}, {0,1,2,4}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}, {3}, {4}, {5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}, {2,3}, {1,3}, {0,3}, {3,4}, {2,4}, {1,4}, {0,4}, {4,5}, {3,5}, {2,5}, {1,5}, {0,5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}, {0,2,3}, {1,2,3}, {0,1,3}, {0,3,4}, {1,3,4}, {2,3,4}, {0,2,4}, {1,2,4}, {0,1,4}, {0,4,5}, {1,4,5}, {2,4,5}, {3,4,5}, {0,3,5}, {1,3,5}, {2,3,5}, {0,2,5}, {1,2,5}, {0,1,5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3}, {0,1,3,4}, {1,2,3,4}, {0,2,3,4}, {0,1,2,4}, {0,1,4,5}, {1,2,4,5}, {0,2,4,5}, {2,3,4,5}, {1,3,4,5}, {0,3,4,5}, {0,1,3,5}, {1,2,3,5}, {0,2,3,5}, {0,1,2,5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4}, {0,1,2,4,5}, {0,2,3,4,5}, {1,2,3,4,5}, {0,1,3,4,5}, {0,1,2,3,5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}, {3}, {4}, {5}, {6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}, {2,3}, {1,3}, {0,3}, {3,4}, {2,4}, {1,4}, {0,4}, {4,5}, {3,5}, {2,5}, {1,5}, {0,5}, {5,6}, {4,6}, {3,6}, {2,6}, {1,6}, {0,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}, {0,2,3}, {1,2,3}, {0,1,3}, {0,3,4}, {1,3,4}, {2,3,4}, {0,2,4}, {1,2,4}, {0,1,4}, {0,4,5}, {1,4,5}, {2,4,5}, {3,4,5}, {0,3,5}, {1,3,5}, {2,3,5}, {0,2,5}, {1,2,5}, {0,1,5}, {0,5,6}, {1,5,6}, {2,5,6}, {3,5,6}, {4,5,6}, {0,4,6}, {1,4,6}, {2,4,6}, {3,4,6}, {0,3,6}, {1,3,6}, {2,3,6}, {0,2,6}, {1,2,6}, {0,1,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3}, {0,1,3,4}, {1,2,3,4}, {0,2,3,4}, {0,1,2,4}, {0,1,4,5}, {1,2,4,5}, {0,2,4,5}, {2,3,4,5}, {1,3,4,5}, {0,3,4,5}, {0,1,3,5}, {1,2,3,5}, {0,2,3,5}, {0,1,2,5}, {0,1,5,6}, {1,2,5,6}, {0,2,5,6}, {2,3,5,6}, {1,3,5,6}, {0,3,5,6}, {3,4,5,6}, {2,4,5,6}, {1,4,5,6}, {0,4,5,6}, {0,1,4,6}, {1,2,4,6}, {0,2,4,6}, {2,3,4,6}, {1,3,4,6}, {0,3,4,6}, {0,1,3,6}, {1,2,3,6}, {0,2,3,6}, {0,1,2,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4}, {0,1,2,4,5}, {0,2,3,4,5}, {1,2,3,4,5}, {0,1,3,4,5}, {0,1,2,3,5}, {0,1,2,5,6}, {0,2,3,5,6}, {1,2,3,5,6}, {0,1,3,5,6}, {0,3,4,5,6}, {1,3,4,5,6}, {2,3,4,5,6}, {0,2,4,5,6}, {1,2,4,5,6}, {0,1,4,5,6}, {0,1,2,4,6}, {0,2,3,4,6}, {1,2,3,4,6}, {0,1,3,4,6}, {0,1,2,3,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5}, {0,1,2,3,5,6}, {0,1,3,4,5,6}, {1,2,3,4,5,6}, {0,2,3,4,5,6}, {0,1,2,4,5,6}, {0,1,2,3,4,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5,6}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[∅], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
  · refine ⟨[{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1}, {1,2}, {0,2}, {2,3}, {1,3}, {0,3}, {3,4}, {2,4}, {1,4}, {0,4}, {4,5}, {3,5}, {2,5}, {1,5}, {0,5}, {5,6}, {4,6}, {3,6}, {2,6}, {1,6}, {0,6}, {6,7}, {5,7}, {4,7}, {3,7}, {2,7}, {1,7}, {0,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2}, {0,2,3}, {1,2,3}, {0,1,3}, {0,3,4}, {1,3,4}, {2,3,4}, {0,2,4}, {1,2,4}, {0,1,4}, {0,4,5}, {1,4,5}, {2,4,5}, {3,4,5}, {0,3,5}, {1,3,5}, {2,3,5}, {0,2,5}, {1,2,5}, {0,1,5}, {0,5,6}, {1,5,6}, {2,5,6}, {3,5,6}, {4,5,6}, {0,4,6}, {1,4,6}, {2,4,6}, {3,4,6}, {0,3,6}, {1,3,6}, {2,3,6}, {0,2,6}, {1,2,6}, {0,1,6}, {0,6,7}, {1,6,7}, {2,6,7}, {3,6,7}, {4,6,7}, {5,6,7}, {0,5,7}, {1,5,7}, {2,5,7}, {3,5,7}, {4,5,7}, {0,4,7}, {1,4,7}, {2,4,7}, {3,4,7}, {0,3,7}, {1,3,7}, {2,3,7}, {0,2,7}, {1,2,7}, {0,1,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3}, {0,1,3,4}, {1,2,3,4}, {0,2,3,4}, {0,1,2,4}, {0,1,4,5}, {1,2,4,5}, {0,2,4,5}, {2,3,4,5}, {1,3,4,5}, {0,3,4,5}, {0,1,3,5}, {1,2,3,5}, {0,2,3,5}, {0,1,2,5}, {0,1,5,6}, {1,2,5,6}, {0,2,5,6}, {2,3,5,6}, {1,3,5,6}, {0,3,5,6}, {3,4,5,6}, {2,4,5,6}, {1,4,5,6}, {0,4,5,6}, {0,1,4,6}, {1,2,4,6}, {0,2,4,6}, {2,3,4,6}, {1,3,4,6}, {0,3,4,6}, {0,1,3,6}, {1,2,3,6}, {0,2,3,6}, {0,1,2,6}, {0,1,6,7}, {1,2,6,7}, {0,2,6,7}, {2,3,6,7}, {1,3,6,7}, {0,3,6,7}, {3,4,6,7}, {2,4,6,7}, {1,4,6,7}, {0,4,6,7}, {4,5,6,7}, {3,5,6,7}, {2,5,6,7}, {1,5,6,7}, {0,5,6,7}, {0,1,5,7}, {1,2,5,7}, {0,2,5,7}, {2,3,5,7}, {1,3,5,7}, {0,3,5,7}, {3,4,5,7}, {2,4,5,7}, {1,4,5,7}, {0,4,5,7}, {0,1,4,7}, {1,2,4,7}, {0,2,4,7}, {2,3,4,7}, {1,3,4,7}, {0,3,4,7}, {0,1,3,7}, {1,2,3,7}, {0,2,3,7}, {0,1,2,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4}, {0,1,2,4,5}, {0,2,3,4,5}, {1,2,3,4,5}, {0,1,3,4,5}, {0,1,2,3,5}, {0,1,2,5,6}, {0,2,3,5,6}, {1,2,3,5,6}, {0,1,3,5,6}, {0,3,4,5,6}, {1,3,4,5,6}, {2,3,4,5,6}, {0,2,4,5,6}, {1,2,4,5,6}, {0,1,4,5,6}, {0,1,2,4,6}, {0,2,3,4,6}, {1,2,3,4,6}, {0,1,3,4,6}, {0,1,2,3,6}, {0,1,2,6,7}, {0,2,3,6,7}, {1,2,3,6,7}, {0,1,3,6,7}, {0,3,4,6,7}, {1,3,4,6,7}, {2,3,4,6,7}, {0,2,4,6,7}, {1,2,4,6,7}, {0,1,4,6,7}, {0,4,5,6,7}, {1,4,5,6,7}, {2,4,5,6,7}, {3,4,5,6,7}, {0,3,5,6,7}, {1,3,5,6,7}, {2,3,5,6,7}, {0,2,5,6,7}, {1,2,5,6,7}, {0,1,5,6,7}, {0,1,2,5,7}, {0,2,3,5,7}, {1,2,3,5,7}, {0,1,3,5,7}, {0,3,4,5,7}, {1,3,4,5,7}, {2,3,4,5,7}, {0,2,4,5,7}, {1,2,4,5,7}, {0,1,4,5,7}, {0,1,2,4,7}, {0,2,3,4,7}, {1,2,3,4,7}, {0,1,3,4,7}, {0,1,2,3,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5}, {0,1,2,3,5,6}, {0,1,3,4,5,6}, {1,2,3,4,5,6}, {0,2,3,4,5,6}, {0,1,2,4,5,6}, {0,1,2,3,4,6}, {0,1,2,3,6,7}, {0,1,3,4,6,7}, {1,2,3,4,6,7}, {0,2,3,4,6,7}, {0,1,2,4,6,7}, {0,1,4,5,6,7}, {1,2,4,5,6,7}, {0,2,4,5,6,7}, {2,3,4,5,6,7}, {1,3,4,5,6,7}, {0,3,4,5,6,7}, {0,1,3,5,6,7}, {1,2,3,5,6,7}, {0,2,3,5,6,7}, {0,1,2,5,6,7}, {0,1,2,3,5,7}, {0,1,3,4,5,7}, {1,2,3,4,5,7}, {0,2,3,4,5,7}, {0,1,2,4,5,7}, {0,1,2,3,4,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5,6}, {0,1,2,3,4,6,7}, {0,1,2,4,5,6,7}, {0,2,3,4,5,6,7}, {1,2,3,4,5,6,7}, {0,1,3,4,5,6,7}, {0,1,2,3,5,6,7}, {0,1,2,3,4,5,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] <;> (repeat' apply And.intro) <;> decide
  · refine ⟨[{0,1,2,3,4,5,6,7}], gray_of_checks _ _ _ (by decide) (by decide) (by decide) ?_⟩
    exact List.isChain_singleton _
