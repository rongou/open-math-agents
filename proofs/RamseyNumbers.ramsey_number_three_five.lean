import FormalConjectures.Wikipedia.RamseyNumbers

/-! The circulant C(13; 1, 5) gives the lower bound. The upper bound uses
the degree bounds and transports complement cliques out of the set of non-neighbors. -/

open SimpleGraph Finset RamseyNumbers
namespace OMA.Ramsey35

private def adj (x y : Fin 13) : Bool := Nat.testBit 4386 ((13 + y.val - x.val) % 13)

private def P : SimpleGraph (Fin 13) where
  Adj x y := adj x y = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel P.Adj := fun _ _ => inferInstanceAs (Decidable (adj _ _ = true))

private lemma lower : ¬ IsGraphRamsey 13 3 5 := fun h => h P
  ⟨cliqueFinset_eq_empty_iff.mp (by decide +kernel), cliqueFinset_eq_empty_iff.mp (by decide +kernel)⟩

private lemma dlt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  exact lt_of_not_ge fun h => hc.mono h _
    ⟨by simpa using G.isIndepSet_neighborSet_of_triangleFree hG v, rfl⟩

private lemma nlt {n k m : ℕ} (hr : IsGraphRamsey m 3 k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) :
    n - 1 - G.degree v < m := by
  classical
  by_contra! h
  have h' : m ≤ Gᶜ.degree v := by simpa [G.degree_compl] using h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m)
    (s := Gᶜ.neighborFinset v) (by simpa using h')
  refine hr (G.comap f) ⟨CliqueFree.comap (Embedding.comap f G).isContained hG, ?_⟩
  intro t ht
  refine hc _ (((ht.map (f := f)).mono ?_).insert (a := v) ?_)
  · rw [map_le_iff_le_comap]
    intro i j
    simp [compl_adj, f.injective.ne_iff]
  · intro w hw
    rcases mem_map.mp hw with ⟨i, _, rfl⟩
    simpa using hf ⟨i, rfl⟩

private lemma r33 : IsGraphRamsey 6 3 3 := fun G ⟨hG, hc⟩ => by
  classical
  have := dlt G hG hc 0
  have h := dlt Gᶜ hc (by simpa using hG) 0
  simp [G.degree_compl] at h; omega

private lemma r34 : IsGraphRamsey 9 3 4 := fun G ⟨hG, hc⟩ => by
  classical
  have hd (v : Fin 9) : G.degree v = 3 := by
    have := dlt G hG hc v; have := nlt r33 G hG hc v; omega
  have := G.sum_degrees_eq_twice_card_edges; simp [hd] at this; omega

private lemma r35 : IsGraphRamsey 14 3 5 := fun G ⟨hG, hc⟩ => by
  classical have := dlt G hG hc 0; have := nlt r34 G hG hc 0; omega

end OMA.Ramsey35

open OMA.Ramsey35 in
theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_five := by
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨r35, fun n hn => ?_⟩
  by_contra! h
  exact lower (monotone_nat_of_le_succ (f := fun m => IsGraphRamsey m 3 5)
    (fun m => IsGraphRamsey.succ m 3 5) (show n ≤ 13 by omega) hn)
