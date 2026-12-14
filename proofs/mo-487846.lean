import OMAStatements.S_mo_487846

open OMA.S_mo_487846 in
theorem OMA.solution : type_of% @OMA.S_mo_487846.main := by
  classical
  intro m n k _
  let u (e : Fin n ↪ Fin m) := (Finset.univ.map e)ᶜ
  let r (e : Fin n ↪ Fin m) := Fintype.piFinset
    (fun _ : Fin n => (u e).powersetCard (k - 1))
  let e (e : Fin n ↪ Fin m) := (r e).image
    (fun t (i : Fin n) => insert (e i) (t i))
  have c : success m n k ⊆ Finset.univ.biUnion e := by
    intro a q
    obtain ⟨t, p⟩ := Finset.mem_filter.mp q
    choose x hx w using p
    have g : Function.Injective x := by
      intro i j h
      by_contra hne
      exact w i j (Ne.symm hne) (h ▸ hx j)
    let e : Fin n ↪ Fin m := ⟨x, g⟩
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨fun i => (a i).erase (x i), Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
    · intro i
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z v
        apply Finset.mem_compl.mpr
        intro y
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp y
        by_cases z : j = i
        · subst j
          exact (Finset.mem_erase.mp v).1 rfl
        · exact w j i (Ne.symm z) (Finset.mem_erase.mp v).2
      · rw [Finset.card_erase_of_mem (hx i)]
        exact congrArg (fun u : ℕ => u - 1)
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp t i)).2
    · funext i
      exact Finset.insert_erase (hx i)
  have H : (success m n k).card ≤ m.descFactorial n * ((m-n).choose (k-1))^n := by
    apply (Finset.card_le_card c).trans
    have s := Finset.card_biUnion_le_card_mul Finset.univ e
      (((m-n).choose (k-1))^n) (by
        intro e _
        apply Finset.card_image_le.trans
        simp [r, u, Finset.card_compl])
    simpa [Fintype.card_embedding_eq] using s
  have f : (choices m n k).card = (m.choose k)^n := by simp [choices]
  rw [f]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast H
