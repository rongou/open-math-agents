import OMAStatements.S_mo_336621

open OMA.S_mo_336621

lemma oma336621_noFan {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨lo, hi, rays, hlohi, hrays, e, he⟩
  let center : vertices a b c := ⟨none, by change True; trivial⟩
  let tip (i : Fin 3) : vertices a b c := ⟨some (i, 0), by
    change 0 < armLength a b c i
    fin_cases i
    · simpa [armLength] using ha
    · simpa [armLength] using hb
    · simpa [armLength] using hc⟩
  let x : ℚ := (e center).val
  let ray (i : Fin 3) : ℚ := (e (tip i)).val
  have hneighbor (i : Fin 3) := (he center (tip i)).mp (by rfl)
  have hcenter (i : Fin 3) : x ≠ ray i := by
    intro h
    exact (hneighbor i).1 (e.injective (Subtype.ext h))
  have hdist {i j : Fin 3} (hij : i ≠ j) : ray i ≠ ray j := by
    intro h
    have hs : e (tip i) = e (tip j) := Subtype.ext h
    have hv := congrArg Subtype.val (e.injective hs)
    change some (i, (0 : ℕ)) = some (j, 0) at hv
    exact hij (congrArg Prod.fst (Option.some.inj hv))
  have hmember (i : Fin 3) : ray i ∈ rays := (e (tip i)).property
  have hpair (i j : Fin 3) (hij : i ≠ j)
      (hs : (x < ray i ∧ x < ray j) ∨ (ray i < x ∧ ray j < x)) : False := by
    rcases hs with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases lt_or_gt_of_ne (hdist hij) with h | h
      · exact (hneighbor j).2 ⟨ray i, hmember i, Or.inl ⟨hi, h⟩⟩
      · exact (hneighbor i).2 ⟨ray j, hmember j, Or.inl ⟨hj, h⟩⟩
    · rcases lt_or_gt_of_ne (hdist hij) with h | h
      · exact (hneighbor i).2 ⟨ray j, hmember j, Or.inr ⟨h, hj⟩⟩
      · exact (hneighbor j).2 ⟨ray i, hmember i, Or.inr ⟨h, hi⟩⟩
  rcases lt_or_gt_of_ne (hcenter 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hcenter 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hcenter 2) with h2 | h2 <;>
    first
      | exact hpair 0 1 (by decide) (Or.inl ⟨h0, h1⟩)
      | exact hpair 0 2 (by decide) (Or.inl ⟨h0, h2⟩)
      | exact hpair 1 2 (by decide) (Or.inl ⟨h1, h2⟩)
      | exact hpair 0 1 (by decide) (Or.inr ⟨h0, h1⟩)
      | exact hpair 0 2 (by decide) (Or.inr ⟨h0, h2⟩)
      | exact hpair 1 2 (by decide) (Or.inr ⟨h1, h2⟩)

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    exact oma336621_noFan (by decide) (by decide) (by omega)
  · exact oma336621_noFan (by decide) (by decide) (by decide)
  · exact oma336621_noFan (by decide) (by decide) (by decide)
  · exact oma336621_noFan (by decide) (by decide) (by decide)
