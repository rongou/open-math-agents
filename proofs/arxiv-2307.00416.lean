import OMAStatements.S_arxiv_2307_00416

open OMA.S_arxiv_2307_00416

namespace OMA.S_arxiv_2307_00416

theorem thickness_le_iff_radical_pow_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) : thickness I ≤ n ↔ I.radical ^ n ≤ I := by
  classical
  unfold thickness
  have hex := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  constructor
  · intro h
    exact (Ideal.pow_le_pow_right h).trans (Nat.find_spec hex)
  · exact Nat.find_min' hex

end OMA.S_arxiv_2307_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have hlocal (n : ℕ) (P : Ideal R) [P.IsMaximal] :
      localThickness I ⟨P, inferInstance⟩ ≤ n ↔
        (I.radical ^ n).map (algebraMap R (Localization.AtPrime P)) ≤
          I.map (algebraMap R (Localization.AtPrime P)) := by
    rw [localThickness, thickness_le_iff_radical_pow_le, Ideal.map_pow,
      IsLocalization.map_radical P.primeCompl]
  have hbound (P : {P : Ideal R // P.IsMaximal}) : localThickness I P ≤ thickness I := by
    exact (@hlocal _ P.val P.property).2
      (Ideal.map_mono ((thickness_le_iff_radical_pow_le I _).1 le_rfl))
  have hbdd : BddAbove (Set.range (localThickness I)) :=
    ⟨thickness I, Set.forall_mem_range.2 hbound⟩
  refine le_antisymm ?_ (ciSup_le' hbound)
  apply (thickness_le_iff_radical_pow_le I _).2
  apply Ideal.le_of_localization_maximal
  intro P hP
  exact (hlocal _ P).1 (le_ciSup hbdd ⟨P, hP⟩)
