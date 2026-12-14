import OMAStatements.S_mo_292113

open OMA.S_mo_292113

namespace OMA.P_mo_292113
end OMA.P_mo_292113

theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  constructor
  · intro s x
    unfold cutVolume cut
    split_ifs with h
    · have hU : {z : Fin 0 → ℝ | (∀ i, z i ∈ Set.Icc (0:ℝ) 1) ∧ ∑ i, (z i - x i) ^ 2 ≤ s} = Set.univ := by
        exact Set.eq_univ_of_forall fun z => ⟨fun i => i.elim0, by simpa using h⟩
      rw [hU, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty (x := x)]
      simp
    · have hE : {z : Fin 0 → ℝ | (∀ i, z i ∈ Set.Icc (0:ℝ) 1) ∧ ∑ i, (z i - x i) ^ 2 ≤ s} = ∅ := by
        ext z
        constructor
        · rintro ⟨-, hz⟩
          exact absurd (by simpa using hz) h
        · intro hz; exact absurd hz (Set.notMem_empty _)
      rw [hE]; simp
  · intro n s x
    let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ∈ Set.Icc (0:ℝ) 1 ∧
      p.2 ∈ Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) ∧
      ∑ i, (p.2 i - Fin.tail x i) ^ 2 ≤ s - (p.1 - x 0) ^ 2}
    have hS : MeasurableSet S := by
      refine (measurableSet_Icc.preimage measurable_fst).inter ?_
      refine ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage measurable_snd).inter ?_
      exact measurableSet_le (f := fun p : ℝ × (Fin n → ℝ) => ∑ i, (p.2 i - Fin.tail x i) ^ 2)
        (g := fun p : ℝ × (Fin n → ℝ) => s - (p.1 - x 0) ^ 2) (by fun_prop) (by fun_prop)
    have hpre : cut (n+1) s x =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' S := by
      ext z
      simp only [cut, S, Set.mem_setOf_eq, Set.mem_preimage, Fin.sum_univ_succ,
        Fin.forall_fin_succ, Set.mem_univ_pi]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
      constructor
      · rintro ⟨⟨h0, hr⟩, hs⟩
        exact ⟨h0, hr, by linarith⟩
      · rintro ⟨h0, hr, hs⟩
        exact ⟨⟨h0, hr⟩, by linarith⟩
    have h1 := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n+1) => ℝ) 0).measure_preimage hS.nullMeasurableSet
    unfold cutVolume
    rw [hpre, h1, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hS, ← MeasureTheory.lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem ht]
      congr 1
      ext y
      simp only [S, cut, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ_pi, ht, true_and]
    · rw [Set.indicator_of_notMem ht]
      have hE : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ht h.1
      rw [hE]; simp
