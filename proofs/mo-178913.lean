import OMAStatements.S_mo_178913

open OMA.S_mo_178913

theorem OMA.solution : type_of% @OMA.S_mo_178913.main := by
  intro n ι _ region f hconv
  have hnull : MeasureTheory.NullMeasurableSet (⋂ i, region i) MeasureTheory.volume :=
    (convex_iInter hconv).nullMeasurableSet MeasureTheory.volume
  rw [← MeasureTheory.integral_indicator₀ hnull]
  congr 1
  ext x
  by_cases hx : x ∈ ⋂ i, region i
  · rw [Set.indicator_of_mem hx]
    have hprod : (∏ i, (region i).indicator (fun _ => (1 : ℝ)) x) = 1 :=
      Finset.prod_eq_one fun i _ => Set.indicator_of_mem (Set.mem_iInter.mp hx i) _
    rw [hprod, one_mul]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x ∉ region i := by simpa [Set.mem_iInter] using hx
    have hprod : (∏ j, (region j).indicator (fun _ => (1 : ℝ)) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [hprod, zero_mul]
