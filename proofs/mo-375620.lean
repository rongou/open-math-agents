import OMAStatements.S_mo_375620

open OMA.S_mo_375620
open scoped MvPowerSeries.WithPiTopology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  classical
  rintro ⟨inner, e, h, _, _⟩
  let c := MvPowerSeries.coeff (R := ℤ) (Finsupp.single (0 : ℕ) 1)
  have hs := (h 1).map c (MvPowerSeries.WithPiTopology.continuous_coeff ℤ _)
  have hf := Summable.hasFiniteSupport_of_discreteTopology _ hs.summable
  let p (n : ℕ) : {J : Finset ℕ // J.card = 1 + 1} :=
    ⟨{0, n + 1}, by simp⟩
  have hp : Function.Injective p := by
    intro n m he
    have he' : (p n).val = (p m).val := congrArg Subtype.val he
    have hm : n + 1 ∈ (p m).val := by
      rw [← he']
      simp [p]
    simpa [p] using hm
  have hv (n : ℕ) : c (term 1 (p n)) = -1 := by
    simp [term, p, c, MvPowerSeries.coeff_index_single_X,
      Finset.sum_insert, add_comm]
  have hsub : Set.range p ⊆ Function.support (fun J => c (term 1 J)) := by
    rintro J ⟨n, rfl⟩
    simp [Function.mem_support, hv]
  exact (Set.infinite_range_of_injective hp) (hf.subset hsub)
