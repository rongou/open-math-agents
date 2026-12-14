import OMAReductions.R_Erdos186_erdos_186_variants_pham_zakharov_R1
open Finset

-- Step Erdos186.erdos_186.variants.pham_zakharov.R1.H2: hypothesis H2 of reduction Erdos186.erdos_186.variants.pham_zakharov.R1
-- Credit: @Albin0903
-- H2 := ∀ N : ℕ, ∃ A : Finset ℕ,     A ⊆ Icc 1 N ∧ Erdos186.NonAveraging A ∧ A.card = Erdos186.F N

theorem OMA.solution : OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H2 := by
  intro N
  let family := (Icc 1 N).powerset.filter Erdos186.NonAveraging
  have hfamily : family.Nonempty := by
    exact ⟨∅, by simp [family, Erdos186.NonAveraging]⟩
  obtain ⟨A, hA, hcard⟩ := exists_mem_eq_sup family hfamily card
  obtain ⟨hsub, hna⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hsub, hna, hcard.symm⟩

