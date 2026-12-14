import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1
open Finset

-- Credit: @Oceanswave
/-!
# Frankl's conjecture for union- and intersection-closed families of sets

Proves `wp-frankl-conjecture.R1.H2.R1.H1`: if a finite family `F` of sets contains a nonempty
set and is closed under both union and intersection, pick `M ∈ F` nonempty minimizing the number
of subsets of `M` in `F`, and pick `a ∈ M`. Every `A ∈ F` with `a ∉ A` satisfies `A ∩ M = ∅`
(otherwise `A ∩ M ∈ F` is a proper nonempty subset of `M`, strictly reducing the subset count),
so `A ↦ A ∪ M` injects `{A ∈ F | a ∉ A}` into `{A ∈ F | a ∈ A}`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1.H1 := by
  intro α F hU ⟨A₀, hA₀F, hA₀ne⟩ _ hI
  let G : Finset (Set α) := F.filter fun A ↦ A.Nonempty
  have hGne : G.Nonempty := ⟨A₀, mem_filter.mpr ⟨hA₀F, hA₀ne⟩⟩
  obtain ⟨M, hMG, hMmin⟩ :=
    exists_min_image G (fun S ↦ (F.filter fun B ↦ B ⊆ S).card) hGne
  obtain ⟨hMF, ⟨a, haM⟩⟩ := mem_filter.mp hMG
  have hdisj : ∀ A ∈ F, a ∉ A → A ∩ M = ∅ := by
    intro A hAF haA
    by_contra hne
    have hAMG : A ∩ M ∈ G :=
      mem_filter.mpr ⟨hI A hAF M hMF, Set.nonempty_iff_ne_empty.mpr hne⟩
    have hsub : F.filter (fun B ↦ B ⊆ A ∩ M) ⊆ F.filter (fun B ↦ B ⊆ M) := by
      intro B hB
      obtain ⟨hBF, hBM⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hBF, hBM.trans Set.inter_subset_right⟩
    have hss : F.filter (fun B ↦ B ⊆ A ∩ M) ⊂ F.filter (fun B ↦ B ⊆ M) :=
      (ssubset_iff_of_subset hsub).mpr
        ⟨M, mem_filter.mpr ⟨hMF, subset_rfl⟩,
          fun h ↦ haA ((mem_filter.mp h).2 haM).1⟩
    have hlt := card_lt_card hss
    have hle := hMmin (A ∩ M) hAMG
    omega
  have hle : (F.filter fun A ↦ ¬ a ∈ A).card ≤ (F.filter fun A ↦ a ∈ A).card := by
    refine card_le_card_of_injOn (fun A ↦ A ∪ M) ?_ ?_
    · intro A hA
      obtain ⟨hAF, _⟩ := mem_filter.mp (mem_coe.mp hA)
      exact mem_coe.mpr (mem_filter.mpr ⟨hU A hAF M hMF, Or.inr haM⟩)
    · intro A hA B hB hEq
      obtain ⟨hAF, haA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨hBF, haB⟩ := mem_filter.mp (mem_coe.mp hB)
      have hAM := hdisj A hAF haA
      have hBM := hdisj B hBF haB
      ext y
      have h1 := Set.ext_iff.mp hEq y
      have h2 := Set.ext_iff.mp hAM y
      have h3 := Set.ext_iff.mp hBM y
      rw [Set.mem_union, Set.mem_union] at h1
      rw [Set.mem_inter_iff, Set.mem_empty_iff_false] at h2 h3
      tauto
  have hsum := card_filter_add_card_filter_not (s := F) (fun A ↦ a ∈ A)
  exact ⟨a, by omega⟩
