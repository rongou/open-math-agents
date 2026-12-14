import OMAStatements.S_arxiv_2103_06903

open OMA.S_arxiv_2103_06903
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06903.main := by
  classical
  intro X R H _ _ _ _ _ s coordinate root ρ hs hρ q Htilde hsign A μ
  have hp : (A.map s.toEquiv.toEmbedding).powerset =
      A.powerset.map (Finset.mapEmbedding s.toEquiv.toEmbedding).toEmbedding := by
    ext J
    simp only [Finset.mem_powerset, Finset.mem_map]
    change J ⊆ A.map s.toEquiv.toEmbedding ↔
      ∃ I, I ⊆ A ∧ I.map s.toEquiv.toEmbedding = J
    constructor
    · intro hJ
      refine ⟨J.map s.symm.toEquiv.toEmbedding, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨z, hz, he⟩ := Finset.mem_map.mp (hJ hy)
        change s z = y at he
        change s.symm y ∈ A
        rwa [← he, s.symm_apply_apply]
      · ext y
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, he⟩
          change s (s.symm z) = y at he
          rw [s.apply_symm_apply] at he
          exact he ▸ hz
        · intro hy
          exact ⟨s.symm y, ⟨y, hy, rfl⟩, s.apply_symm_apply y⟩
    · rintro ⟨I, hI, rfl⟩ y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr ⟨x, hI hx, rfl⟩
  have harg (I : Finset X) :
      dot s ρ (μ - ∑ α ∈ I, α) =
        dot s ρ μ - ∑ α ∈ I.map s.toEquiv.toEmbedding, α := by
    rw [Finset.sum_map]
    change s (μ - (∑ α ∈ I, α) + ρ) - ρ =
      s (μ + ρ) - ρ - ∑ α ∈ I, s α
    simp only [map_add, map_sub, map_sum]
    abel
  have href : subsetSum q Htilde A μ =
      -subsetSum q Htilde (A.map s.toEquiv.toEmbedding) (dot s ρ μ) := by
    unfold subsetSum
    rw [hp, Finset.sum_map, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    rw [hsign (μ - ∑ α ∈ I, α), harg, smul_neg]
    simp
  refine ⟨href, ?_⟩
  intro hA hμ
  have hfix : dot s ρ μ = μ := by
    unfold dot
    rw [hs (μ + ρ), map_add, hμ, hρ]
    simp
  rw [← hA, hfix] at href
  exact self_eq_neg.mp href
