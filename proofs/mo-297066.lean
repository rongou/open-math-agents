import OMAStatements.S_mo_297066

open OMA.S_mo_297066

namespace OMA.P_mo_297066

theorem hU : ({()} : Set Unit) = Set.univ := by
  ext a
  simp

theorem hne : (Set.univ : Set Unit) ≠ ∅ := by
  intro h
  have : () ∈ (Set.univ : Set Unit) := Set.mem_univ _
  rw [h] at this
  exact this

end OMA.P_mo_297066

open OMA.P_mo_297066 in
theorem OMA.solution : type_of% @OMA.S_mo_297066.main := by
  refine ⟨{∅, {Set.univ}}, {{∅}, {Set.univ}}, {{∅, Set.univ}}, ?_, ?_, ?_, ?_⟩
  · simp [faceZeroTwo, faceOneTwo, faceZeroOne, Set.image_insert_eq, Set.image_singleton,
      Set.sUnion_insert, Set.sUnion_singleton, Set.pair_comm]
  · simp [faceZeroTwo, faceTwoTwo, faceOneOne, Set.image_insert_eq, Set.image_singleton,
      Set.sUnion_singleton, hU]
  · simp [faceTwoTwo, faceOneOne, Set.image_insert_eq, Set.image_singleton, hU]
  · rintro ⟨t, h0, h2, h3⟩
    have key : ∀ s ∈ t, faceOneTwo s = faceTwoTwo s := by
      intro s hs
      apply Set.image_congr
      intro e he
      have hx : e ∈ faceZeroThree t := ⟨s, hs, he⟩
      rw [h0] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [faceZeroOne, faceOneOne]
      · simp [faceZeroOne, faceOneOne, hU]
    have hyz : ({{∅}, {Set.univ}} : P₃) = {{∅, Set.univ}} := by
      rw [← h2, ← h3]
      exact Set.image_congr key
    have hm : ({∅} : P₂) ∈ ({{∅}, {Set.univ}} : P₃) := Set.mem_insert _ _
    rw [hyz] at hm
    have h1 : (Set.univ : P₁) ∈ ({∅} : P₂) := by
      rw [Set.mem_singleton_iff.mp hm]
      exact Set.mem_insert_of_mem _ rfl
    exact hne (Set.mem_singleton_iff.mp h1)
