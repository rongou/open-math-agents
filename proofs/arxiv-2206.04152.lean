import OMAStatements.S_arxiv_2206_04152
import Mathlib

theorem OMA.word_of_mem {G : Type} [Group G] (s : Set G) (x : G)
    (h : x ∈ Subgroup.closure s) :
    ∃ l : List G, (∀ y ∈ l, y ∈ s ∨ y⁻¹ ∈ s) ∧ l.prod = x := by
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure h
  exact ⟨l, fun y hy => by simpa using hl y hy, rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS0 _ hfi
  have hw : ∀ q : G ⧸ A₁, ∃ l : List G, (∀ y ∈ l, y ∈ (S₀ : Set G) ∨ y⁻¹ ∈ (S₀ : Set G)) ∧
      l.prod = q.out := fun q => OMA.word_of_mem _ _ (by rw [hS0]; exact Subgroup.mem_top _)
  choose word hword hprod using hw
  haveI : Fintype (G ⧸ A₁) := Fintype.ofFinite _
  refine ⟨Finset.univ.sup (fun q => (word q).length), fun v w => ?_⟩
  set q : G ⧸ A₁ := (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁) with hq
  refine ⟨word q, fun y hy => by simpa using hword q y hy,
    Finset.le_sup (f := fun q => (word q).length) (Finset.mem_univ q), ?_⟩
  have hmem : (q.out)⁻¹ * (v⁻¹ * w) ∈ A₁ := by
    rw [← QuotientGroup.eq]
    simp [hq]
  refine ⟨((q.out)⁻¹ * (v⁻¹ * w))⁻¹, A₁.inv_mem hmem, ?_⟩
  rw [hprod q]
  group
