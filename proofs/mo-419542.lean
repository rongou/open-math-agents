import OMAStatements.S_mo_419542
import Mathlib

open CategoryTheory TopologicalSpace OMA.S_mo_419542 in
/-- A principal downset P has a largest element M not above it; no pair of open subsets of the real line has this property. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419542.main) := by
  rintro ⟨C, _, ⟨e⟩⟩
  have hne : Nonempty C := by
    by_contra hC
    rw [not_nonempty_iff] at hC
    have hall : ∀ S T : PresheafSubterminal C, S = T := by
      intro S T
      apply le_antisymm
      · show S.carrier ⊆ T.carrier
        intro x; exact isEmptyElim x
      · show T.carrier ⊆ S.carrier
        intro x; exact isEmptyElim x
    have h := e.injective (hall (e ⊥) (e ⊤))
    have h0 : (0 : ℝ) ∈ (⊤ : Opens ℝ) := trivial
    rw [← h] at h0
    simp at h0
  obtain ⟨x⟩ := hne
  have hPd : ∀ {X Y : C}, (X ⟶ Y) → Y ∈ {y : C | Nonempty (y ⟶ x)} → X ∈ {y : C | Nonempty (y ⟶ x)} := by
    intro X Y f hY
    obtain ⟨g⟩ := hY
    exact ⟨f ≫ g⟩
  have hMd : ∀ {X Y : C}, (X ⟶ Y) → Y ∈ {y : C | IsEmpty (x ⟶ y)} → X ∈ {y : C | IsEmpty (x ⟶ y)} := by
    intro X Y f hY
    have hY' : IsEmpty (x ⟶ Y) := hY
    exact ⟨fun g => hY'.false (g ≫ f)⟩
  have hPM : ¬ (⟨_, hPd⟩ : PresheafSubterminal C) ≤ ⟨_, hMd⟩ := by
    intro h
    have h' : {y : C | Nonempty (y ⟶ x)} ⊆ {y : C | IsEmpty (x ⟶ y)} := h
    have h1 : IsEmpty (x ⟶ x) := h' (⟨𝟙 x⟩ : Nonempty (x ⟶ x))
    exact h1.false (𝟙 x)
  have hmax : ∀ T : PresheafSubterminal C, ¬ (⟨_, hPd⟩ : PresheafSubterminal C) ≤ T →
      T ≤ ⟨_, hMd⟩ := by
    intro T hT
    show T.carrier ⊆ {y : C | IsEmpty (x ⟶ y)}
    intro y hy
    refine ⟨fun g => hT ?_⟩
    show {y : C | Nonempty (y ⟶ x)} ⊆ T.carrier
    intro z hz
    obtain ⟨f⟩ := hz
    exact T.downward_closed f (T.downward_closed g hy)
  generalize (⟨_, hPd⟩ : PresheafSubterminal C) = P at hPM hmax
  generalize (⟨_, hMd⟩ : PresheafSubterminal C) = M at hPM hmax
  have hUV : ¬ e.symm P ≤ e.symm M := fun h => hPM (e.symm.le_iff_le.1 h)
  have hmax' : ∀ T : Opens ℝ, ¬ e.symm P ≤ T → T ≤ e.symm M := by
    intro T hT
    have h1 : e T ≤ M := hmax (e T) (fun h => hT (by
      have h2 := e.symm.le_iff_le.2 h
      rwa [e.symm_apply_apply] at h2))
    have h3 := e.symm.le_iff_le.2 h1
    rwa [e.symm_apply_apply] at h3
  obtain ⟨a, haU, haV⟩ := Set.not_subset.1 (fun h => hUV (SetLike.coe_subset_coe.1 h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.symm P).isOpen a haU
  have hcU : a + ε / 2 ∈ ((e.symm P : Opens ℝ) : Set ℝ) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring,
      abs_of_pos (by linarith)]
    linarith
  have hT : ¬ e.symm P ≤ (⟨{a + ε / 2}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) := by
    intro h
    have h1 : a + ε / 2 ∈ ({a + ε / 2}ᶜ : Set ℝ) := SetLike.coe_subset_coe.2 h hcU
    exact h1 rfl
  have h5 := SetLike.coe_subset_coe.2 (hmax' _ hT)
  apply haV
  apply h5
  show a ∈ ({a + ε / 2}ᶜ : Set ℝ)
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  linarith
