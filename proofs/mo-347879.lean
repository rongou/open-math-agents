import OMAStatements.S_mo_347879

private abbrev S2 := { s : Finset (Fin 4) // s.Nonempty ∧ s ≠ Finset.univ }

private def v0 : S2 := ⟨{0}, by decide, by decide⟩
private def v1 : S2 := ⟨{1}, by decide, by decide⟩
private def v2 : S2 := ⟨{2}, by decide, by decide⟩
private def v3 : S2 := ⟨{3}, by decide, by decide⟩
private def e12 : S2 := ⟨{1, 2}, by decide, by decide⟩
private def e13 : S2 := ⟨{1, 3}, by decide, by decide⟩
private def e23 : S2 := ⟨{2, 3}, by decide, by decide⟩
private def f123 : S2 := ⟨{1, 2, 3}, by decide, by decide⟩

private lemma insert_zero_ne_univ {s : Finset (Fin 4)} (h0 : (0 : Fin 4) ∉ s)
    (hne : s ≠ {1, 2, 3}) : insert (0 : Fin 4) s ≠ Finset.univ := by
  revert s h0 hne
  decide

private def lift0 (σ : S2) (h0 : (0 : Fin 4) ∉ σ.1) (hne : σ.1 ≠ {1, 2, 3}) : S2 :=
  ⟨insert 0 σ.1, ⟨0, Finset.mem_insert_self 0 σ.1⟩, insert_zero_ne_univ h0 hne⟩

private lemma v0_le_of_mem {σ : S2} (h0 : (0 : Fin 4) ∈ σ.1) : v0 ≤ σ := by
  change ({0} : Finset (Fin 4)) ⊆ σ.1
  exact Finset.singleton_subset_iff.mpr h0

private lemma le_lift0 (σ : S2) (h0 : (0 : Fin 4) ∉ σ.1) (hne : σ.1 ≠ {1, 2, 3}) :
    σ ≤ lift0 σ h0 hne :=
  Finset.subset_insert 0 σ.1

private lemma v0_le_lift0 (σ : S2) (h0 : (0 : Fin 4) ∉ σ.1) (hne : σ.1 ≠ {1, 2, 3}) :
    v0 ≤ lift0 σ h0 hne :=
  v0_le_of_mem (Finset.mem_insert_self 0 σ.1)

theorem OMA.solution : type_of% @OMA.S_mo_347879.main := by
  classical
  intro n V h_id h_comp
  let g0 : ∀ σ : S2, (0 : Fin 4) ∉ σ.1 → σ.1 ≠ {1, 2, 3} →
      Matrix.GeneralLinearGroup (Fin n) ℂ :=
    fun σ h0 hne =>
      (V σ (lift0 σ h0 hne) (le_lift0 σ h0 hne))⁻¹ *
        V v0 (lift0 σ h0 hne) (v0_le_lift0 σ h0 hne)
  let g : S2 → Matrix.GeneralLinearGroup (Fin n) ℂ := fun σ =>
    if h0 : (0 : Fin 4) ∈ σ.1 then
      V v0 σ (v0_le_of_mem h0)
    else if hne : σ.1 ≠ {1, 2, 3} then
      g0 σ h0 hne
    else
      V e12 f123 (by decide) * g0 e12 (by decide) (by decide)
  have hg_zero : ∀ (σ : S2) (h0 : (0 : Fin 4) ∈ σ.1),
      g σ = V v0 σ (v0_le_of_mem h0) := by
    intro σ h0
    simp [g, h0]
  have hg_other : ∀ (σ : S2) (h0 : (0 : Fin 4) ∉ σ.1) (hne : σ.1 ≠ {1, 2, 3}),
      g σ = g0 σ h0 hne := by
    intro σ h0 hne
    simp [g, h0, hne]
  have hg_f123 : g f123 = V e12 f123 (by decide) * g e12 := by
    have h1 : g f123 = V e12 f123 (by decide) * g0 e12 (by decide) (by decide) := by
      simp [g, f123]
    have h2 : g e12 = g0 e12 (by decide) (by decide) :=
      hg_other e12 (by decide) (by decide)
    rw [h1, h2]
  have h_case3 : ∀ (σ τ : S2) (h : σ ≤ τ),
      (0 : Fin 4) ∉ τ.1 → τ.1 ≠ {1, 2, 3} → V σ τ h * g σ = g τ := by
    intro σ τ h h0τ hneτ
    have h0σ : (0 : Fin 4) ∉ σ.1 := fun hm => h0τ (h hm)
    have hneσ : σ.1 ≠ {1, 2, 3} := by
      intro heq
      apply hneτ
      ext x
      fin_cases x
      · simp [h0τ]
      · exact ⟨fun _ => by decide, fun _ => h (heq ▸ by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h (heq ▸ by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h (heq ▸ by decide)⟩
    rw [hg_other σ h0σ hneσ, hg_other τ h0τ hneτ]
    have hlift : lift0 σ h0σ hneσ ≤ lift0 τ h0τ hneτ :=
      Finset.insert_subset_insert 0 h
    have hc1 : V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ) * V σ τ h =
        V (lift0 σ h0σ hneσ) (lift0 τ h0τ hneτ) hlift *
          V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ) := by
      rw [h_comp, h_comp]
    have hc2 : V (lift0 σ h0σ hneσ) (lift0 τ h0τ hneτ) hlift *
        V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ) =
        V v0 (lift0 τ h0τ hneτ) (v0_le_lift0 τ h0τ hneτ) := by
      rw [h_comp]
    dsimp only [g0]
    calc
      V σ τ h * ((V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ))⁻¹ *
          V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ))
        = (V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ))⁻¹ *
            ((V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ) * V σ τ h) *
              (V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ))⁻¹ *
              V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ)) := by group
      _ = (V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ))⁻¹ *
            ((V (lift0 σ h0σ hneσ) (lift0 τ h0τ hneτ) hlift *
                V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ)) *
              (V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ))⁻¹ *
              V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ)) := by rw [hc1]
      _ = (V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ))⁻¹ *
            (V (lift0 σ h0σ hneσ) (lift0 τ h0τ hneτ) hlift *
              V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ)) := by group
      _ = (V τ (lift0 τ h0τ hneτ) (le_lift0 τ h0τ hneτ))⁻¹ *
            V v0 (lift0 τ h0τ hneτ) (v0_le_lift0 τ h0τ hneτ) := by rw [hc2]
  refine ⟨g, fun σ τ h => ?_⟩
  suffices hmul : V σ τ h * g σ = g τ by
    calc
      V σ τ h = V σ τ h * g σ * (g σ)⁻¹ := by group
      _ = g τ * (g σ)⁻¹ := by rw [hmul]
  by_cases h0σ : (0 : Fin 4) ∈ σ.1
  · have h0τ : (0 : Fin 4) ∈ τ.1 := h h0σ
    rw [hg_zero σ h0σ, hg_zero τ h0τ, h_comp]
  · by_cases h0τ : (0 : Fin 4) ∈ τ.1
    · have hneσ : σ.1 ≠ {1, 2, 3} := by
        intro heq
        apply τ.2.2
        ext x
        fin_cases x
        · simp [h0τ]
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h (heq ▸ by decide)⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h (heq ▸ by decide)⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h (heq ▸ by decide)⟩
      rw [hg_other σ h0σ hneσ, hg_zero τ h0τ]
      have hle : lift0 σ h0σ hneσ ≤ τ := Finset.insert_subset h0τ h
      have hc1 : V σ τ h =
          V (lift0 σ h0σ hneσ) τ hle * V σ (lift0 σ h0σ hneσ) (le_lift0 σ h0σ hneσ) := by
        rw [h_comp]
      have hc2 : V (lift0 σ h0σ hneσ) τ hle *
          V v0 (lift0 σ h0σ hneσ) (v0_le_lift0 σ h0σ hneσ) = V v0 τ (v0_le_of_mem h0τ) := by
        rw [h_comp]
      dsimp only [g0]
      rw [hc1, ← hc2]
      group
    · by_cases hneτ : τ.1 ≠ {1, 2, 3}
      · exact h_case3 σ τ h h0τ hneτ
      · have hτ : τ = f123 := Subtype.ext (Classical.not_not.mp hneτ)
        subst hτ
        have h_v1 : V v1 f123 (by decide) * g v1 = g f123 := by
          rw [hg_f123, ← h_case3 v1 e12 (by decide) (by decide) (by decide), ← mul_assoc, h_comp]
        have h_v2 : V v2 f123 (by decide) * g v2 = g f123 := by
          rw [hg_f123, ← h_case3 v2 e12 (by decide) (by decide) (by decide), ← mul_assoc, h_comp]
        have h_e13 : V e13 f123 (by decide) * g e13 = g f123 := by
          rw [← h_case3 v1 e13 (by decide) (by decide) (by decide), ← mul_assoc, h_comp, h_v1]
        have h_v3 : V v3 f123 (by decide) * g v3 = g f123 := by
          rw [← h_e13, ← h_case3 v3 e13 (by decide) (by decide) (by decide), ← mul_assoc, h_comp]
        have h_e23 : V e23 f123 (by decide) * g e23 = g f123 := by
          rw [← h_case3 v2 e23 (by decide) (by decide) (by decide), ← mul_assoc, h_comp, h_v2]
        have hcases : σ = v1 ∨ σ = v2 ∨ σ = v3 ∨ σ = e12 ∨ σ = e13 ∨ σ = e23 ∨ σ = f123 := by
          rcases σ with ⟨s, hsne, hsuniv⟩
          have hsub : s ⊆ {1, 2, 3} := h
          have : s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {1, 2} ∨ s = {1, 3} ∨ s = {2, 3} ∨ s = {1, 2, 3} := by
            revert s hsne hsub
            decide
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [v1, v2, v3, e12, e13, e23, f123]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h_v1
        · exact h_v2
        · exact h_v3
        · exact hg_f123.symm
        · exact h_e13
        · exact h_e23
        · rw [h_id, one_mul]
