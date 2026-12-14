import OMAStatements.S_mo_480370

/-!
Reduction credited to @bigdegenenergy.

In an inclusion chain the difference between the second-least and least
members is contained in all members except the least. For nonchains it
suffices to consider families with empty common intersection: deleting the
common intersection preserves inclusion, unions, differences, and counts.
-/

namespace OMA.R_mo_480370_R2

universe u

private theorem least_chain_member {α : Type u} [DecidableEq α]
    {F : Finset (Finset α)} (hne : F.Nonempty)
    (hchain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) :
    ∃ A ∈ F, ∀ C ∈ F, A ⊆ C := by
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image F Finset.card hne
  refine ⟨A, hA, fun C hC => ?_⟩
  rcases hchain A hA C hC with h | h
  · exact h
  · have heq := Finset.eq_of_subset_of_card_le h (hmin C hC)
    simpa only [heq] using h

/-- Chains have a witness supported by all but one member, without any
union-closure hypothesis. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      ∀ C ∈ F.erase B, (A \ B) ⊆ C

/-- The remaining case: nonchains after deleting the common intersection. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ¬ (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    (∀ x : Fin m, ∃ A ∈ F, x ∉ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card

theorem chain_case : H1 := by
  intro m F hsize hchain
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hleast⟩ := least_chain_member hne hchain
  have herase := Finset.card_erase_add_one hB
  have hne' : (F.erase B).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA, hnext⟩ := least_chain_member hne' (fun C hC D hD =>
    hchain C (Finset.mem_of_mem_erase hC) D (Finset.mem_of_mem_erase hD))
  have hAF := Finset.mem_of_mem_erase hA
  refine ⟨A, hAF, B, hB, ?_, ?_⟩
  · refine Finset.nonempty_iff_ne_empty.mpr ?_
    intro he
    have hAB := Finset.sdiff_eq_empty_iff_subset.mp he
    exact (Finset.mem_erase.mp hA).1 (Finset.Subset.antisymm hAB (hleast A hAF))
  · intro C hC x hx
    exact hnext C hC (Finset.mem_sdiff.mp hx).1

private theorem finite_combination (h1 : H1) (h2 : H2) (m : ℕ)
    (F : Finset (Finset (Fin m))) (hsize : 1 < F.card)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card := by
  classical
  by_cases hchain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A
  · obtain ⟨A, hA, B, hB, hne, hall⟩ := h1 m F hsize hchain
    refine ⟨A, hA, B, hB, hne, ?_⟩
    have hle : (F.erase B).card ≤ (F.filter (fun C => (A \ B) ⊆ C)).card :=
      Finset.card_le_card (fun C hC =>
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hC, hall C hC⟩)
    have herase := Finset.card_erase_add_one hB
    omega
  · have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨T, hT⟩ := hne
    let K := T.filter (fun x => ∀ C ∈ F, x ∈ C)
    let f : Finset (Fin m) → Finset (Fin m) := fun A => A \ K
    let G := F.image f
    have hK : ∀ C ∈ F, K ⊆ C := fun C hC _ hx => (Finset.mem_filter.mp hx).2 C hC
    have hmem {A : Finset (Fin m)} {x : Fin m} :
        x ∈ f A ↔ x ∈ A ∧ x ∉ K := Finset.mem_sdiff
    have horder {A B : Finset (Fin m)} (hB : B ∈ F) : f A ⊆ f B ↔ A ⊆ B := by
      constructor
      · intro h x hx
        by_cases hk : x ∈ K
        · exact hK B hB hk
        · exact (hmem.mp (h (hmem.mpr ⟨hx, hk⟩))).1
      · intro h x hx
        exact hmem.mpr ⟨h (hmem.mp hx).1, (hmem.mp hx).2⟩
    have hinj : Set.InjOn f (↑F : Set (Finset (Fin m))) := by
      intro A hA B hB he
      exact Finset.Subset.antisymm ((horder hB).mp (by simp [he]))
        ((horder hA).mp (by simp [he]))
    have hcard : G.card = F.card := Finset.card_image_of_injOn hinj
    have hGunion : ∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G := by
      intro U hU V hV
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
      refine Finset.mem_image.mpr ⟨A ∪ B, hunion A hA B hB, ?_⟩
      ext x
      simp only [hmem, Finset.mem_union]
      tauto
    have hGnonchain : ¬ (∀ U ∈ G, ∀ V ∈ G, U ⊆ V ∨ V ⊆ U) := by
      intro hc
      apply hchain
      intro A hA B hB
      rcases hc (f A) (Finset.mem_image_of_mem f hA) (f B)
          (Finset.mem_image_of_mem f hB) with h | h
      · exact Or.inl ((horder hB).mp h)
      · exact Or.inr ((horder hA).mp h)
    have hGempty : ∀ x : Fin m, ∃ U ∈ G, x ∉ U := by
      intro x
      by_contra! hall
      have hxT := hmem.mp (hall (f T) (Finset.mem_image_of_mem f hT))
      apply hxT.2
      exact Finset.mem_filter.mpr ⟨hxT.1, fun C hC =>
        (hmem.mp (hall (f C) (Finset.mem_image_of_mem f hC))).1⟩
    have hdiff {A B : Finset (Fin m)} (hB : B ∈ F) : f A \ f B = A \ B := by
      ext x
      simp only [Finset.mem_sdiff, hmem]
      have hk : x ∈ K → x ∈ B := fun hx => hK B hB hx
      tauto
    obtain ⟨U, hU, V, hV, hUV, hbound⟩ :=
      h2 m G (hcard.symm ▸ hsize) hGunion hGnonchain hGempty
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
    rw [hdiff hB] at hUV hbound
    refine ⟨A, hA, B, hB, hUV, ?_⟩
    -- Each supporting member of G comes from a supporting member of F.
    have hsupp : G.filter (fun C => (A \ B) ⊆ C) ⊆
        (F.filter (fun C => (A \ B) ⊆ C)).image f := by
      intro U hU
      obtain ⟨hUG, hcontains⟩ := Finset.mem_filter.mp hU
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hUG
      refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, rfl⟩
      intro x hx
      exact (hmem.mp (hcontains hx)).1
    have hle := (Finset.card_le_card hsupp).trans Finset.card_image_le
    rw [hcard] at hbound
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_480370.main := by
  intro h1 h2 α _ F hsize hunion
  classical
  -- Relabel the finite union of the family by Fin, regardless of the universe of α.
  let S := F.biUnion id
  let e := S.equivFin
  let g : Finset α → Finset (Fin S.card) :=
    fun A => Finset.univ.filter (fun i => (e.symm i : α) ∈ A)
  let G := F.image g
  have hmem {i : Fin S.card} {A : Finset α} : i ∈ g A ↔ (e.symm i : α) ∈ A := by
    simp [g]
  have hS : ∀ A ∈ F, A ⊆ S := fun A hA => Finset.subset_biUnion_of_mem id hA
  have hindex {x : α} (hx : x ∈ S) : ∃ i, (e.symm i : α) = x :=
    ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hreflect {A B : Finset α} (hA : A ∈ F) (h : g A ⊆ g B) : A ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := hindex (hS A hA hx)
    have hia : i ∈ g A := hmem.mpr (hi.symm ▸ hx)
    exact hi ▸ hmem.mp (h hia)
  have hinj : Set.InjOn g (↑F : Set (Finset α)) := by
    intro A hA B hB he
    exact Finset.Subset.antisymm (hreflect hA (by simp [he]))
      (hreflect hB (by simp [he]))
  have hcard : G.card = F.card := Finset.card_image_of_injOn hinj
  have hGunion : ∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G := by
    intro U hU V hV
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
    refine Finset.mem_image.mpr ⟨A ∪ B, hunion A hA B hB, ?_⟩
    ext i
    simp only [Finset.mem_union, hmem]
  obtain ⟨U, hU, V, hV, hUV, hbound⟩ :=
    finite_combination h1 h2 S.card G (hcard.symm ▸ hsize) hGunion
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
  have hdiff {i : Fin S.card} : i ∈ g A \ g B ↔ (e.symm i : α) ∈ A \ B := by
    simp only [Finset.mem_sdiff, hmem]
  refine ⟨A, hA, B, hB, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hUV
    exact ⟨e.symm i, hdiff.mp hi⟩
  · have hsupp : G.filter (fun C => (g A \ g B) ⊆ C) ⊆
        (F.filter (fun C => (A \ B) ⊆ C)).image g := by
      intro U hU
      obtain ⟨hUG, hcontains⟩ := Finset.mem_filter.mp hU
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hUG
      refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, rfl⟩
      intro x hx
      obtain ⟨i, hi⟩ := hindex (hS A hA (Finset.mem_sdiff.mp hx).1)
      have hid : i ∈ g A \ g B := hdiff.mpr (hi.symm ▸ hx)
      exact hi ▸ hmem.mp (hcontains hid)
    have hle := (Finset.card_le_card hsupp).trans Finset.card_image_le
    rw [hcard] at hbound
    omega

end OMA.R_mo_480370_R2
