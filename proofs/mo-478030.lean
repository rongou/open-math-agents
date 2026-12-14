import OMAStatements.S_mo_478030

section
open OMA.S_mo_478030

private lemma small_punit (A : PCA) (a : A.carrier) :
    IsSmall (A := A) ⟨PUnit, fun _ => a⟩ := by
  dsimp [IsSmall]
  rw [Cardinal.mk_punit]
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨A.id_code⟩)

private lemma tracked_const_point {A : PCA} (X : PartitionedAssembly A) (x : X.carrier) :
    IsTracked (⟨PUnit, fun _ => X.realizer x⟩ : PartitionedAssembly A) X (fun _ => x) :=
  ⟨A.id_code, fun _ => A.id_spec (X.realizer x)⟩

theorem OMA.solution : type_of% @OMA.S_mo_478030.main := by
  intro A X Y c hc_tracked hc_compat
  let Zx : X.carrier → PartitionedAssembly A := fun x => ⟨PUnit, fun _ => X.realizer x⟩
  let f : X.carrier → Y.carrier :=
    fun x => c (Zx x) (small_punit A (X.realizer x)) (fun _ => x) (tracked_const_point X x) PUnit.unit
  have hf_compat : ∀ (Z : PartitionedAssembly A) (hZ : IsSmall Z)
      (u : Z.carrier → X.carrier) (hu : IsTracked Z X u) (z : Z.carrier),
      f (u z) = c Z hZ u hu z := by
    intro Z hZ u hu z
    let Zz : PartitionedAssembly A := ⟨PUnit, fun _ => Z.realizer z⟩
    have hZz : IsSmall Zz := small_punit A (Z.realizer z)
    have h_to_Z : IsTracked Zz Z (fun _ => z) :=
      ⟨A.id_code, fun _ => A.id_spec (Z.realizer z)⟩
    have h_to_X : IsTracked Zz X (fun _ => u z) := by
      rcases hu with ⟨a, ha⟩
      exact ⟨a, fun _ => ha z⟩
    have h_to_Zux : IsTracked Zz (Zx (u z)) (fun _ => PUnit.unit) := by
      rcases hu with ⟨a, ha⟩
      exact ⟨a, fun _ => ha z⟩
    have h1 := hc_compat Zz (Zx (u z)) hZz (small_punit A (X.realizer (u z)))
      (fun _ => u z) h_to_X (fun _ => u z) (tracked_const_point X (u z))
      (fun _ => PUnit.unit) h_to_Zux (fun _ => rfl) PUnit.unit
    have h2 := hc_compat Zz Z hZz hZ
      (fun _ => u z) h_to_X u hu
      (fun _ => z) h_to_Z (fun _ => rfl) PUnit.unit
    exact h1.trans h2.symm
  have hf_tracked : IsTracked X Y f := by
    by_contra hnot
    have hex : ∀ a : A.carrier, ∃ x : X.carrier,
        A.app a (X.realizer x) ≠ some (Y.realizer (f x)) := by
      intro a
      by_contra hall
      push_neg at hall
      exact hnot ⟨a, hall⟩
    choose g hg using hex
    let ZA : PartitionedAssembly A := ⟨A.carrier, fun a => X.realizer (g a)⟩
    have hZA : IsSmall ZA := le_rfl
    have hg_tracked : IsTracked ZA X g :=
      ⟨A.id_code, fun a => A.id_spec (X.realizer (g a))⟩
    rcases hc_tracked ZA hZA g hg_tracked with ⟨a, ha⟩
    have hfa := hf_compat ZA hZA g hg_tracked a
    have hcontra := ha a
    rw [← hfa] at hcontra
    exact hg a hcontra
  refine ⟨f, ⟨hf_tracked, hf_compat⟩, ?_⟩
  intro f' ⟨_, hf'_compat⟩
  funext x
  exact hf'_compat (Zx x) (small_punit A (X.realizer x)) (fun _ => x) (tracked_const_point X x) PUnit.unit

end
