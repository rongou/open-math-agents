-- Credit: @zhibuzhibu
import OMAStatements.S_mo_470322

namespace OMA.Work

open OMA.S_mo_470322

def g : FreeAlgebra ℚ Unit := FreeAlgebra.ι ℚ ()

lemma gd :
    g ∈ words ℚ Unit (· = 1) := by
  unfold words
  apply Submodule.subset_span
  refine ⟨[()], rfl, ?_⟩
  simp [g]

lemma gn : g ≠ 0 := by
  intro h
  apply (one_ne_zero : (1 : ℚ) ≠ 0)
  simpa only [g, FreeAlgebra.lift_ι_apply, map_zero] using
    congrArg (FreeAlgebra.lift ℚ (fun _ : Unit => (1 : ℚ))) h

lemma icg :
    g ∈ gradedRelations ℚ Unit
      (TwoSidedIdeal.span (Set.range
        (fun _ : Unit => (0 : FreeAlgebra ℚ Unit) + g))) := by
  unfold gradedRelations
  apply TwoSidedIdeal.subset_span
  refine ⟨1, gd, 0, Submodule.zero_mem _, ?_⟩
  have hgen : (0 : FreeAlgebra ℚ Unit) + g ∈
      TwoSidedIdeal.span (Set.range
        (fun _ : Unit => (0 : FreeAlgebra ℚ Unit) + g)) :=
    TwoSidedIdeal.subset_span ⟨(), rfl⟩
  simpa only [sub_zero, zero_add] using hgen

lemma qb :
    TwoSidedIdeal.span (Set.range (fun _ : Unit => (0 : FreeAlgebra ℚ Unit))) =
      (⊥ : TwoSidedIdeal (FreeAlgebra ℚ Unit)) := by
  apply le_antisymm ?_ bot_le
  apply TwoSidedIdeal.span_le.mpr
  rintro a ⟨t, rfl⟩
  exact TwoSidedIdeal.zero_mem _

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470322.main) := by
  intro h
  have heq := h ℚ Unit Unit
    (fun _ => OMA.Work.g)
    (fun _ => (0 : FreeAlgebra ℚ Unit))
    (fun _ => OMA.Work.gd)
    (fun _ => Submodule.zero_mem _)
  have hmem := OMA.Work.icg
  rw [heq, OMA.Work.qb] at hmem
  exact OMA.Work.gn (by simpa using hmem)

