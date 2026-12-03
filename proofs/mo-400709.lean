import OMAStatements.S_mo_400709
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
theorem OMA.solution : type_of% @OMA.S_mo_400709.main := by
  intro C A _ _ _ _ _ _ _ _ t F _ _ hv K m p q
  refine ⟨?_, ⟨(F.shiftIso q p (p+q) (by omega)).app K⟩⟩
  intro hp
  let T := (t.triangleLEGE m (m+1) rfl).obj K
  have hd := t.triangleLEGE_distinguished m (m+1) rfl K
  have hg : t.IsGE T.obj₃ (m+1) := t.isGE_truncGE_obj K _ _ (le_refl _)
  have h₁ := (F.homologySequence_exact₁ T hd (p-1) p (by omega)).mono_g ((hv _ _ _ hg (by omega)).eq_of_src _ _)
  have h₂ := (F.homologySequence_exact₂ T hd p).epi_f ((hv _ _ _ hg (by omega)).eq_of_tgt _ _)
  change IsIso ((F.shift p).map T.mor₁)
  apply isIso_of_mono_of_epi
