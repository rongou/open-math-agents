import OMAStatements.S_mo_195576
import Mathlib

open OMA.S_mo_195576 

abbrev G3 := GL (Fin 2) (ZMod 3)

theorem center_det : ∀ g : G3, g ∈ Subgroup.center G3 → Matrix.GeneralLinearGroup.det g = 1 := by
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  revert hg
  revert g
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_195576.main := by
  intro htop
  let f : G3 ⧸ Subgroup.center G3 →* (ZMod 3)ˣ :=
    QuotientGroup.lift (Subgroup.center G3) Matrix.GeneralLinearGroup.det
      (fun g hg => (MonoidHom.mem_ker).mpr (center_det g hg))
  have hle : commutator (G3 ⧸ Subgroup.center G3) ≤ f.ker := Abelianization.commutator_subset_ker f
  rw [htop] at hle
  let d : G3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by decide)
  have hd := hle (Subgroup.mem_top (QuotientGroup.mk d))
  rw [MonoidHom.mem_ker] at hd
  have : Matrix.GeneralLinearGroup.det d = 1 := hd
  revert this
  decide +kernel
