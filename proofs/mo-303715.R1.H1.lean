import OMAReductions.R_mo_303715_R1
import Mathlib

namespace OMA.R_mo_303715_R1_H1

open OMA.S_mo_303715

private lemma kleisliMonad_ext {A : PreordObj}
    {m₁ m₂ : KleisliMonad downsetMonad A}
    (h : m₁.endo = m₂.endo) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases h
  congr
  · exact Subsingleton.elim (α := PLift _) _ _
  · exact Subsingleton.elim (α := PLift _) _ _

private def toCoarsening (A : PreordObj)
    (m : KleisliMonad downsetMonad A) : CoarseningPreorder A where
  rel x y := (m.endo.toFun y).mem x
  extends_le {x y} hxy := m.unit.down y x hxy
  rel_trans {x y z} hxy hyz :=
    m.mult.down z x ⟨m.endo.toFun y, ⟨y, hyz, fun _ h => h⟩, hxy⟩

private def ofCoarsening (A : PreordObj)
    (R : CoarseningPreorder A) : KleisliMonad downsetMonad A where
  endo :=
    { toFun := fun y =>
        { mem := fun x => R.rel x y
          down_closed := fun hwx hxy => R.rel_trans (R.extends_le hwx) hxy }
      monotone := fun hyz _ hxy => R.rel_trans hxy (R.extends_le hyz) }
  unit := ⟨fun _ _ hxy => R.extends_le hxy⟩
  mult := ⟨fun _ x ⟨_, ⟨_, hyz, hUy⟩, hxU⟩ => R.rel_trans (hUy x hxU) hyz⟩
  unit_left := Subsingleton.elim (α := PLift _) _ _
  unit_right := Subsingleton.elim (α := PLift _) _ _
  assoc := Subsingleton.elim (α := PLift _) _ _

private def kleisliEquivCoarsening (A : PreordObj) :
    KleisliMonad downsetMonad A ≃ CoarseningPreorder A where
  toFun := toCoarsening A
  invFun := ofCoarsening A
  left_inv m := by
    apply kleisliMonad_ext
    rfl
  right_inv _ := rfl

end OMA.R_mo_303715_R1_H1

theorem OMA.solution : OMA.R_mo_303715_R1.H1 := by
  intro A
  exact ⟨OMA.R_mo_303715_R1_H1.kleisliEquivCoarsening A, fun _ _ _ => Iff.rfl⟩
