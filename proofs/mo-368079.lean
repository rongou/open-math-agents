import OMAStatements.S_mo_368079

open OMA.S_mo_368079

namespace OMA.P_mo_368079

def exampleSch : SchemeCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => Bool.xor g f
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by
    intro W X Y Z h g f
    cases h <;> cases g <;> cases f <;> rfl
  IsSmooth := fun _ => True
  IsEtale := fun _ => True
  IsSurj := fun _ => True

def exampleContext : EtaleStackContext where
  Sch := exampleSch
  X := ()
  StackVal := fun _ => Bool
  Eqv := fun x y => x = y
  eqv_refl := fun x => rfl
  eqv_symm := fun e => e.symm
  eqv_trans := fun e h => e.trans h
  pull := fun f x => Bool.xor x f
  pull_comp := by
    intro W V U f g x
    cases f <;> cases g <;> cases x <;> rfl
  pull_eqv := by
    intro V U f x y e
    exact congrArg (fun b => Bool.xor b f) e
  P := fun _ u => u
  P_nat := by intros; rfl
  rep_smooth_surj := by
    intro U x
    exact ⟨(), false, x, trivial, trivial, by cases x <;> rfl⟩
  smooth_surj_etale_section := by
    intro W U p hp hs
    exact ⟨W, p, false, trivial, trivial, by cases p <;> rfl⟩

end OMA.P_mo_368079

theorem OMA.solution : type_of% @OMA.S_mo_368079.main := by
  constructor
  · intro C U x
    obtain ⟨W, p1, p2, hp1, hs1, he⟩ := C.rep_smooth_surj U x
    obtain ⟨V, g, s, hg, hs, hcomp⟩ := C.smooth_surj_etale_section p1 hp1 hs1
    refine ⟨V, g, C.Sch.comp p2 s, hg, hs, ?_⟩
    apply C.eqv_trans (C.eqv_symm (C.P_nat s p2))
    apply C.eqv_trans (C.pull_eqv s he)
    rw [← hcomp]
    exact C.pull_comp p1 s x
  constructor
  · intro Sch D
    refine ⟨D.etale_base_change D.h_etale D.pb_comm, ?_⟩
    rw [← D.factor, Sch.assoc, D.pb_comm, ← Sch.assoc, D.sigma_sec, Sch.id_comp]
  · refine ⟨OMA.P_mo_368079.exampleContext, (), true, false, ?_, ?_⟩
    · change true ≠ false
      decide
    · exact ⟨(), false, true, trivial, trivial, rfl⟩
