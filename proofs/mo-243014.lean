import OMAStatements.S_mo_243014
import Mathlib
open OMA.S_mo_243014
open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_243014.main := by
  classical
  intro p hp F M _ _ _ _ _ _ _ hdeg h
  have hd := Module.finrank_mul_finrank ℚ F M
  rw [hdeg] at hd
  obtain ⟨u,hu⟩ := h
  let f := IsScalarTower.toAlgHom ℚ F M
  let g := NumberField.RingOfIntegers.mapAlgHom f
  let v := fun i => Units.map g.toMonoidHom (u i)
  have extn (s : E p F) : ∃ t : E p M, ∀ x : F, t (f x) = s x := by
    letI : Algebra F (AlgebraicClosure (Padic p)) := s.toRingHom.toAlgebra
    let t := IsAlgClosed.lift (R := F) (S := M) (M := AlgebraicClosure (Padic p))
    exact ⟨t.toRingHom.toRatAlgHom, fun x => t.commutes x⟩
  choose e he using extn
  let L : (E p M → C p) →ₗ[Padic p] (E p F → C p) := { toFun := fun a s => a (e s), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hv : IndepUnits p M (Module.finrank ℚ F - 1) := by
    refine ⟨v, LinearIndependent.of_comp L ?_⟩
    convert hu using 1
    congr 1
    funext i s
    change lg p (e s (f ((u i).val : F))) = _
    rw [he]
  have hh := Nat.le_findGreatest (P := IndepUnits p M) (show Module.finrank ℚ F - 1 ≤ Module.finrank ℚ M - 1 by omega) hv
  unfold logRank
  grind
