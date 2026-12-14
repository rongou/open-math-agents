import OMAStatements.S_mo_504281
import Mathlib
open OMA.S_mo_504281
open scoped Pointwise
 theorem OMA.solution : type_of% @OMA.S_mo_504281.main := by
  classical
  intro p hp A _ _ _ _ _ I _ F hz hn hs X _
  let B := bounded F hz hn hs (X := X)
  letI : Module (ZMod p) B := AddCommGroup.zmodModule (fun b => by
    apply Subtype.ext
    ext x
    change p • (b.val x) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) p (b.val x), ZMod.natCast_self, zero_smul]) 
  let b := Module.Basis.ofVectorSpace (ZMod p) (↥B) 
  let a := Module.Free.chooseBasis (ZMod p) A
  let i := Classical.arbitrary (Module.Free.ChooseBasisIndex (ZMod p) A)
  let s := (Finsupp.mapRange.addMonoidHom (LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton (ZMod p) A (a i)))).comp b.repr.toAddEquiv.toAddMonoidHom
  let r := b.repr.symm.toAddEquiv.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (a.coord i).toAddMonoidHom)
  refine ⟨_, s, r, ?_⟩
  apply AddMonoidHom.ext
  intro x
  dsimp [s, r]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  simp [Finsupp.mapRange.addMonoidHom_apply, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply]
