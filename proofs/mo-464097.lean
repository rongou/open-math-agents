import OMAStatements.S_mo_464097
import Mathlib
open OMA.S_mo_464097
private noncomputable def seqn (f : K →ₗ[K] K) : ExtData where
  frob := (LinearEquiv.refl K K).skewProd (.refl K K) f
  incl := .inr K K K
  proj := .fst K K K
  inj := LinearMap.inr_injective
  surj := LinearMap.fst_surjective
  exact_seq := LinearMap.range_inr _ _ _
  incl_equiv x := by simp
  proj_equiv v := by simp
theorem OMA.solution : type_of% @OMA.S_mo_464097.main := by
  refine ⟨fun i => seqn (if i then .id else 0), ⟨.inl K K K, fun _ => by simp [seqn], fun x => by simp [seqn]⟩, fun h => ?_⟩
  obtain ⟨s, hs, hf⟩ := h true
  simpa [seqn, show (s 1).1 = 1 from hs 1] using congrArg Prod.snd (hf 1)
