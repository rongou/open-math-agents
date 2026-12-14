import OMAStatements.S_mo_325011
import Mathlib

open OMA.S_mo_325011 ContinuousLinearMap

theorem synth {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ → H) (V : H →L[𝕜] Coeff 𝕜)
    (hv : ∀ x i, (V x) i = inner 𝕜 (v i) x) (c : Coeff 𝕜) :
    HasSum (fun i => c i • v i) (adjoint V c) := by
  have h (i : ℕ) : adjoint V (lp.single 2 i (1 : 𝕜)) = v i := by
    apply ext_inner_right 𝕜
    intro x
    rw [adjoint_inner_left, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, hv]
  have ht (i : ℕ) : adjoint V (lp.single 2 i (c i)) = c i • v i := by
    have hh := lp.single_smul (E := fun _ : ℕ => 𝕜) 2 i (c i) (1 : 𝕜)
    simp at hh
    rw [hh, map_smul, h]
  simpa only [ht] using (adjoint V).hasSum (lp.hasSum_single (by simp) c)

theorem OMA.solution : type_of% @OMA.S_mo_325011.main := by
  intro 𝕜 H _ _ _ _ _ ζ η Z E hz he _ hr
  have h : (adjoint Z).comp E = ContinuousLinearMap.id 𝕜 H := ContinuousLinearMap.ext fun x =>
    (synth ζ Z hz (E x)).unique (by simpa only [he, ContinuousLinearMap.id_apply] using hr x)
  have h' := congrArg adjoint h
  simp only [adjoint_comp, adjoint_adjoint, adjoint_id] at h'
  refine ⟨h', fun x => ?_⟩
  have hx : adjoint E (Z x) = x := DFunLike.congr_fun h' x
  simpa only [hz, hx] using synth η E he (Z x)

