import OMAReductions.R_mo_230766_R1
import Mathlib

-- Step mo-230766.R1.H2: hypothesis H2 of reduction mo-230766.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_230766


namespace OMA.AuxStep

theorem admitsThree : OMA.S_mo_230766.Admits 3 := by
  unfold OMA.S_mo_230766.Admits
  let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
  let w : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let x : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[-2 / 3, -1 / 3, 2 / 3]
  refine ⟨u, v, w, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' constructor
    all_goals
      intro h
      try contradiction
    all_goals
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
      norm_num [u, v, w, x, y, PiLp.toLp_apply] at h0 <;> norm_num [u, v, w, x, y, PiLp.toLp_apply] at h1
  all_goals
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [u, v, w, x, y, PiLp.add_apply, PiLp.toLp_apply, Real.norm_eq_abs, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem existsEmbedding {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι → κ) (he : Function.Injective e) :
    Nonempty (EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ κ) := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let v : ι → EuclideanSpace ℝ κ := fun i => EuclideanSpace.single (e i) 1
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ := b.constr ℝ v
  have hcomp : f ∘ b = v := by
    funext i
    exact b.constr_basis ℝ v i
  have hb : Orthonormal ℝ b := (EuclideanSpace.basisFun ι ℝ).orthonormal
  have hv : Orthonormal ℝ v := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := κ)).comp e he
  exact ⟨f.isometryOfOrthonormal hb (hcomp ▸ hv)⟩

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_230766_R1.H2 := by
  unfold OMA.R_mo_230766_R1.H2
  intro d hd
  obtain ⟨f⟩ := OMA.AuxStep.existsEmbedding (Fin.castLE (show 3 ≤ d by omega))
    (Fin.castLE_injective _)
  obtain ⟨u,v,w,x,y,hn,hu,hv,hw,hx,hy,hux,huy,hwx,hwy⟩ :=
    OMA.AuxStep.admitsThree
  refine ⟨f u, f v, f w, f x, f y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.map f.injective hn
  all_goals
    simp only [← map_add, LinearIsometry.norm_map]
    assumption
