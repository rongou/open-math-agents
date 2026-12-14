import OMAStatements.S_mo_299924

open OMA.S_mo_299924
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_299924.main := by
  classical
  intro E F A B _ _ _ _ _ _ _ _ _ _ _ _ X Y _ _ _ _ hsX hsY hiX hiY f hf x
  let L : E →L[ℝ] A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun z : X => (z : A)) x
  let M : F →L[ℝ] B := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) (fun z : Y => (z : B)) (f x)
  let P : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  let Q := LinearEquiv.ofInjective L.toLinearMap (hiX x)
  refine ⟨L.toLinearMap.range, M.toLinearMap.comp (P.toLinearMap.comp Q.symm.toLinearMap), ?_⟩
  intro c d hx hc hy hd hcs hcsi hds hdsi
  have hc' : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hcs.mdifferentiableOn (by simp), hcsi.mdifferentiableOn (by simp)⟩
  have hd' : d.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) :=
    ⟨hds.mdifferentiableOn (by simp), hdsi.mdifferentiableOn (by simp)⟩
  have hct : (0 : E) ∈ c.target := hc ▸ c.map_source hx
  have hdt : (0 : F) ∈ d.target := hd ▸ d.map_source hy
  have hcx : c.symm (0 : E) = x := by rw [← hc, c.left_inv hx]
  have hdy : d.symm (0 : F) = f x := by rw [← hd, d.left_inv hy]
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (0 : E)
  let U : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) d.symm (0 : F)
  let V : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) d (f x)
  have hC : Function.Surjective C := hc'.symm.mfderiv_surjective hct
  have hUV : U.comp V = ContinuousLinearMap.id ℝ F := by
    have h := hd'.symm_comp_deriv hy
    rw [hd] at h
    exact h
  have hL : fderiv ℝ (fun z : E => (c.symm z : A)) (0 : E) = L.comp C := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) ((fun z : X => (z : A)) ∘ c.symm) (0 : E) = _
    rw [mfderiv_comp_of_eq (hsX.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt_symm hct) hcx]
    rw [hcx] <;> rfl
  have hM : fderiv ℝ (fun z : F => (d.symm z : B)) (0 : F) = M.comp U := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) ((fun z : Y => (z : B)) ∘ d.symm) (0 : F) = _
    rw [mfderiv_comp_of_eq (hsY.mdifferentiableAt (by simp))
      (hd'.mdifferentiableAt_symm hdt) hdy]
    rw [hdy] <;> rfl
  have hfc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ c.symm) (0 : E) = P.comp C := by
    rw [mfderiv_comp_of_eq (hf.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt_symm hct) hcx]
    rw [hcx] <;> rfl
  have hfc' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ c.symm) (0 : E) :=
    MDifferentiableAt.comp_of_eq (0 : E) (y := x) (hf.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt_symm hct) hcx
  have hV : fderiv ℝ (fun z : E => d (f (c.symm z))) (0 : E) = V.comp (P.comp C) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (d ∘ (f ∘ c.symm)) (0 : E) = _
    rw [mfderiv_comp_of_eq (hd'.mdifferentiableAt hy) hfc' (congrArg f hcx), hfc]
    change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) d (f (c.symm (0 : E)))).comp (P.comp C) = _
    rw [hcx] <;> rfl
  have hUV' (w : F) : U (V w) = w :=
    congrArg (fun k : F →L[ℝ] F => k w) hUV
  rw [hL, hM, hV]
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Q (C v), ?_⟩
    change (L (C v), M (P (Q.symm (Q (C v))))) =
      (L (C v), M (U (V (P (C v)))))
    rw [Q.symm_apply_apply, hUV']
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hC (Q.symm v)
    refine ⟨w, ?_⟩
    change (L (C w), M (U (V (P (C w))))) = ((v : A), M (P (Q.symm v)))
    rw [hUV', hw]
    exact Prod.ext (LinearEquiv.ofInjective_symm_apply (f := L.toLinearMap) v) rfl
