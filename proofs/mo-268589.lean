import OMAStatements.S_mo_268589
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_268589.main := by
  intro V W _ _ _ _ f hcomm
  by_cases hn : ∃ w : W, w ≠ 0
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
    let J : V →ₗ[ℂ] V ⊗[ℂ] W := (TensorProduct.mk ℂ V W).flip w
    let K : V ⊗[ℂ] W →ₗ[ℂ] V :=
      (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map .id φ)
    have hKJ (v : V) : K (J v) = v := by simp [J, K, hφ]
    let R : W →ₗ[ℂ] W := .id - (2 : ℂ) • φ.smulRight w
    have hinv : Function.Involutive R := fun x => by
      simp [R, hφ]
      module
    let g : W ≃ₗ[ℂ] W := { R with invFun := R, left_inv := hinv, right_inv := hinv }
    have hGe : (TensorProduct.congr (.refl ℂ V) g).toLinearMap = .id - (2 : ℂ) • J.comp K :=
      TensorProduct.ext' fun v u => by
        change v ⊗ₜ[ℂ] R u = v ⊗ₜ[ℂ] u - (2 : ℂ) • ((φ u • v) ⊗ₜ[ℂ] w)
        simp [R, TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hG (z : V ⊗[ℂ] W) : TensorProduct.congr (.refl ℂ V) g z = z - (2 : ℂ) • J (K z) :=
      LinearMap.congr_fun hGe z
    have hproj (z : V ⊗[ℂ] W) : f (J (K z)) = J (K (f z)) := by
      have hz := hcomm g z
      rw [hG, hG, map_sub, map_smul] at hz
      exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) (sub_right_inj.mp hz)
    let H : V →ₗ[ℂ] V := K.comp (f.toLinearMap.comp J)
    have hline (v : V) : f (J v) = J (H v) := by simpa [H, hKJ] using hproj (J v)
    have htmul (v : V) (u : W) : f (v ⊗ₜ[ℂ] u) = H v ⊗ₜ[ℂ] u := by
      by_cases hu : u = 0
      · simp [hu]
      let e₁ := LinearEquiv.toSpanNonzeroSingleton ℂ W w hw
      let e₂ := LinearEquiv.toSpanNonzeroSingleton ℂ W u hu
      obtain ⟨a, ha⟩ := Submodule.exists_linearEquiv_restrict_eq (e₁.symm.trans e₂)
      have haw : a w = u := by
        have h1 := (ha (e₁ 1)).symm
        simp at h1
        simpa [e₁, e₂] using h1
      have hc := hcomm a (J v)
      rw [hline] at hc
      simpa [J, haw] using hc
    have hKf : K.comp f.toLinearMap = H.comp K := TensorProduct.ext' fun v u => by
      change K (f (v ⊗ₜ[ℂ] u)) = H (K (v ⊗ₜ[ℂ] u)); simp [htmul, K]
    refine ⟨LinearEquiv.ofBijective H ⟨fun v v' hv => by
        simpa [hKJ] using congrArg K (f.injective (show f (J v) = f (J v') by rw [hline, hline, hv])),
      fun v => let ⟨z, hz⟩ := f.surjective (J v);
        ⟨K z, by have hEq : K (f z) = H (K z) := LinearMap.congr_fun hKf z; rw [← hEq, hz, hKJ]⟩⟩,
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v u => htmul v u)⟩
  · refine ⟨.refl ℂ V, LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun v u => ?_⟩
    simp [show u = 0 by by_contra h; exact hn ⟨u, h⟩]
