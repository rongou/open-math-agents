import OMAStatements.S_mo_139338
import Mathlib.LinearAlgebra.Projection

theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hU, hW, hcompl⟩
    let e : Module.End R M := U.subtype.comp (Submodule.projectionOnto U W hcompl)
    have he_idem : e * e = e := by
      ext m
      change U.subtype (Submodule.projectionOnto U W hcompl
        (U.subtype (Submodule.projectionOnto U W hcompl m))) =
        U.subtype (Submodule.projectionOnto U W hcompl m)
      congr 1
      exact Submodule.projectionOnto_apply_left hcompl _
    have he_ne_zero : e ≠ 0 := by
      intro h0
      apply hU
      rw [Submodule.eq_bot_iff]
      intro u hu
      have h1 : e u = 0 := by rw [h0]; rfl
      have h2 : e u = u := by
        change (Submodule.projectionOnto U W hcompl (⟨u, hu⟩ : U) : M) = u
        rw [Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩]
      exact h2.symm.trans h1
    have he_ne_one : e ≠ 1 := by
      intro h1
      apply hW
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h2 : e w = w := by rw [h1]; rfl
      have h3 : e w = 0 := by
        change (Submodule.projectionOnto U W hcompl (⟨w, hw⟩ : W) : M) = 0
        rw [Submodule.projectionOnto_apply_right hcompl ⟨w, hw⟩]
        rfl
      exact h2.symm.trans h3
    exact ⟨e, he_idem, he_ne_zero, he_ne_one⟩
  · rintro ⟨e, he_idem, he_ne_zero, he_ne_one⟩
    have hee : ∀ m : M, e (e m) = e m := fun m => DFunLike.congr_fun he_idem m
    refine ⟨LinearMap.range e, LinearMap.ker e, ?_, ?_, ?_⟩
    · intro hbot
      apply he_ne_zero
      ext m
      have hmem : e m ∈ LinearMap.range e := ⟨m, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    · intro hbot
      apply he_ne_one
      ext m
      have hmem : m - e m ∈ LinearMap.ker e := by
        rw [LinearMap.mem_ker, map_sub, hee, sub_self]
      rw [hbot, Submodule.mem_bot] at hmem
      exact (sub_eq_zero.mp hmem).symm
    · rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨⟨m, rfl⟩, hxker⟩
        change e (e m) = 0 at hxker
        rwa [hee] at hxker
      · rw [codisjoint_iff, eq_top_iff]
        intro m _
        have hdecomp : m = e m + (m - e m) := (add_sub_cancel (e m) m).symm
        rw [hdecomp]
        refine Submodule.add_mem_sup ⟨m, rfl⟩ ?_
        rw [LinearMap.mem_ker, map_sub, hee, sub_self]
