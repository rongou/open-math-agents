import OMAStatements.S_mo_487551

open OMA.S_mo_487551

theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ hd
  have hP_alg : ∀ c : K, traceProj K L (algebraMap K L c) = algebraMap K L c := fun c => by
    simp only [traceProj, LinearMap.comp_apply, LinearMap.smul_apply, Algebra.linearMap_apply,
      smul_eq_mul, Algebra.trace_algebraMap]
    rw [nsmul_eq_mul, inv_mul_cancel_left₀ hd]
  have hidem : (traceProj K L).comp (traceProj K L) = traceProj K L := by
    refine LinearMap.ext fun x => ?_
    change traceProj K L (algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x)) =
      traceProj K L x
    rw [hP_alg]
    rfl
  have hrange : LinearMap.range (traceProj K L) = LinearMap.range (Algebra.linearMap K L) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(Module.finrank K L : K)⁻¹ * Algebra.trace K L x, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K L c, hP_alg c⟩
  have hker : LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    simp only [LinearMap.mem_ker, traceProj, LinearMap.comp_apply, LinearMap.smul_apply,
      Algebra.linearMap_apply, smul_eq_mul, map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective,
      mul_eq_zero, inv_eq_zero, hd, false_or]
  have hcompl : IsCompl (LinearMap.range (Algebra.linearMap K L)) (LinearMap.ker (Algebra.trace K L)) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro x ⟨⟨c, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Algebra.linearMap_apply,
        Algebra.trace_algebraMap, nsmul_eq_mul] at hx
      have hc : c = 0 := (mul_eq_zero.mp hx).resolve_left hd
      rw [hc, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : traceProj K L x ∈ LinearMap.range (Algebra.linearMap K L) := by
        rw [← hrange]
        exact LinearMap.mem_range_self (traceProj K L) x
      have h2 : x - traceProj K L x ∈ LinearMap.ker (Algebra.trace K L) := by
        rw [← hker, LinearMap.mem_ker, map_sub]
        have heq : traceProj K L (traceProj K L x) = traceProj K L x :=
          LinearMap.congr_fun hidem x
        rw [heq, sub_self]
      have hdecomp : traceProj K L x + (x - traceProj K L x) = x := add_sub_cancel _ _
      rw [← hdecomp]
      exact Submodule.add_mem_sup h1 h2
  exact ⟨hidem, hrange, hker, hcompl⟩
