import OMAStatements.S_mo_315866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315866.main := by
  constructor
  · intro x hx
    have h0 : 2 * x 0 * x 1 = 0 := by simpa [OMA.S_mo_315866.cubicGrad] using congrFun hx 0
    have h1 : x 0 ^ 2 + 3 * x 1 ^ 2 = 0 := by simpa [OMA.S_mo_315866.cubicGrad] using congrFun hx 1
    have h2 : 3 * x 2 ^ 2 = 0 := by simpa [OMA.S_mo_315866.cubicGrad] using congrFun hx 2
    have h3 : 3 * x 3 ^ 2 = 0 := by simpa [OMA.S_mo_315866.cubicGrad] using congrFun hx 3
    have h4 : 3 * x 4 ^ 2 = 0 := by simpa [OMA.S_mo_315866.cubicGrad] using congrFun hx 4
    have hx2 : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp this
    have hx3 : x 3 = 0 := by
      have : x 3 ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp this
    have hx4 : x 4 = 0 := by
      have : x 4 ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp this
    have hx01 : x 0 = 0 ∧ x 1 = 0 := by
      have h0' : x 0 * x 1 = 0 := by
        have : 2 * (x 0 * x 1) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases mul_eq_zero.mp h0' with hx0 | hx1
      · refine ⟨hx0, ?_⟩
        rw [hx0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
      · refine ⟨?_, hx1⟩
        rw [hx1, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h1
        exact sq_eq_zero_iff.mp h1
    ext i
    fin_cases i
    · exact hx01.1
    · exact hx01.2
    · exact hx2
    · exact hx3
    · exact hx4
  · let P : Fin 5 → ℂ := ![0, 1, -1, 0, 0]
    let φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun v => ![v 0, v 1, -v 1, v 2, 0]
        map_add' := fun v w => by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by
          ext i
          fin_cases i <;> simp }
    refine ⟨P, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hP
      have : (1 : ℂ) = 0 := by simpa [P] using congrFun hP 1
      exact one_ne_zero this
    · simp [OMA.S_mo_315866.cubicThreefold, P]; ring
    · intro v w hvw
      ext i
      fin_cases i
      · simpa [φ] using congrFun hvw 0
      · simpa [φ] using congrFun hvw 1
      · simpa [φ] using congrFun hvw 3
    · refine ⟨![0, 1, 0], ?_⟩
      ext i
      fin_cases i <;> simp [φ, P]
    · intro v
      simp [Fin.sum_univ_five, OMA.S_mo_315866.cubicGrad, P, φ]
    · rintro ⟨L₁, L₂, L₃, hL⟩
      have hEval : ∀ u v w : ℂ,
          u ^ 2 * v + w ^ 3 = L₁ ![u, v, w] * L₂ ![u, v, w] * L₃ ![u, v, w] := by
        intro u v w
        have h := hL ![u, v, w]
        simp only [OMA.S_mo_315866.cubicThreefold, φ, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        convert h using 1
        ring
      have hLin : ∀ (L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (u v w : ℂ),
          L ![u, v, w] = u * L ![1, 0, 0] + v * L ![0, 1, 0] + w * L ![0, 0, 1] := by
        intro L u v w
        have hvec : (![u, v, w] : Fin 3 → ℂ) =
            u • ![1, 0, 0] + v • ![0, 1, 0] + w • ![0, 0, 1] := by
          ext i
          fin_cases i <;> simp
        rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
        simp [smul_eq_mul]
      have ha1 : L₁ ![1, 0, 0] = 0 := by
        by_contra hne
        set u := -(L₁ ![0, 0, 1]) / L₁ ![1, 0, 0]
        have h := hEval u 0 1
        rw [hLin L₁ u 0 1] at h
        have hzero : u * L₁ ![1, 0, 0] + 0 * L₁ ![0, 1, 0] + 1 * L₁ ![0, 0, 1] = 0 := by
          simp only [u]
          field_simp [hne]
          ring
        rw [hzero, zero_mul, zero_mul] at h
        norm_num at h
      have ha2 : L₂ ![1, 0, 0] = 0 := by
        by_contra hne
        set u := -(L₂ ![0, 0, 1]) / L₂ ![1, 0, 0]
        have h := hEval u 0 1
        rw [hLin L₂ u 0 1] at h
        have hzero : u * L₂ ![1, 0, 0] + 0 * L₂ ![0, 1, 0] + 1 * L₂ ![0, 0, 1] = 0 := by
          simp only [u]
          field_simp [hne]
          ring
        rw [hzero] at h
        norm_num at h
      have ha3 : L₃ ![1, 0, 0] = 0 := by
        by_contra hne
        set u := -(L₃ ![0, 0, 1]) / L₃ ![1, 0, 0]
        have h := hEval u 0 1
        rw [hLin L₃ u 0 1] at h
        have hzero : u * L₃ ![1, 0, 0] + 0 * L₃ ![0, 1, 0] + 1 * L₃ ![0, 0, 1] = 0 := by
          simp only [u]
          field_simp [hne]
          ring
        rw [hzero, mul_zero] at h
        norm_num at h
      have h10 := hEval 1 1 0
      have h00 := hEval 0 1 0
      rw [hLin L₁, hLin L₂, hLin L₃, ha1, ha2, ha3] at h10 h00
      simp only [mul_zero, zero_add, one_mul, add_zero, zero_mul, one_pow, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0)] at h10 h00
      have : (1 : ℂ) = 0 := h10.trans h00.symm
      exact one_ne_zero this
