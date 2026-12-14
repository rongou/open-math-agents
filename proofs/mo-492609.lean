import OMAStatements.S_mo_492609
import Mathlib.Tactic.LinearCombination

-- Problem: mo-492609, the finite sweep for labeled series-reduced mobiles (A032188).
-- Upstream: formal-conjectures statements/mo-492609.lean:0 (declaration OMA.S_mo_492609.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `S_i = X * Sum_k row i k X^k`. The recursions for `carry` and `row` say
`(1 - 2X) * carry_i = S_i'` and `S_{i+1} = S_i' - row i 0 + X * carry_i`, hence
`(1 - 2X) (S_{i+1} + row i 0) = (1 - X) S_i'`. Substitute `A` (constant term 0) and put
`T_i = S_i(A)`: by the chain rule `T_i' = S_i'(A) A'`, and `(1 - 2A) A' = 1 - A` gives
`(1 - 2A) T_i' = (1 - 2A) (T_{i+1} + row i 0)`, so `T_i' = T_{i+1} + row i 0`. Hence
`T_{i+1}' = T_i''`, and since `T_0 = A`, `T_i' = A^{(i+1)}`. Taking constant terms
(`T_{i+1}(0) = 0`) gives `row i 0 = A^{(i+1)}(0) = (i+1)! [x^{i+1}] A`. -/


open PowerSeries OMA.S_mo_492609

noncomputable def s (i : ℕ) : ℚ⟦X⟧ := mk fun k => (row i k : ℚ)

noncomputable def cr (i : ℕ) : ℚ⟦X⟧ := mk fun k => (carry (row i) k : ℚ)

theorem s_zero : s 0 = 1 := by
  ext k
  simp [s, row, coeff_one]

theorem factA (i : ℕ) : cr i = derivative ℚ (X * s i) + X * cr i + X * cr i := by
  ext n
  rcases n with _ | m
  · rw [map_add, map_add, coeff_derivative, coeff_succ_X_mul, coeff_zero_X_mul]
    simp [cr, s, carry]
  · rw [map_add, map_add, coeff_derivative]
    simp only [coeff_succ_X_mul]
    simp only [cr, s, coeff_mk, carry]
    push_cast
    ring

theorem factB (i : ℕ) :
    X * s (i + 1) = derivative ℚ (X * s i) - C (row i 0 : ℚ) + X * cr i := by
  ext n
  rcases n with _ | m
  · rw [map_add, map_sub, coeff_derivative, coeff_succ_X_mul, coeff_zero_X_mul, coeff_zero_X_mul,
      coeff_C]
    simp [s]
  · rw [map_add, map_sub, coeff_derivative, coeff_C, if_neg (by omega)]
    simp only [coeff_succ_X_mul]
    simp only [s, cr, coeff_mk, row]
    push_cast
    ring

theorem factP (i : ℕ) :
    (1 - 2 * X) * (X * s (i + 1) + (row i 0 : ℚ⟦X⟧)) = (1 - X) * derivative ℚ (X * s i) := by
  have hA := factA i
  have hB := factB i
  rw [map_natCast] at hB
  linear_combination (1 - 2 * X) * hB + X * hA

theorem OMA.solution : type_of% @OMA.S_mo_492609.main := by
  intro A hA0 hode
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hne : (1 - 2 * A : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hA0] at this
  have key : ∀ i, derivative ℚ ((X * s i).subst A : ℚ⟦X⟧) =
      ((X * s (i + 1)).subst A : ℚ⟦X⟧) + (row i 0 : ℚ⟦X⟧) := by
    intro i
    have hP := factP i
    generalize hg : X * s (i + 1) = g at hP
    generalize hh : derivative ℚ (X * s i) = h at hP
    have hP2 := congrArg (substAlgHom (R := ℚ) hA) hP
    simp only [map_mul, map_sub, map_add, map_one, map_natCast, map_ofNat, substAlgHom_X,
      coe_substAlgHom] at hP2
    have hc : derivative ℚ ((X * s i).subst A : ℚ⟦X⟧) = (h.subst A : ℚ⟦X⟧) * derivative ℚ A := by
      rw [derivative_subst hA, hh]
    apply mul_left_cancel₀ hne
    rw [hc]
    linear_combination (h.subst A : ℚ⟦X⟧) * hode - hP2
  have hD : ∀ i, derivative ℚ ((X * s i).subst A : ℚ⟦X⟧) = (derivative ℚ)^[i + 1] A := by
    intro i
    induction i with
    | zero =>
      rw [s_zero, mul_one, subst_X hA]
      rfl
    | succ k ih =>
      have e : ((X * s (k + 1)).subst A : ℚ⟦X⟧) =
          derivative ℚ ((X * s k).subst A : ℚ⟦X⟧) - (row k 0 : ℚ⟦X⟧) := by
        rw [key k]; ring
      rw [e, map_sub, Derivation.map_natCast, sub_zero, ih, ← Function.iterate_succ_apply' (derivative ℚ)]
  intro i
  have h0 : constantCoeff ((X * s (i + 1)).subst A : ℚ⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero hA0 _ (by simp)
  have h1 := congrArg constantCoeff (key i)
  rw [map_add, h0, map_natCast, zero_add, hD i, constantCoeff_iterate_derivative] at h1
  rw [← h1]

