import OMAStatements.S_mo_362060

-- Problem: mo-362060 (statement written in this run, statements/mo-362060.lean)
-- Credit: @julianibarz

open Polynomial OMA.S_mo_362060

lemma mo362060_derivative_factor (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n) :
    (basePoly n m v).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  have hpow : (X : ℂ[X]) ^ (n - m) = X ^ (n - m - 1) * X := by
    rw [← pow_succ, show n - m - 1 + 1 = n - m by omega]
  rw [basePoly, derivative_mul, derivative_X_pow, criticalPart, hpow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hf : (factors m v).natDegree = m := by simp [factors]
  have hb : (basePoly n m v).natDegree = n := by
    have hmonic : (factors m v).Monic := monic_prod_X_sub_C v Finset.univ
    rw [basePoly, natDegree_X_pow_mul _ hmonic.ne_zero, hf]
    omega
  have hd := mo362060_derivative_factor n m v hmn
  have hc : criticalPart n m v ≠ 0 := by
    intro he
    have hz : (basePoly n m v).derivative = 0 := by simp only [hd, he, mul_zero]
    rw [derivative_eq_zero, hb] at hz
    omega
  have hcd : (criticalPart n m v).natDegree = m := by
    have hdeg := congrArg natDegree hd
    rw [natDegree_derivative, hb, natDegree_X_pow_mul _ hc] at hdeg
    omega
  have hcard : (criticalPart n m v).roots.card = m :=
    (IsAlgClosed.card_roots_eq_natDegree).trans hcd
  let values := (criticalPart n m v).roots.map (basePoly n m v).eval
  have hvalues : criticalValues n m v = (values.map fun a => X - C a).prod := by
    simp only [criticalValues, values, Multiset.map_map, Function.comp_def]
  refine ⟨hvalues ▸ monic_multisetProd_X_sub_C values, ?_, ?_⟩
  · rw [hvalues, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hcard]
  intro z hz
  have hshift (w : ℂ) : (shiftedPoly n m v z).IsRoot w ↔
      (basePoly n m v).eval w = z ^ n := by
    simp [IsRoot, shiftedPoly, sub_eq_zero]
  have hcrit (w : ℂ) (hw : (shiftedPoly n m v z).IsRoot w) :
      (shiftedPoly n m v z).derivative.IsRoot w ↔ w ∈ (criticalPart n m v).roots := by
    have hw0 : w ≠ 0 := by
      rintro rfl
      have he := (hshift 0).mp hw
      have hk : n - m ≠ 0 := by omega
      simp [basePoly, zero_pow hk] at he
      exact pow_ne_zero n hz he.symm
    have hder : (shiftedPoly n m v z).derivative = (basePoly n m v).derivative := by
      simp only [shiftedPoly, map_sub, derivative_C, sub_zero]
    rw [hder, hd, mem_roots hc]
    simp [IsRoot, pow_ne_zero _ hw0]
  have hvalue : (criticalValues n m v).eval (z ^ n) = 0 ↔
      ∃ w ∈ (criticalPart n m v).roots, (basePoly n m v).eval w = z ^ n := by
    simp only [criticalValues, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_X, eval_C, Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  constructor
  · intro h he
    obtain ⟨w, hw, hv⟩ := hvalue.mp he
    have hroot := (hshift w).mpr hv
    exact h w hroot ((hcrit w hroot).mpr hw)
  · intro h w hw hl
    exact h (hvalue.mpr ⟨w, (hcrit w hw).mp hl, (hshift w).mp hw⟩)
