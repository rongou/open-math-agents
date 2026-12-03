import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
-- Credit: @Oceanswave

/-!
Stereographic projection `u ↦ (u 0 / (1 - u 2), u 1 / (1 - u 2))` is injective on the punctured
unit sphere `{u | u 0² + u 1² + u 2² = 1 ∧ u 2 < 1}`. Choosing `t ∈ ℝ` outside the finite set of
bad slopes `-(x u - x v) / (y u - y v)` for `(u, v) ∈ U × U` separates all points of `U`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := by
  classical
  intro U hU
  let x : (Fin 3 → ℝ) → ℝ := fun u => u 0 / (1 - u 2)
  let y : (Fin 3 → ℝ) → ℝ := fun u => u 1 / (1 - u 2)
  have hstereo : ∀ u ∈ U, ∀ v ∈ U, x u = x v → y u = y v → u = v := by
    intro u hu v hv hxu hyu
    obtain ⟨hu_sq, hu_lt⟩ := hU u hu
    obtain ⟨hv_sq, hv_lt⟩ := hU v hv
    have hu1 : 1 - u 2 ≠ 0 := by linarith
    have hv1 : 1 - v 2 ≠ 0 := by linarith
    have hx : u 0 * (1 - v 2) = v 0 * (1 - u 2) := (div_eq_div_iff hu1 hv1).mp hxu
    have hy : u 1 * (1 - v 2) = v 1 * (1 - u 2) := (div_eq_div_iff hu1 hv1).mp hyu
    have hsq : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
      linear_combination (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * hx +
        (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * hy
    have h2 : 2 * (1 - u 2) * (1 - v 2) * (u 2 - v 2) = 0 := by
      linear_combination hsq - (1 - v 2) ^ 2 * hu_sq + (1 - u 2) ^ 2 * hv_sq
    have h2_ne : 2 * (1 - u 2) * (1 - v 2) ≠ 0 := by nlinarith
    have hu2 : u 2 = v 2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne)
    rw [hu2] at hx hy
    have hu0 : u 0 = v 0 := mul_right_cancel₀ hv1 hx
    have hu1' : u 1 = v 1 := mul_right_cancel₀ hv1 hy
    funext i
    fin_cases i
    · exact hu0
    · exact hu1'
    · exact hu2
  let B : Finset ℝ := (U ×ˢ U).image (fun p => -(x p.1 - x p.2) / (y p.1 - y p.2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset B
  refine ⟨t, fun u hu v hv heq => ?_⟩
  have heq' : x u + t * y u = x v + t * y v := by
    simpa only [x, y, add_div, mul_div_assoc] using heq
  by_cases hy : y u = y v
  · exact hstereo u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) (by rw [hy] at heq'; linarith) hy
  · have hy0 : y u - y v ≠ 0 := sub_ne_zero.mpr hy
    have ht_eq : t = -(x u - x v) / (y u - y v) := (eq_div_iff hy0).mpr (by linarith)
    exfalso
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩, rfl⟩
