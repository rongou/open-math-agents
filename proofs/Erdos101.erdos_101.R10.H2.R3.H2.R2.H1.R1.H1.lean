import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1.H1 := by
  intro U hU
  let A : (Fin 3 → ℝ) → ℝ := fun u => u 0 / (1 - u 2)
  let B : (Fin 3 → ℝ) → ℝ := fun u => u 1 / (1 - u 2)
  let g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun p => (A p.2 - A p.1) / (B p.1 - B p.2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((U ×ˢ U).image g)
  refine ⟨t, ?_⟩
  intro u hu v hv huv
  have hu' := hU u hu
  have hv' := hU v hv
  have hs : (0:ℝ) < 1 - u 2 := by linarith [hu'.2]
  have hr : (0:ℝ) < 1 - v 2 := by linarith [hv'.2]
  have key : ∀ w : Fin 3 → ℝ, (w 0 + t * w 1) / (1 - w 2) = A w + t * B w := by
    intro w
    simp only [A, B]
    ring
  simp only at huv
  rw [key u, key v] at huv
  by_cases hb : B u = B v
  · have ha : A u = A v := by rw [hb] at huv; linarith
    simp only [A, B] at ha hb
    rw [div_eq_div_iff hs.ne' hr.ne'] at ha hb
    -- ha : u0 * r = v0 * s, hb : u1 * r = v1 * s
    have e1 : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (2 - (1 - u 2)) := by nlinarith [hu'.1]
    have e2 : v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (2 - (1 - v 2)) := by nlinarith [hv'.1]
    have e3 : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
      have : (u 0 * (1 - v 2)) ^ 2 + (u 1 * (1 - v 2)) ^ 2
          = (v 0 * (1 - u 2)) ^ 2 + (v 1 * (1 - u 2)) ^ 2 := by rw [ha, hb]
      nlinarith [this]
    rw [e1, e2] at e3
    have e4 : (1 - u 2) * (1 - v 2) * ((2 - (1 - u 2)) * (1 - v 2) - (2 - (1 - v 2)) * (1 - u 2)) = 0 := by
      nlinarith [e3]
    have hpos : (1 - u 2) * (1 - v 2) ≠ 0 := (mul_pos hs hr).ne'
    have e5 := (mul_eq_zero.mp e4).resolve_left hpos
    have h2 : u 2 = v 2 := by linarith
    have hsr : 1 - v 2 = 1 - u 2 := by rw [h2]
    rw [hsr] at ha hb
    have h0 : u 0 = v 0 := mul_right_cancel₀ hs.ne' ha
    have h1 : u 1 = v 1 := mul_right_cancel₀ hs.ne' hb
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    have hb' : B u - B v ≠ 0 := sub_ne_zero.mpr hb
    show (A v - A u) / (B u - B v) = t
    rw [div_eq_iff hb']
    linarith
