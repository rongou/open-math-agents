import OMAStatements.S_mo_292970

open OMA.S_mo_292970

theorem OMA.solution : type_of% @OMA.S_mo_292970.main := by
  intro r hr
  constructor
  · intro u v huv
    have hs_pos : 0 < r - (u ^ 2 + v ^ 2) / 4 := by linarith
    have hs_ne : Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.mpr hs_pos)
    have hsq : Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) ^ 2 = r - (u ^ 2 + v ^ 2) / 4 :=
      Real.sq_sqrt (le_of_lt hs_pos)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- On the orbit O_r
      simp only [dot3, normalFormMap]
      have : u * Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) *
          (u * Real.sqrt (r - (u ^ 2 + v ^ 2) / 4)) +
          v * Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) *
          (v * Real.sqrt (r - (u ^ 2 + v ^ 2) / 4)) +
          (r - (u ^ 2 + v ^ 2) / 2) * (r - (u ^ 2 + v ^ 2) / 2)
        = (u ^ 2 + v ^ 2) * Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) ^ 2 +
          (r - (u ^ 2 + v ^ 2) / 2) ^ 2 := by ring
      rw [this, hsq]
      ring
    · -- Moment map intertwiner
      rfl
    · -- Symplectomorphism: pullback of KKS form equals 1
      simp only [kksForm, dot3, cross3, normalFormMap, normalFormDu, normalFormDv]
      have hr_ne : r ≠ 0 := ne_of_gt hr
      set s := Real.sqrt (r - (u ^ 2 + v ^ 2) / 4) with hs_def
      have hsq' : s ^ 2 = r - (u ^ 2 + v ^ 2) / 4 := hsq
      have hcross1 : -(u * v) / (4 * s) * -v - -u * (s - v ^ 2 / (4 * s)) = u * s := by
        field_simp [hs_ne]
        ring
      have hcross2 : -u * (-(u * v) / (4 * s)) - (s - u ^ 2 / (4 * s)) * -v = v * s := by
        field_simp [hs_ne]
        ring
      have hcross3 :
          (s - u ^ 2 / (4 * s)) * (s - v ^ 2 / (4 * s)) -
          -(u * v) / (4 * s) * (-(u * v) / (4 * s)) = r - (u ^ 2 + v ^ 2) / 2 := by
        have h1 : (s - u ^ 2 / (4 * s)) * (s - v ^ 2 / (4 * s)) -
            -(u * v) / (4 * s) * (-(u * v) / (4 * s)) =
            s ^ 2 - (u ^ 2 + v ^ 2) / 4 := by
          field_simp [hs_ne]
          ring
        rw [h1, hsq']
        ring
      rw [hcross1, hcross2, hcross3]
      have hnorm :
          u * s * (u * s) + v * s * (v * s) +
          (r - (u ^ 2 + v ^ 2) / 2) * (r - (u ^ 2 + v ^ 2) / 2) = r ^ 2 := by
        have : u * s * (u * s) + v * s * (v * s) +
            (r - (u ^ 2 + v ^ 2) / 2) * (r - (u ^ 2 + v ^ 2) / 2) =
            (u ^ 2 + v ^ 2) * s ^ 2 + (r - (u ^ 2 + v ^ 2) / 2) ^ 2 := by ring
        rw [this, hsq']
        ring
      rw [hnorm]
      field_simp [hr_ne]
    · -- T-equivariance
      intro θ
      simp only [normalFormMap, torusAction2, torusAction3]
      have hrot :
          (u * Real.cos θ - v * Real.sin θ) ^ 2 + (u * Real.sin θ + v * Real.cos θ) ^ 2 =
          u ^ 2 + v ^ 2 := by
        have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg u, sq_nonneg v]
      rw [hrot]
      ext <;> ring
  · -- Surjectivity onto O_r \ {(0, 0, -r)}
    rintro ⟨x, y, z⟩ hp hz
    simp only [dot3] at hp
    have hrz_pos : 0 < (r + z) / 2 := by linarith
    set s := Real.sqrt ((r + z) / 2) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrz_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hsq : s ^ 2 = (r + z) / 2 := Real.sq_sqrt (le_of_lt hrz_pos)
    refine ⟨x / s, y / s, ?_, ?_⟩
    · have huv : (x / s) ^ 2 + (y / s) ^ 2 = 2 * (r - z) := by
        have hxy : x ^ 2 + y ^ 2 = (r - z) * (r + z) := by linarith
        field_simp [hs_ne]
        rw [hsq]
        linarith
      rw [huv]
      linarith
    · have huv : (x / s) ^ 2 + (y / s) ^ 2 = 2 * (r - z) := by
        have hxy : x ^ 2 + y ^ 2 = (r - z) * (r + z) := by linarith
        field_simp [hs_ne]
        rw [hsq]
        linarith
      simp only [normalFormMap]
      rw [huv]
      have harg : r - 2 * (r - z) / 4 = (r + z) / 2 := by ring
      rw [harg]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x / s * s = x
        field_simp [hs_ne]
      · change y / s * s = y
        field_simp [hs_ne]
      · ring
