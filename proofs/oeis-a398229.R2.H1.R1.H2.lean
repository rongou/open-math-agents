import OMAReductions.R_oeis_a398229_R2_H1_R1

-- Credit: @chaselario
open Polynomial

-- Given a short multiplier g for the new denominator, divide g*s by b.
-- Its quotient is a short multiplier for the old denominator, and the
-- resulting remainder is the negative of the one we need to bound.
theorem OMA.solution : OMA.R_oeis_a398229_R2_H1_R1.H2 := by
  intro s b h hb1
  obtain ⟨hs, hb, hbs, hcop, hbound⟩ := h
  have hmon : b.Monic := by
    have hf : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact hf b.leadingCoeff (leadingCoeff_ne_zero.mpr hb)
  refine ⟨s /ₘ b, s %ₘ b, ?_, ?_, hmon, ?_, natDegree_modByMonic_lt s hmon hb1, ?_, ?_⟩
  · rw [mul_comm, add_comm, modByMonic_add_div]
  · rw [natDegree_divByMonic _ hmon]
    omega
  · intro hz
    exact hb1 (hmon.eq_one_of_isUnit
      (hcop.symm.isUnit_of_dvd ((modByMonic_eq_zero_iff_dvd hmon).mp hz)))
  · rw [← modByMonic_add_div s b] at hcop
    exact hcop.of_add_mul_left_left.symm
  · intro g hg hgb
    let u := (g * s) /ₘ b
    have hu : u.natDegree = g.natDegree + s.natDegree - b.natDegree := by
      unfold u
      rw [natDegree_divByMonic _ hmon, natDegree_mul hg hs.ne_zero]
    have hn : u ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hu
      omega
    have hlow := hbound u hn (by omega)
    have hrem : (g * (s %ₘ b)) %ₘ b = (g * s) %ₘ b := by
      apply modByMonic_eq_of_dvd_sub hmon
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub s b) _
    have hswap : (u * b) %ₘ s = -((g * s) %ₘ b) := by
      have he : u * b = g * s - (g * s) %ₘ b := by
        rw [eq_sub_iff_add_eq, mul_comm, add_comm]
        exact modByMonic_add_div _ _
      rw [he, sub_modByMonic, mul_self_modByMonic hs, zero_sub,
        (modByMonic_eq_self_iff hs).mpr ((degree_modByMonic_lt _ hmon).trans (degree_lt_degree hbs))]
    rw [hswap, natDegree_neg] at hlow
    rw [hrem]
    omega
