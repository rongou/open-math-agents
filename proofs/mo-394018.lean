import OMAStatements.S_mo_394018

open OMA.S_mo_394018

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_394018.main := by
  intro J y k x₀ hk hJ ε hε
  obtain ⟨δ₁, hδ₁, H⟩ := hJ (ε/2) (by linarith)
  obtain ⟨δ₂, hδ₂, Hk⟩ := Metric.continuousAt_iff.mp hk (ε/2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro h hh hkh hpos hsupp hI hIδ
  have habs : (∫ x, |h x|) = ∫ x, h x := by
    congr 1; funext x; exact abs_of_nonneg (hpos x)
  have h1 := H h hh (by rw [habs]; exact lt_of_lt_of_le hIδ (min_le_left _ _))
  rw [habs] at h1
  have hpt : ∀ x, |k x * h x - k x₀ * h x| ≤ ε/2 * h x := by
    intro x
    by_cases hx : min δ₁ δ₂ ≤ |x - x₀|
    · rw [hsupp x hx]; simp
    · push_neg at hx
      have hd : dist x x₀ < δ₂ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_right _ _)
      have hk' := Hk hd
      rw [Real.dist_eq] at hk'
      rw [← sub_mul, abs_mul, abs_of_nonneg (hpos x)]
      exact mul_le_mul_of_nonneg_right hk'.le (hpos x)
  have h2 : |(∫ x, k x * h x) - k x₀ * ∫ x, h x| ≤ ε/2 * ∫ x, h x := by
    rw [← integral_const_mul, ← integral_sub hkh (hh.const_mul _), ← integral_const_mul]
    calc |∫ x, (k x * h x - k x₀ * h x)| ≤ ∫ x, |k x * h x - k x₀ * h x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, ε/2 * h x := integral_mono (hkh.sub (hh.const_mul _)).abs (hh.const_mul _) hpt
  have key : (J (y + h) - J y) / (∫ x, h x) - k x₀
      = ((J (y + h) - J y) - k x₀ * ∫ x, h x) / (∫ x, h x) := by
    field_simp
  rw [key, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  calc |(J (y + h) - J y) - k x₀ * ∫ x, h x|
      = |(J (y + h) - J y - ∫ x, k x * h x) + ((∫ x, k x * h x) - k x₀ * ∫ x, h x)| := by
        ring_nf
    _ ≤ |J (y + h) - J y - ∫ x, k x * h x| + |(∫ x, k x * h x) - k x₀ * ∫ x, h x| :=
        abs_add_le _ _
    _ ≤ ε/2 * (∫ x, h x) + ε/2 * ∫ x, h x := add_le_add h1 h2
    _ = ε * ∫ x, h x := by ring
