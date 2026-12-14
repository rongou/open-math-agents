import OMAReductions.R_mo_267347_R1

-- Step mo-267347.R1.H2: hypothesis H2 of reduction mo-267347.R1
-- Credit: @MatEE404
-- H2 := equators are null for the spherical area measure.
-- Proof: by Measure.toSphere_apply' the area is dim times the volume of the open cone over the
-- equator. That cone lies in the hyperplane orthogonal to y, a proper submodule, which is
-- Lebesgue-null (Measure.addHaar_submodule).

open OMA.S_mo_267347 (Space Sphere)
open Set MeasureTheory Metric
open scoped Pointwise

theorem OMA.solution : OMA.R_mo_267347_R1.H2 := by
  intro n y
  have hyn : ‖(y : Space n)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using y.property
  have hmeas : MeasurableSet {z : Sphere n | inner ℝ (z : Space n) (y : Space n) = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hnull : (volume : Measure (Space n))
      ((Submodule.span ℝ {(y : Space n)})ᗮ : Set (Space n)) = 0 := by
    apply Measure.addHaar_submodule
    intro htop
    have hy : (y : Space n) ∈ (Submodule.span ℝ {(y : Space n)})ᗮ := by
      rw [htop]; exact Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq,
      hyn] at hy
    norm_num at hy
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' {z : Sphere n | inner ℝ (z : Space n) (y : Space n) = 0})
      ⊆ ((Submodule.span ℝ {(y : Space n)})ᗮ : Set (Space n)) := by
    intro x hx
    obtain ⟨r, _, w, hw, rfl⟩ := Set.mem_smul.mp hx
    obtain ⟨z, hz, rfl⟩ := hw
    simp only [Set.mem_setOf_eq] at hz
    simp only [SetLike.mem_coe]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, real_inner_comm, hz,
      mul_zero]
  rw [measure_mono_null hsub hnull, mul_zero]
