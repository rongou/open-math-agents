import OMAStatements.S_mo_321017

open Set Filter Topology MeasureTheory Matrix
open scoped RealInnerProductSpace
open OMA.S_mo_321017 (Space SmoothNormal)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321017.main) := by
  intro claim
  let e : Space 1 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let ρ : Space 1 →L[ℝ] ℝ := innerSL ℝ e
  let D := ρ ⁻¹' Iio (0 : ℝ)
  have hnorm : ‖e‖ = 1 := by simp [e]
  have hρe : ρ e = 1 := by simp [ρ, hnorm]
  have hsurj : Function.Surjective ρ := fun t => ⟨t • e, by simp [hρe]⟩
  have hfrontier : frontier D = ρ ⁻¹' ({0} : Set ℝ) := by
    change frontier (ρ ⁻¹' Iio (0 : ℝ)) = _
    rw [← (ρ.isOpenMap hsurj).preimage_frontier_eq_frontier_preimage ρ.continuous,
      frontier_Iio]
  have hnormal : SmoothNormal D (fun _ => e) := by
    intro x hx
    rw [hfrontier] at hx
    refine ⟨hnorm, ρ, ρ.contDiff.contDiffAt, hx, Eventually.of_forall (fun _ => Iff.rfl),
      1, zero_lt_one, ?_⟩
    intro u
    rw [ρ.fderiv]
    simp [ρ, innerSL_apply_apply]
  have hzero : (0 : Space 1) ∈ frontier D := by
    rw [hfrontier]
    simp
  obtain ⟨φ, _, _, hboundary⟩ := claim 1 (by norm_num) D
    (isOpen_Iio.preimage ρ.continuous)
    ⟨-e, by change ρ (-e) < 0; simp [hρe]⟩
    ((convex_Iio (0 : ℝ)).linear_preimage ρ.toLinearMap)
    (fun _ => e) hnormal (fun _ => 0) contDiff_const.contDiffOn
    (by simp) (by simp) (by simp)
  have hload := hboundary 0 hzero
  have he : e = 0 := by
    ext i
    exact congrFun (by simpa only [adjugate_fin_one, transpose_one, one_mulVec] using hload) i
  simp [he] at hnorm
