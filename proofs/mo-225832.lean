import OMAStatements.S_mo_225832

open Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225832.main) := by
  intro hmain
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {e1, -e1}
  let g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e1
  let M := fun y : EuclideanSpace ℝ (Fin 1) => sInf {t : ℝ | 0 ≤ t ∧ y ∈ t • convexHull ℝ A}
  have hdiff : DifferentiableAt ℝ M (g 0) := by
    rw [map_zero]
    exact hmain 1 le_rfl A 0
  have hcomp : DifferentiableAt ℝ (M ∘ g) 0 :=
    hdiff.comp (0 : ℝ) g.differentiableAt
  have heq : M ∘ g = (abs : ℝ → ℝ) := by
    funext r
    change sInf {t : ℝ | 0 ≤ t ∧ r • e1 ∈ t • convexHull ℝ A} = |r|
    have hmem : |r| ∈ {t : ℝ | 0 ≤ t ∧ r • e1 ∈ t • convexHull ℝ A} := by
      refine ⟨abs_nonneg r, ?_⟩
      rcases le_total 0 r with hr | hr
      · refine ⟨e1, subset_convexHull ℝ A (by simp [A]), ?_⟩
        rw [abs_of_nonneg hr]
      · refine ⟨-e1, subset_convexHull ℝ A (by simp [A]), ?_⟩
        simp [abs_of_nonpos hr]
    refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ hmem) (le_csInf ⟨|r|, hmem⟩ ?_)
    intro t ⟨ht0, ht⟩
    dsimp only [A] at ht
    rw [convexHull_pair e1 (-e1)] at ht
    rcases ht with ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, htz⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) htz
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      e1, PiLp.single_eq_same] at h0
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp
