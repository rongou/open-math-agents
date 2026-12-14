import OMAStatements.S_mo_414824

open OMA.S_mo_414824
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  classical
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf ha hsep
  let u : X → (Fin k → ℝ) := fun x i => dist (f x) (a i)
  have hcoord (i : Fin k) : Measurable (fun x => u x i) :=
    (continuous_id.dist continuous_const :
      Continuous (fun y : Y => dist y (a i))).measurable.comp hf
  have hu : Measurable u := measurable_pi_lambda _ hcoord
  have hd : ∀ x y, dist (u x) (u y) = dist (f x) (f y) := by
    intro x y
    apply le_antisymm
    · apply (dist_pi_le_iff dist_nonneg).2
      intro i
      change dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ dist (f x) (f y)
      rw [Real.dist_eq]
      apply abs_le.mpr
      constructor
      · have h := dist_triangle (f y) (f x) (a i)
        rw [dist_comm (f y) (f x)] at h
        linarith
      · have h := dist_triangle (f x) (f y) (a i)
        linarith
    · obtain ⟨i, hi⟩ := ha y
      have h := dist_le_pi_dist (u x) (u y) i
      change dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ _ at h
      rw [← hi, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact h
  let v : Set.range u → Y := fun z => f (Classical.choose z.property)
  have hv : ∀ z : Set.range u, u (Classical.choose z.property) = z.val :=
    fun z => Classical.choose_spec z.property
  refine ⟨u, v, hu, ?_, hd, ?_, ?_⟩
  · intro i
    let M : ℝ := ∑ j : Fin k, dist (a j) (a i)
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
    have hbound : ∀ x, ‖u x i‖ ≤ M := by
      intro x
      obtain ⟨j, hj⟩ := ha x
      change ‖dist (f x) (a i)‖ ≤ M
      rw [hj, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact Finset.single_le_sum (fun j _ => dist_nonneg (x := a j) (y := a i))
        (Finset.mem_univ j)
    have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ _
    let C : ℝ := M / δ ^ s
    have hC : 0 ≤ C := div_nonneg hM hδs.le
    refine ⟨(integrable_const M).mono' (hcoord i).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound), fun _ => C, integrable_const C,
      fun _ => hC, ∅, measure_empty, ?_⟩
    intro x _ y _
    change dist (u x i) (u y i) ≤ (C + C) * dist x y ^ s
    by_cases hxy : f x = f y
    · have hux : u x i = u y i := by
        change dist (f x) (a i) = dist (f y) (a i)
        rw [hxy]
      rw [hux, dist_self]
      exact mul_nonneg (add_nonneg hC hC) (Real.rpow_nonneg dist_nonneg _)
    · calc
        dist (u x i) (u y i) ≤ ‖u x i‖ + ‖u y i‖ := dist_le_norm_add_norm _ _
        _ ≤ M + M := add_le_add (hbound x) (hbound y)
        _ = (C + C) * δ ^ s := by
          dsimp [C]
          rw [add_mul, div_mul_cancel₀ _ hδs.ne']
        _ ≤ (C + C) * dist x y ^ s :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hδ.le (hsep x y hxy) hs.le) (add_nonneg hC hC)
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (f (Classical.choose z.property)) (f (Classical.choose w.property)) ≤
      (1 : ℝ) * dist z.val w.val
    rw [← hd, hv, hv, one_mul]
  · intro x
    apply dist_eq_zero.mp
    change dist (f (Classical.choose (Set.rangeFactorization u x).property)) (f x) = 0
    rw [← hd, hv]
    exact dist_self _
