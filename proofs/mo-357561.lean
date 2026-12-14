import OMAStatements.S_mo_357561

open OMA.S_mo_357561

private lemma continuous_iteratedIntegral {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (ω : ℝ → A) (hω : Continuous ω) (a : ℝ) :
    ∀ m : ℕ, Continuous (iteratedIntegral ω a m)
  | 0 => continuous_const
  | m + 1 => by
    have hcont : Continuous (fun t => iteratedIntegral ω a m t * ω t) :=
      (continuous_iteratedIntegral ω hω a m).mul hω
    exact intervalIntegral.continuous_primitive (fun x y => hcont.intervalIntegrable x y) a

theorem OMA.solution : type_of% @OMA.S_mo_357561.main := by
  intro A _ _ _ ω hω a b c m
  induction m generalizing c with
  | zero =>
    simp [iteratedIntegral]
  | succ m ih =>
    have hcont : Continuous (fun t => iteratedIntegral ω a m t * ω t) :=
      (continuous_iteratedIntegral ω hω a m).mul hω
    have hsplit :
        iteratedIntegral ω a (m + 1) c =
          iteratedIntegral ω a (m + 1) b + ∫ t in b..c, iteratedIntegral ω a m t * ω t := by
      simp only [iteratedIntegral]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b c)).symm
    rw [hsplit]
    have hsum :
        (∫ t in b..c, iteratedIntegral ω a m t * ω t) =
          ∑ k ∈ Finset.range (m + 1),
            iteratedIntegral ω a k b * iteratedIntegral ω b (m + 1 - k) c := by
      have hfun : (fun t => iteratedIntegral ω a m t * ω t) =
          fun t => ∑ k ∈ Finset.range (m + 1),
            iteratedIntegral ω a k b * (iteratedIntegral ω b (m - k) t * ω t) := by
        ext t
        rw [ih t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc]
      rw [hfun]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub]
        simp only [iteratedIntegral]
        exact (ContinuousLinearMap.mul ℝ A (iteratedIntegral ω a k b)).intervalIntegral_comp_comm
          (((continuous_iteratedIntegral ω hω b (m - k)).mul hω).intervalIntegrable b c)
      · intro k _
        exact (continuous_const.mul ((continuous_iteratedIntegral ω hω b (m - k)).mul hω)).intervalIntegrable b c
    rw [hsum, add_comm]
    rw [Finset.sum_range_succ (n := m + 1)]
    simp [iteratedIntegral]
