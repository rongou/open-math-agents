import OMAStatements.S_mo_327888

open OMA.S_mo_327888

private lemma continuous_eval_pc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) :
    @Continuous (X →L[ℂ] X) X (pcTopology X) inferInstance (fun A => A x) := by
  letI : TopologicalSpace (X →L[ℂ] X) := pcTopology X
  exact (continuous_apply x).comp continuous_induced_dom

private lemma continuous_term_pc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) (x : X) (f : X →L[ℂ] ℂ) :
    @Continuous (X →L[ℂ] X) ℂ (pcTopology X) inferInstance (fun A => c * f (A x)) := by
  letI : TopologicalSpace (X →L[ℂ] X) := pcTopology X
  exact continuous_const.mul (f.continuous.comp (continuous_eval_pc x))

theorem OMA.solution : type_of% @OMA.S_mo_327888.main := by
  intro X _ _ _ u T hu hT
  rcases hu with ⟨lam, x, f, hlam, hx, hf, hu_eq⟩
  -- Each orbit `{A x | A ∈ T}` is totally bounded, hence bounded, so by Banach-Steinhaus
  -- `T` is uniformly norm-bounded.
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ A ∈ T, ‖A‖ ≤ M := by
    have hpt : ∀ v : X, ∃ C : ℝ, ∀ A : T, ‖(A : X →L[ℂ] X) v‖ ≤ C := by
      intro v
      have hb : Bornology.IsBounded ((fun A : X →L[ℂ] X => A v) '' T) := (hT v).isBounded
      rcases hb.subset_closedBall 0 with ⟨C, hC⟩
      refine ⟨C, fun A => ?_⟩
      have hmem : (A : X →L[ℂ] X) v ∈ Metric.closedBall (0 : X) C :=
        hC ⟨A.1, A.2, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    rcases banach_steinhaus (g := fun A : T => (A : X →L[ℂ] X)) hpt with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun A hA => (hM ⟨A, hA⟩).trans (le_max_left _ _)⟩
  rcases hbound with ⟨M, hM0, hM⟩
  letI : TopologicalSpace (X →L[ℂ] X) := pcTopology X
  have hfun : u = fun A => ∑' n, lam n * f n (A (x n)) := funext hu_eq
  rw [hfun]
  -- Apply `continuousOn_tsum` with summable bound `fun n => ‖lam n‖ * M`.
  refine continuousOn_tsum (u := fun n => ‖lam n‖ * M) ?_ (hlam.mul_right M) ?_
  · intro n
    exact (continuous_term_pc (lam n) (x n) (f n)).continuousOn
  · intro n A hA
    calc ‖lam n * f n (A (x n))‖
        = ‖lam n‖ * ‖f n (A (x n))‖ := norm_mul _ _
      _ ≤ ‖lam n‖ * (‖f n‖ * ‖A (x n)‖) := by
          gcongr
          exact (f n).le_opNorm _
      _ ≤ ‖lam n‖ * (1 * (‖A‖ * ‖x n‖)) := by
          gcongr
          · exact hf n
          · exact A.le_opNorm _
      _ ≤ ‖lam n‖ * (1 * (M * 1)) := by
          gcongr
          · exact hM A hA
          · exact hx n
      _ = ‖lam n‖ * M := by ring
