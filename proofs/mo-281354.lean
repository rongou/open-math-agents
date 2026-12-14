import OMAStatements.S_mo_281354

open OMA.S_mo_281354
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  classical
  intro N hN x₀ ρ hρ f M hM hf K hK hc
  by_cases hn : K.Nonempty
  · obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hn
      (continuous_id.dist continuous_const : Continuous (fun x => dist x x₀)).continuousOn
    let d := ρ - dist p x₀
    have hd : 0 < d := sub_pos.mpr (hK hp)
    have hdist (x) (hx : x ∈ K) : dist x x₀ ≤ dist p x₀ := hm hx
    let E := EuclideanSpace ℝ (Fin N)
    let b (x : E) : ContDiffBump x := ⟨d / 4, d / 2, by linarith, by linarith⟩
    have hs : ContDiff ℝ (⊤ : ℕ∞) (b 0 : E → ℝ) := (b 0).contDiff
    have hl : Continuous (fun y : E => |laplacian (b 0) y|) := by
      apply Continuous.abs
      unfold laplacian
      apply continuous_finsetSum
      intro i hi
      have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : E =>
          fderiv ℝ (b 0 : E → ℝ) z (EuclideanSpace.single i 1)) :=
        (hs.fderiv_right (by simp)).clm_apply contDiff_const
      exact ((h₁.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (2 * ρ)).bddAbove_image hl.continuousOn
    refine ⟨M * B, ?_⟩
    intro x hx
    have hxb := hK hx
    have hsub : closedBall x (3 * d / 4) ⊆ ball x₀ ρ := by
      intro y hy
      have hy' := mem_closedBall.mp hy
      have ht := dist_triangle y x x₀
      have hx' := hdist x hx
      apply mem_ball.mpr
      dsimp [d] at hd hy' ⊢
      linarith
    have ht : tsupport (b x : E → ℝ) ⊆ ball x (3 * d / 4) := by
      rw [(b x).tsupport_eq]
      intro y hy
      have hy' := mem_closedBall.mp hy
      change dist y x ≤ d / 2 at hy'
      exact mem_ball.mpr (by linarith)
    have hb := hf x hxb (3 * d / 4) (d / 4) (by linarith) (by linarith)
      hsub (b x) (b x).contDiff (fun y => ⟨(b x).nonneg, (b x).le_one⟩) ht
      (fun y hy => (b x).one_of_mem_closedBall hy)
    have htrans : (b x : E → ℝ) = fun y => b 0 (y - x) := by
      funext y
      simp [ContDiffBump.apply, b]
    have hLap (y : E) : laplacian (b x) y = laplacian (b 0) (y - x) := by
      rw [htrans]
      unfold laplacian
      apply Finset.sum_congr rfl
      intro i hi
      let v := EuclideanSpace.single i (1 : ℝ)
      have he : (fun z : E => fderiv ℝ (fun w : E => b 0 (w - x)) z v) =
          (fun z : E => fderiv ℝ (b 0 : E → ℝ) (z - x) v) := by
        funext z
        exact congrArg (fun L : E →L[ℝ] ℝ => L v)
          (fderiv_comp_sub (f := (b 0 : E → ℝ)) (x := z) x)
      change fderiv ℝ (fun z : E => fderiv ℝ (fun w : E => b 0 (w - x)) z v) y v =
        fderiv ℝ (fun z : E => fderiv ℝ (b 0 : E → ℝ) z v) (y - x) v
      rw [he]
      exact congrArg (fun L : E →L[ℝ] ℝ => L v)
        (fderiv_comp_sub (f := fun z : E => fderiv ℝ (b 0 : E → ℝ) z v) (x := y) x)
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply csSup_le
    · exact ⟨_, x, hxb, rfl⟩
    · rintro v ⟨y, hy, rfl⟩
      change |laplacian (b x) y| ≤ B
      rw [hLap]
      apply hB
      refine ⟨y - x, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      have hyt := mem_ball.mp hy
      have hxt := mem_ball.mp hxb
      have htri := dist_triangle y x₀ x
      rw [dist_comm x₀ x] at htri
      linarith
  · exact ⟨0, fun x hx => (hn ⟨x, hx⟩).elim⟩
