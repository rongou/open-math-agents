import OMAReductions.R_mo_132610_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Step H1 of the reduction R1 of mo-132610: ultrafilter-limit (weak-star compactness) argument.
-/

theorem OMA.solution : OMA.R_mo_132610_R1.H1 := by
  intro E _ _ _ F _ _ i Q hi hQ hQi hε Y _ _ _ X T
  choose Tn hTn1 hTn2 using
    fun n : ℕ => hε (1 / ((n : ℝ) + 1)) (by positivity) Y X T
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hUle : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  have hbd : ∀ n : ℕ, ∀ y f, ‖i (Tn n y) f‖ ≤
      (1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖ * ‖f‖ := by
    intro n y f
    have h1 : ‖i (Tn n y) f‖ ≤ ‖i‖ * ‖Tn n y‖ * ‖f‖ := by
      calc ‖i (Tn n y) f‖ ≤ ‖i (Tn n y)‖ * ‖f‖ := (i (Tn n y)).le_opNorm f
        _ ≤ (‖i‖ * ‖Tn n y‖) * ‖f‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact i.le_opNorm _
    have h2 : ‖Tn n y‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖ :=
      le_trans ((Tn n).le_opNorm y)
        (mul_le_mul_of_nonneg_right (hTn2 n) (norm_nonneg _))
    have h3 : ‖i‖ * ‖Tn n y‖ ≤ 1 * ((1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖) :=
      mul_le_mul hi h2 (norm_nonneg _) zero_le_one
    calc ‖i (Tn n y) f‖ ≤ ‖i‖ * ‖Tn n y‖ * ‖f‖ := h1
      _ ≤ 1 * ((1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = (1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖ * ‖f‖ := by ring
  have hlim : ∀ (y : Y) (f : F), ∃ L : ℂ,
      Filter.Tendsto (fun n => i (Tn n y) f) (U : Filter ℕ) (nhds L) := by
    intro y f
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (2 * ‖T‖ * ‖y‖ * ‖f‖)).ultrafilter_le_nhds
      (U.map fun n => i (Tn n y) f) (by
        rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        refine Filter.Eventually.of_forall (fun n => ?_)
        show i (Tn n y) f ∈ Metric.closedBall (0 : ℂ) _
        rw [mem_closedBall_zero_iff]
        refine le_trans (hbd n y f) ?_
        have hn : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have : 0 ≤ ‖T‖ * ‖y‖ * ‖f‖ := by positivity
        nlinarith)
    exact ⟨L, hL⟩
  choose S0 hS0 using hlim
  have hnorm : ∀ y f, ‖S0 y f‖ ≤ ‖T‖ * ‖y‖ * ‖f‖ := by
    intro y f
    have h1 : Filter.Tendsto (fun n => ‖i (Tn n y) f‖) (U : Filter ℕ) (nhds ‖S0 y f‖) :=
      (hS0 y f).norm
    have h2 : Filter.Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * ‖T‖ * ‖y‖ * ‖f‖)
        (U : Filter ℕ) (nhds ((1 + 0) * ‖T‖ * ‖y‖ * ‖f‖)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul_const ‖T‖).mul_const ‖y‖).mul_const
        ‖f‖
      exact this.mono_left hUle
    have := le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall (fun n => hbd n y f))
    simpa using this
  have hadd : ∀ y z f, S0 (y + z) f = S0 y f + S0 z f := by
    intro y z f
    refine tendsto_nhds_unique (hS0 _ _) ?_
    simpa [map_add] using (hS0 y f).add (hS0 z f)
  have hsmul : ∀ (c : ℂ) y f, S0 (c • y) f = c * S0 y f := by
    intro c y f
    refine tendsto_nhds_unique (hS0 _ _) ?_
    simpa [map_smul] using (hS0 y f).const_mul c
  have hfadd : ∀ y f g, S0 y (f + g) = S0 y f + S0 y g := by
    intro y f g
    refine tendsto_nhds_unique (hS0 _ _) ?_
    simpa [map_add] using (hS0 y f).add (hS0 y g)
  have hfsmul : ∀ (c : ℂ) y f, S0 y (c • f) = c * S0 y f := by
    intro c y f
    refine tendsto_nhds_unique (hS0 _ _) ?_
    simpa [map_smul] using (hS0 y f).const_mul c
  let Sy : Y → StrongDual ℂ F := fun y =>
    LinearMap.mkContinuous
      ({ toFun := fun f => S0 y f
         map_add' := hfadd y
         map_smul' := fun c f => by simpa using hfsmul c y f } : F →ₗ[ℂ] ℂ)
      (‖T‖ * ‖y‖) (fun f => hnorm y f)
  have hSy : ∀ y f, Sy y f = S0 y f := fun y f => rfl
  let Sl : Y →ₗ[ℂ] StrongDual ℂ F :=
    { toFun := Sy
      map_add' := fun y z => by
        ext f
        simp only [hSy, hadd, ContinuousLinearMap.add_apply]
      map_smul' := fun c y => by
        ext f
        simp only [hSy, hsmul, ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let S : Y →L[ℂ] StrongDual ℂ F :=
    Sl.mkContinuous ‖T‖ (fun y =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => hnorm y f))
  have hS : ‖S‖ ≤ ‖T‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hSapp : ∀ y f, S y f = S0 y f := fun y f => rfl
  refine ⟨Q.comp S, ?_, ?_⟩
  · ext x
    have hx : S (x : Y) = i (T x) := by
      ext f
      rw [hSapp]
      refine tendsto_nhds_unique (hS0 _ _) ?_
      have : ∀ n, Tn n (x : Y) = T x := fun n => DFunLike.congr_fun (hTn1 n) x
      simp only [this]
      exact tendsto_const_nhds
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hx, hQi]
  · calc ‖Q.comp S‖ ≤ ‖Q‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖T‖ := mul_le_mul hQ hS (norm_nonneg S) zero_le_one
