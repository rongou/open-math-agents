import OMAStatements.S_mo_482083
import Mathlib
open OMA.S_mo_482083
open Filter Topology
open scoped ContDiff
open MeasureTheory
noncomputable section
theorem OMA.solution : type_of% @OMA.S_mo_482083.main := by
  intro n hn R hR
  let q : ℝ → ℝ := fun t => R^2 - 4 + 3*t^2
  have qcd : ContDiff ℝ ∞ q := by dsimp [q]; fun_prop
  have qpos (t : ℝ) : 0 < q t := by dsimp [q]; nlinarith [sq_nonneg t]
  let b : ℝ → ℝ := fun t => Real.sqrt (q t)
  have bs : ContDiff ℝ ∞ b := qcd.sqrt (fun t => (qpos t).ne')
  have dbs : ContDiff ℝ ∞ (deriv b) := by
    have btop : ContDiff ℝ (∞ + 1) b := by simpa using bs
    simpa using btop.deriv'
  let g : ℝ → ℝ := fun t => Real.sqrt ((deriv b t)^2 + 1)
  have gpos (t : ℝ) : 0 < (deriv b t)^2 + 1 := by positivity
  have gs : ContDiff ℝ ∞ g := ((dbs.pow 2).add contDiff_const).sqrt (fun t => (gpos t).ne')
  let h : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, g u
  have hd (t : ℝ) : HasDerivAt h (g t) t := by
    apply intervalIntegral.integral_hasDerivAt_right (gs.continuous.intervalIntegrable 0 t)
    · exact gs.continuous.stronglyMeasurableAtFilter volume (𝓝 t)
    · exact gs.continuous.continuousAt
  have hs : ContDiff ℝ ∞ h := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [show deriv h = g from funext fun t => (hd t).deriv]
    exact gs
  have hp (t : ℝ) : 0 < deriv h t := by
    rw [(hd t).deriv]; exact Real.sqrt_pos.2 (gpos t)
  refine ⟨h,b,hs,bs,strictMono_of_deriv_pos hp,hp,?_,?_,?_⟩
  · intro p H
    simp only [sMap, norm_smul, b, Real.sq_sqrt (qpos p.2).le]
    norm_num [q, Real.norm_eq_abs]
    unfold Surface at H
    nlinarith
  · intro p v
    have A := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (2 : ℝ)
    have B := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
    have D := (hd p.2).hasFDerivAt.comp p B
    have Db := (bs.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p B
    rw [show fderiv ℝ (eMap h) p = _ from (A.prodMk D).fderiv, show fderiv ℝ (sMap b) p = _ from ((A.prodMk B).prodMk Db).fderiv]
    simp [ContinuousLinearMap.comp_apply, g, mul_pow, Real.sq_sqrt (gpos p.2).le] <;> ring
  · have hq : HasDerivAt q 0 0 := by
      have H := (hasDerivAt_const (x := (0 : ℝ)) (c := R^2 - 4)).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3:ℝ))
      change HasDerivAt q _ 0 at H
      norm_num at H
      exact H
    have hb0 : HasDerivAt b 0 0 := by
      simpa [b] using hq.sqrt (qpos 0).ne'
    rw [(hd 0).deriv]
    norm_num [g, hb0.deriv]
