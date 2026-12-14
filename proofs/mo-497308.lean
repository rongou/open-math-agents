import OMAStatements.S_mo_497308
import Mathlib
open OMA.S_mo_497308 Set MeasureTheory
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497308.main) := by
  intro h
  let U := Metric.ball (0 : Plane) 1
  have ho : IsOpen U := Metric.isOpen_ball
  have hc : IsConnected U := (convex_ball (0 : Plane) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  obtain ⟨F,hF,hbij,_,hpull⟩ := h U ho hc (fun _ => 1) (fun _ => 2) contDiffOn_const contDiffOn_const (by norm_num) ⟨fun _ => 0, Prod.fst, contDiffOn_const, contDiff_fst.contDiffOn, by
    intro z hz
    norm_num [fderiv_fst]⟩
  let f : Plane → Plane := fun z => F (1,z)
  have hf : ContDiffOn ℝ ∞ f U := by
    simpa [f, Function.comp_def] using
      hF.comp (contDiffOn_const.prodMk contDiffOn_id)
        (by intro x hx; exact ⟨by norm_num, hx⟩)
  have hb := (hbij 1 (by norm_num)).1
  have eq := lintegral_abs_det_fderiv_eq_addHaar_image volume ho.measurableSet (fun x hx => ((hf.differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hb.injOn
  have he : ∀ x ∈ U, ENNReal.ofReal |(fderiv ℝ f x).det| = 2 := by
    intro x hx
    norm_num [show (fderiv ℝ f x).det = 2 by simpa [f] using hpull x hx]
  rw [setLIntegral_congr_fun ho.measurableSet he, hb.image_eq] at eq
  simp only [lintegral_const, Measure.restrict_apply_univ] at eq
  have hpos : 0 < volume U := ho.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩
  have hfin : volume U ≠ ⊤ := (measure_ball_lt_top (μ := volume) (x := (0 : Plane)) (r := 1)).ne
  have hlt : (1 : ENNReal) * volume U < 2 * volume U :=
    ENNReal.mul_lt_mul_left hpos.ne' hfin (by norm_num)
  exact (ne_of_lt hlt) (by simpa using eq.symm)

