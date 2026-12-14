import OMAStatements.S_mo_453999
import Mathlib

open OMA.S_mo_453999

private def d (x y : ℝ) : ℝ := 1 + (x^2 + y^2)
private theorem dn (x y : ℝ) : d x y ≠ 0 := by unfold d; positivity
private noncomputable def u (p : Plane) : ℝ := 2 / d p.1 p.2 - 1
private noncomputable def c (p : Plane) : ℝ := 8 / (d p.1 p.2)^2

private theorem dd (x y : ℝ) : HasDerivAt (fun t => d t y) (2*x) x := by
  unfold d
  simpa using (((hasDerivAt_id x).pow 2).add_const (y^2)).const_add 1

private theorem du (y : ℝ) : deriv (fun x => u (x,y)) = fun x => -4*x/(d x y)^2 := by
  funext x
  have h := (((hasDerivAt_const x (2:ℝ)).div (dd x y) (dn x y)).sub_const 1).deriv
  change deriv (fun t => 2 / d t y - 1) x = _
  convert h using 1
  · congr 1
  · ring

private theorem ddu (x y : ℝ) : deriv (deriv (fun t => u (t,y))) x =
    -4/(d x y)^2 + 16*x^2/(d x y)^3 := by
  rw [du]
  have h := ((((hasDerivAt_id x).const_mul (-4)).div ((dd x y).pow 2) (pow_ne_zero 2 (dn x y)))).deriv
  change deriv (fun t => -4 * id t / d t y ^ 2) x = _
  convert h using 1
  · congr 1
  · simp only [Pi.pow_apply, id_eq]; field_simp [dn]; ring

private theorem symmu (x y : ℝ) : u (x,y) = u (y,x) := by simp [u,d,add_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453999.main) := by
  intro h
  have hn (p : Plane) : 1 + (p.1^2 + p.2^2) ≠ 0 := dn _ _
  have hc : AnalyticOnNhd ℝ c Set.univ := by
    intro p hp
    have hx : AnalyticAt ℝ (fun z : Plane => z.1) p := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p
    have hy : AnalyticAt ℝ (fun z : Plane => z.2) p := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p
    unfold c d
    apply AnalyticAt.div analyticAt_const
    · exact (AnalyticAt.add analyticAt_const ((hx.pow 2).add (hy.pow 2))).pow 2
    · grind
  have hu : ContDiff ℝ 2 u := by unfold u d; fun_prop (disch := positivity)
  have hs : Solves c (fun _ => 0) u := by
    refine ⟨hu.continuous.continuousOn, hu.contDiffOn, ?_, ?_⟩
    · rintro ⟨x,y⟩ _
      unfold lap
      change deriv (deriv (fun t => u (t,y))) x + deriv (deriv (fun t => u (x,t))) y + _ = _
      rw [show (fun t => u (x,t)) = (fun t => u (t,x)) from funext (symmu x), ddu, ddu]
      simp only [u,c, d, add_comm (y^2) (x^2)]
      field_simp [hn (x,y), dn]; ring
    · rintro ⟨x,y⟩ hp
      change x^2+y^2 = 1 at hp
      norm_num [u,d,hp]
  have hz : Solves c (fun _ => 0) (fun _ => 0) := by
    refine ⟨continuousOn_const, contDiffOn_const, ?_, fun _ _ => rfl⟩
    intro p hp; simp [lap]
  have he := h c (by intro p; unfold c d; positivity) hc _ continuousOn_const _ _ hs hz
  have hf := he (show ((0,0) : Plane) ∈ disk by norm_num [disk])
  norm_num [u,d] at hf
