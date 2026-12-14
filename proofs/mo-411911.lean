import OMAStatements.S_mo_411911
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_411911

namespace OMA.P_mo_411911

open Real

lemma d2cos (x : ℝ) : iteratedDeriv 2 Real.cos x = -Real.cos x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_cos']
  have h : HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg
  rw [h.deriv]

lemma dhalf : deriv (fun x : ℝ => Real.cos (x / 2)) = fun x => -(Real.sin (x / 2) / 2) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id x).div_const 2).cos
  rw [h.deriv]
  simp
  ring

lemma d2half (x : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => Real.cos (x / 2)) x = -(Real.cos (x / 2) / 4) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, dhalf]
  have h : HasDerivAt (fun x : ℝ => -(Real.sin (x / 2) / 2))
      (-(Real.cos (x / 2) * (1 / 2) / 2)) x :=
    (((hasDerivAt_id x).div_const 2).sin.div_const 2).neg
  rw [h.deriv]
  simp
  ring

end OMA.P_mo_411911

open OMA.P_mo_411911 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411911.main) := by
  intro h
  have hab : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have key := h ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun _ => 1 / 4) Real.cos
    (fun x => Real.cos (x / 2)) (3 / 4) isOpen_Ioo (isConnected_Ioo hab)
    (Metric.isBounded_Ioo _ _) contDiffOn_const (fun _ _ => by norm_num)
    Real.contDiff_cos.contDiffOn Real.continuous_cos.continuousOn
    (fun x hx => Real.cos_pos_of_mem_Ioo hx)
    (by
      intro x hx
      rw [frontier_Ioo hab] at hx
      rcases hx with hx | hx
      · rw [hx, Real.cos_neg, Real.cos_pi_div_two]
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, Real.cos_pi_div_two])
    (by norm_num)
    (by
      intro x _
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, d2cos]
      ring)
    ((Real.contDiff_cos.comp (contDiff_id.div_const 2)).contDiffOn)
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn)
    (by
      intro x _
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, d2half]
      ring)
  have h1 : sSup ((fun x => |Real.cos (x / 2)|) '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) = 1 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩, ?_⟩
    rintro y ⟨x, _, rfl⟩
    exact Real.abs_cos_le_one _
  have h2 : sSup ((fun x => |Real.cos (x / 2)|) '' frontier (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
      = √2 / 2 := by
    rw [frontier_Ioo hab, Set.image_pair]
    have e1 : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    have e2 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    simp only [e1, e2, Real.cos_neg, Real.cos_pi_div_four, Set.pair_eq_singleton, csSup_singleton]
    rw [abs_of_pos (by positivity)]
  rw [h1, h2] at key
  have hs : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith
