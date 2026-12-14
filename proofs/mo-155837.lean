import OMAStatements.S_mo_155837

open OMA.S_mo_155837 Set Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_155837.main := by
  intro a b ha hab p₂ p₁ ⟨hz₂, hz₁, hder⟩
  have solve (r : ℝ) (f : ℝ → ℝ) (df : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-r * f t) (Ici 0) t)
      (t : ℝ) (ht : 0 ≤ t) : f t = f 0 * exp (-(r*t)) := by
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => f x * exp (r*x)) (f' := fun _ => 0)
      (fun x hx => by convert (df x hx).mul ((hasDerivAt_id x).const_mul r).exp.hasDerivWithinAt using 1 <;> first | rfl | ring)
      (C := 0) (by simp) (mem_Ici.2 le_rfl) ht
    simp [sub_eq_zero] at this
    rw [exp_neg, ← this]
    field_simp
  have second (t) (ht : 0 ≤ t) : p₂ t = exp (-(a*t)) := by
    simpa [hz₂] using solve a p₂ (fun x hx => (hder x hx).1) t ht
  have diff (t) (ht : 0 ≤ t) : (b-a)*p₁ t - a*p₂ t = -a * exp (-(b*t)) := by
    simpa [hz₁, hz₂] using solve b (fun z => (b-a)*p₁ z - a*p₂ z) (fun x hx => by
      convert ((hder x hx).2.const_mul (b-a)).sub ((hder x hx).1.const_mul a) using 1 <;> first | rfl | ring) t ht
  have ee (t : ℝ) : exp (-((b-a)*t)) * exp (-(a*t)) = exp (-(b*t)) := by rw [← exp_add]; ring_nf
  have hb : 0 < b := ha.trans hab
  have L (c d : ℝ) (x : ℝ → ℝ) (h : ∀ t ≥ 0, x t * (b - a * exp (-((b-a)*t))) = (c - d * exp (-((b-a)*t))) * (p₁ t + p₂ t)) :
      Tendsto (fun t => x t / (p₁ t + p₂ t)) atTop (𝓝 (c / b)) := by
    have hu := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.2 hab))
    have := (tendsto_const_nhds (x := c)).sub (hu.const_mul d) |>.div ((tendsto_const_nhds (x := b)).sub (hu.const_mul a)) (by simpa using hb.ne')
    simp only [mul_zero, sub_zero, Function.comp_def, id] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := exp_le_one_iff.2 (show -((b-a)*t) ≤ 0 by nlinarith)
    refine (div_eq_div_iff (by nlinarith) ?_).2 (h t ht).symm
    nlinarith [ee t, diff t ht, second t ht, mul_pos (exp_pos (-(a*t))) (show 0 < b - a * exp (-((b-a)*t)) by nlinarith)]
  refine ⟨L a a p₁ fun t ht => ?_, ?_⟩
  · linear_combination diff t ht + a * exp (-((b-a)*t)) * second t ht + a * ee t
  rw [one_sub_div hb.ne']
  refine L (b-a) 0 p₂ fun t ht => ?_
  linear_combination -diff t ht - a * exp (-((b-a)*t)) * second t ht - a * ee t
