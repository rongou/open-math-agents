import OMAStatements.S_arxiv_2602_18215

-- Problem: On the shape of minimizers for the periodic nonlocal perimeter in R^2
-- Upstream: formal-conjectures statements/arxiv-2602.18215.lean:0 (declaration OMA.S_arxiv_2602_18215.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- The third derivative is not assumed continuous, so the expansion is done at 0 only. With f1, f2, f3
-- the derivatives at 0: A = (f''(x) - f2) / x tends to f3 (definition of the derivative),
-- B = (f'(x) - f1 - f2 x) / x^2 tends to f3 / 2 and C = (f(x) - f(0) - f1 x - f2 x^2 / 2) / x^3 tends to
-- f3 / 6 (L'Hopital on the punctured neighbourhood, each from the previous limit). For x != 0 the
-- expression of the statement equals A - 2 B + 2 C.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf' hf''
  set f1 := deriv f 0 with hf1
  set f2 := deriv (deriv f) 0 with hf2
  set f3 := deriv (deriv (deriv f)) 0 with hf3
  have hd1 : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x => (hf' x).hasDerivAt
  have hd3 : HasDerivAt (deriv (deriv f)) f3 0 := (hf'' 0).hasDerivAt
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := eventually_mem_nhdsWithin
  -- A
  have hA : Tendsto (fun x : ℝ => (deriv (deriv f) x - f2) / x) (𝓝[≠] 0) (𝓝 f3) := by
    have h := hd3.tendsto_slope_zero
    refine h.congr (fun x => ?_)
    simp [div_eq_inv_mul, hf2]
  -- B
  have hB : Tendsto (fun x : ℝ => (deriv f x - f1 - f2 * x) / x ^ 2) (𝓝[≠] 0) (𝓝 (f3 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => deriv (deriv f) x - f2)
      (g' := fun x => 2 * x) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have h : HasDerivAt (fun y => deriv f y - f1 - f2 * y) (deriv (deriv f) x - f2 * 1) x :=
        ((hd2 x).sub_const f1).sub ((hasDerivAt_id' x).const_mul f2)
      simpa using h
    · refine Eventually.of_forall fun x => ?_
      simpa using hasDerivAt_pow 2 x
    · filter_upwards [hne] with x hx
      simpa using hx
    · have hc : ContinuousAt (fun x : ℝ => deriv f x - f1 - f2 * x) 0 :=
        (((hd2 0).continuousAt).sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id)
      have h0 : deriv f 0 - f1 - f2 * 0 = 0 := by simp [hf1]
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt (fun x : ℝ => x ^ 2) 0 := (continuous_pow 2).continuousAt
      have := hc.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h := hA.div_const 2
      refine h.congr (fun x => ?_)
      rw [div_div, mul_comm x 2]
  -- C
  have hC : Tendsto (fun x : ℝ => (f x - f 0 - f1 * x - f2 * x ^ 2 / 2) / x ^ 3) (𝓝[≠] 0)
      (𝓝 (f3 / 2 / 3)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => deriv f x - f1 - f2 * x)
      (g' := fun x => 3 * x ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have h : HasDerivAt (fun y => f y - f 0 - f1 * y - f2 * y ^ 2 / 2)
          (deriv f x - f1 * 1 - f2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2) x :=
        (((hd1 x).sub_const (f 0)).sub ((hasDerivAt_id' x).const_mul f1)).sub
          (((hasDerivAt_pow 2 x).const_mul f2).div_const 2)
      have e : deriv f x - f1 * 1 - f2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2 =
          deriv f x - f1 - f2 * x := by
        norm_num
        ring
      rw [← e]
      exact h
    · refine Eventually.of_forall fun x => ?_
      simpa using hasDerivAt_pow 3 x
    · filter_upwards [hne] with x hx
      positivity
    · have hc : ContinuousAt (fun x : ℝ => f x - f 0 - f1 * x - f2 * x ^ 2 / 2) 0 := by
        have := (hd1 0).continuousAt
        fun_prop
      have h0 : f 0 - f 0 - f1 * 0 - f2 * 0 ^ 2 / 2 = 0 := by simp
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt (fun x : ℝ => x ^ 3) 0 := (continuous_pow 3).continuousAt
      have := hc.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h := hB.div_const 3
      refine h.congr (fun x => ?_)
      rw [div_div, mul_comm (x ^ 2) 3]
  have hlim : f3 - 2 * (f3 / 2) + 2 * (f3 / 2 / 3) = f3 / 3 := by ring
  rw [← hlim]
  refine ((hA.sub (hB.const_mul 2)).add (hC.const_mul 2)).congr' ?_
  filter_upwards [hne] with x hx
  field_simp
  ring
