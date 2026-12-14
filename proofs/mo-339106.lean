import OMAStatements.S_mo_339106
open Real

-- Step mo-339106: pointwise bound t <= -11/6 + 3e^t - 3/2 e^(2t) + 1/3 e^(3t) (derivative (e^t-1)^3), then integrate.
-- Credit: @Sebastian-J-U

open MeasureTheory

lemma oma_key_ineq (t : ℝ) :
    t ≤ -11/6 + 3 * exp t - 3/2 * exp t ^ 2 + 1/3 * exp t ^ 3 := by
  let h : ℝ → ℝ := fun y =>
    -11/6 + 3 * exp y - 3/2 * exp y ^ 2 + 1/3 * exp y ^ 3 - y
  have hd : ∀ x, HasDerivAt h ((exp x - 1) ^ 3) x := by
    intro x
    have e1 := hasDerivAt_exp x
    have e2 := (hasDerivAt_exp x).pow 2
    have e3 := (hasDerivAt_exp x).pow 3
    have := ((((e1.const_mul 3).const_add (-11/6)).sub (e2.const_mul (3/2))).add
      (e3.const_mul (1/3))).sub (hasDerivAt_id' x)
    refine this.congr_deriv ?_
    norm_num
    ring
  have hderiv : ∀ x, deriv h x = (exp x - 1) ^ 3 := fun x => (hd x).deriv
  have hdiff : Differentiable ℝ h := fun x => (hd x).differentiableAt
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro x hx
    simp only [interior_Ici, Set.mem_Ioi] at hx
    rw [hderiv]
    have := add_one_le_exp x
    exact pow_nonneg (by linarith) 3
  have hanti : AntitoneOn h (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro x hx
    simp only [interior_Iic, Set.mem_Iio] at hx
    rw [hderiv]
    have := exp_lt_exp.mpr hx
    rw [exp_zero] at this
    exact Odd.pow_nonpos ⟨1, by norm_num⟩ (by linarith)
  have h0 : h 0 = 0 := by norm_num [h]
  have hpos : 0 ≤ h t := by
    rcases le_total 0 t with ht | ht
    · have := hmono Set.self_mem_Ici (Set.mem_Ici.mpr ht) ht
      linarith
    · have := hanti (Set.mem_Iic.mpr ht) Set.self_mem_Iic ht
      linarith
  change 0 ≤ -11/6 + 3 * exp t - 3/2 * exp t ^ 2 + 1/3 * exp t ^ 3 - t at hpos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_339106.main := by
  intro Ω _ μ _ X α hα0 _ hX hexp k hk b
  have hc : 0 < (k : ℝ) * α := mul_pos (by exact_mod_cast hk) hα0
  have hpt : ∀ ω, (k : ℝ) * α * X ω ≤ b - 11/6 + 3 * exp (-b) * exp (k * α * X ω)
      - (3/2) * (exp (-b)) ^ 2 * exp (((2 * k : ℕ) : ℝ) * α * X ω)
      + (1/3) * (exp (-b)) ^ 3 * exp (((3 * k : ℕ) : ℝ) * α * X ω) := by
    intro ω
    have h1 := oma_key_ineq ((k : ℝ) * α * X ω - b)
    have hE : exp ((k : ℝ) * α * X ω - b) = exp (-b) * exp (k * α * X ω) := by
      rw [← exp_add]
      ring_nf
    have h2 : exp (((2 * k : ℕ) : ℝ) * α * X ω) = exp (k * α * X ω) ^ 2 := by
      rw [← exp_nat_mul]
      push_cast
      ring_nf
    have h3 : exp (((3 * k : ℕ) : ℝ) * α * X ω) = exp (k * α * X ω) ^ 3 := by
      rw [← exp_nat_mul]
      push_cast
      ring_nf
    rw [hE, mul_pow, mul_pow] at h1
    rw [h2, h3]
    linarith
  have i0 : Integrable (fun _ : Ω => b - 11/6) μ := integrable_const _
  have i1 : Integrable (fun ω => 3 * exp (-b) * exp (k * α * X ω)) μ :=
    (hexp k).const_mul _
  have i2 : Integrable (fun ω => (3/2) * (exp (-b)) ^ 2 *
      exp (((2 * k : ℕ) : ℝ) * α * X ω)) μ := (hexp (2 * k)).const_mul _
  have i3 : Integrable (fun ω => (1/3) * (exp (-b)) ^ 3 *
      exp (((3 * k : ℕ) : ℝ) * α * X ω)) μ := (hexp (3 * k)).const_mul _
  have hR : ∫ ω, (b - 11/6 + 3 * exp (-b) * exp (k * α * X ω)
      - (3/2) * (exp (-b)) ^ 2 * exp (((2 * k : ℕ) : ℝ) * α * X ω)
      + (1/3) * (exp (-b)) ^ 3 * exp (((3 * k : ℕ) : ℝ) * α * X ω)) ∂μ
      = b - 11/6 + 3 * exp (-b) * OMA.S_mo_339106.sample μ X α k -
      (3/2) * (exp (-b)) ^ 2 * OMA.S_mo_339106.sample μ X α (2 * k) +
      (1/3) * (exp (-b)) ^ 3 * OMA.S_mo_339106.sample μ X α (3 * k) := by
    have i01 : Integrable (fun ω => b - 11/6 + 3 * exp (-b) * exp (k * α * X ω)) μ :=
      i0.add i1
    have i012 : Integrable (fun ω => b - 11/6 + 3 * exp (-b) * exp (k * α * X ω)
        - (3/2) * (exp (-b)) ^ 2 * exp (((2 * k : ℕ) : ℝ) * α * X ω)) μ := i01.sub i2
    rw [integral_add i012 i3, integral_sub i01 i2, integral_add i0 i1, integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp only [probReal_univ, one_smul, OMA.S_mo_339106.sample]
  have hL : ∫ ω, (k : ℝ) * α * X ω ∂μ = ((k : ℝ) * α) * ∫ ω, X ω ∂μ :=
    integral_const_mul _ _
  rw [le_div_iff₀ hc]
  calc (∫ ω, X ω ∂μ) * ((k : ℝ) * α) = ∫ ω, (k : ℝ) * α * X ω ∂μ := by rw [hL]; ring
    _ ≤ ∫ ω, (b - 11/6 + 3 * exp (-b) * exp (k * α * X ω)
      - (3/2) * (exp (-b)) ^ 2 * exp (((2 * k : ℕ) : ℝ) * α * X ω)
      + (1/3) * (exp (-b)) ^ 3 * exp (((3 * k : ℕ) : ℝ) * α * X ω)) ∂μ :=
        integral_mono (hX.const_mul ((k : ℝ) * α)) (((i0.add i1).sub i2).add i3) hpt
    _ = _ := hR

