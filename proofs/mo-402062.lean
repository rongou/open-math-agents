import OMAStatements.S_mo_402062

open OMA.S_mo_402062
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_402062.main := by
  intro E ι _ _ _ _ _ basis intersection effective push pull D
    symmetric adjoint pull_effective nef_in_closure ample_nef ample_perturbations
  let B := intersection.toContinuousLinearMap
  have push_nef (x : E) (hx : Nef B effective x) : Nef B effective (push x) := by
    intro c hc
    change 0 ≤ (intersection (push x) c).re ∧ (intersection (push x) c).im = 0
    rw [adjoint]
    exact hx (pull c) (pull_effective hc)
  have pow_nef (n : ℕ) (x : E) (hx : Nef B effective x) :
      Nef B effective ((push ^ n) x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact push_nef _ ih
  have pair_nonneg (n : ℕ) (x y : E) (hx : Nef B effective x) (hy : Nef B effective y) :
      0 ≤ (intersection ((push ^ n) x) y).re ∧
        (intersection ((push ^ n) x) y).im = 0 := by
    let f := intersection ((push ^ n) x)
    have hre := Complex.continuous_re.comp f.continuous
    have him := Complex.continuous_im.comp f.continuous
    have hclosed : IsClosed {z : E | 0 ≤ (f z).re ∧ (f z).im = 0} :=
      (isClosed_le continuous_const hre).inter (isClosed_eq him continuous_const)
    exact closure_minimal (pow_nef n x hx) hclosed (nef_in_closure hy)
  let a : ℕ → ℝ := fun n => (intersection D ((push ^ n) D)).re
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    rw [symmetric]
    exact (pair_nonneg n D D ample_nef ample_nef).1
  have entries (n : ℕ) (i j : ι) : ‖intersection ((push ^ n) (basis i)) (basis j)‖ ≤ a n := by
    obtain ⟨hi₁, hi₂⟩ := ample_perturbations i
    obtain ⟨hj₁, hj₂⟩ := ample_perturbations j
    obtain ⟨hpp, ipp⟩ := pair_nonneg n _ _ hi₁ hj₁
    obtain ⟨hpm, ipm⟩ := pair_nonneg n _ _ hi₁ hj₂
    obtain ⟨hmp, imp⟩ := pair_nonneg n _ _ hi₂ hj₁
    obtain ⟨hmm, imm⟩ := pair_nonneg n _ _ hi₂ hj₂
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
      at hpp hpm hmp hmm ipp ipm imp imm
    have hz : (intersection ((push ^ n) (basis i)) (basis j)).im = 0 := by linarith
    have hbase : (intersection ((push ^ n) D) D).re = a n := by
      dsimp [a]
      rw [symmetric]
    rw [Complex.norm_def, Complex.normSq_apply, hz, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨C, hC, hnorm⟩ := basis.exists_opNorm_le (F := ℂ)
  obtain ⟨K, hK, hnorm'⟩ := basis.exists_opNorm_le (F := E)
  let L := ‖intersection.symm.toContinuousLinearMap‖ * C + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have op_bound (n : ℕ) : ‖push ^ n‖ ≤ (K * L) * a n := by
    rw [mul_assoc]
    apply hnorm' (mul_nonneg hL.le (ha n))
    intro i
    let x := (push ^ n) (basis i)
    have hf : ‖intersection x‖ ≤ C * a n := hnorm (ha n) (entries n i)
    calc
      ‖x‖ = ‖intersection.symm (intersection x)‖ := by rw [intersection.symm_apply_apply]
      _ ≤ ‖intersection.symm.toContinuousLinearMap‖ * ‖intersection x‖ :=
        intersection.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖intersection.symm.toContinuousLinearMap‖ * (C * a n) :=
        mul_le_mul_of_nonneg_left hf (norm_nonneg intersection.symm.toContinuousLinearMap)
      _ ≤ L * a n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (ha n)
  let U := ‖intersection D‖ * ‖D‖ + 1
  have hU : 0 < U := by dsimp [U]; positivity
  have degree_bound (n : ℕ) : a n ≤ U * ‖push ^ n‖ := by
    calc
      a n ≤ ‖intersection D ((push ^ n) D)‖ := Complex.re_le_norm _
      _ ≤ ‖intersection D‖ * ‖(push ^ n) D‖ := (intersection D).le_opNorm _
      _ ≤ ‖intersection D‖ * (‖push ^ n‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left ((push ^ n).le_opNorm D) (norm_nonneg _)
      _ = (‖intersection D‖ * ‖D‖) * ‖push ^ n‖ := by ring
      _ ≤ U * ‖push ^ n‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  let r : ℕ → ℝ := fun n => 1 / (n : ℝ)
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hs : spectralRadius ℂ push ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm push)
  have hlim : Tendsto (fun n : ℕ => ‖push ^ n‖ ^ r n) atTop
      (𝓝 (spectralRadius ℂ push).toReal) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      using (ENNReal.tendsto_toReal hs).comp (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius push)
  have scaled (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n : ℕ => (t * ‖push ^ n‖) ^ r n) atTop
        (𝓝 (spectralRadius ℂ push).toReal) := by
    have htlim : Tendsto (fun n => t ^ r n) atTop (𝓝 (t ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl ht.ne')
    simpa only [Real.mul_rpow ht.le (norm_nonneg _), Real.rpow_zero, one_mul] using htlim.mul hlim
  have hKL : 0 < K * L := mul_pos hK hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (scaled (K * L)⁻¹ (inv_pos.mpr hKL)) (scaled U hU) ?_ ?_
  · intro n
    apply Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hKL.le) (norm_nonneg _)) _ (hr n)
    rw [← div_eq_inv_mul, div_le_iff₀ hKL, mul_comm]
    exact op_bound n
  · intro n
    exact Real.rpow_le_rpow (ha n) (degree_bound n) (hr n)
