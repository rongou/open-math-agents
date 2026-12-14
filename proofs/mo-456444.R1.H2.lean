import OMAReductions.R_mo_456444_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-456444.lean (author @mjsechrest2)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_456444), followed by this step's proof.


namespace OMA.S_mo_456444.Proof

open scoped BigOperators Topology
open Filter Real

/-!
## Section 1: Evaluation of `L(3, χ_{-3}) = ∑' j : ℕ, (1/(3j+1)^3 - 1/(3j+2)^3) = 4π^3 / (81√3)`
-/

private lemma hasDerivAt_pi_mul_cot_pi {z : ℂ} (hsin : Complex.sin (↑π * z) ≠ 0) :
    HasDerivAt (fun x : ℂ => (↑π : ℂ) * Complex.cot (↑π * x))
      (-(↑π : ℂ) ^ 2 / Complex.sin (↑π * z) ^ 2) z := by
  have h1 : HasDerivAt (fun x : ℂ => (↑π : ℂ) * x) (↑π : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (↑π : ℂ)
  have hcos : HasDerivAt (fun x : ℂ => Complex.cos (↑π * x))
      (-Complex.sin (↑π * z) * (↑π : ℂ)) z :=
    (Complex.hasDerivAt_cos ((↑π : ℂ) * z)).comp z h1
  have hsin' : HasDerivAt (fun x : ℂ => Complex.sin (↑π * x))
      (Complex.cos (↑π * z) * (↑π : ℂ)) z :=
    (Complex.hasDerivAt_sin ((↑π : ℂ) * z)).comp z h1
  have hcot : HasDerivAt (fun x : ℂ => Complex.cos (↑π * x) / Complex.sin (↑π * x))
      ((-Complex.sin (↑π * z) * (↑π : ℂ) * Complex.sin (↑π * z) -
        Complex.cos (↑π * z) * (Complex.cos (↑π * z) * (↑π : ℂ))) /
        Complex.sin (↑π * z) ^ 2) z :=
    hcos.div hsin' hsin
  have hmul := hcot.const_mul (↑π : ℂ)
  have hfn : (fun x : ℂ => (↑π : ℂ) * Complex.cot (↑π * x)) =
      (fun x : ℂ => (↑π : ℂ) * (Complex.cos (↑π * x) / Complex.sin (↑π * x))) := by
    ext x; simp [Complex.cot]
  rw [hfn]
  refine hmul.congr_deriv ?_
  have hpyth := Complex.sin_sq_add_cos_sq ((↑π : ℂ) * z)
  have hsin2 : Complex.sin (↑π * z) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [mul_div_assoc', div_eq_div_iff hsin2 hsin2]
  linear_combination -(↑π : ℂ) ^ 2 * Complex.sin (↑π * z) ^ 2 * hpyth

private lemma hasDerivAt_neg_pi_sq_div_sin_sq {z : ℂ} (hsin : Complex.sin (↑π * z) ≠ 0) :
    HasDerivAt (fun x : ℂ => -(↑π : ℂ) ^ 2 / Complex.sin (↑π * x) ^ 2)
      (2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z) / Complex.sin (↑π * z) ^ 3) z := by
  have h1 : HasDerivAt (fun x : ℂ => (↑π : ℂ) * x) (↑π : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (↑π : ℂ)
  have hsin' : HasDerivAt (fun x : ℂ => Complex.sin (↑π * x))
      (Complex.cos (↑π * z) * (↑π : ℂ)) z :=
    (Complex.hasDerivAt_sin ((↑π : ℂ) * z)).comp z h1
  have hsq : HasDerivAt (fun x : ℂ => Complex.sin (↑π * x) ^ 2)
      (2 * Complex.sin (↑π * z) ^ (2 - 1) * (Complex.cos (↑π * z) * (↑π : ℂ))) z :=
    hsin'.pow 2
  have hdiv := (hasDerivAt_const z (-(↑π : ℂ) ^ 2)).div hsq (pow_ne_zero 2 hsin)
  refine hdiv.congr_deriv ?_
  have hsin3 : Complex.sin (↑π * z) ^ 3 ≠ 0 := pow_ne_zero 3 hsin
  have hsin4 : (Complex.sin (↑π * z) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hsin)
  rw [div_eq_div_iff hsin4 hsin3]
  ring

private lemma sin_pi_mul_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.sin (↑π * z) ≠ 0 := by
  intro h0
  rw [Complex.sin_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have him := congr_arg Complex.im hk
  simp [Complex.mul_im] at him
  have hpi : (0 : ℝ) < π := Real.pi_pos
  nlinarith

private lemma cot_second_deriv_upperHalf {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z) / Complex.sin (↑π * z) ^ 3 =
      2 * ∑' n : ℤ, (1 : ℂ) / (z + n) ^ 3 := by
  have hcot := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 2) (by norm_num) hz
  have hopen := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hiter : iteratedDerivWithin 2 (fun x : ℂ => (↑π : ℂ) * Complex.cot (↑π * x))
      UpperHalfPlane.upperHalfPlaneSet z =
      2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z) / Complex.sin (↑π * z) ^ 3 := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hderiv1 : Set.EqOn (derivWithin (fun x : ℂ => (↑π : ℂ) * Complex.cot (↑π * x))
        UpperHalfPlane.upperHalfPlaneSet)
        (fun x : ℂ => -(↑π : ℂ) ^ 2 / Complex.sin (↑π * x) ^ 2)
        UpperHalfPlane.upperHalfPlaneSet := by
      intro x hx
      rw [derivWithin_of_isOpen hopen hx]
      exact (hasDerivAt_pi_mul_cot_pi (sin_pi_mul_ne_zero_of_im_pos hx)).deriv
    rw [derivWithin_congr hderiv1 (hderiv1 hz), derivWithin_of_isOpen hopen hz]
    exact (hasDerivAt_neg_pi_sq_div_sin_sq (sin_pi_mul_ne_zero_of_im_pos hz)).deriv
  rw [← hiter, hcot]
  norm_num

private lemma summable_nat_inv_cube_add_one :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 3) := by
  have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (3 : ℕ))
  rw [← summable_nat_add_iff 1] at h
  simpa [one_div] using h

private lemma summable_int_inv_cube_third :
    Summable (fun n : ℤ => (1 : ℝ) / |(1 / 3 : ℝ) + n| ^ 3) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_nat_inv_cube_add_one.mul_left 27)
    simp only [Int.cast_natCast]
    have h1 : (1 / 3 : ℝ) * ((k : ℝ) + 1) ≤ |(1 / 3 : ℝ) + (k : ℝ)| := by
      rw [abs_of_pos (by positivity)]; linarith
    have h2 : (1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3 ≤ |(1 / 3 : ℝ) + (k : ℝ)| ^ 3 := by
      calc (1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3 = ((1 / 3 : ℝ) * ((k : ℝ) + 1)) ^ 3 := by ring
        _ ≤ |(1 / 3 : ℝ) + (k : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hpos : (0 : ℝ) < |(1 / 3 : ℝ) + (k : ℝ)| ^ 3 := by
      have : (0 : ℝ) < (1 / 3 : ℝ) + (k : ℝ) := by positivity
      positivity
    rw [div_le_iff₀ hpos]
    calc (1 : ℝ) = 27 * (1 / ((k : ℝ) + 1) ^ 3) * ((1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3) := by
          field_simp
      _ ≤ 27 * (1 / ((k : ℝ) + 1) ^ 3) * |(1 / 3 : ℝ) + (k : ℝ)| ^ 3 := by
          gcongr
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_nat_inv_cube_add_one.mul_left 27)
    have hcast : (1 / 3 : ℝ) + (↑(-(↑(k + 1) : ℤ)) : ℝ) = -((k : ℝ) + 2 / 3) := by
      push_cast; ring
    rw [hcast, abs_neg, abs_of_pos (by positivity)]
    have h1 : (1 / 3 : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ) + 2 / 3 := by linarith
    have h2 : (1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 2 / 3) ^ 3 := by
      calc (1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3 = ((1 / 3 : ℝ) * ((k : ℝ) + 1)) ^ 3 := by ring
        _ ≤ ((k : ℝ) + 2 / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 27 * (1 / ((k : ℝ) + 1) ^ 3) * ((1 / 27 : ℝ) * ((k : ℝ) + 1) ^ 3) := by
          field_simp
      _ ≤ 27 * (1 / ((k : ℝ) + 1) ^ 3) * ((k : ℝ) + 2 / 3) ^ 3 := by
          gcongr

private lemma tsum_L3_chi3 :
    ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3) =
      4 * π ^ 3 / (81 * √3) := by
  let z : ℝ → ℂ := fun y => (1 / 3 : ℂ) + (y : ℂ) * Complex.I
  have hz_eq : ∀ y : ℝ, 0 < y →
      2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z y) / Complex.sin (↑π * z y) ^ 3 =
        2 * ∑' n : ℤ, (1 : ℂ) / (z y + n) ^ 3 := fun y hy => by
    apply cot_second_deriv_upperHalf
    simp [z, UpperHalfPlane.upperHalfPlaneSet, hy]
  have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (1 / 3 : ℂ)) := by
    have : Tendsto (fun y : ℝ => (1 / 3 : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 ((1 / 3 : ℂ) + (0 : ℂ) * Complex.I)) := by
      refine Tendsto.add tendsto_const_nhds ?_
      exact (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds
    simpa [z] using this
  have hsin_third : Complex.sin (↑π * (1 / 3 : ℂ)) ≠ 0 := by
    have h : Complex.sin (↑π * (1 / 3 : ℂ)) = ↑(Real.sin (π / 3)) := by
      rw [show (↑π : ℂ) * (1 / 3 : ℂ) = ↑(π / 3) by push_cast; ring, Complex.ofReal_sin]
    rw [h, Real.sin_pi_div_three]
    exact_mod_cast (by positivity : (0 : ℝ) < √3 / 2).ne'
  have hlhs_tend : Tendsto
      (fun y : ℝ => 2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z y) / Complex.sin (↑π * z y) ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * (1 / 3 : ℂ)) /
        Complex.sin (↑π * (1 / 3 : ℂ)) ^ 3)) := by
    have hmul : Tendsto (fun y : ℝ => (↑π : ℂ) * z y) (𝓝[>] 0) (𝓝 ((↑π : ℂ) * (1 / 3 : ℂ))) :=
      tendsto_const_nhds.mul hz_tend
    refine (tendsto_const_nhds.mul (Complex.continuous_cos.tendsto _ |>.comp hmul)).div
      ((Complex.continuous_sin.tendsto _ |>.comp hmul).pow 3) (pow_ne_zero 3 hsin_third)
  have hrhs_tend : Tendsto
      (fun y : ℝ => 2 * ∑' n : ℤ, (1 : ℂ) / (z y + n) ^ 3)
      (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑' n : ℤ, (1 : ℂ) / ((1 / 3 : ℂ) + n) ^ 3)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated_convergence summable_int_inv_cube_third (fun n => ?_) ?_
    · have hne : ((1 / 3 : ℂ) + n) ^ 3 ≠ 0 := by
        apply pow_ne_zero 3
        intro h0
        have hre := congr_arg Complex.re h0
        simp at hre
        have h3 : (1 : ℝ) + 3 * (n : ℝ) = 0 := by linarith
        have h3z : (1 : ℤ) + 3 * n = 0 := by exact_mod_cast h3
        omega
      exact tendsto_const_nhds.div ((hz_tend.add tendsto_const_nhds).pow 3) hne
    · refine Eventually.of_forall (fun y n => ?_)
      rw [norm_div, norm_one, norm_pow]
      have hre : |(1 / 3 : ℝ) + (n : ℝ)| ≤ ‖z y + n‖ := by
        have h1 : (z y + n).re = (1 / 3 : ℝ) + (n : ℝ) := by simp [z]
        rw [← h1]
        exact Complex.abs_re_le_norm (z y + n)
      have hpos : (0 : ℝ) < |(1 / 3 : ℝ) + (n : ℝ)| := by
        rw [abs_pos]
        intro h0
        have h3 : (1 : ℝ) + 3 * (n : ℝ) = 0 := by linarith
        have h3z : (1 : ℤ) + 3 * n = 0 := by exact_mod_cast h3
        omega
      gcongr
  have heq_ev : (fun y : ℝ => 2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * z y) /
      Complex.sin (↑π * z y) ^ 3) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y : ℝ => 2 * ∑' n : ℤ, (1 : ℂ) / (z y + n) ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hz_eq y hy
  have hC : 2 * (↑π : ℂ) ^ 3 * Complex.cos (↑π * (1 / 3 : ℂ)) /
      Complex.sin (↑π * (1 / 3 : ℂ)) ^ 3 =
      2 * ∑' n : ℤ, (1 : ℂ) / ((1 / 3 : ℂ) + n) ^ 3 :=
    tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' heq_ev.symm)
  have hsum_int : Summable (fun n : ℤ => (1 : ℝ) / ((1 / 3 : ℝ) + n) ^ 3) := by
    refine Summable.of_norm_bounded summable_int_inv_cube_third (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_pow]
  have hC_re := congr_arg Complex.re hC
  have hlhs_re : (2 * (↑π : ℂ) ^ 3 * Complex.cos ((↑π : ℂ) * (1 / 3 : ℂ)) /
      Complex.sin ((↑π : ℂ) * (1 / 3 : ℂ)) ^ 3).re = 8 * π ^ 3 / (3 * √3) := by
    have h1 : (↑π : ℂ) * (1 / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    have : 2 * (↑π : ℂ) ^ 3 * ((1 / 2 : ℝ) : ℂ) / ((√3 / 2 : ℝ) : ℂ) ^ 3 =
        ((8 * π ^ 3 / (3 * √3) : ℝ) : ℂ) := by
      push_cast
      have hs3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √3).ne'
      have hsq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      field_simp [hs3]
      rw [hsq]; norm_num
    rw [this, Complex.ofReal_re]
  have hrhs_re : (2 * ∑' n : ℤ, (1 : ℂ) / ((1 / 3 : ℂ) + n) ^ 3).re =
      2 * ∑' n : ℤ, (1 : ℝ) / ((1 / 3 : ℝ) + n) ^ 3 := by
    have hcast : ∀ n : ℤ, (1 : ℂ) / ((1 / 3 : ℂ) + n) ^ 3 =
        ((1 / ((1 / 3 : ℝ) + (n : ℝ)) ^ 3 : ℝ) : ℂ) := fun n => by push_cast; ring
    simp_rw [hcast]
    rw [← Complex.ofReal_tsum]
    norm_cast
  rw [hlhs_re, hrhs_re] at hC_re
  have hsplit : ∑' n : ℤ, (1 : ℝ) / ((1 / 3 : ℝ) + n) ^ 3 =
      27 * ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3) := by
    let f : ℤ → ℝ := fun n => (1 : ℝ) / ((1 / 3 : ℝ) + (n : ℝ)) ^ 3
    have hf_sum : Summable f := hsum_int
    have hsplit_int := summable_int_iff_summable_nat_and_neg.mp hf_sum
    have hpos : Summable (fun j : ℕ => f j) := hsplit_int.1
    have hneg : Summable (fun j : ℕ => f (-((j : ℤ) + 1))) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsplit_int.2
    change ∑' n : ℤ, f n = _
    rw [tsum_of_nat_of_neg_add_one hpos hneg, ← hpos.tsum_add hneg, ← tsum_mul_left]
    dsimp only [f]
    congr 1; ext j
    push_cast
    have h1 : (3 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (j : ℝ) + 2) ≠ 0 := by positivity
    have ha : (1 : ℝ) / ((1 / 3 : ℝ) + (j : ℝ)) ^ 3 = 27 / (3 * (j : ℝ) + 1) ^ 3 := by
      rw [show (1 / 3 : ℝ) + (j : ℝ) = (3 * (j : ℝ) + 1) / 3 by ring, div_pow, div_div_eq_mul_div]
      norm_num
    have hb : (1 : ℝ) / ((1 / 3 : ℝ) + -((j : ℝ) + 1)) ^ 3 = -27 / (3 * (j : ℝ) + 2) ^ 3 := by
      have h3 : ((1 / 3 : ℝ) + -((j : ℝ) + 1)) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
      rw [div_eq_div_iff h3 (pow_ne_zero 3 h2)]; ring
    rw [ha, hb]; ring
  rw [hsplit] at hC_re
  have hs3 : √3 ≠ 0 := (by positivity : (0 : ℝ) < √3).ne'
  have hdiv54 : 8 * π ^ 3 / (3 * √3) / 54 = 4 * π ^ 3 / (81 * √3) := by field_simp [hs3]; ring
  linarith

/-!
## Section 2: Pochhammer symbols & the 1-line telescoping evaluation of `T(s)`
-/

private def poch (x : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (x + j)

private lemma poch_zero (x : ℝ) : poch x 0 = 1 := by simp [poch]

private lemma poch_succ (x : ℝ) (k : ℕ) : poch x (k + 1) = poch x k * (x + k) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_succ' (x : ℝ) (k : ℕ) : poch x (k + 1) = x * poch (x + 1) k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ, ih, poch_succ]
    push_cast; ring

private lemma poch_add (x : ℝ) (a b : ℕ) :
    poch x (a + b) = poch x a * poch (x + a) b := by
  induction b with
  | zero => simp [poch_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, poch_succ, ih, poch_succ]
    push_cast; ring

private lemma poch_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < poch x k := by
  apply Finset.prod_pos
  intro j _
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma poch_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : poch x k ≠ 0 :=
  (poch_pos hx k).ne'

private noncomputable def U (s : ℝ) (m : ℕ) : ℝ := poch (1 + s) m / poch (2 / 3 - s) (m + 1)

private noncomputable def Tterm (s : ℝ) (m : ℕ) : ℝ :=
  s * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) * U s m

private noncomputable def gterm (s : ℝ) (m : ℕ) : ℝ :=
  s * (3 * (m : ℝ) + 1) / ((3 * s - 1) * ((m : ℝ) + s)) * U s m

private lemma U_succ_m (s : ℝ) (m : ℕ) :
    U s (m + 1) = U s m * (((m : ℝ) + 1 + s) / ((m : ℝ) + 5 / 3 - s)) := by
  simp only [U, poch_succ]
  have heq : 2 / 3 - s + ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 5 / 3 - s := by push_cast; ring
  have heq2 : 1 + s + (m : ℝ) = (m : ℝ) + 1 + s := by ring
  rw [heq, heq2, mul_div_mul_comm]

private lemma U_sub_one {s : ℝ} (hs_nonint : ∀ m : ℕ, (m : ℝ) + s ≠ 0) (hs2 : s < 2 / 3) (m : ℕ) :
    U (s - 1) m = U s m * (s * (2 / 3 - s) / (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s))) := by
  have h1 : poch (1 + (s - 1)) m * ((m : ℝ) + s) = s * poch (1 + s) m := by
    have h := poch_succ' s m
    have h' := poch_succ s m
    rw [show (1 : ℝ) + (s - 1) = s by ring, show s + 1 = 1 + s by ring] at *
    linarith [h, h']
  have h2 : poch (2 / 3 - (s - 1)) (m + 1) * (2 / 3 - s) =
      poch (2 / 3 - s) (m + 1) * ((m : ℝ) + 5 / 3 - s) := by
    have h := poch_succ' (2 / 3 - s) (m + 1)
    have h' := poch_succ (2 / 3 - s) (m + 1)
    rw [show 2 / 3 - s + 1 = 2 / 3 - (s - 1) by ring] at h
    rw [show (2 / 3 - s + ↑(m + 1)) = (m : ℝ) + 5 / 3 - s by push_cast; ring] at h'
    linarith [h, h']
  have hd1 : poch (2 / 3 - s) (m + 1) ≠ 0 := poch_ne_zero_of_pos (by linarith) _
  have hd2 : poch (2 / 3 - (s - 1)) (m + 1) ≠ 0 := poch_ne_zero_of_pos (by linarith) _
  have hd3 : (m : ℝ) + s ≠ 0 := hs_nonint m
  have hd4 : (m : ℝ) + 5 / 3 - s ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [U]
  rw [← mul_div_mul_comm, div_eq_div_iff hd2 (mul_ne_zero hd1 (mul_ne_zero hd3 hd4))]
  calc poch (1 + (s - 1)) m * (poch (2 / 3 - s) (m + 1) * (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s)))
      = (poch (1 + (s - 1)) m * ((m : ℝ) + s)) *
          (poch (2 / 3 - s) (m + 1) * ((m : ℝ) + 5 / 3 - s)) := by ring
    _ = (s * poch (1 + s) m) * (poch (2 / 3 - (s - 1)) (m + 1) * (2 / 3 - s)) := by rw [h1, h2]
    _ = poch (1 + s) m * (s * (2 / 3 - s)) * poch (2 / 3 - (s - 1)) (m + 1) := by ring

private lemma Tterm_sub_eq_gterm_diff {s : ℝ} (hs_nonint : ∀ m : ℕ, (m : ℝ) + s ≠ 0)
    (hs1 : s < 1 / 3) (m : ℕ) :
    Tterm s m - Tterm (s - 1) m = gterm s (m + 1) - gterm s m := by
  simp only [Tterm, gterm]
  rw [U_sub_one hs_nonint (by linarith) m, U_succ_m s m]
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 / 3 ≠ 0 := by positivity
  have h3 : (m : ℝ) + s ≠ 0 := hs_nonint m
  have h4 : (m : ℝ) + 1 + s ≠ 0 := by
    have := hs_nonint (m + 1)
    rwa [Nat.cast_add, Nat.cast_one] at this
  have h5 : (m : ℝ) + 5 / 3 - s ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h6 : 3 * s - 1 ≠ 0 := by linarith
  have hlhs : s * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) * U s m -
      (s - 1) * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) *
        (U s m * (s * (2 / 3 - s) / (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s)))) =
      U s m * (s * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) *
        (1 - (s - 1) * (2 / 3 - s) / (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s)))) := by ring
  have hrhs : s * (3 * (((m + 1 : ℕ) : ℝ)) + 1) / ((3 * s - 1) * (((m + 1 : ℕ) : ℝ) + s)) *
        (U s m * (((m : ℝ) + 1 + s) / ((m : ℝ) + 5 / 3 - s))) -
      s * (3 * (m : ℝ) + 1) / ((3 * s - 1) * ((m : ℝ) + s)) * U s m =
      U s m * (s * (3 * ((m : ℝ) + 1) + 1) / ((3 * s - 1) * ((m : ℝ) + 1 + s)) *
        (((m : ℝ) + 1 + s) / ((m : ℝ) + 5 / 3 - s)) -
        s * (3 * (m : ℝ) + 1) / ((3 * s - 1) * ((m : ℝ) + s))) := by push_cast; ring
  rw [hlhs, hrhs]
  congr 1
  have hA : (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) =
      (2 * (m : ℝ) + 5 / 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2 / 3)) := by
    rw [div_add_div _ _ h1 h2]; ring
  have hB : 1 - (s - 1) * (2 / 3 - s) / (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s)) =
      (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s) - (s - 1) * (2 / 3 - s)) /
        (((m : ℝ) + s) * ((m : ℝ) + 5 / 3 - s)) := by
    rw [one_sub_div (mul_ne_zero h3 h5)]
  have hC : s * (3 * ((m : ℝ) + 1) + 1) / ((3 * s - 1) * ((m : ℝ) + 1 + s)) *
        (((m : ℝ) + 1 + s) / ((m : ℝ) + 5 / 3 - s)) =
      s * (3 * ((m : ℝ) + 1) + 1) / ((3 * s - 1) * ((m : ℝ) + 5 / 3 - s)) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero h6 h4) h5) (mul_ne_zero h6 h5)]
    ring
  rw [hA, hB, hC]
  rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_div, div_sub_div _ _ (mul_ne_zero h6 h5) (mul_ne_zero h6 h3)]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h5))
    (mul_ne_zero (mul_ne_zero h6 h5) (mul_ne_zero h6 h3))]
  ring

private lemma gterm_zero {s : ℝ} (hs0 : s ≠ 0) (hs1 : s < 1 / 3) :
    gterm s 0 = -3 / ((1 - 3 * s) * (2 - 3 * s)) := by
  simp only [gterm, U, poch_zero, poch_succ, Nat.cast_zero]
  have h1 : 3 * s - 1 ≠ 0 := by linarith
  have h2 : 1 - 3 * s ≠ 0 := by linarith
  have h3 : 2 - 3 * s ≠ 0 := by linarith
  have h4 : 2 / 3 - s ≠ 0 := by linarith
  rw [show (1 : ℝ) / (1 * (2 / 3 - s + 0)) = 3 / (2 - 3 * s) by
    rw [one_mul, add_zero, div_eq_div_iff h4 h3]; ring]
  rw [show s * (3 * (0 : ℝ) + 1) / ((3 * s - 1) * (0 + s)) = 1 / (3 * s - 1) by
    rw [zero_add, div_eq_div_iff (mul_ne_zero h1 hs0) h1]; ring]
  rw [← mul_div_mul_comm, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h2 h3)]
  ring

/-- Key elementary decay bound for `U t k` when `|t| ≤ 1/10`: `U t k ≤ 3 / (k + 1)^(1/3)`. -/
private lemma U_le_three_div_cbrt {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (k : ℕ) :
    U t k ≤ 3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  induction k with
  | zero =>
    simp only [U, poch_zero, poch_succ, Nat.cast_zero, zero_add, one_rpow, div_one]
    rw [one_mul, add_zero, div_le_iff₀ (by linarith)]
    linarith
  | succ k ih =>
    rw [U_succ_m t k]
    have hU_nn : 0 ≤ U t k := by
      unfold U
      exact div_nonneg (poch_pos (by linarith) k).le (poch_pos (by linarith) (k + 1)).le
    have hstep : ((k : ℝ) + 1 + t) / ((k : ℝ) + 5 / 3 - t) ≤
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (1 / 3 : ℝ) := by
      have hposL : 0 ≤ ((k : ℝ) + 1 + t) / ((k : ℝ) + 5 / 3 - t) := by
        apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      have hposR : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      rw [← Real.rpow_le_rpow_iff hposL (Real.rpow_nonneg hposR _) (by norm_num : (0 : ℝ) < 3)]
      rw [← Real.rpow_mul hposR, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
      have hden_pos : (0 : ℝ) < (k : ℝ) + 5 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Real.rpow_ofNat, div_pow, div_le_div_iff₀ (pow_pos hden_pos 3) (by positivity)]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) + 1 + t ≤ (k : ℝ) + 11 / 10 := by linarith
      have h2 : (k : ℝ) + 47 / 30 ≤ (k : ℝ) + 5 / 3 - t := by linarith
      have h3 : ((k : ℝ) + 1 + t) ^ 3 ≤ ((k : ℝ) + 11 / 10) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h1 3
      have h4 : ((k : ℝ) + 47 / 30) ^ 3 ≤ ((k : ℝ) + 5 / 3 - t) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h2 3
      have hpoly : ((k : ℝ) + 2) * ((k : ℝ) + 11 / 10) ^ 3 ≤
          ((k : ℝ) + 1) * ((k : ℝ) + 47 / 30) ^ 3 := by
        have hdiff : ((k : ℝ) + 1) * ((k : ℝ) + 47 / 30) ^ 3 -
            ((k : ℝ) + 2) * ((k : ℝ) + 11 / 10) ^ 3 =
            (2 / 5 : ℝ) * (k : ℝ) ^ 3 + (11 / 6 : ℝ) * (k : ℝ) ^ 2 +
            (17669 / 6750 : ℝ) * (k : ℝ) + (31949 / 27000 : ℝ) := by ring
        nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))]
      calc ((k : ℝ) + 1 + t) ^ 3 * ((k : ℝ) + 2)
          = ((k : ℝ) + 2) * ((k : ℝ) + 1 + t) ^ 3 := by ring
        _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 11 / 10) ^ 3 := by gcongr
        _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 47 / 30) ^ 3 := hpoly
        _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 5 / 3 - t) ^ 3 := by gcongr
    have hdiv : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (1 / 3 : ℝ) =
        ((k : ℝ) + 1) ^ (1 / 3 : ℝ) / ((k : ℝ) + 2) ^ (1 / 3 : ℝ) :=
      Real.div_rpow (by positivity) (by positivity) _
    calc U t k * (((k : ℝ) + 1 + t) / ((k : ℝ) + 5 / 3 - t))
        ≤ (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            (((k : ℝ) + 1) ^ (1 / 3 : ℝ) / ((k : ℝ) + 2) ^ (1 / 3 : ℝ)) := by
          rw [← hdiv]
          exact mul_le_mul ih hstep (by apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) k])
            (by positivity)
      _ = 3 / ((k : ℝ) + 2) ^ (1 / 3 : ℝ) := by
          have hp : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          field_simp [hp]
      _ = 3 / (((k + 1 : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ) := by push_cast; ring_nf

private lemma U_abs_le_of_sub_nat {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) (N : ℕ) :
    (∀ m, m < N → |U (t - N) m| ≤ 1 / ((N : ℝ) + 2 / 3 - t)) ∧
    (∀ k, |U (t - N) (N + k)| ≤
      (if N = 0 then 1 else t / (2 * (N : ℝ) * ((N : ℝ) + 2 / 3 - t))) *
        (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by
  constructor
  · intro m hm
    unfold U
    rw [abs_div, show 2 / 3 - (t - N) = (N : ℝ) + 2 / 3 - t by ring, poch_succ']
    have hd1 : 0 < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hd2 : 0 < poch ((N : ℝ) + 2 / 3 - t + 1) m := poch_pos (by linarith) m
    rw [abs_of_pos (mul_pos hd1 hd2)]
    have hprod : |poch (1 + (t - N)) m| ≤ poch ((N : ℝ) + 2 / 3 - t + 1) m := by
      unfold poch
      rw [Finset.abs_prod]
      apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
      intro j hj
      rw [Finset.mem_range] at hj
      have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_trans hj hm)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
    rw [div_le_div_iff₀ (mul_pos hd1 hd2) hd1]
    nlinarith
  · intro k
    cases N with
    | zero =>
      simp only [↓reduceIte, one_mul, Nat.cast_zero, sub_zero, zero_add]
      have hUnn : 0 ≤ U t k := by
        unfold U
        exact div_nonneg (poch_pos (by linarith) k).le (poch_pos (by linarith) (k + 1)).le
      rw [abs_of_nonneg hUnn]
      exact U_le_three_div_cbrt (by linarith) ht2 k
    | succ N' =>
      set N := N' + 1
      simp only [show N ≠ 0 from Nat.succ_ne_zero N', ↓reduceIte]
      have hpoch_num : poch (1 + (t - N)) (N + k) =
          poch (1 + (t - N)) N' * t * poch (1 + t) k := by
        rw [poch_add, show (1 : ℝ) + (t - N) + N = 1 + t by ring,
          show N = N' + 1 by rfl, poch_succ]
        push_cast; ring_nf
      have hpoch_den : poch (2 / 3 - (t - N)) (N + k + 1) =
          poch (2 / 3 - (t - N)) N * poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1) := by
        rw [Nat.add_assoc, poch_add]
        congr 2; ring
      unfold U
      rw [hpoch_num, hpoch_den, abs_div,
        abs_of_pos (mul_pos (poch_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) N)
          (poch_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) (k + 1))),
        abs_mul, abs_mul, abs_of_pos ht1, abs_of_pos (poch_pos (by linarith) k)]
      have h1 : |poch (1 + (t - N)) N'| / poch (2 / 3 - (t - N)) N ≤
          1 / ((N : ℝ) + 2 / 3 - t) := by
        rw [show poch (2 / 3 - (t - N)) N = ((N : ℝ) + 2 / 3 - t) * poch ((N : ℝ) + 5 / 3 - t) N' by
          rw [show N = N' + 1 by rfl, poch_succ']
          congr 1; ring; congr 1; ring]
        have hle : |poch (1 + (t - N)) N'| ≤ poch ((N : ℝ) + 5 / 3 - t) N' := by
          unfold poch
          rw [Finset.abs_prod]
          apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
          intro j hj
          rw [Finset.mem_range] at hj
          have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by
            have : j + 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj)
            exact_mod_cast this
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
        have hd1 : 0 < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have hd2 : 0 < poch ((N : ℝ) + 5 / 3 - t) N' := poch_pos (by linarith) N'
        rw [div_le_div_iff₀ (mul_pos hd1 hd2) hd1]
        nlinarith
      have h2 : poch (1 + t) k / poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1) ≤
          (1 / (2 * (N : ℝ))) * U t k := by
        unfold U
        have hden : 2 * (N : ℝ) * poch (2 / 3 - t) (k + 1) ≤
            poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1) := by
          rw [poch_succ', poch_succ']
          have hfirst : 2 * (N : ℝ) * (2 / 3 - t) ≤ 2 * (N : ℝ) + 2 / 3 - t := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos N'
            nlinarith
          have hrest : poch (2 / 3 - t + 1) k ≤ poch (2 * (N : ℝ) + 2 / 3 - t + 1) k := by
            apply Finset.prod_le_prod (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
            intro j _
            linarith [Nat.cast_nonneg (α := ℝ) N]
          calc 2 * (N : ℝ) * ((2 / 3 - t) * poch (2 / 3 - t + 1) k)
              = (2 * (N : ℝ) * (2 / 3 - t)) * poch (2 / 3 - t + 1) k := by ring
            _ ≤ (2 * (N : ℝ) + 2 / 3 - t) * poch (2 * (N : ℝ) + 2 / 3 - t + 1) k :=
                mul_le_mul hfirst hrest (poch_pos (by linarith) k).le (by linarith [Nat.cast_nonneg (α := ℝ) N])
        have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have hp1 : 0 < poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1) := poch_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) _
        have hp2 : 0 < poch (2 / 3 - t) (k + 1) := poch_pos (by linarith) _
        rw [← mul_div_mul_comm, one_mul, div_le_div_iff₀ hp1 (mul_pos hNpos hp2)]
        exact mul_le_mul_of_nonneg_left hden (poch_pos (by linarith) k).le
      have h3 : U t k ≤ 3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := U_le_three_div_cbrt (by linarith) ht2 k
      have hNgt : (0 : ℝ) < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc |poch (1 + (t - N)) N'| * t * poch (1 + t) k /
            (poch (2 / 3 - (t - N)) N * poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1))
          = (|poch (1 + (t - N)) N'| / poch (2 / 3 - (t - N)) N) * t *
            (poch (1 + t) k / poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1)) := by ring
        _ ≤ (1 / ((N : ℝ) + 2 / 3 - t)) * t * ((1 / (2 * (N : ℝ))) * U t k) := by
            have hb : 0 ≤ poch (1 + t) k / poch (2 * (N : ℝ) + 2 / 3 - t) (k + 1) :=
              div_nonneg (poch_pos (by linarith) k).le (poch_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 ht1.le) h2 hb (by positivity)
        _ ≤ (1 / ((N : ℝ) + 2 / 3 - t)) * t * ((1 / (2 * (N : ℝ))) * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by
            have h1t : 0 ≤ 1 / ((N : ℝ) + 2 / 3 - t) * t := by positivity
            have h2N : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h2N) h1t
        _ = t / (2 * (N : ℝ) * ((N : ℝ) + 2 / 3 - t)) * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
            field_simp [hNpos.ne', hNgt.ne']

private lemma summable_rpow_neg_four_thirds :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := by
  have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)
  rw [← summable_nat_add_iff 1] at h
  simpa [one_div] using h

private lemma summable_Tterm_sub_nat {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) (N : ℕ) :
    Summable (fun m : ℕ => Tterm (t - N) m) := by
  rw [← summable_nat_add_iff N]
  let C : ℝ := if N = 0 then 1 else t / (2 * (N : ℝ) * ((N : ℝ) + 2 / 3 - t))
  have hC : 0 ≤ C := by
    dsimp [C]
    split_ifs with hN
    · norm_num
    · have : (0 : ℝ) < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
      positivity
  refine Summable.of_norm_bounded (summable_rpow_neg_four_thirds.mul_left (9 * |t - N| * C)) ?_
  intro k
  rw [Real.norm_eq_abs, Nat.add_comm k N]
  unfold Tterm
  rw [abs_mul, abs_mul]
  have hfrac : |1 / (((N + k : ℕ) : ℝ) + 1) + 1 / (((N + k : ℕ) : ℝ) + 2 / 3)| ≤
      3 / ((k : ℝ) + 1) := by
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / (((N + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 : (1 : ℝ) / (((N + k : ℕ) : ℝ) + 2 / 3) ≤ 2 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
    have h3 : (1 : ℝ) / ((k : ℝ) + 1) + 2 / ((k : ℝ) + 1) = 3 / ((k : ℝ) + 1) := by ring
    linarith
  have hU : |U (t - N) (N + k)| ≤ C * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
    (U_abs_le_of_sub_nat ht1 ht2 N).2 k
  have hrpow : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ)
        = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = ((k : ℝ) + 1) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hpos 1 (1 / 3)).symm
      _ = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by norm_num
  calc |t - N| * |1 / (((N + k : ℕ) : ℝ) + 1) + 1 / (((N + k : ℕ) : ℝ) + 2 / 3)| * |U (t - N) (N + k)|
      ≤ |t - N| * (3 / ((k : ℝ) + 1)) * (C * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)) hU (abs_nonneg _) (by positivity)
    _ = 9 * |t - N| * C * (1 / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by ring
    _ = 9 * |t - N| * C * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by rw [one_div_mul_one_div]
    _ = 9 * |t - N| * C * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := by rw [hrpow]

private lemma tendsto_gterm_sub_nat {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) (N : ℕ) :
    Tendsto (fun m : ℕ => gterm (t - N) m) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat N]
  let C : ℝ := if N = 0 then 1 else t / (2 * (N : ℝ) * ((N : ℝ) + 2 / 3 - t))
  have hC : 0 ≤ C := by
    dsimp [C]
    split_ifs with hN
    · norm_num
    · have : (0 : ℝ) < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
      positivity
  let K : ℝ := 21 * |t - N| / |3 * (t - N) - 1| * C
  have h0 : Tendsto (fun k : ℕ => K * (1 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv : Tendsto (fun k : ℕ => (((k : ℝ) + 1) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hpow
      simpa only [one_div] using hinv
    simpa only [mul_zero] using h1.const_mul K
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  rw [Real.norm_eq_abs, Nat.add_comm k N]
  unfold gterm
  rw [abs_mul, abs_div, abs_mul, abs_mul]
  have hratio : |3 * (((N + k : ℕ) : ℝ)) + 1| / |((N + k : ℕ) : ℝ) + (t - N)| ≤ 7 := by
    have hden : (k : ℝ) + t = ((N + k : ℕ) : ℝ) + (t - N) := by push_cast; ring
    rw [← hden, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hkN' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    push_cast; linarith
  have hU : |U (t - N) (N + k)| ≤ C * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
    (U_abs_le_of_sub_nat ht1 ht2 N).2 k
  calc |t - N| * |3 * (((N + k : ℕ) : ℝ)) + 1| /
        (|3 * (t - N) - 1| * |((N + k : ℕ) : ℝ) + (t - N)|) * |U (t - N) (N + k)|
      = (|t - N| / |3 * (t - N) - 1|) *
          (|3 * (((N + k : ℕ) : ℝ)) + 1| / |((N + k : ℕ) : ℝ) + (t - N)|) *
          |U (t - N) (N + k)| := by ring
    _ ≤ (|t - N| / |3 * (t - N) - 1|) * 7 * (C * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hU (abs_nonneg _) (by positivity)
    _ = K * (1 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) := by dsimp [K]; ring

private noncomputable def Tsum (s : ℝ) : ℝ := ∑' m : ℕ, Tterm s m

private lemma Tsum_sub_nat_step {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) (N : ℕ) :
    Tsum (t - N) - Tsum (t - (N + 1 : ℕ)) =
      3 / ((3 * (N : ℝ) + 1 - 3 * t) * (3 * (N : ℝ) + 2 - 3 * t)) := by
  have hs_nonint : ∀ m : ℕ, (m : ℝ) + (t - N) ≠ 0 := by
    intro m h0
    have hm : t = (N : ℝ) - (m : ℝ) := by linarith
    have hz : t = ((N : ℤ) - (m : ℤ) : ℝ) := by push_cast; exact hm
    have hlt : (0 : ℝ) < t := ht1
    have hgt : t < 1 := by linarith
    rcases le_or_gt ((N : ℤ) - (m : ℤ)) 0 with hle | hge
    · have : ((N : ℤ) - (m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    · have : (1 : ℝ) ≤ ((N : ℤ) - (m : ℤ) : ℝ) := by exact_mod_cast hge
      linarith
  have hs1 : t - N < 1 / 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hstep : ∀ m : ℕ, Tterm (t - N) m - Tterm (t - (N + 1 : ℕ)) m =
      gterm (t - N) (m + 1) - gterm (t - N) m := by
    intro m
    rw [show t - ((N + 1 : ℕ) : ℝ) = (t - N) - 1 by push_cast; ring]
    exact Tterm_sub_eq_gterm_diff hs_nonint hs1 m
  have hsum1 := summable_Tterm_sub_nat ht1 ht2 N
  have hsum2 := summable_Tterm_sub_nat ht1 ht2 (N + 1)
  have hdiff_sum : HasSum (fun m : ℕ => Tterm (t - N) m - Tterm (t - (N + 1 : ℕ)) m)
      (Tsum (t - N) - Tsum (t - (N + 1 : ℕ))) := hsum1.hasSum.sub hsum2.hasSum
  have htele : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
      (Tterm (t - N) m - Tterm (t - (N + 1 : ℕ)) m)) atTop (𝓝 (-gterm (t - N) 0)) := by
    have hsum_eq : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (Tterm (t - N) m - Tterm (t - (N + 1 : ℕ)) m) =
        gterm (t - N) M - gterm (t - N) 0 := by
      intro M
      simp_rw [hstep]
      exact Finset.sum_range_sub (gterm (t - N)) M
    simp_rw [hsum_eq]
    simpa using (tendsto_gterm_sub_nat ht1 ht2 N).sub_const (gterm (t - N) 0)
  have heq : Tsum (t - N) - Tsum (t - (N + 1 : ℕ)) = -gterm (t - N) 0 :=
    tendsto_nhds_unique hdiff_sum.tendsto_sum_nat htele
  rw [heq, gterm_zero (by simpa using hs_nonint 0) hs1]
  have h1 : 1 - 3 * (t - N) = 3 * (N : ℝ) + 1 - 3 * t := by ring
  have h2 : 2 - 3 * (t - N) = 3 * (N : ℝ) + 2 - 3 * t := by ring
  rw [h1, h2]
  ring

/-- Leibniz alternating series tail bound on a finite range `Ico M N`. -/
private lemma abs_sum_alt_Ico_le (a : ℕ → ℝ) (N : ℕ)
    (hnn : ∀ k, k < N → 0 ≤ a k) (hanti : ∀ k, k + 1 < N → a (k + 1) ≤ a k)
    (M : ℕ) (hM : M < N) :
    |∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k + 1) * a k| ≤ a M := by
  -- Prove `0 ≤ ∑ k ∈ Ico M N, (-1)^(k - M) * a k ≤ a M` by strong induction on `N - M`
  have hmain : ∀ d : ℕ, ∀ M : ℕ, M + d = N → 0 < d →
      0 ≤ ∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k - M) * a k ∧
      ∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k - M) * a k ≤ a M := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro M hMN hd
      by_cases hd1 : d = 1
      · subst hd1
        have hIco : Finset.Ico M (M + 1) = {M} := Nat.Ico_succ_singleton M
        rw [← hMN, hIco, Finset.sum_singleton]
        simp [hnn M (by omega)]
      · have hd2 : 2 ≤ d := by omega
        have hM1 : M + 1 < N := by omega
        have hsplit : ∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k - M) * a k =
            a M - a (M + 1) + ∑ k ∈ Finset.Ico (M + 2) N, (-1 : ℝ) ^ (k - (M + 2)) * a k := by
          have h1 : Finset.Ico M N = insert M (insert (M + 1) (Finset.Ico (M + 2) N)) := by
            ext x; simp; omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have h2 : ∑ k ∈ Finset.Ico (M + 2) N, (-1 : ℝ) ^ (k - M) * a k =
              ∑ k ∈ Finset.Ico (M + 2) N, (-1 : ℝ) ^ (k - (M + 2)) * a k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_Ico] at hk
            have : k - M = (k - (M + 2)) + 2 := by omega
            rw [this, pow_add]; norm_num
          rw [h2, show M - M = 0 by omega, show M + 1 - M = 1 by omega]
          ring
        rw [hsplit]
        by_cases hd2eq : d = 2
        · have hEmpty : Finset.Ico (M + 2) N = ∅ := by ext x; simp; omega
          rw [hEmpty, Finset.sum_empty, add_zero]
          exact ⟨by linarith [hanti M hM1], by linarith [hnn (M + 1) hM1]⟩
        · have ⟨hlo, hhi⟩ := ih (d - 2) (by omega) (M + 2) (by omega) (by omega)
          have ha1 : a (M + 1) ≤ a M := hanti M hM1
          have ha2 : a (M + 2) ≤ a (M + 1) := hanti (M + 1) (by omega)
          exact ⟨by linarith, by linarith⟩
  have ⟨hlo, hhi⟩ := hmain (N - M) M (by omega) (by omega)
  have hsign : ∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k + 1) * a k =
      (-1 : ℝ) ^ (M + 1) * ∑ k ∈ Finset.Ico M N, (-1 : ℝ) ^ (k - M) * a k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [← mul_assoc, ← pow_add, show M + 1 + (k - M) = k + 1 by omega]
  rw [hsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hlo]
  exact hhi

/-- For `t ∈ (0, 1/10)`, `Tsum (t - N)` converges as `N → ∞` to a limit independent of `t`. -/
private lemma tendsto_Tsum_sub_nat_sub_eq_zero {t₁ t₂ : ℝ}
    (ht₁1 : 0 < t₁) (ht₁2 : t₁ ≤ 1 / 10) (ht₂1 : 0 < t₂) (ht₂2 : t₂ ≤ 1 / 10) :
    Tendsto (fun N : ℕ => Tsum (t₁ - N) - Tsum (t₂ - N)) atTop (𝓝 0) := by
  -- Show for any `ε > 0`, eventually `|Tsum (t₁ - N) - Tsum (t₂ - N)| < ε`
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick cutoff `M` so `6 / (M + 1) < ε / 3`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 6 / ((M : ℝ) + 1) < ε / 3 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (18 / ε)
    refine ⟨M, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hM' : 18 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    linarith
  -- Helper: for any `t ∈ (0, 1/10)` and `N > M`, bound `|Tsum (t - N) - ∑ m < M, Tterm (t - N) m|`
  have htail_bound : ∀ t : ℝ, 0 < t → t ≤ 1 / 10 → ∀ N : ℕ, M < N →
      |Tsum (t - N) - ∑ m ∈ Finset.range M, Tterm (t - N) m| ≤
        3 / ((M : ℝ) + 1) + (9 * t / (2 * (N : ℝ))) * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    intro t ht1 ht2 N hMN
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le M) hMN
    have hsum := summable_Tterm_sub_nat ht1 ht2 N
    have hsplit : Tsum (t - N) = (∑ m ∈ Finset.range N, Tterm (t - N) m) +
        ∑' k : ℕ, Tterm (t - N) (k + N) := by
      unfold Tsum
      exact (hsum.sum_add_tsum_nat_add N).symm
    have hrange : (∑ m ∈ Finset.range N, Tterm (t - N) m) -
        (∑ m ∈ Finset.range M, Tterm (t - N) m) =
        ∑ m ∈ Finset.Ico M N, Tterm (t - N) m := by
      have h := Finset.sum_range_add_sum_Ico (fun m => Tterm (t - N) m) (le_of_lt hMN)
      linarith
    rw [hsplit, add_sub_right_comm, hrange]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · -- Alternating series bound on `Ico M N`
      let a : ℕ → ℝ := fun m =>
        (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) * ((N : ℝ) - t) * |U (t - N) m|
      have hT_eq : ∀ m, m < N → Tterm (t - N) m = (-1 : ℝ) ^ (m + 1) * a m := by
        intro m hm
        have hpoch_sign : poch (1 + (t - N)) m = (-1 : ℝ) ^ m * |poch (1 + (t - N)) m| := by
          unfold poch
          rw [Finset.abs_prod]
          have hprod : ∏ j ∈ Finset.range m, (1 + (t - N) + j) =
              ∏ j ∈ Finset.range m, ((-1 : ℝ) * |1 + (t - N) + j|) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            have hjN : (j : ℝ) + 2 ≤ (N : ℝ) := by
              have : j + 2 ≤ N := by omega
              exact_mod_cast this
            have hneg : 1 + (t - N) + (j : ℝ) < 0 := by linarith
            rw [abs_of_neg hneg]; ring
          rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        have hU_sign : U (t - N) m = (-1 : ℝ) ^ m * |U (t - N) m| := by
          unfold U
          have hden_pos : 0 < poch (2 / 3 - (t - N)) (m + 1) :=
            poch_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) _
          rw [abs_div, abs_of_pos hden_pos]
          conv_lhs => rw [hpoch_sign]
          ring
        dsimp [Tterm, a]
        conv_lhs => rw [hU_sign]
        rw [pow_succ]; ring
      have hsum_eq : ∑ m ∈ Finset.Ico M N, Tterm (t - N) m =
          ∑ m ∈ Finset.Ico M N, (-1 : ℝ) ^ (m + 1) * a m :=
        Finset.sum_congr rfl (fun m hm => hT_eq m (Finset.mem_Ico.mp hm).2)
      rw [hsum_eq]
      have hle_aM : |∑ m ∈ Finset.Ico M N, (-1 : ℝ) ^ (m + 1) * a m| ≤ a M := by
        apply abs_sum_alt_Ico_le a N
        · intro k _
          dsimp [a]
          have : 0 ≤ (N : ℝ) - t := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
            linarith
          positivity
        · intro k hk
          dsimp [a]
          have hU_anti : |U (t - N) (k + 1)| ≤ |U (t - N) k| := by
            rw [U_succ_m, abs_mul]
            have hrat : |((k : ℝ) + 1 + (t - N)) / ((k : ℝ) + 5 / 3 - (t - N))| ≤ 1 := by
              have hdp : 0 < (k : ℝ) + 5 / 3 - (t - N) := by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
              rw [abs_div, abs_of_pos hdp, div_le_one hdp, abs_le]
              have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt hk
              constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
            exact mul_le_of_le_one_right (abs_nonneg _) hrat
          have hf_anti : (1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (((k + 1 : ℕ) : ℝ) + 2 / 3)) ≤
              (1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2 / 3)) := by
            push_cast
            gcongr <;> linarith
          have hNt : 0 ≤ (N : ℝ) - t := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right hf_anti hNt) hU_anti (abs_nonneg _) (by positivity)
        · exact hMN
      refine le_trans hle_aM ?_
      dsimp [a]
      have hU_M := (U_abs_le_of_sub_nat ht1 ht2 N).1 M hMN
      have hNt_le : ((N : ℝ) - t) * |U (t - N) M| ≤ 1 := by
        have hNt : 0 ≤ (N : ℝ) - t := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
          linarith
        calc ((N : ℝ) - t) * |U (t - N) M|
            ≤ ((N : ℝ) - t) * (1 / ((N : ℝ) + 2 / 3 - t)) := mul_le_mul_of_nonneg_left hU_M hNt
          _ ≤ 1 := by
              rw [mul_one_div, div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]
              linarith
      have hf_M : 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 2 / 3) ≤ 3 / ((M : ℝ) + 1) := by
        have h1 : (1 : ℝ) / ((M : ℝ) + 2 / 3) ≤ 2 / ((M : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h2 : (1 : ℝ) / ((M : ℝ) + 1) + 2 / ((M : ℝ) + 1) = 3 / ((M : ℝ) + 1) := by ring
        linarith
      calc (1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 2 / 3)) * ((N : ℝ) - t) * |U (t - N) M|
          = (1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 2 / 3)) * (((N : ℝ) - t) * |U (t - N) M|) := by ring
        _ ≤ (1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 2 / 3)) * 1 :=
            mul_le_mul_of_nonneg_left hNt_le (by positivity)
        _ ≤ 3 / ((M : ℝ) + 1) := by linarith
    · -- Tail bound for `m ≥ N`
      have hsum_tail : Summable (fun k : ℕ => Tterm (t - N) (k + N)) :=
        (summable_nat_add_iff N).mpr hsum
      have hbound : ∀ k : ℕ, |Tterm (t - N) (k + N)| ≤
          (9 * t / (2 * (N : ℝ))) * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := by
        intro k
        rw [Nat.add_comm k N]
        unfold Tterm
        rw [abs_mul, abs_mul]
        have hNt : |t - N| = (N : ℝ) - t := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
          rw [abs_of_neg (by linarith)]; ring
        have hfrac : |1 / (((N + k : ℕ) : ℝ) + 1) + 1 / (((N + k : ℕ) : ℝ) + 2 / 3)| ≤
            3 / ((k : ℝ) + 1) := by
          rw [abs_of_pos (by positivity)]
          have h1 : (1 : ℝ) / (((N + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) N]
          have h2 : (1 : ℝ) / (((N + k : ℕ) : ℝ) + 2 / 3) ≤ 2 / ((k : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
          have h3 : (1 : ℝ) / ((k : ℝ) + 1) + 2 / ((k : ℝ) + 1) = 3 / ((k : ℝ) + 1) := by ring
          linarith
        have hU := (U_abs_le_of_sub_nat ht1 ht2 N).2 k
        simp only [show N ≠ 0 from hNpos.ne', ↓reduceIte] at hU
        have hNt_div : ((N : ℝ) - t) / ((N : ℝ) + 2 / 3 - t) ≤ 1 := by
          rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
        have hrpow : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ)
              = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
            _ = ((k : ℝ) + 1) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hpos 1 (1 / 3)).symm
            _ = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by norm_num
        have hNgt : (0 : ℝ) < (N : ℝ) + 2 / 3 - t := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have hNpos' : (0 : ℝ) < (N : ℝ) := by positivity
        calc |t - N| * |1 / (((N + k : ℕ) : ℝ) + 1) + 1 / (((N + k : ℕ) : ℝ) + 2 / 3)| * |U (t - N) (N + k)|
            ≤ ((N : ℝ) - t) * (3 / ((k : ℝ) + 1)) *
              ((t / (2 * (N : ℝ) * ((N : ℝ) + 2 / 3 - t))) * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by
              rw [← hNt]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)) hU (abs_nonneg _) (by positivity)
          _ = (((N : ℝ) - t) / ((N : ℝ) + 2 / 3 - t)) *
              ((9 * t / (2 * (N : ℝ))) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ)))) := by
              field_simp [hNpos'.ne', hNgt.ne']; ring
          _ ≤ 1 * ((9 * t / (2 * (N : ℝ))) * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ))) := by
              rw [hrpow]
              exact mul_le_mul_of_nonneg_right hNt_div (by positivity)
          _ = (9 * t / (2 * (N : ℝ))) * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := one_mul _
      calc |∑' k : ℕ, Tterm (t - N) (k + N)|
          ≤ ∑' k : ℕ, |Tterm (t - N) (k + N)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail.norm
        _ ≤ ∑' k : ℕ, (9 * t / (2 * (N : ℝ))) * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) :=
            Summable.tsum_le_tsum hbound hsum_tail.abs (summable_rpow_neg_four_thirds.mul_left _)
        _ = (9 * t / (2 * (N : ℝ))) * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ) :=
            tsum_mul_left
  -- For fixed `M`, `∑ m < M, Tterm (t - N) m` converges to the same finite sum as `N → ∞`!
  have hfin_tend : ∀ t : ℝ, 0 < t → t ≤ 1 / 10 →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.range M, Tterm (t - N) m) atTop
        (𝓝 (∑ m ∈ Finset.range M, (-1 : ℝ) ^ (m + 1) * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)))) := by
    intro t ht1 ht2
    apply tendsto_finsetSum
    intro m _
    have hlim_U : Tendsto (fun N : ℕ => (t - N) * U (t - N) m) atTop (𝓝 ((-1 : ℝ) ^ (m + 1))) := by
      have hfactor : ∀ N : ℕ, (t - N) * U (t - N) m =
          ((t - N) / (2 / 3 - (t - N))) *
            ∏ j ∈ Finset.range m, ((1 + (t - N) + (j : ℝ)) / (2 / 3 - (t - N) + ((j + 1 : ℕ) : ℝ))) := by
        intro N
        unfold U poch
        rw [Finset.prod_range_succ', Finset.prod_div_distrib]
        simp only [Nat.cast_zero, add_zero, ← mul_div_mul_comm]
        ring
      simp_rw [hfactor]
      have hlead : Tendsto (fun N : ℕ => (t - (N : ℝ)) / (2 / 3 - (t - (N : ℝ)))) atTop (𝓝 (-1 : ℝ)) := by
        have hrew : ∀ᶠ N : ℕ in atTop,
            (t - (N : ℝ)) / (2 / 3 - (t - (N : ℝ))) =
            (t / (N : ℝ) - 1) / ((2 / 3 - t) / (N : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
          field_simp [hN0]; ring
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hnum : Tendsto (fun N : ℕ => t / (N : ℝ) - 1) atTop (𝓝 (0 - 1)) := by
          simpa [div_eq_mul_inv] using (hinv.const_mul t).sub_const 1
        have hden : Tendsto (fun N : ℕ => (2 / 3 - t) / (N : ℝ) + 1) atTop (𝓝 (0 + 1)) := by
          simpa [div_eq_mul_inv] using (hinv.const_mul (2 / 3 - t)).add_const 1
        have hdiv := hnum.div hden (by norm_num)
        simpa only [Pi.div_def, zero_sub, zero_add, div_one] using hdiv
      have hprod : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range m,
          ((1 + (t - (N : ℝ)) + (j : ℝ)) / (2 / 3 - (t - (N : ℝ)) + ((j + 1 : ℕ) : ℝ))))
          atTop (𝓝 (∏ _j ∈ Finset.range m, (-1 : ℝ))) := by
        apply tendsto_finsetProd
        intro j _
        have hrew : ∀ᶠ N : ℕ in atTop,
            (1 + (t - (N : ℝ)) + (j : ℝ)) / (2 / 3 - (t - (N : ℝ)) + ((j + 1 : ℕ) : ℝ)) =
            ((1 + t + (j : ℝ)) / (N : ℝ) - 1) / ((2 / 3 - t + ((j + 1 : ℕ) : ℝ)) / (N : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
          field_simp [hN0]; ring
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hnum : Tendsto (fun N : ℕ => (1 + t + (j : ℝ)) / (N : ℝ) - 1) atTop (𝓝 (0 - 1)) := by
          simpa [div_eq_mul_inv] using (hinv.const_mul (1 + t + (j : ℝ))).sub_const 1
        have hden : Tendsto (fun N : ℕ => (2 / 3 - t + ((j + 1 : ℕ) : ℝ)) / (N : ℝ) + 1) atTop (𝓝 (0 + 1)) := by
          simpa [div_eq_mul_inv] using (hinv.const_mul (2 / 3 - t + ((j + 1 : ℕ) : ℝ))).add_const 1
        have hdiv := hnum.div hden (by norm_num)
        simpa only [Pi.div_def, zero_sub, zero_add, div_one] using hdiv
      simpa [Finset.prod_const, pow_succ'] using hlead.mul hprod
    have hTrew : ∀ N : ℕ, Tterm (t - N) m =
        ((t - N) * U (t - N) m) * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2 / 3)) := fun N => by
      unfold Tterm; ring
    simp_rw [hTrew]
    exact hlim_U.mul_const _
  -- Combine finite part difference → 0 and tail bounds → < ε/3
  have hdiff_fin : Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.range M, Tterm (t₁ - N) m) - (∑ m ∈ Finset.range M, Tterm (t₂ - N) m))
      atTop (𝓝 0) := by
    simpa using (hfin_tend t₁ ht₁1 ht₁2).sub (hfin_tend t₂ ht₂1 ht₂2)
  rw [Metric.tendsto_atTop] at hdiff_fin
  obtain ⟨N1, hN1⟩ := hdiff_fin (ε / 3) (by linarith)
  let S43 : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)
  have hS43 : 0 ≤ S43 := tsum_nonneg (fun k => by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (9 * (t₁ + t₂) * S43 / (2 * (ε / 3)) + 1)
  refine ⟨max (max N1 N2) (M + 1), fun N hN => ?_⟩
  have hN_N1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_N2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hMN : M < N := Nat.lt_of_succ_le (le_trans (le_max_right _ _) hN)
  have hb1 := htail_bound t₁ ht₁1 ht₁2 N hMN
  have hb2 := htail_bound t₂ ht₂1 ht₂2 N hMN
  have hbf := hN1 N hN_N1
  rw [Real.dist_eq, sub_zero] at hbf ⊢
  have hdecomp : Tsum (t₁ - N) - Tsum (t₂ - N) =
      (Tsum (t₁ - N) - ∑ m ∈ Finset.range M, Tterm (t₁ - N) m) -
      (Tsum (t₂ - N) - ∑ m ∈ Finset.range M, Tterm (t₂ - N) m) +
      ((∑ m ∈ Finset.range M, Tterm (t₁ - N) m) - (∑ m ∈ Finset.range M, Tterm (t₂ - N) m)) := by
    ring
  have htri : |Tsum (t₁ - N) - Tsum (t₂ - N)| ≤
      |Tsum (t₁ - N) - ∑ m ∈ Finset.range M, Tterm (t₁ - N) m| +
      |Tsum (t₂ - N) - ∑ m ∈ Finset.range M, Tterm (t₂ - N) m| +
      |(∑ m ∈ Finset.range M, Tterm (t₁ - N) m) - (∑ m ∈ Finset.range M, Tterm (t₂ - N) m)| := by
    rw [hdecomp]
    exact le_trans (abs_add_le _ _) (add_le_add_left (abs_sub _ _) _)
  have htail_small : (9 * (t₁ + t₂) / (2 * (N : ℝ))) * S43 < ε / 3 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le M) hMN
    have hNgt : 9 * (t₁ + t₂) * S43 / (2 * (ε / 3)) < (N : ℝ) := by
      have : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_N2
      linarith
    rw [div_lt_iff₀ (by linarith)] at hNgt
    calc (9 * (t₁ + t₂) / (2 * (N : ℝ))) * S43
        = (9 * (t₁ + t₂) * S43) / (2 * (N : ℝ)) := by ring
      _ < ε / 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hcomb : (9 * t₁ / (2 * (N : ℝ))) * S43 + (9 * t₂ / (2 * (N : ℝ))) * S43 =
      (9 * (t₁ + t₂) / (2 * (N : ℝ))) * S43 := by ring
  have h36 : (3 : ℝ) / ((M : ℝ) + 1) + 3 / ((M : ℝ) + 1) = 6 / ((M : ℝ) + 1) := by ring
  dsimp only [S43] at htail_small hcomb
  linarith

private lemma summable_rhs_term {t : ℝ} (_ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) :
    Summable (fun j : ℕ => 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) := by
  have hsq : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    rw [← summable_nat_add_iff 1] at h
    simpa [one_div] using h
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hsq.mul_left 10)
  · have h1 : 0 < 3 * (j : ℝ) + 1 - 3 * t := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < 3 * (j : ℝ) + 2 - 3 * t := by linarith [Nat.cast_nonneg (α := ℝ) j]
    positivity
  · have h1 : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 1 - 3 * t := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 2 - 3 * t := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1p : 0 < 3 * (j : ℝ) + 1 - 3 * t := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2p : 0 < 3 * (j : ℝ) + 2 - 3 * t := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [mul_one_div, div_le_div_iff₀ (mul_pos h1p h2p) (by positivity)]
    have hmul : ((7 / 10 : ℝ) * ((j : ℝ) + 1)) ^ 2 ≤
        (3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t) := by
      rw [sq]
      exact mul_le_mul h1 h2 (by positivity) h1p.le
    nlinarith [sq_nonneg ((j : ℝ) + 1)]

/-- Exact evaluation of `Tsum t` for `t ∈ (0, 1/10]`. -/
private lemma Tsum_eq_tsum_rhs {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) :
    Tsum t = 9 * t * ∑' j : ℕ,
      (1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t)) -
       1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t))) := by
  -- For any `t' ∈ (0, 1/10]`, telescope `Tsum t - Tsum t'`!
  have hdiff_t : ∀ t' : ℝ, 0 < t' → t' ≤ 1 / 10 →
      Tsum t - Tsum t' =
        (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
        (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t'))) := by
    intro t' ht'1 ht'2
    have htele : ∀ N : ℕ, (Tsum t - Tsum t') - (Tsum (t - N) - Tsum (t' - N)) =
        (∑ j ∈ Finset.range N, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
        (∑ j ∈ Finset.range N, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t'))) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hs1 := Tsum_sub_nat_step ht1 ht2 N
        have hs2 := Tsum_sub_nat_step ht'1 ht'2 N
        linarith
    have hlhs : Tendsto (fun N : ℕ => (Tsum t - Tsum t') - (Tsum (t - N) - Tsum (t' - N)))
        atTop (𝓝 (Tsum t - Tsum t')) := by
      simpa using tendsto_const_nhds.sub (tendsto_Tsum_sub_nat_sub_eq_zero ht1 ht2 ht'1 ht'2)
    have hrhs : Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range N, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
        (∑ j ∈ Finset.range N, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t'))))
        atTop (𝓝 ((∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
                  (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t'))))) :=
      (summable_rhs_term (by linarith) ht2).hasSum.tendsto_sum_nat.sub
        (summable_rhs_term (by linarith) ht'2).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hlhs (hrhs.congr (fun N => (htele N).symm))
  -- Now take `t' → 0⁺`!
  have hT_zero : Tendsto Tsum (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ t' : ℝ, 0 < t' → t' ≤ 1 / 10 →
        |Tsum t'| ≤ 9 * t' * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by
      intro t' ht'1 ht'2
      have hsum := summable_Tterm_sub_nat ht'1 ht'2 0
      simp only [Nat.cast_zero, sub_zero] at hsum
      have hterm : ∀ k : ℕ, |Tterm t' k| ≤ 9 * t' * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := by
        intro k
        unfold Tterm
        rw [abs_mul, abs_mul, abs_of_pos ht'1, abs_of_pos (by positivity)]
        have hfrac : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2 / 3) ≤ 3 / ((k : ℝ) + 1) := by
          have : (1 : ℝ) / ((k : ℝ) + 2 / 3) ≤ 2 / ((k : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have h3 : (1 : ℝ) / ((k : ℝ) + 1) + 2 / ((k : ℝ) + 1) = 3 / ((k : ℝ) + 1) := by ring
          linarith
        have hU : |U t' k| ≤ 3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by
          have := (U_abs_le_of_sub_nat ht'1 ht'2 0).2 k
          simpa using this
        have hrpow : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ)
              = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
            _ = ((k : ℝ) + 1) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hpos 1 (1 / 3)).symm
            _ = ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := by norm_num
        calc t' * (1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2 / 3)) * |U t' k|
            ≤ t' * (3 / ((k : ℝ) + 1)) * (3 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfrac ht'1.le) hU (abs_nonneg _) (by positivity)
          _ = 9 * t' * (1 / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by ring
          _ = 9 * t' * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 3 : ℝ))) := by rw [one_div_mul_one_div]
          _ = 9 * t' * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) := by rw [hrpow]
      calc |Tsum t'| ≤ ∑' k : ℕ, |Tterm t' k| := by
            unfold Tsum; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' k : ℕ, 9 * t' * (1 / ((k : ℝ) + 1) ^ (4 / 3 : ℝ)) :=
            Summable.tsum_le_tsum hterm hsum.abs (summable_rpow_neg_four_thirds.mul_left _)
        _ = 9 * t' * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ) := tsum_mul_left
    have hlim0 : Tendsto (fun t' : ℝ => 9 * t' * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (4 / 3 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun t' : ℝ => t') (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid.const_mul 9).mul_const _
    refine squeeze_zero_norm' ?_ hlim0
    have hIoo : Set.Ioo (0 : ℝ) (1 / 10) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with t' ht'
    rw [Real.norm_eq_abs]
    exact hbound t' ht'.1 ht'.2.le
  have hS_zero : Tendsto (fun t' : ℝ =>
      ∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t')))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 2)))) := by
    have hdom : Summable (fun j : ℕ => (10 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
      rw [← summable_nat_add_iff 1] at h
      exact (by simpa [one_div] using h : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2)).mul_left 10
    refine tendsto_tsum_of_dominated_convergence hdom (fun j => ?_) ?_
    · have hid : Tendsto (fun t' : ℝ => t') (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun t' : ℝ => 3 * (j : ℝ) + 1 - 3 * t') (𝓝[>] 0) (𝓝 (3 * (j : ℝ) + 1)) := by
        simpa using tendsto_const_nhds.sub (hid.const_mul 3)
      have h2 : Tendsto (fun t' : ℝ => 3 * (j : ℝ) + 2 - 3 * t') (𝓝[>] 0) (𝓝 (3 * (j : ℝ) + 2)) := by
        simpa using tendsto_const_nhds.sub (hid.const_mul 3)
      exact tendsto_const_nhds.div (h1.mul h2) (by positivity)
    · have hIoo : Set.Ioo (0 : ℝ) (1 / 10) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hIoo] with t' ht' j
      rw [Real.norm_eq_abs, abs_of_pos (by
        have : 0 < 3 * (j : ℝ) + 1 - 3 * t' := by linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
        have : 0 < 3 * (j : ℝ) + 2 - 3 * t' := by linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
        positivity)]
      have h1 : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 1 - 3 * t' := by
        linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
      have h2 : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 2 - 3 * t' := by
        linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
      have h1p : 0 < 3 * (j : ℝ) + 1 - 3 * t' := by linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
      have h2p : 0 < 3 * (j : ℝ) + 2 - 3 * t' := by linarith [Nat.cast_nonneg (α := ℝ) j, ht'.2]
      rw [mul_one_div, div_le_div_iff₀ (mul_pos h1p h2p) (by positivity)]
      have hmul : ((7 / 10 : ℝ) * ((j : ℝ) + 1)) ^ 2 ≤
          (3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t') := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) h1p.le
      nlinarith [sq_nonneg ((j : ℝ) + 1)]
  have hlimL : Tendsto (fun t' : ℝ => Tsum t - Tsum t') (𝓝[>] (0 : ℝ)) (𝓝 (Tsum t)) := by
    simpa using tendsto_const_nhds.sub hT_zero
  have hlimR : Tendsto (fun t' : ℝ =>
      (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
      (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t'))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
          (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 2))))) :=
    tendsto_const_nhds.sub hS_zero
  have hev : (fun t' : ℝ => Tsum t - Tsum t') =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t' : ℝ =>
        (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
        (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t') * (3 * (j : ℝ) + 2 - 3 * t')))) := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 10) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with t' ht'
    exact hdiff_t t' ht'.1 ht'.2.le
  have hT_eq : Tsum t =
      (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1 - 3 * t) * (3 * (j : ℝ) + 2 - 3 * t))) -
      (∑' j : ℕ, 3 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 2))) :=
    tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
  rw [hT_eq, ← (summable_rhs_term (by linarith) ht2).tsum_sub
    (by simpa using summable_rhs_term (t := 0) (by norm_num) (by norm_num)), ← tsum_mul_left]
  congr 1; ext j
  have h1 : 3 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 3 * (j : ℝ) + 2 ≠ 0 := by positivity
  have h3 : 3 * (j : ℝ) + 1 - 3 * t ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h4 : 3 * (j : ℝ) + 2 - 3 * t ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  field_simp [h1, h2, h3, h4]
  ring


/-!
## Section 3: Purely rational WZ-pair `(Ftilde, Gtilde)` & telescoping summation
-/

private noncomputable def Ppoly (n m : ℕ) (t : ℝ) : ℝ :=
  (81 * (m : ℝ) ^ 3 + 351 * (m : ℝ) ^ 2 * (n : ℝ) + 270 * (m : ℝ) ^ 2 +
    522 * (m : ℝ) * (n : ℝ) ^ 2 + 810 * (m : ℝ) * (n : ℝ) + 306 * (m : ℝ) +
    252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114 -
    t * (81 * (m : ℝ) ^ 2 + 270 * (m : ℝ) * (n : ℝ) + 216 * (m : ℝ) +
      180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)) / 9

private noncomputable def Ftilde (n m : ℕ) (t : ℝ) : ℝ :=
  -((-1 : ℝ) ^ n) * (1 / 3 : ℝ) ^ n * (6 * (m : ℝ) + 6 * (n : ℝ) + 5) / 6 *
    ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ)) *
    (poch (1 - 3 * t) n / poch (1 / 3 - t) n) *
    (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1))

private noncomputable def Gtilde (n m : ℕ) (t : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n) * (1 / 3 : ℝ) ^ n / 6 * Ppoly n m t *
    ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
      (Nat.factorial (3 * m + 4 * n + 4) : ℝ)) *
    (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1)) *
    (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1))

/-- Purely algebraic WZ identity: `Ftilde (n + 1) m t - Ftilde n m t = Gtilde n m t - Gtilde n (m + 1) t`. -/
private lemma Ftilde_sub_eq_Gtilde_sub {t : ℝ} (_ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (n m : ℕ) :
    Ftilde (n + 1) m t - Ftilde n m t = Gtilde n m t - Gtilde n (m + 1) t := by
  -- Express all 4 terms as rational multiples of the common factor `B`
  let B : ℝ := (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
    ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ)) *
    (poch (1 - 3 * t) n / poch (1 / 3 - t) n) *
    (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1))
  have hfac1 : (Nat.factorial (3 * m + 2 * (n + 1) + 1) : ℝ) =
      (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
        ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3)) := by
    rw [show 3 * m + 2 * (n + 1) + 1 = (3 * m + 2 * n + 1) + 2 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac2 : (Nat.factorial (2 * (n + 1)) : ℝ) =
      (Nat.factorial (2 * n) : ℝ) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac3 : (Nat.factorial (3 * m + 4 * (n + 1) + 3) : ℝ) =
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ) *
        ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
         (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7)) := by
    rw [show 3 * m + 4 * (n + 1) + 3 = (3 * m + 4 * n + 3) + 4 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac4 : (Nat.factorial (3 * m + 4 * n + 4) : ℝ) =
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ) * (3 * (m : ℝ) + 4 * (n : ℝ) + 4) := by
    rw [show 3 * m + 4 * n + 4 = (3 * m + 4 * n + 3) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hfac5 : (Nat.factorial (3 * (m + 1) + 2 * n + 1) : ℝ) =
      (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
        ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
         (3 * (m : ℝ) + 2 * (n : ℝ) + 4)) := by
    rw [show 3 * (m + 1) + 2 * n + 1 = (3 * m + 2 * n + 1) + 3 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac6 : (Nat.factorial (3 * (m + 1) + 4 * n + 4) : ℝ) =
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ) *
        ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
         (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7)) := by
    rw [show 3 * (m + 1) + 4 * n + 4 = (3 * m + 4 * n + 3) + 4 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  -- Nonzero denominators
  have hd_mn4 : 3 * (m : ℝ) + 4 * (n : ℝ) + 4 ≠ 0 := by positivity
  have hd_mn5 : 3 * (m : ℝ) + 4 * (n : ℝ) + 5 ≠ 0 := by positivity
  have hd_mn6 : 3 * (m : ℝ) + 4 * (n : ℝ) + 6 ≠ 0 := by positivity
  have hd_mn7 : 3 * (m : ℝ) + 4 * (n : ℝ) + 7 ≠ 0 := by positivity
  have hd_n13 : 1 / 3 - t + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_mn53 : 2 / 3 - t + ((m + n + 1 : ℕ) : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (m + n + 1)]
  have hF0 : Ftilde n m t = B * (-(6 * (m : ℝ) + 6 * (n : ℝ) + 5)) := by
    dsimp only [Ftilde, B]; ring
  have hF1 : Ftilde (n + 1) m t = B * ((1 / 3 : ℝ) * (6 * (m : ℝ) + 6 * ((n : ℝ) + 1) + 5) *
      ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
        (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) /
        ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
         (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7))) *
      ((1 - 3 * t + (n : ℝ)) / (1 / 3 - t + (n : ℝ))) *
      ((1 + t + ((m + n : ℕ) : ℝ)) / (2 / 3 - t + ((m + n + 1 : ℕ) : ℝ)))) := by
    dsimp only [Ftilde, B]
    rw [pow_succ (-1 : ℝ) n, pow_succ (1 / 3 : ℝ) n, hfac1, hfac2, hfac3,
      show m + (n + 1) = (m + n) + 1 by omega,
      poch_succ (1 - 3 * t) n, poch_succ (1 / 3 - t) n,
      poch_succ (1 + t) (m + n), poch_succ (2 / 3 - t) (m + n + 1)]
    have hdiv_fac :
        ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
          ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3)) *
          ((Nat.factorial (2 * n) : ℝ) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) /
        ((Nat.factorial (3 * m + 4 * n + 3) : ℝ) *
          ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
           (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7)))) =
        ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
          (Nat.factorial (3 * m + 4 * n + 3) : ℝ)) *
        ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
          (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) /
          ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
           (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7))) := by
      rw [← mul_div_mul_comm]; congr 1; ring
    rw [hdiv_fac, mul_div_mul_comm (poch (1 - 3 * t) n), mul_div_mul_comm (poch (1 + t) (m + n))]
    push_cast; ring
  have hG0 : Gtilde n m t = B * (Ppoly n m t /
      ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (1 / 3 - t + (n : ℝ)))) := by
    dsimp only [Gtilde, B]
    rw [hfac4, poch_succ (1 / 3 - t) n]
    have hfp1 : (Nat.factorial (3 * m + 4 * n + 3) : ℝ) ≠ 0 := by positivity
    have hpp1 : poch (1 / 3 - t) n ≠ 0 := poch_ne_zero_of_pos (by linarith) n
    have hpp2 : poch (2 / 3 - t) (m + n + 1) ≠ 0 := poch_ne_zero_of_pos (by linarith) _
    field_simp [hfp1, hpp1, hpp2, hd_mn4, hd_n13]
  have hG1 : Gtilde n (m + 1) t = B * (Ppoly n (m + 1) t *
      ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
        (3 * (m : ℝ) + 2 * (n : ℝ) + 4) /
        ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
         (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7))) *
      (1 / (1 / 3 - t + (n : ℝ))) *
      ((1 + t + ((m + n : ℕ) : ℝ)) / (2 / 3 - t + ((m + n + 1 : ℕ) : ℝ)))) := by
    dsimp only [Gtilde, B]
    rw [hfac5, hfac6, show m + 1 + n = (m + n) + 1 by omega,
      poch_succ (1 / 3 - t) n, poch_succ (1 + t) (m + n), poch_succ (2 / 3 - t) (m + n + 1)]
    have hdiv_fac :
        ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
          ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
           (3 * (m : ℝ) + 2 * (n : ℝ) + 4)) * (Nat.factorial (2 * n) : ℝ) /
        ((Nat.factorial (3 * m + 4 * n + 3) : ℝ) *
          ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
           (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7)))) =
        ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
          (Nat.factorial (3 * m + 4 * n + 3) : ℝ)) *
        ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
          (3 * (m : ℝ) + 2 * (n : ℝ) + 4) /
          ((3 * (m : ℝ) + 4 * (n : ℝ) + 4) * (3 * (m : ℝ) + 4 * (n : ℝ) + 5) *
           (3 * (m : ℝ) + 4 * (n : ℝ) + 6) * (3 * (m : ℝ) + 4 * (n : ℝ) + 7))) := by
      rw [← mul_div_mul_comm]; congr 1; ring
    have hdiv_p1 : poch (1 - 3 * t) n / (poch (1 / 3 - t) n * (1 / 3 - t + (n : ℝ))) =
        (poch (1 - 3 * t) n / poch (1 / 3 - t) n) * (1 / (1 / 3 - t + (n : ℝ))) := by
      rw [← mul_div_mul_comm, mul_one]
    rw [hdiv_fac, hdiv_p1, mul_div_mul_comm (poch (1 + t) (m + n))]
    ring
  rw [hF0, hF1, hG0, hG1, ← mul_sub, ← mul_sub]
  congr 1
  dsimp only [Ppoly]
  push_cast
  have hden1 : 1 - 3 * t + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden2 : 5 - 3 * t + 3 * (m : ℝ) + 3 * (n : ℝ) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hr1 : 1 / 3 - t + (n : ℝ) = (1 - 3 * t + 3 * (n : ℝ)) / 3 := by ring
  have hr2 : 2 / 3 - t + ((m : ℝ) + (n : ℝ) + 1) = (5 - 3 * t + 3 * (m : ℝ) + 3 * (n : ℝ)) / 3 := by ring
  rw [hr1, hr2]
  field_simp [hd_mn4, hd_mn5, hd_mn6, hd_mn7, hden1, hden2]
  ring

/-- Elementary factorial inequality: `(a)! * (2n)! / (a + 2n)! ≤ (1/4)^n` when `2n ≤ a`. -/
private lemma factorial_ratio_le_quarter_pow (a n : ℕ) (ha : 2 * n ≤ a) :
    (Nat.factorial a : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (a + 2 * n) : ℝ) ≤
      (1 / 4 : ℝ) ^ n := by
  have hmain : ∀ k : ℕ, k ≤ a →
      (Nat.factorial a : ℝ) * (Nat.factorial k : ℝ) / (Nat.factorial (a + k) : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [div_self (by positivity : (Nat.factorial a : ℝ) ≠ 0)]
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have hratio : ((k : ℝ) + 1) / ((a : ℝ) + (k : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk' : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hk
        linarith
      have hfa : (Nat.factorial (a + k) : ℝ) ≠ 0 := by positivity
      calc (Nat.factorial a : ℝ) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) /
            (((a : ℝ) + (k : ℝ) + 1) * (Nat.factorial (a + k) : ℝ))
          = ((Nat.factorial a : ℝ) * (Nat.factorial k : ℝ) / (Nat.factorial (a + k) : ℝ)) *
              (((k : ℝ) + 1) / ((a : ℝ) + (k : ℝ) + 1)) := by
            field_simp [hfa]
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) :=
            mul_le_mul h1 hratio (by positivity) (by positivity)
  have h := hmain (2 * n) ha
  have hpow : (1 / 2 : ℝ) ^ (2 * n) = (1 / 4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  linarith

/-- Elementary Pochhammer ratio bound: `poch (1 - 3*t) n / poch (1/3 - t) n ≤ 6 * 2^n` for `|t| ≤ 1/10`. -/
private lemma poch_one_sub_three_t_div_le {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (n : ℕ) :
    poch (1 - 3 * t) n / poch (1 / 3 - t) n ≤ 6 * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [poch_succ, poch_succ, pow_succ]
    have hnn : 0 ≤ poch (1 - 3 * t) n / poch (1 / 3 - t) n :=
      div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le
    cases n with
    | zero =>
      simp only [poch_zero, Nat.cast_zero, add_zero, pow_zero, one_mul]
      rw [div_le_iff₀ (by linarith)]
      linarith
    | succ n' =>
      have hfac : (1 - 3 * t + ((n' + 1 : ℕ) : ℝ)) / (1 / 3 - t + ((n' + 1 : ℕ) : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n'])]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n']
      rw [mul_div_mul_comm]
      calc (poch (1 - 3 * t) (n' + 1) / poch (1 / 3 - t) (n' + 1)) *
            ((1 - 3 * t + ((n' + 1 : ℕ) : ℝ)) / (1 / 3 - t + ((n' + 1 : ℕ) : ℝ)))
          ≤ (6 * (2 : ℝ) ^ (n' + 1)) * 2 :=
            mul_le_mul ih hfac (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n'])
              (by linarith [Nat.cast_nonneg (α := ℝ) n'])) (by positivity)
        _ = 6 * ((2 : ℝ) ^ (n' + 1) * 2) := by ring

/-- Uniform bound on `|Ftilde n m t|` for `|t| ≤ 1/10`: decays as `(1/6)^n * (m + 1)^(-4/3)`. -/
private lemma abs_Ftilde_le {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (n m : ℕ) :
    |Ftilde n m t| ≤ 6 * (1 / 6 : ℝ) ^ n * (1 / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) := by
  unfold Ftilde
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_neg, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ n),
    abs_of_pos (by positivity : (0 : ℝ) < 6 * (m : ℝ) + 6 * (n : ℝ) + 5),
    abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
      (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (3 * m + 4 * n + 3) : ℝ)),
    abs_of_pos (div_pos (poch_pos (by linarith) n) (poch_pos (by linarith) n)),
    abs_of_pos (div_pos (poch_pos (by linarith) (m + n)) (poch_pos (by linarith) (m + n + 1)))]
  have hfac_split : (Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
      (Nat.factorial (3 * m + 4 * n + 3) : ℝ) =
      ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial ((3 * m + 2 * n + 1) + 2 * n) : ℝ)) *
      (1 / ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3))) := by
    have hfac_eq : (Nat.factorial (3 * m + 4 * n + 3) : ℝ) =
        (Nat.factorial ((3 * m + 2 * n + 1) + 2 * n) : ℝ) *
          ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)) := by
      rw [show 3 * m + 4 * n + 3 = (((3 * m + 2 * n + 1) + 2 * n) + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac_eq]
    have hfa : (Nat.factorial ((3 * m + 2 * n + 1) + 2 * n) : ℝ) ≠ 0 := by positivity
    have hd1 : 3 * (m : ℝ) + 4 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hd2 : 3 * (m : ℝ) + 4 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hfa, hd1, hd2]
  have hfac_le := factorial_ratio_le_quarter_pow (3 * m + 2 * n + 1) n (by omega)
  have hrat_m : (6 * (m : ℝ) + 6 * (n : ℝ) + 5) /
      (6 * ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3))) ≤
      1 / (3 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hpoch1 := poch_one_sub_three_t_div_le ht1 ht2 n
  have hpoch2 : poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1) ≤
      3 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have hU : U t (m + n) ≤ 3 / (((m + n : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ) :=
      U_le_three_div_cbrt ht1 ht2 (m + n)
    refine le_trans hU ?_
    gcongr
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (1 / 3 : ℝ) = ((m : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (1 / 3 : ℝ)
        = ((m : ℝ) + 1) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = ((m : ℝ) + 1) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hpos 1 (1 / 3)).symm
      _ = ((m : ℝ) + 1) ^ (4 / 3 : ℝ) := by norm_num
  rw [hfac_split]
  have hrearr : (1 / 3 : ℝ) ^ n * (6 * (m : ℝ) + 6 * (n : ℝ) + 5) / 6 *
      (((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial (3 * m + 2 * n + 1 + 2 * n) : ℝ)) *
        (1 / ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)))) *
      (poch (1 - 3 * t) n / poch (1 / 3 - t) n) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) =
      (1 / 3 : ℝ) ^ n *
      ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial (3 * m + 2 * n + 1 + 2 * n) : ℝ)) *
      (poch (1 - 3 * t) n / poch (1 / 3 - t) n) *
      ((6 * (m : ℝ) + 6 * (n : ℝ) + 5) /
        (6 * ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)))) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) := by
    have hd1 : 3 * (m : ℝ) + 4 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hd2 : 3 * (m : ℝ) + 4 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rw [hrearr]
  have h1 : (1 / 3 : ℝ) ^ n *
      ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial (3 * m + 2 * n + 1 + 2 * n) : ℝ)) *
      (poch (1 - 3 * t) n / poch (1 / 3 - t) n) ≤ 6 * (1 / 6 : ℝ) ^ n := by
    have hpow : (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n * (6 * (2 : ℝ) ^ n) = 6 * (1 / 6 : ℝ) ^ n := by
      have : (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n = (1 / 3 * (1 / 4) * 2) ^ n := by
        rw [← mul_pow, ← mul_pow]
      linarith [show (1 / 3 : ℝ) * (1 / 4) * 2 = 1 / 6 by norm_num]
    calc (1 / 3 : ℝ) ^ n *
          ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
            (Nat.factorial (3 * m + 2 * n + 1 + 2 * n) : ℝ)) *
          (poch (1 - 3 * t) n / poch (1 / 3 - t) n)
        ≤ (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n * (6 * (2 : ℝ) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (by positivity)) hpoch1
            (div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) n).le) (by positivity)
      _ = 6 * (1 / 6 : ℝ) ^ n := hpow
  have h2 : ((6 * (m : ℝ) + 6 * (n : ℝ) + 5) /
        (6 * ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)))) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) ≤
      1 / ((m : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    calc ((6 * (m : ℝ) + 6 * (n : ℝ) + 5) /
          (6 * ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)))) *
        (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1))
        ≤ (1 / (3 * ((m : ℝ) + 1))) * (3 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
          mul_le_mul hrat_m hpoch2
            (div_nonneg (poch_pos (by linarith) (m + n)).le (poch_pos (by linarith) (m + n + 1)).le)
            (by positivity)
      _ = 1 / ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hmr : ((m : ℝ) + 1) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          field_simp [hm1, hmr]
      _ = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) := one_div_mul_one_div _ _
      _ = 1 / ((m : ℝ) + 1) ^ (4 / 3 : ℝ) := by rw [hrpow]
  rw [mul_assoc]
  have h2_nn : 0 ≤ ((6 * (m : ℝ) + 6 * (n : ℝ) + 5) /
        (6 * ((3 * (m : ℝ) + 4 * (n : ℝ) + 2) * (3 * (m : ℝ) + 4 * (n : ℝ) + 3)))) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) :=
    mul_nonneg (by positivity) (div_nonneg (poch_pos (by linarith) (m + n)).le (poch_pos (by linarith) (m + n + 1)).le)
  exact mul_le_mul h1 h2 h2_nn (by positivity)

private lemma summable_Ftilde {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (n : ℕ) :
    Summable (fun m : ℕ => Ftilde n m t) :=
  Summable.of_norm_bounded (summable_rpow_neg_four_thirds.mul_left (6 * (1 / 6 : ℝ) ^ n))
    (fun m => by rw [Real.norm_eq_abs]; exact abs_Ftilde_le ht1 ht2 n m)

/-- For fixed `n` and `|t| ≤ 1/10`, `Gtilde n m t → 0` as `m → ∞`. -/
private lemma tendsto_Gtilde_m {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) (n : ℕ) :
    Tendsto (fun m : ℕ => Gtilde n m t) atTop (𝓝 0) := by
  let C : ℝ := (1 / 3 : ℝ) ^ n / 6 * (Nat.factorial (2 * n) : ℝ) *
    (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1)) * 300 * ((n : ℝ) + 1) ^ 3 * 3
  have h0 : Tendsto (fun m : ℕ => C * (1 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv : Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hpow
      simpa only [one_div] using hinv
    simpa only [mul_zero] using h1.const_mul C
  refine squeeze_zero_norm' (Eventually.of_forall fun m => ?_) h0
  rw [Real.norm_eq_abs]
  unfold Gtilde
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ n),
    abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
      (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (3 * m + 4 * n + 4) : ℝ)),
    abs_of_pos (div_pos (poch_pos (by linarith) n) (poch_pos (by linarith) (n + 1))),
    abs_of_pos (div_pos (poch_pos (by linarith) (m + n)) (poch_pos (by linarith) (m + n + 1)))]
  have hP : |Ppoly n m t| ≤ 300 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := by
    unfold Ppoly
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9), div_le_iff₀ (by norm_num)]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have ht_abs : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hA : |81 * (m : ℝ) ^ 3 + 351 * (m : ℝ) ^ 2 * (n : ℝ) + 270 * (m : ℝ) ^ 2 +
        522 * (m : ℝ) * (n : ℝ) ^ 2 + 810 * (m : ℝ) * (n : ℝ) + 306 * (m : ℝ) +
        252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114| ≤
        2000 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := by
      rw [abs_of_pos (by positivity)]
      have h1 : ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 =
          ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) *
          ((m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1) := by ring
      nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ),
        mul_nonneg hm (sq_nonneg (m : ℝ)), mul_nonneg hn (sq_nonneg (n : ℝ)),
        mul_nonneg hm hn, mul_nonneg (sq_nonneg (m : ℝ)) hn, mul_nonneg hm (sq_nonneg (n : ℝ)),
        mul_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg (n : ℝ)),
        mul_nonneg (mul_nonneg hm (sq_nonneg (m : ℝ))) hn,
        mul_nonneg hm (mul_nonneg hn (sq_nonneg (n : ℝ)))]
    have hB : |t * (81 * (m : ℝ) ^ 2 + 270 * (m : ℝ) * (n : ℝ) + 216 * (m : ℝ) +
        180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)| ≤
        700 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 81 * (m : ℝ) ^ 2 +
        270 * (m : ℝ) * (n : ℝ) + 216 * (m : ℝ) + 180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)]
      have hB0 : 81 * (m : ℝ) ^ 2 + 270 * (m : ℝ) * (n : ℝ) + 216 * (m : ℝ) +
          180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126 ≤
          700 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := by
        have h1 : ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 =
            ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) *
            ((m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1) := by ring
        nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ),
          mul_nonneg hm (sq_nonneg (m : ℝ)), mul_nonneg hn (sq_nonneg (n : ℝ)),
          mul_nonneg hm hn, mul_nonneg (sq_nonneg (m : ℝ)) hn, mul_nonneg hm (sq_nonneg (n : ℝ)),
          mul_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg (n : ℝ))]
      calc |t| * (81 * (m : ℝ) ^ 2 + 270 * (m : ℝ) * (n : ℝ) + 216 * (m : ℝ) +
            180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)
          ≤ 1 * (700 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3) :=
            mul_le_mul ht_abs hB0 (by positivity) (by norm_num)
        _ = 700 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3 := one_mul _
    exact le_trans (abs_sub _ _) (by linarith)
  have hfac_le : (Nat.factorial (3 * m + 2 * n + 1) : ℝ) / (Nat.factorial (3 * m + 4 * n + 4) : ℝ) ≤
      1 / ((m : ℝ) + 1) ^ 3 := by
    have hmono : Nat.factorial (3 * m + 2 * n + 4) ≤ Nat.factorial (3 * m + 4 * n + 4) :=
      Nat.factorial_le (by omega)
    have hstep : (Nat.factorial (3 * m + 2 * n + 4) : ℝ) =
        (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
          ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
           (3 * (m : ℝ) + 2 * (n : ℝ) + 4)) := by
      rw [show 3 * m + 2 * n + 4 = (3 * m + 2 * n + 1) + 3 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hle1 : ((m : ℝ) + 1) ^ 3 ≤ (3 * (m : ℝ) + 2 * (n : ℝ) + 2) *
        (3 * (m : ℝ) + 2 * (n : ℝ) + 3) * (3 * (m : ℝ) + 2 * (n : ℝ) + 4) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have ha : (m : ℝ) + 1 ≤ 3 * (m : ℝ) + 2 * (n : ℝ) + 2 := by linarith
      have hb : (m : ℝ) + 1 ≤ 3 * (m : ℝ) + 2 * (n : ℝ) + 3 := by linarith
      have hc : (m : ℝ) + 1 ≤ 3 * (m : ℝ) + 2 * (n : ℝ) + 4 := by linarith
      calc ((m : ℝ) + 1) ^ 3 = ((m : ℝ) + 1) * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by ring
        _ ≤ (3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
              (3 * (m : ℝ) + 2 * (n : ℝ) + 4) :=
            mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hmono' : (Nat.factorial (3 * m + 2 * n + 4) : ℝ) ≤ (Nat.factorial (3 * m + 4 * n + 4) : ℝ) := by
      exact_mod_cast hmono
    calc (Nat.factorial (3 * m + 2 * n + 1) : ℝ) * ((m : ℝ) + 1) ^ 3
        ≤ (Nat.factorial (3 * m + 2 * n + 1) : ℝ) *
            ((3 * (m : ℝ) + 2 * (n : ℝ) + 2) * (3 * (m : ℝ) + 2 * (n : ℝ) + 3) *
             (3 * (m : ℝ) + 2 * (n : ℝ) + 4)) := by gcongr
      _ = (Nat.factorial (3 * m + 2 * n + 4) : ℝ) := hstep.symm
      _ ≤ (Nat.factorial (3 * m + 4 * n + 4) : ℝ) := hmono'
  have hpoch2 : poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1) ≤
      3 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have hU : U t (m + n) ≤ 3 / (((m + n : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ) :=
      U_le_three_div_cbrt ht1 ht2 (m + n)
    refine le_trans hU ?_
    gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hPfac : |Ppoly n m t| * ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) /
      (Nat.factorial (3 * m + 4 * n + 4) : ℝ)) ≤ 300 * ((n : ℝ) + 1) ^ 3 := by
    calc |Ppoly n m t| * ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) /
          (Nat.factorial (3 * m + 4 * n + 4) : ℝ))
        ≤ (300 * ((n : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ 3) * (1 / ((m : ℝ) + 1) ^ 3) :=
          mul_le_mul hP hfac_le (by positivity) (by positivity)
      _ = 300 * ((n : ℝ) + 1) ^ 3 := by field_simp
  have hrew : (1 / 3 : ℝ) ^ n / 6 * |Ppoly n m t| *
      ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial (3 * m + 4 * n + 4) : ℝ)) *
      (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1)) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) =
      ((1 / 3 : ℝ) ^ n / 6 * (Nat.factorial (2 * n) : ℝ) *
        (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1))) *
      (|Ppoly n m t| * ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) /
        (Nat.factorial (3 * m + 4 * n + 4) : ℝ))) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1)) := by ring
  rw [hrew]
  have hpref_nn : 0 ≤ (1 / 3 : ℝ) ^ n / 6 * (Nat.factorial (2 * n) : ℝ) *
      (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1)) :=
    mul_nonneg (by positivity) (div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) (n + 1)).le)
  calc ((1 / 3 : ℝ) ^ n / 6 * (Nat.factorial (2 * n) : ℝ) *
        (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1))) *
      (|Ppoly n m t| * ((Nat.factorial (3 * m + 2 * n + 1) : ℝ) /
        (Nat.factorial (3 * m + 4 * n + 4) : ℝ))) *
      (poch (1 + t) (m + n) / poch (2 / 3 - t) (m + n + 1))
      ≤ ((1 / 3 : ℝ) ^ n / 6 * (Nat.factorial (2 * n) : ℝ) *
          (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1))) *
        (300 * ((n : ℝ) + 1) ^ 3) * (3 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPfac hpref_nn) hpoch2
          (div_nonneg (poch_pos (by linarith) (m + n)).le (poch_pos (by linarith) (m + n + 1)).le)
          (by positivity)
    _ = C * (1 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) := by dsimp [C]; ring

/-- Main WZ summation theorem: for `|t| ≤ 1/10`, `HasSum (fun n => Gtilde n 0 t) (-(∑' m, Ftilde 0 m t))`. -/
private lemma hasSum_Gtilde_zero {t : ℝ} (ht1 : -1 / 10 ≤ t) (ht2 : t ≤ 1 / 10) :
    HasSum (fun n : ℕ => Gtilde n 0 t) (-(∑' m : ℕ, Ftilde 0 m t)) := by
  -- Step 1: for each `n`, `Gtilde n 0 t = ∑' m, Ftilde (n + 1) m t - ∑' m, Ftilde n m t`
  have hrow : ∀ n : ℕ, Gtilde n 0 t =
      (∑' m : ℕ, Ftilde (n + 1) m t) - (∑' m : ℕ, Ftilde n m t) := by
    intro n
    have hsum1 := summable_Ftilde ht1 ht2 (n + 1)
    have hsum0 := summable_Ftilde ht1 ht2 n
    have hdiff : HasSum (fun m : ℕ => Ftilde (n + 1) m t - Ftilde n m t)
        ((∑' m : ℕ, Ftilde (n + 1) m t) - (∑' m : ℕ, Ftilde n m t)) :=
      hsum1.hasSum.sub hsum0.hasSum
    have htele : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (Ftilde (n + 1) m t - Ftilde n m t))
        atTop (𝓝 (Gtilde n 0 t)) := by
      have heq : ∀ M : ℕ, ∑ m ∈ Finset.range M, (Ftilde (n + 1) m t - Ftilde n m t) =
          Gtilde n 0 t - Gtilde n M t := by
        intro M
        have h1 : ∀ m, Ftilde (n + 1) m t - Ftilde n m t = -(Gtilde n (m + 1) t - Gtilde n m t) := by
          intro m; linarith [Ftilde_sub_eq_Gtilde_sub ht1 ht2 n m]
        simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_range_sub (fun m => Gtilde n m t) M]
        ring
      simp_rw [heq]
      simpa using tendsto_const_nhds.sub (tendsto_Gtilde_m ht1 ht2 n)
    exact tendsto_nhds_unique htele hdiff.tendsto_sum_nat
  -- Step 2: `∑' m, Ftilde N m t → 0` as `N → ∞`
  have hcol_lim : Tendsto (fun N : ℕ => ∑' m : ℕ, Ftilde N m t) atTop (𝓝 0) := by
    let S43 : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)
    have h0 : Tendsto (fun N : ℕ => (6 * S43) * (1 / 6 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).const_mul (6 * S43)
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) h0
    rw [Real.norm_eq_abs]
    have hsum := summable_Ftilde ht1 ht2 N
    calc |∑' m : ℕ, Ftilde N m t|
        ≤ ∑' m : ℕ, |Ftilde N m t| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' m : ℕ, (6 * (1 / 6 : ℝ) ^ N) * (1 / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) :=
          Summable.tsum_le_tsum (fun m => abs_Ftilde_le ht1 ht2 N m) hsum.abs
            (summable_rpow_neg_four_thirds.mul_left _)
      _ = (6 * S43) * (1 / 6 : ℝ) ^ N := by rw [tsum_mul_left]; dsimp [S43]; ring
  -- Step 3: `Gtilde n 0 t` is summable (since it decays exponentially in `n`)
  have hsum_G : Summable (fun n : ℕ => Gtilde n 0 t) := by
    have hS : Summable (fun n : ℕ => (6 * (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ))) *
        ((1 / 6 : ℝ) ^ (n + 1) + (1 / 6 : ℝ) ^ n)) := by
      have hg : Summable (fun n : ℕ => (1 / 6 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((hg.comp_injective Nat.succ_injective).add hg).mul_left _
    refine Summable.of_norm_bounded hS (fun n => ?_)
    rw [Real.norm_eq_abs, hrow n]
    have hb : ∀ k : ℕ, |∑' m : ℕ, Ftilde k m t| ≤
        6 * (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) * (1 / 6 : ℝ) ^ k := by
      intro k
      have hk := summable_Ftilde ht1 ht2 k
      calc |∑' m : ℕ, Ftilde k m t|
          ≤ ∑' m : ℕ, |Ftilde k m t| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hk.norm
        _ ≤ ∑' m : ℕ, (6 * (1 / 6 : ℝ) ^ k) * (1 / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) :=
            Summable.tsum_le_tsum (fun m => abs_Ftilde_le ht1 ht2 k m) hk.abs
              (summable_rpow_neg_four_thirds.mul_left _)
        _ = 6 * (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) * (1 / 6 : ℝ) ^ k := by
            rw [tsum_mul_left]; ring
    calc |(∑' m : ℕ, Ftilde (n + 1) m t) - (∑' m : ℕ, Ftilde n m t)|
        ≤ |∑' m : ℕ, Ftilde (n + 1) m t| + |∑' m : ℕ, Ftilde n m t| := abs_sub _ _
      _ ≤ 6 * (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) * (1 / 6 : ℝ) ^ (n + 1) +
          6 * (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (4 / 3 : ℝ)) * (1 / 6 : ℝ) ^ n :=
          add_le_add (hb (n + 1)) (hb n)
      _ = _ := by ring
  -- Step 4: telescope partial sums `∑ n ∈ range N, Gtilde n 0 t`
  rw [hsum_G.hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, Gtilde n 0 t =
      (∑' m : ℕ, Ftilde N m t) - (∑' m : ℕ, Ftilde 0 m t) := by
    intro N
    simp_rw [hrow]
    exact Finset.sum_range_sub (fun n => ∑' m : ℕ, Ftilde n m t) N
  simp_rw [hpart]
  simpa using hcol_lim.sub_const (∑' m : ℕ, Ftilde 0 m t)

/-- Combined master identity for `t ∈ (0, 1/10]`. -/
private lemma tsum_Gtilde_eq_rhs_pos {t : ℝ} (ht1 : 0 < t) (ht2 : t ≤ 1 / 10) :
    ∑' n : ℕ, Gtilde n 0 t =
      (1 / 2 : ℝ) * ∑' j : ℕ,
        (1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t)) -
         1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t))) := by
  have h1 := (hasSum_Gtilde_zero (by linarith) ht2).tsum_eq
  have hF0 : ∀ m : ℕ, -Ftilde 0 m t = Tterm t m / (18 * t) := by
    intro m
    unfold Ftilde Tterm U
    simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, poch_zero, div_one]
    have hfac : (Nat.factorial (3 * m + 3) : ℝ) =
        (Nat.factorial (3 * m + 1) : ℝ) * ((3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 3)) := by
      rw [show 3 * m + 3 = (3 * m + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have hfa : (Nat.factorial (3 * m + 1) : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 / 3 = (3 * (m : ℝ) + 2) / 3 := by ring
    rw [hm2]
    field_simp [hfa, h1, h2, h3, ht1.ne']
    ring
  rw [h1, ← tsum_neg]
  simp_rw [hF0, tsum_div_const]
  change Tsum t / (18 * t) = _
  rw [Tsum_eq_tsum_rhs ht1 ht2]
  field_simp [ht1.ne']
  ring

/-!
## Section 4: Termwise differentiation at `t = 0` & Proof of `OMA.S_mo_456444.main`
-/

private lemma poch_one (n : ℕ) : poch (1 : ℝ) n = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [poch_succ, ih, Nat.factorial_succ]
    push_cast; ring

private lemma poch_third_mul_two_thirds (n : ℕ) :
    poch (1 / 3 : ℝ) (n + 1) * poch (2 / 3 : ℝ) (n + 1) * (Nat.factorial n : ℝ) =
      (Nat.factorial (3 * n + 2) : ℝ) / (3 : ℝ) ^ (3 * n + 2) := by
  induction n with
  | zero =>
    simp only [poch_succ, poch_zero, Nat.cast_zero, add_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, mul_one, mul_zero, zero_add]
    norm_num [Nat.factorial]
  | succ n ih =>
    rw [poch_succ (1 / 3 : ℝ) (n + 1), poch_succ (2 / 3 : ℝ) (n + 1), Nat.factorial_succ]
    have hfac : (Nat.factorial (3 * (n + 1) + 2) : ℝ) =
        (Nat.factorial (3 * n + 2) : ℝ) *
          ((3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5)) := by
      rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpow : (3 : ℝ) ^ (3 * (n + 1) + 2) = (3 : ℝ) ^ (3 * n + 2) * 27 := by
      rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega, pow_add]; norm_num
    rw [hfac, hpow]; push_cast
    calc (poch (1 / 3 : ℝ) (n + 1) * (1 / 3 + ((n : ℝ) + 1))) *
          (poch (2 / 3 : ℝ) (n + 1) * (2 / 3 + ((n : ℝ) + 1))) *
          (((n : ℝ) + 1) * (Nat.factorial n : ℝ))
        = (poch (1 / 3 : ℝ) (n + 1) * poch (2 / 3 : ℝ) (n + 1) * (Nat.factorial n : ℝ)) *
            ((1 / 3 + ((n : ℝ) + 1)) * (2 / 3 + ((n : ℝ) + 1)) * ((n : ℝ) + 1)) := by
          push_cast; ring
      _ = ((Nat.factorial (3 * n + 2) : ℝ) / (3 : ℝ) ^ (3 * n + 2)) *
            ((1 / 3 + ((n : ℝ) + 1)) * (2 / 3 + ((n : ℝ) + 1)) * ((n : ℝ) + 1)) := by rw [ih]
      _ = (Nat.factorial (3 * n + 2) : ℝ) *
            ((3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5)) /
            ((3 : ℝ) ^ (3 * n + 2) * 27) := by
          have hp : (3 : ℝ) ^ (3 * n + 2) ≠ 0 := by positivity
          field_simp [hp]; ring

/-- Exact evaluation of `Gtilde n 0 0` in terms of `e (n + 1)`. -/
private lemma Gtilde_zero_zero (n : ℕ) :
    Gtilde n 0 0 =
      -(1 / 12 : ℝ) * (42 * ((n + 1 : ℕ) : ℝ) ^ 2 - 27 * ((n + 1 : ℕ) : ℝ) + 4) * e (n + 1) := by
  unfold Gtilde Ppoly e
  simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  rw [poch_one n]
  have hP : (252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114) / 9 =
      (2 / 3 : ℝ) * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) := by ring
  rw [hP]
  have hpoch := poch_third_mul_two_thirds n
  have hp1 : poch (1 / 3 : ℝ) (n + 1) ≠ 0 := poch_ne_zero_of_pos (by norm_num) _
  have hp2 : poch (2 / 3 : ℝ) (n + 1) ≠ 0 := poch_ne_zero_of_pos (by norm_num) _
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h3p : (3 : ℝ) ^ (3 * n + 2) ≠ 0 := by positivity
  have hpoch_eq : poch (1 / 3 : ℝ) (n + 1) * poch (2 / 3 : ℝ) (n + 1) =
      (Nat.factorial (3 * n + 2) : ℝ) / ((3 : ℝ) ^ (3 * n + 2) * (Nat.factorial n : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero h3p hfn)]
    have := congr_arg (· * (3 : ℝ) ^ (3 * n + 2)) hpoch
    field_simp [h3p] at this
    linarith
  -- Express binomial coefficients in terms of factorials
  set k := n + 1
  have hc2 : (((2 * k).choose k : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) =
      (Nat.factorial (2 * k) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, mul_assoc] at h
    exact_mod_cast h
  have hc3 : (((3 * k).choose k : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (2 * k) : ℝ)) =
      (Nat.factorial (3 * k) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    rw [show 3 * k - k = 2 * k by omega, mul_assoc] at h
    exact_mod_cast h
  have hc4 : (((4 * k).choose (2 * k) : ℕ) : ℝ) * ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ)) =
      (Nat.factorial (4 * k) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 4 * k by omega)
    rw [show 4 * k - 2 * k = 2 * k by omega, mul_assoc] at h
    exact_mod_cast h
  have hc2_pos : (0 : ℝ) < ((2 * k).choose k : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc3_pos : (0 : ℝ) < ((3 * k).choose k : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc4_pos : (0 : ℝ) < ((4 * k).choose (2 * k) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hfk_eq : (Nat.factorial k : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
    simp only [k, Nat.factorial_succ]; push_cast; ring
  have hf2k_eq : (Nat.factorial (2 * k) : ℝ) = (2 * ((n : ℝ) + 1)) * (Nat.factorial (2 * n + 1) : ℝ) := by
    rw [show 2 * k = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf2n1_eq : (Nat.factorial (2 * n + 1) : ℝ) = (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3k_eq : (Nat.factorial (3 * k) : ℝ) = (3 * ((n : ℝ) + 1)) * (Nat.factorial (3 * n + 2) : ℝ) := by
    rw [show 3 * k = (3 * n + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf4k_eq : 4 * k = 4 * n + 4 := by omega
  have hpow9 : (-9 : ℝ) ^ k = -((-1 : ℝ) ^ n) * (3 : ℝ) ^ (2 * n + 2) := by
    simp only [k]
    rw [pow_succ, show (-9 : ℝ) = (-1 : ℝ) * (3 : ℝ) ^ 2 by norm_num, mul_pow, ← pow_mul]
    rw [show 2 * n + 2 = 2 * n + 2 by rfl, pow_add]; ring
  have hpow3 : (1 / 3 : ℝ) ^ n * (3 : ℝ) ^ (3 * n + 2) = (3 : ℝ) ^ (2 * n + 2) := by
    rw [one_div, inv_pow, show 3 * n + 2 = n + (2 * n + 2) by omega, pow_add]
    field_simp
  -- Clear denominators
  have hden_e : ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
      (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) ≠ 0 := by
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by simp only [k]; push_cast; linarith
    positivity
  have hf4_ne : (Nat.factorial (4 * n + 4) : ℝ) ≠ 0 := by positivity
  have hf3_ne : (Nat.factorial (3 * n + 2) : ℝ) ≠ 0 := by positivity
  have hchoose_prod : (((2 * k).choose k : ℕ) : ℝ) * (((3 * k).choose k : ℕ) : ℝ) *
      (((4 * k).choose (2 * k) : ℕ) : ℝ) *
      ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) =
      (Nat.factorial (2 * k) : ℝ) * (Nat.factorial (3 * k) : ℝ) * (Nat.factorial (4 * k) : ℝ) := by
    calc (((2 * k).choose k : ℕ) : ℝ) * (((3 * k).choose k : ℕ) : ℝ) *
          (((4 * k).choose (2 * k) : ℕ) : ℝ) *
          ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3)
        = ((((2 * k).choose k : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial k : ℝ))) *
          ((((3 * k).choose k : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (2 * k) : ℝ))) *
          ((((4 * k).choose (2 * k) : ℕ) : ℝ) * ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ))) := by ring
      _ = (Nat.factorial (2 * k) : ℝ) * (Nat.factorial (3 * k) : ℝ) * (Nat.factorial (4 * k) : ℝ) := by
          rw [hc2, hc3, hc4]
  have hLHS : (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
      (2 / 3 * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4)) *
      ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ)) *
      ((Nat.factorial n : ℝ) / poch (1 / 3 : ℝ) (n + 1)) *
      ((Nat.factorial n : ℝ) / poch (2 / 3 : ℝ) (n + 1)) =
      ((-1 : ℝ) ^ n * (3 : ℝ) ^ (2 * n + 2) / 9) * ((n : ℝ) + 1) *
      (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
      ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
        ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ))) := by
    have hpp : poch (1 / 3 : ℝ) (n + 1) * poch (2 / 3 : ℝ) (n + 1) ≠ 0 := mul_ne_zero hp1 hp2
    calc (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
          (2 / 3 * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4)) *
          ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ)) *
          ((Nat.factorial n : ℝ) / poch (1 / 3 : ℝ) (n + 1)) *
          ((Nat.factorial n : ℝ) / poch (2 / 3 : ℝ) (n + 1))
        = (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 9 * ((n : ℝ) + 1) *
          (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
          ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 2 /
            ((Nat.factorial (4 * n + 4) : ℝ) * (poch (1 / 3 : ℝ) (n + 1) * poch (2 / 3 : ℝ) (n + 1)))) := by
          field_simp [hp1, hp2, hf4_ne]; ring
      _ = (-1 : ℝ) ^ n * ((1 / 3 : ℝ) ^ n * (3 : ℝ) ^ (3 * n + 2)) / 9 * ((n : ℝ) + 1) *
          (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
          ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
            ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ))) := by
          rw [hpoch_eq]; field_simp [hf4_ne, hf3_ne, h3p, hfn]
      _ = _ := by rw [hpow3]
  rw [hLHS]
  -- Now compare with RHS by multiplying both sides by the denominator of `e k` and `(k!)^3 * (2k)!^3`
  have hRHS_eq : -(1 / 12 : ℝ) * (42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) *
      ((-9 : ℝ) ^ k / ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
        (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ))) =
      ((-1 : ℝ) ^ n * (3 : ℝ) ^ (2 * n + 2) / 9) * ((n : ℝ) + 1) *
      (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
      ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
        ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ))) := by
    rw [hpow9]
    have hfk_ne : (Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3 ≠ 0 := by positivity
    apply mul_right_cancel₀ hfk_ne
    have hdenom_mul : ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
        (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) *
        ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) =
        (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
        ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (3 * k) : ℝ) * (Nat.factorial (4 * k) : ℝ)) := by
      push_cast; linear_combination (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) * hchoose_prod
    have h1 : (-(1 / 12 : ℝ) * (42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) *
        (-((-1 : ℝ) ^ n) * (3 : ℝ) ^ (2 * n + 2) / ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)))) *
        ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) *
        ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) =
        (((-1 : ℝ) ^ n * (3 : ℝ) ^ (2 * n + 2) / 9) * ((n : ℝ) + 1) *
        (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
        ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
          ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ)))) *
        ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) *
        ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) := by
      rw [show (-(1 / 12 : ℝ) * (42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) *
            (-((-1 : ℝ) ^ n) * (3 : ℝ) ^ (2 * n + 2) / ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
              (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)))) *
            ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) *
            ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
              (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) =
          (-(1 / 12 : ℝ) * (42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) *
            (-((-1 : ℝ) ^ n) * (3 : ℝ) ^ (2 * n + 2))) *
            ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have h2k1_ne : 2 * (k : ℝ) - 1 ≠ 0 := by simp only [k]; push_cast; linarith
        field_simp [hden_e, hk_ne, h2k1_ne]
        rw [show (k : ℝ) * 2 - 1 = 2 * (k : ℝ) - 1 by ring, mul_div_cancel_right₀ _ h2k1_ne]]
      rw [show (((-1 : ℝ) ^ n * (3 : ℝ) ^ (2 * n + 2) / 9) * ((n : ℝ) + 1) *
            (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
            ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
              ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ)))) *
            ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3) *
            ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
              (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) =
          (((-1 : ℝ) ^ n * (3 : ℝ) ^ (2 * n + 2) / 9) * ((n : ℝ) + 1) *
            (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
            ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial n : ℝ) ^ 3 /
              ((Nat.factorial (4 * n + 4) : ℝ) * (Nat.factorial (3 * n + 2) : ℝ)))) *
            (((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
              (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) *
              ((Nat.factorial k : ℝ) ^ 3 * (Nat.factorial (2 * k) : ℝ) ^ 3)) by ring]
      rw [hdenom_mul, hf4k_eq, hf3k_eq, hfk_eq, hf2k_eq, hf2n1_eq]
      simp only [k]; push_cast
      field_simp [hf4_ne, hf3_ne]
      ring
    exact mul_right_cancel₀ hden_e h1
  exact hRHS_eq.symm

/-- Derivative of `t ↦ poch (a + c * t) k` using its logarithmic derivative. -/
private lemma hasDerivAt_poch (a c : ℝ) (k : ℕ) {t : ℝ}
    (hpos : ∀ j ∈ Finset.range k, a + c * t + (j : ℝ) ≠ 0) :
    HasDerivAt (fun x : ℝ => poch (a + c * x) k)
      (poch (a + c * t) k * ∑ j ∈ Finset.range k, c / (a + c * t + (j : ℝ))) t := by
  induction k with
  | zero =>
    simp [poch_zero, hasDerivAt_const]
  | succ k ih =>
    have hpos_k : ∀ j ∈ Finset.range k, a + c * t + (j : ℝ) ≠ 0 :=
      fun j hj => hpos j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hlast : a + c * t + (k : ℝ) ≠ 0 := hpos k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hd_k := ih hpos_k
    have hd_last : HasDerivAt (fun x : ℝ => a + c * x + (k : ℝ)) c t := by
      simpa using ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul c)).add_const (k : ℝ)
    have hmul := hd_k.mul hd_last
    have hfn : (fun x : ℝ => poch (a + c * x) (k + 1)) =
        (fun x : ℝ => poch (a + c * x) k * (a + c * x + (k : ℝ))) := by
      ext x; exact poch_succ (a + c * x) k
    rw [hfn]
    refine hmul.congr_deriv ?_
    rw [poch_succ, Finset.sum_range_succ, mul_add]
    field_simp [hlast]

/-- Harmonic sum identity: `∑ j < n, (-3/(j+1) + 1/(j+1)) + ∑ j < n+1, (1/(j+1/3) + 1/(j+2/3)) = 3 * (H_{3n+2} - H_n)`. -/
private lemma log_deriv_sum_eq_harmonic (n : ℕ) :
    (∑ j ∈ Finset.range n, (-3 : ℝ) / ((j : ℝ) + 1)) +
    (∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1 / 3)) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 2 / 3)) =
      3 * ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
      Finset.range_one, Finset.sum_singleton, mul_zero, harmonic_zero, Rat.cast_zero, sub_zero]
    norm_num [harmonic_succ, harmonic_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
    have h3 : 3 * (n + 1) + 2 = (3 * n + 2) + 3 := by omega
    rw [h3, harmonic_succ (3 * n + 2 + 2), harmonic_succ (3 * n + 2 + 1), harmonic_succ (3 * n + 2), harmonic_succ n]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 / 3 ≠ 0 := by positivity
    have h3' : (n : ℝ) + 1 + 2 / 3 ≠ 0 := by positivity
    have h4 : 3 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 3 * (n : ℝ) + 4 ≠ 0 := by positivity
    have h6 : 3 * (n : ℝ) + 5 ≠ 0 := by positivity
    have hstep : (-3 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) +
        1 / ((n : ℝ) + 1 + 1 / 3) + 1 / ((n : ℝ) + 1 + 2 / 3) =
        3 * (((3 * (n : ℝ) + 2 + 1)⁻¹ + (3 * (n : ℝ) + 2 + 1 + 1)⁻¹ + (3 * (n : ℝ) + 2 + 2 + 1)⁻¹) -
          ((n : ℝ) + 1)⁻¹) := by
      rw [show 3 * (n : ℝ) + 2 + 1 = 3 * (n : ℝ) + 3 by ring,
        show 3 * (n : ℝ) + 3 + 1 = 3 * (n : ℝ) + 4 by ring,
        show 3 * (n : ℝ) + 2 + 2 + 1 = 3 * (n : ℝ) + 5 by ring]
      field_simp [h1, h2, h3', h4, h5, h6]; ring
    linarith

/-- Explicit derivative of `t ↦ Gtilde n 0 t` on `Ioo (-1/10) (1/10)`. -/
private noncomputable def Gtilde_zero_deriv (n : ℕ) (t : ℝ) : ℝ :=
  let C : ℝ := (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
    ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ))
  let R : ℝ := (poch (1 - 3 * t) n * poch (1 + t) n) /
    (poch (1 / 3 - t) (n + 1) * poch (2 / 3 - t) (n + 1))
  let P' : ℝ := -(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9
  let L : ℝ :=
    (∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * t + (j : ℝ))) +
    (∑ j ∈ Finset.range n, (1 : ℝ) / (1 + t + (j : ℝ))) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - t + (j : ℝ))) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - t + (j : ℝ)))
  C * (P' * R + Ppoly n 0 t * (R * L))

private lemma hasDerivAt_Gtilde_zero (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10)) :
    HasDerivAt (fun x : ℝ => Gtilde n 0 x) (Gtilde_zero_deriv n t) t := by
  have ht1 : -1 / 10 < t := ht.1
  have ht2 : t < 1 / 10 := ht.2
  let C : ℝ := (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
    ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ))
  have hfn : (fun x : ℝ => Gtilde n 0 x) = fun x =>
      C * (Ppoly n 0 x *
        ((poch (1 - 3 * x) n * poch (1 + x) n) /
          (poch (1 / 3 - x) (n + 1) * poch (2 / 3 - x) (n + 1)))) := by
    ext x; unfold Gtilde; dsimp [C]; simp only [zero_add]; ring
  rw [hfn]
  have hd_P : HasDerivAt (fun x : ℝ => Ppoly n 0 x)
      (-(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9) t := by
    have hPfn : (fun x : ℝ => Ppoly n 0 x) = fun x =>
        (252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114) / 9 +
        (-(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9) * x := by
      ext x; unfold Ppoly; simp; ring
    rw [hPfn]
    have h := ((hasDerivAt_id t).const_mul (-(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9)).const_add
      ((252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114) / 9)
    simpa using h
  have hd1 : HasDerivAt (fun x : ℝ => poch (1 - 3 * x) n)
      (poch (1 - 3 * t) n * ∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * t + (j : ℝ))) t := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      hasDerivAt_poch 1 (-3) n (t := t) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hd2 : HasDerivAt (fun x : ℝ => poch (1 + x) n)
      (poch (1 + t) n * ∑ j ∈ Finset.range n, (1 : ℝ) / (1 + t + (j : ℝ))) t := by
    simpa only [one_mul] using
      hasDerivAt_poch 1 1 n (t := t) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hd3 : HasDerivAt (fun x : ℝ => poch (1 / 3 - x) (n + 1))
      (poch (1 / 3 - t) (n + 1) * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) / (1 / 3 - t + (j : ℝ))) t := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      hasDerivAt_poch (1 / 3) (-1) (n + 1) (t := t) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hd4 : HasDerivAt (fun x : ℝ => poch (2 / 3 - x) (n + 1))
      (poch (2 / 3 - t) (n + 1) * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) / (2 / 3 - t + (j : ℝ))) t := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      hasDerivAt_poch (2 / 3) (-1) (n + 1) (t := t) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hnum := hd1.mul hd2
  have hden := hd3.mul hd4
  have hden_ne : poch (1 / 3 - t) (n + 1) * poch (2 / 3 - t) (n + 1) ≠ 0 :=
    mul_ne_zero (poch_ne_zero_of_pos (by linarith) _) (poch_ne_zero_of_pos (by linarith) _)
  have hR := hnum.div hden hden_ne
  have htot := (hd_P.mul hR).const_mul C
  refine htot.congr_deriv ?_
  unfold Gtilde_zero_deriv
  dsimp only [C]
  have hneg3 : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) / (1 / 3 - t + (j : ℝ))) =
      -(∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - t + (j : ℝ))) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
  have hneg4 : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) / (2 / 3 - t + (j : ℝ))) =
      -(∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - t + (j : ℝ))) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [hneg3, hneg4]
  have hp3 : poch (1 / 3 - t) (n + 1) ≠ 0 := poch_ne_zero_of_pos (by linarith) _
  have hp4 : poch (2 / 3 - t) (n + 1) ≠ 0 := poch_ne_zero_of_pos (by linarith) _
  field_simp [hp3, hp4]
  ring

/-- Uniform summable bound on `|Gtilde_zero_deriv n t|` for `t ∈ Ioo (-1/10) (1/10)`. -/
private lemma norm_Gtilde_zero_deriv_le (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10)) :
    ‖Gtilde_zero_deriv n t‖ ≤ 2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n := by
  have ht1 : -1 / 10 ≤ t := ht.1.le
  have ht2 : t ≤ 1 / 10 := ht.2.le
  rw [Real.norm_eq_abs]
  unfold Gtilde_zero_deriv
  set C : ℝ := (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
    ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ))
  set R : ℝ := (poch (1 - 3 * t) n * poch (1 + t) n) /
    (poch (1 / 3 - t) (n + 1) * poch (2 / 3 - t) (n + 1))
  set P' : ℝ := -(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9
  set L : ℝ :=
    (∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * t + (j : ℝ))) +
    (∑ j ∈ Finset.range n, (1 : ℝ) / (1 + t + (j : ℝ))) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - t + (j : ℝ))) +
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - t + (j : ℝ)))
  have hC_le : |C| ≤ (1 / 12 : ℝ) ^ n := by
    dsimp [C]
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ n),
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (by positivity)]
    have hfac_mono : (Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
        (Nat.factorial (4 * n + 4) : ℝ) ≤ (1 / 4 : ℝ) ^ n := by
      have h1 := factorial_ratio_le_quarter_pow (2 * n + 1) n (by omega)
      have hfle : (Nat.factorial ((2 * n + 1) + 2 * n) : ℝ) ≤ (Nat.factorial (4 * n + 4) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      refine le_trans ?_ h1
      gcongr
    have hpow : (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 12 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    calc (1 / 3 : ℝ) ^ n / 6 * ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) /
          (Nat.factorial (4 * n + 4) : ℝ))
        ≤ (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
          have h6 : (1 / 3 : ℝ) ^ n / 6 ≤ (1 / 3 : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n by positivity]
          exact mul_le_mul h6 hfac_mono (by positivity) (by positivity)
      _ = (1 / 12 : ℝ) ^ n := hpow
  have hR_le : |R| ≤ 100 * (2 : ℝ) ^ n := by
    dsimp [R]
    rw [abs_of_pos (div_pos (mul_pos (poch_pos (by linarith) n) (poch_pos (by linarith) n))
      (mul_pos (poch_pos (by linarith) (n + 1)) (poch_pos (by linarith) (n + 1))))]
    have h1 : poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1) ≤ 30 * (2 : ℝ) ^ n := by
      rw [poch_succ (1 / 3 - t) n, ← div_div]
      have hle := poch_one_sub_three_t_div_le ht1 ht2 n
      have hd : (1 / 5 : ℝ) ≤ 1 / 3 - t + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [div_le_iff₀ (by linarith)]
      calc poch (1 - 3 * t) n / poch (1 / 3 - t) n ≤ 6 * (2 : ℝ) ^ n := hle
        _ = 30 * (2 : ℝ) ^ n * (1 / 5 : ℝ) := by ring
        _ ≤ 30 * (2 : ℝ) ^ n * (1 / 3 - t + (n : ℝ)) := mul_le_mul_of_nonneg_left hd (by positivity)
    have h2 : poch (1 + t) n / poch (2 / 3 - t) (n + 1) ≤ 3 := by
      have hU := U_le_three_div_cbrt ht1 ht2 n
      refine le_trans hU ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
      linarith
    calc poch (1 - 3 * t) n * poch (1 + t) n /
          (poch (1 / 3 - t) (n + 1) * poch (2 / 3 - t) (n + 1))
        = (poch (1 - 3 * t) n / poch (1 / 3 - t) (n + 1)) *
          (poch (1 + t) n / poch (2 / 3 - t) (n + 1)) := by ring
      _ ≤ (30 * (2 : ℝ) ^ n) * 3 :=
          mul_le_mul h1 h2 (div_nonneg (poch_pos (by linarith) n).le (poch_pos (by linarith) _).le)
            (by positivity)
      _ ≤ 100 * (2 : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hP_le : |Ppoly n 0 t| ≤ 300 * ((n : ℝ) + 1) ^ 3 := by
    unfold Ppoly
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, add_zero, zero_add]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9), div_le_iff₀ (by norm_num)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ht_abs : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1 : |252 * (n : ℝ) ^ 3 + 594 * (n : ℝ) ^ 2 + 456 * (n : ℝ) + 114| ≤
        2000 * ((n : ℝ) + 1) ^ 3 := by
      rw [abs_of_pos (by positivity)]
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]
    have h2 : |t * (180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)| ≤ 700 * ((n : ℝ) + 1) ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)]
      have h20 : 180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126 ≤ 700 * ((n : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]
      calc |t| * (180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126)
          ≤ 1 * (700 * ((n : ℝ) + 1) ^ 3) := mul_le_mul ht_abs h20 (by positivity) (by norm_num)
        _ = 700 * ((n : ℝ) + 1) ^ 3 := one_mul _
    exact le_trans (abs_sub _ _) (by linarith)
  have hP'_le : |P'| ≤ 100 * ((n : ℝ) + 1) ^ 3 := by
    dsimp [P']
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 9),
      div_le_iff₀ (by norm_num)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]
  have hL_le : |L| ≤ 20 * ((n : ℝ) + 1) := by
    dsimp [L]
    have hs1 : |∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * t + (j : ℝ))| ≤ 5 * (n : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j ∈ Finset.range n, |(-3 : ℝ) / (1 - 3 * t + (j : ℝ))| ≤
          ∑ _j ∈ Finset.range n, (5 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
          div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa [mul_comm] using hle
    have hs2 : |∑ j ∈ Finset.range n, (1 : ℝ) / (1 + t + (j : ℝ))| ≤ 2 * (n : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j ∈ Finset.range n, |(1 : ℝ) / (1 + t + (j : ℝ))| ≤
          ∑ _j ∈ Finset.range n, (2 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_div, abs_one, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
          div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa [mul_comm] using hle
    have hs3 : |∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - t + (j : ℝ))| ≤ 5 * ((n : ℝ) + 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j ∈ Finset.range (n + 1), |(1 : ℝ) / (1 / 3 - t + (j : ℝ))| ≤
          ∑ _j ∈ Finset.range (n + 1), (5 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_div, abs_one, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
          div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hle
    have hs4 : |∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - t + (j : ℝ))| ≤ 5 * ((n : ℝ) + 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j ∈ Finset.range (n + 1), |(1 : ℝ) / (2 / 3 - t + (j : ℝ))| ≤
          ∑ _j ∈ Finset.range (n + 1), (5 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_div, abs_one, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
          div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hle
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)) le_rfl) ?_
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_mul]
  have hinner : |P' * R + Ppoly n 0 t * (R * L)| ≤ 2000000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n := by
    have h1 : |P' * R| ≤ 10000 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ n := by
      rw [abs_mul]
      calc |P'| * |R| ≤ (100 * ((n : ℝ) + 1) ^ 3) * (100 * (2 : ℝ) ^ n) :=
            mul_le_mul hP'_le hR_le (abs_nonneg _) (by positivity)
        _ = 10000 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ n := by ring
    have h2 : |Ppoly n 0 t * (R * L)| ≤ 600000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n := by
      rw [abs_mul, abs_mul]
      calc |Ppoly n 0 t| * (|R| * |L|)
          ≤ (300 * ((n : ℝ) + 1) ^ 3) * ((100 * (2 : ℝ) ^ n) * (20 * ((n : ℝ) + 1))) :=
            mul_le_mul hP_le (mul_le_mul hR_le hL_le (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 600000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n := by ring
    have hn1 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 4 := by
      calc ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        _ = ((n : ℝ) + 1) ^ 4 := by ring
    have h1' : 10000 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ n ≤ 10000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 (by norm_num)) (by positivity)
    exact le_trans (abs_add_le _ _) (by
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n := by positivity
      linarith)
  have hpow : (1 / 12 : ℝ) ^ n * (2000000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n) =
      2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n := by
    have : (1 / 12 : ℝ) ^ n * (2 : ℝ) ^ n = (1 / 6 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc (1 / 12 : ℝ) ^ n * (2000000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n)
        = 2000000 * ((n : ℝ) + 1) ^ 4 * ((1 / 12 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      _ = 2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n := by rw [this]
  calc |C| * |P' * R + Ppoly n 0 t * (R * L)|
      ≤ (1 / 12 : ℝ) ^ n * (2000000 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ n) :=
        mul_le_mul hC_le hinner (abs_nonneg _) (by positivity)
    _ = 2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n := hpow

/-- Evaluation of `Gtilde_zero_deriv n 0` in terms of `e (n + 1)` and `harmonic`. -/
private lemma Gtilde_zero_deriv_at_zero (n : ℕ) :
    Gtilde_zero_deriv n 0 =
      -(1 / 4 : ℝ) * e (n + 1) *
        ((42 * ((n + 1 : ℕ) : ℝ) ^ 2 - 27 * ((n + 1 : ℕ) : ℝ) + 4) *
          ((harmonic (3 * n + 2) : ℝ) - harmonic n) - 10 * ((n + 1 : ℕ) : ℝ) + 3) := by
  have hG0 := Gtilde_zero_zero n
  unfold Gtilde_zero_deriv
  set C : ℝ := (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / 6 *
    ((Nat.factorial (2 * n + 1) : ℝ) * (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (4 * n + 4) : ℝ))
  set R : ℝ := (poch (1 - 3 * 0) n * poch (1 + 0) n) /
    (poch (1 / 3 - 0) (n + 1) * poch (2 / 3 - 0) (n + 1))
  have hCR : C * Ppoly n 0 0 * R = Gtilde n 0 0 := by
    unfold Gtilde; dsimp [C, R]; simp only [mul_zero, zero_add]; ring
  have hP0 : Ppoly n 0 0 = (2 / 3 : ℝ) * ((n : ℝ) + 1) *
      (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) := by
    unfold Ppoly; simp; ring
  have hP' : -(180 * (n : ℝ) ^ 2 + 306 * (n : ℝ) + 126) / 9 =
      -2 * ((n : ℝ) + 1) * (10 * ((n : ℝ) + 1) - 3) := by ring
  have hQne : 42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4 ≠ 0 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  have hCR_val : C * R = -(1 / 8 : ℝ) / ((n : ℝ) + 1) * e (n + 1) := by
    have h1 : C * R * Ppoly n 0 0 =
        -(1 / 12 : ℝ) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) * e (n + 1) := by
      have : C * R * Ppoly n 0 0 = C * Ppoly n 0 0 * R := by ring
      rw [this, hCR, hG0]; push_cast; rfl
    rw [hP0] at h1
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (2 / 3 : ℝ) * ((n : ℝ) + 1) *
        (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hn1) hQne
    apply mul_right_cancel₀ hfac_ne
    rw [h1]; field_simp [hn1]; ring
  have hL :
      (∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * 0 + (j : ℝ))) +
      (∑ j ∈ Finset.range n, (1 : ℝ) / (1 + 0 + (j : ℝ))) +
      (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - 0 + (j : ℝ))) +
      (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - 0 + (j : ℝ))) =
      3 * ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ)) := by
    convert log_deriv_sum_eq_harmonic n using 1
    have hs1 : (∑ j ∈ Finset.range n, (-3 : ℝ) / (1 - 3 * 0 + (j : ℝ))) =
        ∑ j ∈ Finset.range n, (-3 : ℝ) / ((j : ℝ) + 1) := by
      apply Finset.sum_congr rfl; intro j _; ring
    have hs2 : (∑ j ∈ Finset.range n, (1 : ℝ) / (1 + 0 + (j : ℝ))) =
        ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) := by
      apply Finset.sum_congr rfl; intro j _; ring
    have hs3 : (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 / 3 - 0 + (j : ℝ))) =
        ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1 / 3) := by
      apply Finset.sum_congr rfl; intro j _; ring
    have hs4 : (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 / 3 - 0 + (j : ℝ))) =
        ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 2 / 3) := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hs1, hs2, hs3, hs4]
  rw [hL, hP', hP0]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  calc C * (-2 * ((n : ℝ) + 1) * (10 * ((n : ℝ) + 1) - 3) * R +
        2 / 3 * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
          (R * (3 * ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ)))))
      = (C * R) * (-2 * ((n : ℝ) + 1) * (10 * ((n : ℝ) + 1) - 3) +
          2 * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
            ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ))) := by ring
    _ = (-(1 / 8 : ℝ) / ((n : ℝ) + 1) * e (n + 1)) *
          (-2 * ((n : ℝ) + 1) * (10 * ((n : ℝ) + 1) - 3) +
          2 * ((n : ℝ) + 1) * (42 * ((n : ℝ) + 1) ^ 2 - 27 * ((n : ℝ) + 1) + 4) *
            ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ))) := by rw [hCR_val]
    _ = -(1 / 4 : ℝ) * e (n + 1) *
          ((42 * ((n + 1 : ℕ) : ℝ) ^ 2 - 27 * ((n + 1 : ℕ) : ℝ) + 4) *
            ((harmonic (3 * n + 2) : ℝ) - (harmonic n : ℝ)) - 10 * ((n + 1 : ℕ) : ℝ) + 3) := by
          push_cast; field_simp [hn1]; ring

/-- Derivative of the RHS series at `t = 0`. -/
private lemma hasDerivAt_rhs_tsum :
    HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑' j : ℕ,
        (1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t)) -
         1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t))))
      ((3 / 2 : ℝ) * ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3)) 0 := by
  let g : ℕ → ℝ → ℝ := fun j t =>
    1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t)) -
    1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t))
  let g' : ℕ → ℝ → ℝ := fun j t =>
    3 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t) ^ 2) -
    3 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t) ^ 2)
  have hg : ∀ j y, y ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10) → HasDerivAt (g j) (g' j y) y := by
    intro j y hy
    have h1 : 3 * (j : ℝ) + 1 - 3 * y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
    have h2 : 3 * (j : ℝ) + 2 - 3 * y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
    have hj1 : 3 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : 3 * (j : ℝ) + 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ => (3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t))
        ((3 * (j : ℝ) + 1) * (-3)) y := by
      have := ((hasDerivAt_const y (3 * (j : ℝ) + 1)).sub ((hasDerivAt_id y).const_mul 3)).const_mul
        (3 * (j : ℝ) + 1)
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => (3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t))
        ((3 * (j : ℝ) + 2) * (-3)) y := by
      have := ((hasDerivAt_const y (3 * (j : ℝ) + 2)).sub ((hasDerivAt_id y).const_mul 3)).const_mul
        (3 * (j : ℝ) + 2)
      simpa using this
    have ha := (hasDerivAt_const y (1 : ℝ)).div hd1 (mul_ne_zero hj1 h1)
    have hb := (hasDerivAt_const y (1 : ℝ)).div hd2 (mul_ne_zero hj2 h2)
    refine (ha.sub hb).congr_deriv ?_
    dsimp [g']
    field_simp [hj1, hj2, h1, h2]
    ring
  have hg' : ∀ j y, y ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10) →
      ‖g' j y‖ ≤ 100 * (1 / ((j : ℝ) + 1) ^ 3) := by
    intro j y hy
    rw [Real.norm_eq_abs]
    dsimp [g']
    have h1p : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 1 - 3 * y := by
      linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
    have h2p : (7 / 10 : ℝ) * ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 2 - 3 * y := by
      linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
    have hj1 : ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hj2 : ((j : ℝ) + 1) ≤ 3 * (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have ha : |3 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * y) ^ 2)| ≤
        50 * (1 / ((j : ℝ) + 1) ^ 3) := by
      have hd : 0 < (3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * y) ^ 2 := by
        have : 0 < 3 * (j : ℝ) + 1 - 3 * y := by linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
        positivity
      rw [abs_of_pos (div_pos (by norm_num) hd), mul_one_div, div_le_div_iff₀ hd (by positivity)]
      have hsq : ((7 / 10 : ℝ) * ((j : ℝ) + 1)) ^ 2 ≤ (3 * (j : ℝ) + 1 - 3 * y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1p 2
      have hmul := mul_le_mul hj1 hsq (by positivity) (by positivity)
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) 3]
    have hb : |3 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * y) ^ 2)| ≤
        50 * (1 / ((j : ℝ) + 1) ^ 3) := by
      have hd : 0 < (3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * y) ^ 2 := by
        have : 0 < 3 * (j : ℝ) + 2 - 3 * y := by linarith [Nat.cast_nonneg (α := ℝ) j, hy.2]
        positivity
      rw [abs_of_pos (div_pos (by norm_num) hd), mul_one_div, div_le_div_iff₀ hd (by positivity)]
      have hsq : ((7 / 10 : ℝ) * ((j : ℝ) + 1)) ^ 2 ≤ (3 * (j : ℝ) + 2 - 3 * y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2p 2
      have hmul := mul_le_mul hj2 hsq (by positivity) (by positivity)
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) 3]
    exact le_trans (abs_sub _ _) (by linarith)
  have hg0 : Summable (fun j : ℕ => g j 0) := by
    have hsq : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine Summable.of_norm_bounded (hsq.mul_left 2) (fun j => ?_)
    rw [Real.norm_eq_abs]
    dsimp [g]
    simp only [mul_zero, sub_zero]
    have h1 : |1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1))| ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : |1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2))| ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact le_trans (abs_sub _ _) (by linarith)
  have htsum := hasDerivAt_tsum_of_isPreconnected (summable_nat_inv_cube_add_one.mul_left 100)
    isOpen_Ioo isPreconnected_Ioo hg hg' (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10))
    hg0 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10))
  have hmul := htsum.const_mul (1 / 2 : ℝ)
  refine hmul.congr_deriv ?_
  have hg'0 : (fun j : ℕ => g' j 0) =
      fun j : ℕ => 3 * (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3) := by
    ext j; dsimp [g']; simp only [mul_zero, sub_zero]; ring
  rw [hg'0, tsum_mul_left]
  ring

/-- Derivative of the LHS series `t ↦ ∑' n, Gtilde n 0 t` at `t = 0`. -/
private lemma hasDerivAt_lhs_tsum :
    HasDerivAt (fun t : ℝ => ∑' n : ℕ, Gtilde n 0 t) (∑' n : ℕ, Gtilde_zero_deriv n 0) 0 := by
  have hu : Summable (fun n : ℕ => 2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n) := by
      have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 4 * (1 / 6 : ℝ) ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)
      have hshift := (summable_nat_add_iff 1).mpr h0
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hshift.mul_left 6)
      push_cast; rw [pow_succ]; ring_nf; exact le_rfl
    simpa only [mul_assoc] using h1.mul_left 2000000
  have hg0 : Summable (fun n : ℕ => Gtilde n 0 0) :=
    (hasSum_Gtilde_zero (by norm_num) (by norm_num)).summable
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n _ hy => hasDerivAt_Gtilde_zero n hy)
    (fun n _ hy => norm_Gtilde_zero_deriv_le n hy)
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10))
    hg0
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10))

/-- Main theorem proving both identities of `mo-456444`. -/
private theorem main_proof :
    HasSum (fun k : ℕ => (42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) * e (k + 1))
      (-6 * K) ∧
    HasSum (fun k : ℕ => e (k + 1) *
        ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
          ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3))
      (-8 * Real.pi ^ 3 / (27 * Real.sqrt 3)) := by
  let Lfun : ℝ → ℝ := fun t => ∑' n : ℕ, Gtilde n 0 t
  let Rfun : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑' j : ℕ,
    (1 / ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) + 1 - 3 * t)) -
     1 / ((3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 2 - 3 * t)))
  have hLR_ev : Lfun =ᶠ[𝓝[>] (0 : ℝ)] Rfun := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 10) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with t ht
    exact tsum_Gtilde_eq_rhs_pos ht.1 ht.2.le
  have hdL : HasDerivAt Lfun (∑' n : ℕ, Gtilde_zero_deriv n 0) 0 := hasDerivAt_lhs_tsum
  have hdR : HasDerivAt Rfun
      ((3 / 2 : ℝ) * ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3)) 0 :=
    hasDerivAt_rhs_tsum
  -- Part 1: `Lfun 0 = Rfun 0` by right-continuity at `0`
  have h0_eq : Lfun 0 = Rfun 0 :=
    tendsto_nhds_unique (hdL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hdR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hLR_ev.symm)
  have hR0 : Rfun 0 = (1 / 2 : ℝ) * K := by
    dsimp [Rfun, K]
    congr 1; congr 1; ext j
    simp only [mul_zero, sub_zero, sq]
  -- Part 2: `deriv Lfun 0 = deriv Rfun 0` by equality on `𝓝[>] 0`
  have hd_eq : (∑' n : ℕ, Gtilde_zero_deriv n 0) =
      (3 / 2 : ℝ) * ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3) := by
    have hdL' : HasDerivWithinAt Lfun (∑' n : ℕ, Gtilde_zero_deriv n 0) (Set.Ici 0) 0 :=
      hdL.hasDerivWithinAt
    have hdR' : HasDerivWithinAt Rfun
        ((3 / 2 : ℝ) * ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 3 - 1 / (3 * (j : ℝ) + 2) ^ 3))
        (Set.Ici 0) 0 := hdR.hasDerivWithinAt
    have hLR_Ici : Lfun =ᶠ[𝓝[Set.Ici 0] (0 : ℝ)] Rfun := by
      have hIco : Set.Ico (0 : ℝ) (1 / 10) ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
        Ico_mem_nhdsGE (by norm_num)
      filter_upwards [hIco] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact h0_eq
      · exact tsum_Gtilde_eq_rhs_pos hpos ht.2.le
    have hdL_R := hdR'.congr_of_eventuallyEq hLR_Ici h0_eq
    rw [← hdL'.derivWithin (uniqueDiffWithinAt_Ici 0), hdL_R.derivWithin (uniqueDiffWithinAt_Ici 0)]
  constructor
  · -- Identity 1
    have hsum1 : HasSum (fun n : ℕ => Gtilde n 0 0) ((1 / 2 : ℝ) * K) := by
      have hs := (hasSum_Gtilde_zero (t := 0) (by norm_num) (by norm_num)).summable.hasSum
      rwa [show (∑' n : ℕ, Gtilde n 0 0) = Lfun 0 from rfl, h0_eq, hR0] at hs
    have hmul := hsum1.mul_left (-12 : ℝ)
    have hfun : (fun k : ℕ => (42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) * e (k + 1)) =
        (fun n : ℕ => -12 * Gtilde n 0 0) := by
      ext n; rw [Gtilde_zero_zero n]; ring
    have hval : (-6 * K : ℝ) = -12 * ((1 / 2 : ℝ) * K) := by ring
    rw [hfun, hval]; exact hmul
  · -- Identity 2
    have hsum_d : Summable (fun n : ℕ => Gtilde_zero_deriv n 0) := by
      have hu : Summable (fun n : ℕ => 2000000 * ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n) := by
        have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * (1 / 6 : ℝ) ^ n) := by
          have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 4 * (1 / 6 : ℝ) ^ n) :=
            summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)
          have hshift := (summable_nat_add_iff 1).mpr h0
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hshift.mul_left 6)
          push_cast; rw [pow_succ]; ring_nf; exact le_rfl
        simpa only [mul_assoc] using h1.mul_left 2000000
      exact Summable.of_norm_bounded hu (fun n => norm_Gtilde_zero_deriv_le n (by norm_num))
    have hsum2 : HasSum (fun n : ℕ => Gtilde_zero_deriv n 0)
        ((3 / 2 : ℝ) * (4 * π ^ 3 / (81 * √3))) := by
      have hs := hsum_d.hasSum
      rwa [hd_eq, tsum_L3_chi3] at hs
    have hmul := hsum2.mul_left (-4 : ℝ)
    have hfun : (fun k : ℕ => e (k + 1) *
          ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
            ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3)) =
        (fun n : ℕ => -4 * Gtilde_zero_deriv n 0) := by
      ext n; rw [Gtilde_zero_deriv_at_zero n]; ring
    have hval : (-8 * Real.pi ^ 3 / (27 * Real.sqrt 3)) =
        -4 * ((3 / 2 : ℝ) * (4 * π ^ 3 / (81 * √3))) := by ring
    rw [hfun, hval]; exact hmul

end OMA.S_mo_456444.Proof

theorem OMA.rootSolution_mo_456444 : type_of% @OMA.S_mo_456444.main :=
  OMA.S_mo_456444.Proof.main_proof


-- Step proof (proverF2r for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_mo_456444_R1.H2 :=
  OMA.rootSolution_mo_456444.2.tsum_eq
