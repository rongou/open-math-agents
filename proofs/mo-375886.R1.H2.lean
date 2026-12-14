import OMAReductions.R_mo_375886_R1

open scoped Real Topology BigOperators
open Complex Filter Metric Set

namespace MO375886

/-- Center of the Cauchy disk containing the interpolation segment `[1/3, 4/3] + 14i`. -/
noncomputable def c0 : ℂ := 5 / 6 + 14 * I

/-- Approximate location of the first nontrivial zeta zero on the critical line. -/
noncomputable def rho0 : ℂ := 1 / 2 + (14135 / 1000 : ℝ) * I

/-- Approximate value of `ζ'(rho0)`. -/
noncomputable def a0 : ℂ := (783 / 1000 : ℝ) + (125 / 1000 : ℝ) * I

/-- Order-3 Euler-Maclaurin approximation to `riemannZeta s` with cutoff `N`. -/
noncomputable def emZeta (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
    (s / 12) * (N : ℂ) ^ (-s - 1)

/-! ### Hole 1: Explicit Order-3 Euler-Maclaurin Formula for `riemannZeta` -/

/-- For `N ≥ 2`, `Re(s) > 0`, and `s ≠ 1`, the order-3 Euler-Maclaurin approximation `emZeta N s`
approximates `riemannZeta s` with explicit remainder bound
`‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 60 * ((N - 1) ^ (-(Re s + 2)) / (Re s + 2))`. -/
lemma euler_maclaurin_zeta (N : ℕ) (hN : 2 ≤ N) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - emZeta N s‖ ≤
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 60) * ((N - 1 : ℝ) ^ (-(s.re + 2)) / (s.re + 2)) := by
  -- Bernoulli kernel P3(t) = B3(t) / 6 = (t^3 - 3/2 t^2 + 1/2 t) / 6
  let P3 : ℝ → ℝ := fun t => (t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) / 6
  -- Individual Euler-Maclaurin remainder term on [n, n+1]
  let emTerm : ℕ → ℂ → ℂ := fun n z =>
    (n : ℂ) ^ (-z) + (1 / 2 : ℂ) * (((n : ℂ) + 1) ^ (-z) - (n : ℂ) ^ (-z)) +
      (z / 12) * (((n : ℂ) + 1) ^ (-z - 1) - (n : ℂ) ^ (-z - 1)) -
      ((n : ℂ) ^ (1 - z) - ((n : ℂ) + 1) ^ (1 - z)) / (z - 1)
  -- Step 1: Uniform bound |P3 t| ≤ 1/60 on [0, 1]
  have hP3_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P3 t| ≤ 1 / 60 := by
    intro t ht
    have h0 : 0 ≤ t := ht.1
    have h1 : t ≤ 1 := ht.2
    let u : ℝ := t - 1 / 2
    let v : ℝ := u ^ 2
    have hv0 : 0 ≤ v := sq_nonneg u
    have hv1 : v ≤ 1 / 4 := by
      have hu1 : -(1 / 2 : ℝ) ≤ u := by simp only [u]; linarith
      have hu2 : u ≤ 1 / 2 := by simp only [u]; linarith
      simp only [v]
      nlinarith
    have hsq : P3 t ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by
      have hid : P3 t ^ 2 = (1 / 36 : ℝ) * (1 / 432 - (v - 1 / 12) ^ 2 * (1 / 3 - v)) := by
        simp only [P3, v, u]
        ring
      rw [hid]
      have hnonneg : 0 ≤ (v - 1 / 12) ^ 2 * (1 / 3 - v) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  -- Step 2: Integral representation of emTerm n z via a single FTC on [0, 1]
  have hemTerm_eq_int : ∀ (n : ℕ), 1 ≤ n → ∀ (z : ℂ), z ≠ 1 →
      emTerm n z = -(z * (z + 1) * (z + 2)) *
        ∫ t in (0 : ℝ)..1, (P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3) := by
    intro n hn z hz1
    let P3' : ℝ → ℝ := fun t => t ^ 2 / 2 - t / 2 + 1 / 12
    let P3'' : ℝ → ℝ := fun t => t - 1 / 2
    let P3C : ℂ → ℂ := fun t => (t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) / 6
    let P3'C : ℂ → ℂ := fun t => t ^ 2 / 2 - t / 2 + 1 / 12
    let P3''C : ℂ → ℂ := fun t => t - 1 / 2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcpow_deriv : ∀ (w : ℂ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 →
        HasDerivAt (fun x : ℝ => ((n : ℂ) + (x : ℂ)) ^ w)
          (w * ((n : ℂ) + (t : ℂ)) ^ (w - 1)) t := by
      intro w t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hre : 0 < ((n : ℂ) + (t : ℂ)).re := by
        simp only [add_re, natCast_re, ofReal_re]
        linarith [ht.1]
      have hslit : (n : ℂ) + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hre)
      have h1 : HasDerivAt (fun y : ℂ => ((n : ℂ) + y) ^ w)
          (w * ((n : ℂ) + (t : ℂ)) ^ (w - 1)) (t : ℂ) := by
        have hadd : HasDerivAt (fun y : ℂ => (n : ℂ) + y) 1 (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_add (n : ℂ)
        simpa using hadd.cpow_const hslit
      exact h1.comp_ofReal
    have hP3_eq : ∀ t : ℝ, (P3 t : ℂ) = P3C (t : ℂ) := fun t => by simp [P3, P3C]
    have hP3'_eq : ∀ t : ℝ, (P3' t : ℂ) = P3'C (t : ℂ) := fun t => by simp [P3', P3'C]
    have hP3''_eq : ∀ t : ℝ, (P3'' t : ℂ) = P3''C (t : ℂ) := fun t => by simp [P3'', P3''C]
    have hP3_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (P3 x : ℂ)) (P3' t : ℂ) t := by
      intro t
      have hc : HasDerivAt P3C (P3'C (t : ℂ)) (t : ℂ) := by
        have h := (((hasDerivAt_pow 3 (t : ℂ)).sub
          ((hasDerivAt_pow 2 (t : ℂ)).const_mul (3 / 2 : ℂ))).add
          ((hasDerivAt_id (t : ℂ)).const_mul (1 / 2 : ℂ))).div_const (6 : ℂ)
        exact h.congr_deriv (by simp only [P3'C]; ring)
      have hfun : (fun x : ℝ => (P3 x : ℂ)) = (fun x : ℝ => P3C (x : ℂ)) := funext hP3_eq
      rw [hfun, hP3'_eq]
      exact hc.comp_ofReal
    have hP3'_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (P3' x : ℂ)) (P3'' t : ℂ) t := by
      intro t
      have hc : HasDerivAt P3'C (P3''C (t : ℂ)) (t : ℂ) := by
        have h := (((hasDerivAt_pow 2 (t : ℂ)).div_const (2 : ℂ)).sub
          ((hasDerivAt_id (t : ℂ)).div_const (2 : ℂ))).add_const (1 / 12 : ℂ)
        exact h.congr_deriv (by simp only [P3''C]; ring)
      have hfun : (fun x : ℝ => (P3' x : ℂ)) = (fun x : ℝ => P3'C (x : ℂ)) := funext hP3'_eq
      rw [hfun, hP3''_eq]
      exact hc.comp_ofReal
    have hP3''_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (P3'' x : ℂ)) 1 t := by
      intro t
      have hc : HasDerivAt P3''C 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).sub_const (1 / 2 : ℂ)
      have hfun : (fun x : ℝ => (P3'' x : ℂ)) = (fun x : ℝ => P3''C (x : ℂ)) := funext hP3''_eq
      rw [hfun]
      exact hc.comp_ofReal
    let H : ℝ → ℂ := fun t =>
      (P3 t : ℂ) * (z * (z + 1) * ((n : ℂ) + (t : ℂ)) ^ (-z - 2)) -
      (P3' t : ℂ) * (-z * ((n : ℂ) + (t : ℂ)) ^ (-z - 1)) +
      (P3'' t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z) -
      ((n : ℂ) + (t : ℂ)) ^ (1 - z) / (1 - z)
    have h1z_ne : (1 - z : ℂ) ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (-(z * (z + 1) * (z + 2)) *
          ((P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3))) t := by
      intro t ht
      have hd1 := (hP3_d t).mul (((hcpow_deriv (-z - 2) t ht).const_mul (z * (z + 1))))
      have hd2 := (hP3'_d t).mul (((hcpow_deriv (-z - 1) t ht).const_mul (-z)))
      have hd3 := (hP3''_d t).mul (hcpow_deriv (-z) t ht)
      have hd4 := (hcpow_deriv (1 - z) t ht).div_const (1 - z)
      have hcomb := ((hd1.sub hd2).add hd3).sub hd4
      refine hcomb.congr_deriv ?_
      have he1 : (-z - 2 : ℂ) - 1 = -z - 3 := by ring
      have he2 : (-z - 1 : ℂ) - 1 = -z - 2 := by ring
      have he3 : (-z : ℂ) - 1 = -z - 1 := by ring
      have he4 : (1 - z : ℂ) - 1 = -z := by ring
      rw [he1, he2, he3, he4]
      field_simp [h1z_ne]
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ => -(z * (z + 1) * (z + 2)) *
          ((P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3)))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have hc1 : ContinuousAt (fun x : ℝ => (P3 x : ℂ)) t := (hP3_d t).continuousAt
      have hc2 : ContinuousAt (fun x : ℝ => ((n : ℂ) + (x : ℂ)) ^ (-z - 3)) t :=
        (hcpow_deriv (-z - 3) t ht).continuousAt
      exact ((hc1.mul hc2).const_mul _).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [hftc]
    have hP3_0 : P3 0 = 0 := by norm_num [P3]
    have hP3_1 : P3 1 = 0 := by norm_num [P3]
    have hP3'_0 : P3' 0 = 1 / 12 := by norm_num [P3']
    have hP3'_1 : P3' 1 = 1 / 12 := by norm_num [P3']
    have hP3''_0 : P3'' 0 = -(1 / 2) := by norm_num [P3'']
    have hP3''_1 : P3'' 1 = 1 / 2 := by norm_num [P3'']
    have hz1' : (z - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hz1
    simp only [H, emTerm, hP3_0, hP3_1, hP3'_0, hP3'_1, hP3''_0, hP3''_1,
      Complex.ofReal_zero, Complex.ofReal_one, add_zero]
    push_cast
    field_simp [h1z_ne, hz1']
    ring
  -- Step 3: Real integral of (n + t)^(-(σ + 3)) on [0, 1] and both norm bounds on emTerm n z
  have hrpow_int : ∀ (n : ℕ), 1 ≤ n → ∀ (σ : ℝ), 0 < σ →
      ∫ t in (0 : ℝ)..1, ((n : ℝ) + t) ^ (-(σ + 3)) =
        ((n : ℝ) ^ (-(σ + 2)) - ((n : ℝ) + 1) ^ (-(σ + 2))) / (σ + 2) := by
    intro n hn σ hσ
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hσ2 : σ + 2 ≠ 0 := by linarith
    let F : ℝ → ℝ := fun t => -(((n : ℝ) + t) ^ (-(σ + 2))) / (σ + 2)
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((n : ℝ) + t) ^ (-(σ + 3))) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : (n : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hadd : HasDerivAt (fun x : ℝ => (n : ℝ) + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (n : ℝ)
      have hrp := (Real.hasDerivAt_rpow_const (p := -(σ + 2)) (Or.inl hpos)).comp t hadd
      have hF := (hrp.neg).div_const (σ + 2)
      refine hF.congr_deriv ?_
      have he : -(σ + 2) - 1 = -(σ + 3) := by ring
      rw [he]
      field_simp [hσ2]
    have hint : IntervalIntegrable (fun t : ℝ => ((n : ℝ) + t) ^ (-(σ + 3)))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : (n : ℝ) + t ≠ 0 := by linarith [ht.1]
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    simp only [F, add_zero]
    ring
  have hemTerm_norm_le : ∀ (n : ℕ), 1 ≤ n → ∀ (z : ℂ), 0 < z.re → z ≠ 1 →
      ‖emTerm n z‖ ≤ (‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60) *
        (((n : ℝ) ^ (-(z.re + 2)) - ((n : ℝ) + 1) ^ (-(z.re + 2))) / (z.re + 2)) := by
    intro n hn z hz hz1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hemTerm_eq_int n hn z hz1, norm_mul, norm_neg, norm_mul, norm_mul]
    have hnorm_le_int :
        ‖∫ t in (0 : ℝ)..1, (P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3)‖ ≤
          ∫ t in (0 : ℝ)..1, (1 / 60 : ℝ) * ((n : ℝ) + t) ^ (-(z.re + 3)) := by
      calc ‖∫ t in (0 : ℝ)..1, (P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3)‖
          ≤ ∫ t in (0 : ℝ)..1, ‖(P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, (1 / 60 : ℝ) * ((n : ℝ) + t) ^ (-(z.re + 3)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
            · apply ContinuousOn.intervalIntegrable
              intro t ht
              rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
              have hre : 0 < ((n : ℂ) + (t : ℂ)).re := by
                simp only [add_re, natCast_re, ofReal_re]; linarith [ht.1]
              have hslit : (n : ℂ) + (t : ℂ) ∈ Complex.slitPlane :=
                Complex.mem_slitPlane_iff.mpr (Or.inl hre)
              have hc1 : ContinuousAt (fun x : ℝ => (P3 x : ℂ)) t :=
                Complex.continuous_ofReal.continuousAt.comp (by
                  fun_prop)
              have hc2 : ContinuousAt (fun x : ℝ => ((n : ℂ) + (x : ℂ)) ^ (-z - 3)) t := by
                have hadd : ContinuousAt (fun x : ℝ => (n : ℂ) + (x : ℂ)) t :=
                  continuousAt_const.add Complex.continuous_ofReal.continuousAt
                exact ContinuousAt.comp (g := fun y : ℂ => y ^ (-z - 3))
                  (continuousAt_cpow_const hslit) hadd
              exact (hc1.mul hc2).norm.continuousWithinAt
            · apply ContinuousOn.intervalIntegrable
              intro t ht
              rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
              have hpos : (n : ℝ) + t ≠ 0 := by linarith [ht.1]
              exact (continuousAt_const.mul
                ((continuousAt_const.add continuousAt_id).rpow_const
                  (Or.inl hpos))).continuousWithinAt
            · intro t ht
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hpos : 0 < (n : ℝ) + t := by linarith [ht.1]
              have hcast : (n : ℂ) + (t : ℂ) = (((n : ℝ) + t : ℝ) : ℂ) := by push_cast; rfl
              rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
              have hre_exp : (-z - 3 : ℂ).re = -(z.re + 3) := by simp; ring
              rw [hre_exp]
              exact mul_le_mul_of_nonneg_right (hP3_abs t ht) (Real.rpow_nonneg hpos.le _)
    rw [intervalIntegral.integral_const_mul, hrpow_int n hn z.re hz] at hnorm_le_int
    calc ‖z‖ * ‖z + 1‖ * ‖z + 2‖ *
          ‖∫ t in (0 : ℝ)..1, (P3 t : ℂ) * ((n : ℂ) + (t : ℂ)) ^ (-z - 3)‖
        ≤ ‖z‖ * ‖z + 1‖ * ‖z + 2‖ *
          ((1 / 60 : ℝ) * (((n : ℝ) ^ (-(z.re + 2)) - ((n : ℝ) + 1) ^ (-(z.re + 2))) / (z.re + 2))) :=
          mul_le_mul_of_nonneg_left hnorm_le_int
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      _ = (‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60) *
          (((n : ℝ) ^ (-(z.re + 2)) - ((n : ℝ) + 1) ^ (-(z.re + 2))) / (z.re + 2)) := by ring
  have hemTerm_norm_le_cube : ∀ (n : ℕ), 1 ≤ n → ∀ (z : ℂ), 0 < z.re → z ≠ 1 →
      ‖emTerm n z‖ ≤ (‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60) * ((n : ℝ) ^ (-3 : ℝ)) := by
    intro n hn z hz hz1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have htele := hemTerm_norm_le n hn z hz hz1
    have hbound : ((n : ℝ) ^ (-(z.re + 2)) - ((n : ℝ) + 1) ^ (-(z.re + 2))) / (z.re + 2) ≤
        (n : ℝ) ^ (-3 : ℝ) := by
      rw [← hrpow_int n hn z.re hz]
      have hconst : ∫ _t in (0 : ℝ)..1, (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-3 : ℝ) := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
      · apply ContinuousOn.intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hpos : (n : ℝ) + t ≠ 0 := by linarith [ht.1]
        exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos)).continuousWithinAt
      · intro t ht
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + t := by linarith [ht.1]
        calc ((n : ℝ) + t) ^ (-(z.re + 3))
            ≤ ((n : ℝ) + t) ^ (-3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
          _ ≤ (n : ℝ) ^ (-3 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by norm_num)
    exact htele.trans (mul_le_mul_of_nonneg_left hbound
      (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (by norm_num)))
  -- Step 4: Holomorphic function G(z) = ∑' k, emTerm (N + k) z on U = {z | 0 < z.re ∧ z ≠ 1}
  clear hP3_abs hemTerm_eq_int hrpow_int
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let G : ℂ → ℂ := fun z => ∑' k : ℕ, emTerm (N + k) z
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    let U1 : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    let U2 : Set ℂ := {z : ℂ | 1 < z.re}
    let U3 : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    let U4 : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
    have hconv1 : Convex ℝ U1 := by
      intro x hx y hy a b ha hb hab
      simp only [U1, Set.mem_ofPred_eq, add_re, add_im, Complex.real_smul, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, mul_im, add_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    have hconv2 : Convex ℝ U2 := by
      intro x hx y hy a b ha hb hab
      simp only [U2, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have hconv3 : Convex ℝ U3 := by
      intro x hx y hy a b ha hb hab
      simp only [U3, Set.mem_ofPred_eq, add_re, add_im, Complex.real_smul, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, mul_im, add_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    have hconv4 : Convex ℝ U4 := by
      intro x hx y hy a b ha hb hab
      simp only [U4, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    have h12 : IsPreconnected (U1 ∪ U2) :=
      hconv1.isPreconnected.union (2 + I)
        (by simp [U1]) (by simp [U2]) hconv2.isPreconnected
    have h123 : IsPreconnected ((U1 ∪ U2) ∪ U3) :=
      h12.union (2 - I)
        (Or.inr (by simp [U2])) (by simp [U3]) hconv3.isPreconnected
    have h1234 : IsPreconnected (((U1 ∪ U2) ∪ U3) ∪ U4) :=
      h123.union ((1 / 2 : ℂ) + I)
        (Or.inl (Or.inl (by simp [U1]))) (by simp [U4]; norm_num) hconv4.isPreconnected
    have hEqU : (((U1 ∪ U2) ∪ U3) ∪ U4) = U := by
      ext z
      simp only [U1, U2, U3, U4, U, mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (((⟨hre, him⟩ | hre) | ⟨hre, him⟩) | ⟨hre, hlt⟩)
        · exact ⟨hre, fun h => by rw [h] at him; simp at him⟩
        · exact ⟨by linarith, fun h => by rw [h] at hre; simp at hre⟩
        · exact ⟨hre, fun h => by rw [h] at him; simp at him⟩
        · exact ⟨hre, fun h => by rw [h] at hlt; simp at hlt⟩
      · rintro ⟨hre, hne⟩
        rcases lt_trichotomy z.im 0 with him | him | him
        · exact Or.inl (Or.inr ⟨hre, him⟩)
        · have hre_ne : z.re ≠ 1 := fun h => hne (Complex.ext h (by simpa using him))
          rcases lt_or_gt_of_ne hre_ne with hlt | hgt
          · exact Or.inr ⟨hre, hlt⟩
          · exact Or.inl (Or.inl (Or.inr hgt))
        · exact Or.inl (Or.inl (Or.inl ⟨hre, him⟩))
    rwa [← hEqU]
  -- Helper: z ↦ c ^ f(z) is differentiable when c ≠ 0
  have hcpow_diff : ∀ (c : ℂ), c ≠ 0 → ∀ (f : ℂ → ℂ) (z : ℂ),
      DifferentiableAt ℂ f z → DifferentiableAt ℂ (fun w => c ^ f w) z := by
    intro c hc f z hf
    have heq : (fun w => c ^ f w) = (fun w => Complex.exp (Complex.log c * f w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero hc]
    rw [heq]
    exact (hf.const_mul (Complex.log c)).cexp
  have hemTerm_diff : ∀ (n : ℕ), 1 ≤ n → ∀ (z : ℂ), z ≠ 1 →
      DifferentiableAt ℂ (emTerm n) z := by
    intro n hn z hz1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_0 : (n : ℂ) + 1 ≠ 0 := by
      have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    have d1 := hcpow_diff (n : ℂ) hn0 (fun w => -w) z differentiableAt_id.neg
    have d2 := hcpow_diff ((n : ℂ) + 1) hn1_0 (fun w => -w) z differentiableAt_id.neg
    have d3 := hcpow_diff (n : ℂ) hn0 (fun w => -w - 1) z
      (differentiableAt_id.neg.sub (differentiableAt_const 1))
    have d4 := hcpow_diff ((n : ℂ) + 1) hn1_0 (fun w => -w - 1) z
      (differentiableAt_id.neg.sub (differentiableAt_const 1))
    have d5 := hcpow_diff (n : ℂ) hn0 (fun w => 1 - w) z
      ((differentiableAt_const 1).sub differentiableAt_id)
    have d6 := hcpow_diff ((n : ℂ) + 1) hn1_0 (fun w => 1 - w) z
      ((differentiableAt_const 1).sub differentiableAt_id)
    have d7 := (d5.sub d6).div (differentiableAt_id.sub (differentiableAt_const 1))
      (sub_ne_zero.mpr hz1)
    exact ((d1.add ((d2.sub d1).const_mul (1 / 2 : ℂ))).add
      ((differentiableAt_id.div_const 12).mul (d4.sub d3))).sub d7
  have hsummable_cube : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-3 : ℝ)) := by
    have h3 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
      (summable_nat_add_iff N).mpr h3
    refine hshift.congr fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), add_comm]
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    let R : ℝ := ‖z‖ + r
    let C : ℝ := R * (R + 1) * (R + 2) / 60
    have hu : Summable (fun k : ℕ => C * (((N + k : ℕ) : ℝ) ^ (-3 : ℝ))) :=
      hsummable_cube.mul_left C
    have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball z r →
        ‖emTerm (N + k) w‖ ≤ C * (((N + k : ℕ) : ℝ) ^ (-3 : ℝ)) := by
      intro k w hw
      have hwU : w ∈ U := hball hw
      have hw_norm : ‖w‖ ≤ R := by
        have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ R := by linarith
      have hw1 : ‖w + 1‖ ≤ R + 1 := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + 1 := by simp
          _ ≤ R + 1 := by linarith
      have hw2 : ‖w + 2‖ ≤ R + 2 := by
        calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + 2 := by simp
          _ ≤ R + 2 := by linarith
      have hprod : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ / 60 ≤ C := by
        have hR0 : 0 ≤ R := add_nonneg (norm_nonneg z) hr.le
        have h1 : ‖w‖ * ‖w + 1‖ ≤ R * (R + 1) :=
          mul_le_mul hw_norm hw1 (norm_nonneg _) hR0
        have h2 : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ ≤ R * (R + 1) * (R + 2) :=
          mul_le_mul h1 hw2 (norm_nonneg _) (mul_nonneg hR0 (by linarith))
        simp only [C]; linarith
      have hbase := hemTerm_norm_le_cube (N + k) (by omega) w hwU.1 hwU.2
      exact hbase.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hunif : TendstoUniformlyOn
        (fun m w => ∑ k ∈ Finset.range m, emTerm (N + k) w) G atTop (Metric.ball z r) :=
      tendstoUniformlyOn_tsum_nat hu hbound
    have hdiff_part : ∀ᶠ m in atTop,
        DifferentiableOn ℂ (fun w => ∑ k ∈ Finset.range m, emTerm (N + k) w) (Metric.ball z r) := by
      refine Filter.Eventually.of_forall fun m w hw => ?_
      have hwU : w ∈ U := hball hw
      have hda : DifferentiableAt ℂ (fun w => ∑ k ∈ Finset.range m, emTerm (N + k) w) w := by
        classical
        induction m with
        | zero => simp [differentiableAt_const]
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hemTerm_diff (N + m) (by omega) w hwU.2)
      exact hda.differentiableWithinAt
    have hball_diff : DifferentiableOn ℂ G (Metric.ball z r) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn hdiff_part Metric.isOpen_ball
    exact (hball_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt
  have hL_diff : DifferentiableOn ℂ (fun z => riemannZeta z - emZeta N z) U := by
    intro z hz
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_diff : DifferentiableAt ℂ (fun w => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w)) z := by
      classical
      have : ∀ (S : Finset ℕ), (∀ n ∈ S, (n : ℂ) ≠ 0) →
          DifferentiableAt ℂ (fun w => ∑ n ∈ S, (n : ℂ) ^ (-w)) z := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [differentiableAt_const]
        | @insert a S ha ih =>
          intro hS
          simp_rw [Finset.sum_insert ha]
          exact (hcpow_diff (a : ℂ) (hS a (Finset.mem_insert_self _ _))
            (fun w => -w) z differentiableAt_id.neg).add
            (ih fun n hn => hS n (Finset.mem_insert_of_mem hn))
      exact this _ fun n hn => Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hn).1; omega)
    have hd_em : DifferentiableAt ℂ (emZeta N) z := by
      unfold emZeta
      have d1 := (hcpow_diff (N : ℂ) hN0 (fun w => 1 - w) z
        ((differentiableAt_const 1).sub differentiableAt_id)).div
        (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2)
      have d2 := (hcpow_diff (N : ℂ) hN0 (fun w => -w) z differentiableAt_id.neg).const_mul (1 / 2 : ℂ)
      have d3 := (differentiableAt_id.div_const 12).mul
        (hcpow_diff (N : ℂ) hN0 (fun w => -w - 1) z
          (differentiableAt_id.neg.sub (differentiableAt_const 1)))
      exact ((hsum_diff.add d1).add d2).add d3
    exact ((differentiableAt_riemannZeta hz.2).sub hd_em).differentiableWithinAt
  -- Step 5: Exact identity riemannZeta z - emZeta N z = G z for 1 < z.re
  have hN_add_atTop : Filter.Tendsto (fun m : ℕ => N + m) atTop atTop :=
    (tendsto_add_atTop_nat N).congr fun m => add_comm m N
  have hgt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z - emZeta N z = G z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz_pos : 0 < z.re := by linarith
    -- Exact telescoping for every partial sum m
    have htele : ∀ m : ℕ,
        emZeta N z + ∑ k ∈ Finset.range m, emTerm (N + k) z =
          (∑ n ∈ Finset.Ico 1 (N + m), (n : ℂ) ^ (-z)) +
          ((N + m : ℕ) : ℂ) ^ (1 - z) / (z - 1) +
          (1 / 2 : ℂ) * ((N + m : ℕ) : ℂ) ^ (-z) +
          (z / 12) * ((N + m : ℕ) : ℂ) ^ (-z - 1) := by
      intro m
      induction m with
      | zero => simp [emZeta]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        have hIco : ∑ n ∈ Finset.Ico 1 (N + (m + 1)), (n : ℂ) ^ (-z) =
            (∑ n ∈ Finset.Ico 1 (N + m), (n : ℂ) ^ (-z)) + ((N + m : ℕ) : ℂ) ^ (-z) := by
          have : N + (m + 1) = (N + m) + 1 := by omega
          rw [this, Finset.sum_Ico_succ_top (by omega)]
        rw [hIco]
        have hcast : ((N + (m + 1) : ℕ) : ℂ) = ((N + m : ℕ) : ℂ) + 1 := by push_cast; ring
        rw [hcast]
        simp only [emTerm]
        ring
    -- Helper: ((N + m : ℕ) : ℂ) ^ w → 0 when w.re < 0
    have hcpow_zero : ∀ w : ℂ, w.re < 0 →
        Filter.Tendsto (fun m : ℕ => ((N + m : ℕ) : ℂ) ^ w) atTop (nhds 0) := by
      intro w hw
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ m : ℕ, ‖((N + m : ℕ) : ℂ) ^ w‖ = ((N + m : ℕ) : ℝ) ^ w.re := by
        intro m
        have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((N + m : ℕ) : ℂ) = (((N + m : ℕ) : ℝ) : ℂ) := by simp
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp_rw [hnorm]
      have hnat : Filter.Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hN_add_atTop
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < -w.re)).comp hnat |>.congr (by
        intro m; simp)
    -- Summability of emTerm (N + k) z
    have hsum_em : Summable (fun k : ℕ => emTerm (N + k) z) := by
      refine Summable.of_norm_bounded
        (hsummable_cube.mul_left (‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60)) fun k => ?_
      exact hemTerm_norm_le_cube (N + k) (by omega) z hz_pos hz1
    have hLHS : Filter.Tendsto
        (fun m : ℕ => emZeta N z + ∑ k ∈ Finset.range m, emTerm (N + k) z)
        atTop (nhds (emZeta N z + G z)) :=
      tendsto_const_nhds.add hsum_em.hasSum.tendsto_sum_nat
    -- Limit of partial Dirichlet sum = riemannZeta z
    have hsum_dir : Summable (fun n : ℕ => (n : ℂ) ^ (-z)) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) :=
        Complex.summable_one_div_nat_cpow.mpr hz
      refine h1.congr fun n => ?_
      rw [Complex.cpow_neg, one_div]
    have hzeta_eq : ∑' n : ℕ, (n : ℂ) ^ (-z) = riemannZeta z := by
      rw [zeta_eq_tsum_one_div_nat_cpow hz]
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_neg, one_div]
    have hdir_lim : Filter.Tendsto
        (fun m : ℕ => ∑ n ∈ Finset.Ico 1 (N + m), (n : ℂ) ^ (-z))
        atTop (nhds (riemannZeta z)) := by
      have hrange : ∀ m : ℕ,
          ∑ n ∈ Finset.Ico 1 (N + m), (n : ℂ) ^ (-z) =
            ∑ n ∈ Finset.range (N + m), (n : ℂ) ^ (-z) := by
        intro m
        have hset : Finset.range (N + m) = insert 0 (Finset.Ico 1 (N + m)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hset, Finset.sum_insert (by simp)]
        have h0 : ((0 : ℕ) : ℂ) ^ (-z) = 0 := by
          simp [Complex.zero_cpow (neg_ne_zero.mpr hz0)]
        rw [h0, zero_add]
      simp_rw [hrange]
      rw [← hzeta_eq]
      exact hsum_dir.hasSum.tendsto_sum_nat.comp hN_add_atTop
    have hRHS : Filter.Tendsto
        (fun m : ℕ =>
          (∑ n ∈ Finset.Ico 1 (N + m), (n : ℂ) ^ (-z)) +
          ((N + m : ℕ) : ℂ) ^ (1 - z) / (z - 1) +
          (1 / 2 : ℂ) * ((N + m : ℕ) : ℂ) ^ (-z) +
          (z / 12) * ((N + m : ℕ) : ℂ) ^ (-z - 1))
        atTop (nhds (riemannZeta z)) := by
      have ht1 := (hcpow_zero (1 - z) (by simp; linarith)).div_const (z - 1)
      have ht2 := (hcpow_zero (-z) (by simp; linarith)).const_mul (1 / 2 : ℂ)
      have ht3 := (hcpow_zero (-z - 1) (by simp; linarith)).const_mul (z / 12)
      simpa using ((hdir_lim.add ht1).add ht2).add ht3
    have hRHS' : Filter.Tendsto
        (fun m : ℕ => emZeta N z + ∑ k ∈ Finset.range m, emTerm (N + k) z)
        atTop (nhds (riemannZeta z)) := by
      simpa only [← htele] using hRHS
    have heq : emZeta N z + G z = riemannZeta z := tendsto_nhds_unique hLHS hRHS'
    linear_combination -heq
  -- Step 6: Analytic continuation from {1 < Re z} to all of U
  have hL_an : AnalyticOnNhd ℂ (fun z => riemannZeta z - emZeta N z) U :=
    hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨by simp, ?_⟩
    intro h; have := congrArg Complex.re h; simp at this
  have hev : (fun z => riemannZeta z - emZeta N z) =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by simp)
    exact Filter.eventually_of_mem hnhds fun z hz => hgt1 z hz
  have hEqOn : Set.EqOn (fun z => riemannZeta z - emZeta N z) G U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h2_mem hev
  have hs_eq : riemannZeta s - emZeta N s = G s := hEqOn ⟨hs, hs1⟩
  clear hU_open hU_conn hcpow_diff hemTerm_diff hsummable_cube hG_diff hL_diff hgt1
    hL_an hR_an h2_mem hev hEqOn hemTerm_norm_le_cube
  -- Step 7: Final norm bound via telescoping real series
  rw [hs_eq]
  let C : ℝ := ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 60
  let a : ℕ → ℝ := fun k => ((N + k : ℕ) : ℝ) ^ (-(s.re + 2)) / (s.re + 2)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k - a (k + 1) := by
    intro k
    have hle : ((N + (k + 1) : ℕ) : ℝ) ^ (-(s.re + 2)) ≤ ((N + k : ℕ) : ℝ) ^ (-(s.re + 2)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (by omega)) (by linarith only [hs])
    have hden : 0 < s.re + 2 := by linarith only [hs]
    simp only [a]
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right hle hden.le
  have ha_lim : Filter.Tendsto a atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ => ((N + k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN_add_atTop
    have hrp : Filter.Tendsto (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-(s.re + 2))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith only [hs] : 0 < s.re + 2)).comp hnat
    simpa [a] using hrp.div_const (s.re + 2)
  have ha_hasSum : HasSum (fun k : ℕ => a k - a (k + 1)) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg ha_nonneg]
    have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, (a k - a (k + 1)) = a 0 - a m :=
      fun m => Finset.sum_range_sub' a m
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub ha_lim
  have hC_hasSum : HasSum (fun k : ℕ => C * (a k - a (k + 1))) (C * a 0) :=
    ha_hasSum.mul_left C
  have hterm_le : ∀ k : ℕ, ‖emTerm (N + k) s‖ ≤ C * (a k - a (k + 1)) := by
    intro k
    have h1 := hemTerm_norm_le (N + k) (by omega) s hs hs1
    have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hrhs : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 60) *
        ((((N + k : ℕ) : ℝ) ^ (-(s.re + 2)) - (((N + k : ℕ) : ℝ) + 1) ^ (-(s.re + 2))) /
          (s.re + 2)) = C * (a k - a (k + 1)) := by
      simp only [C, a, hcast]
      ring
    exact hrhs ▸ h1
  have hnorm_sum : Summable (fun k : ℕ => ‖emTerm (N + k) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hC_hasSum.summable
  have hle_tsum : ‖G s‖ ≤ C * a 0 := by
    calc ‖G s‖ = ‖∑' k : ℕ, emTerm (N + k) s‖ := rfl
      _ ≤ ∑' k : ℕ, ‖emTerm (N + k) s‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, C * (a k - a (k + 1)) :=
          Summable.tsum_le_tsum hterm_le hnorm_sum hC_hasSum.summable
      _ = C * a 0 := hC_hasSum.tsum_eq
  have ha0_le : a 0 ≤ (N - 1 : ℝ) ^ (-(s.re + 2)) / (s.re + 2) := by
    simp only [a, add_zero]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hrp : (N : ℝ) ^ (-(s.re + 2)) ≤ (N - 1 : ℝ) ^ (-(s.re + 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hN2]) (by linarith only [hN2])
        (by linarith only [hs])
    exact div_le_div_of_nonneg_right hrp (by linarith only [hs])
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (by norm_num)
  exact hle_tsum.trans (mul_le_mul_of_nonneg_left ha0_le hC_nonneg)

/-! ### Hole 2: Linear Approximation to `riemannZeta` on `closedBall rho0 (2 / 5)` -/

private def h2_bx : ℕ → ℤ
  | 1 => 1000000 | 2 => -658522 | 3 => -568117 | 4 => 367302 | 5 => -324693
  | 6 => 400607 | 7 => -271636 | 8 => -154491 | 9 => 312181 | 10 => 134603
  | 11 => -237586 | 12 => -243558 | 13 => 35197 | 14 => 246575 | 15 => 216090
  | 16 => 19820 | 17 => -170150 | 18 => -235676 | 19 => -163265 | 20 => -14931
  | 21 => 127294 | 22 => 204273 | 23 => 196722 | 24 => 120473 | 25 => 10851
  | _ => 0

private def h2_by : ℕ → ℤ
  | 1 => 0 | 2 => 257584 | 3 => -102839 | 4 => -339249 | 5 => 307530
  | 6 => -78616 | 7 => -262813 | 8 => 318014 | 9 => 116849 | 10 => -286151
  | 11 => -185638 | 12 => 154960 | 13 => 275108 | 14 => 103099 | 15 => -141322
  | 16 => -249214 | 17 => -172837 | 18 => 3465 | 19 => 161171 | 20 => 223108
  | 21 => 177243 | 22 => 61048 | 23 => -69127 | 24 => -164781 | 25 => -199706
  | _ => 0

private def h2_bl : ℕ → ℤ
  | 1 => 0 | 2 => 69315 | 3 => 109861 | 4 => 138629 | 5 => 160944
  | 6 => 179176 | 7 => 194591 | 8 => 207944 | 9 => 219722 | 10 => 230259
  | 11 => 239790 | 12 => 248491 | 13 => 256495 | 14 => 263906 | 15 => 270805
  | 16 => 277259 | 17 => 283321 | 18 => 289037 | 19 => 294444 | 20 => 299573
  | 21 => 304452 | 22 => 309104 | 23 => 313549 | 24 => 317805 | 25 => 321888
  | _ => 0

private noncomputable def h2_B (n : ℕ) : ℂ := ((h2_bx n : ℂ) + (h2_by n : ℂ) * I) / (10 ^ 6 : ℂ)
private noncomputable def h2_L (n : ℕ) : ℝ := (h2_bl n : ℝ) / (10 ^ 5 : ℝ)
private noncomputable def h2_d : ℂ := rho0 - 1
private noncomputable def h2_w25 (k : ℕ) : ℂ := (-(h2_L 25 : ℂ)) ^ k / (k.factorial : ℂ)

private noncomputable def h2_Cterm (k : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 25, h2_B n * (-(h2_L n : ℂ)) ^ k / (k.factorial : ℂ)) +
  (25 : ℂ) * h2_B 25 * (h2_w25 k * h2_d⁻¹ +
    (if 1 ≤ k then h2_w25 (k - 1) * (-h2_d⁻¹ ^ 2) else 0) +
    (if 2 ≤ k then h2_w25 (k - 2) * (h2_d⁻¹ ^ 3) else 0)) +
  (1 / 2 : ℂ) * h2_B 25 * h2_w25 k +
  (rho0 / 12) * ((1 / 25 : ℂ) * h2_B 25) * h2_w25 k +
  (if 1 ≤ k then (1 / 12 : ℂ) * ((1 / 25 : ℂ) * h2_B 25) * h2_w25 (k - 1) else 0) -
  (if k = 1 then a0 else 0)

private lemma h2_norm_le_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hsq : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  have h1 : ‖z‖ ^ 2 ≤ r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  nlinarith [norm_nonneg z]

private lemma h2_B_eq_ri (n : ℕ) :
    h2_B n = Complex.ofReal ((h2_bx n : ℝ) / 10 ^ 6) +
      Complex.ofReal ((h2_by n : ℝ) / 10 ^ 6) * I := by
  simp only [h2_B, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

private def h2_S7 : ℤ := 10 ^ 7

private def h2_P8 (s : ℤ) : ℤ :=
  322560 * h2_S7 ^ 8 + 322560 * s * h2_S7 ^ 7 + 161280 * s ^ 2 * h2_S7 ^ 6 +
  53760 * s ^ 3 * h2_S7 ^ 5 + 13440 * s ^ 4 * h2_S7 ^ 4 + 2688 * s ^ 5 * h2_S7 ^ 3 +
  448 * s ^ 6 * h2_S7 ^ 2 + 64 * s ^ 7 * h2_S7

private lemma h2_abs_log_sub_le_int (a b r : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hrlo : 0 ≤ r - 1) (hrhi : r + 1 ≤ h2_S7)
    (h1 : b * (h2_P8 (r - 1) + 9 * (r - 1) ^ 8) ≤ a * 322560 * h2_S7 ^ 8)
    (h2 : a * 322560 * h2_S7 ^ 8 ≤ b * (h2_P8 (r + 1) - 9 * (r + 1) ^ 8)) :
    |Real.log ((a : ℝ) / (b : ℝ)) - (r : ℝ) / (10 ^ 7 : ℝ)| ≤ 1 / (10 ^ 7 : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hS7' : (h2_S7 : ℝ) = (10 ^ 7 : ℝ) := by norm_num [h2_S7]
  have hD_pos : (0 : ℝ) < 322560 * (h2_S7 : ℝ) ^ 8 := by rw [hS7']; positivity
  have hsum_P8 : ∀ s : ℤ,
      (∑ m ∈ Finset.range 8, ((s : ℝ) / (h2_S7 : ℝ)) ^ m / (m.factorial : ℝ)) =
      (h2_P8 s : ℝ) / (322560 * (h2_S7 : ℝ) ^ 8) := by
    intro s
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, h2_P8]
    push_cast
    have hS0 : (h2_S7 : ℝ) ≠ 0 := by rw [hS7']; norm_num
    field_simp [hS0]
    ring
  have hx_lo : |((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ)| ≤ 1 := by
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℤ) : ℝ) := by exact_mod_cast hrlo
    have hle : ((r - 1 : ℤ) : ℝ) ≤ (h2_S7 : ℝ) := by
      have : r - 1 ≤ h2_S7 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (div_nonneg hnn (by rw [hS7']; positivity)),
      div_le_one (by rw [hS7']; positivity)]
    exact hle
  have hx_hi : |((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ)| ≤ 1 := by
    have hnn : (0 : ℝ) ≤ ((r + 1 : ℤ) : ℝ) := by
      have : 0 ≤ r + 1 := by omega
      exact_mod_cast this
    have hle : ((r + 1 : ℤ) : ℝ) ≤ (h2_S7 : ℝ) := by exact_mod_cast hrhi
    rw [abs_of_nonneg (div_nonneg hnn (by rw [hS7']; positivity)),
      div_le_one (by rw [hS7']; positivity)]
    exact hle
  have hfac : ((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℕ) * (8 : ℕ) : ℝ) =
      9 / 322560 := by norm_num [Nat.factorial]
  have hb1 := Real.exp_bound (x := ((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ)) hx_lo (n := 8) (by norm_num)
  have hb2 := Real.exp_bound (x := ((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ)) hx_hi (n := 8) (by norm_num)
  rw [hfac, hsum_P8 (r - 1)] at hb1
  rw [hfac, hsum_P8 (r + 1)] at hb2
  have habs8 : ∀ s : ℤ, |((s : ℝ) / (h2_S7 : ℝ))| ^ 8 * (9 / 322560 : ℝ) =
      (9 * (s : ℝ) ^ 8) / (322560 * (h2_S7 : ℝ) ^ 8) := by
    intro s
    have heven : |((s : ℝ) / (h2_S7 : ℝ))| ^ 8 = ((s : ℝ) / (h2_S7 : ℝ)) ^ 8 := by
      have : (8 : ℕ) = 2 * 4 := rfl
      rw [this, pow_mul, sq_abs, ← pow_mul]
    rw [heven, div_pow]; ring
  rw [habs8 (r - 1)] at hb1
  rw [habs8 (r + 1)] at hb2
  have h1' : (b : ℝ) * ((h2_P8 (r - 1) : ℝ) + 9 * ((r - 1 : ℤ) : ℝ) ^ 8) ≤
      (a : ℝ) * 322560 * (h2_S7 : ℝ) ^ 8 := by exact_mod_cast h1
  have h2' : (a : ℝ) * 322560 * (h2_S7 : ℝ) ^ 8 ≤
      (b : ℝ) * ((h2_P8 (r + 1) : ℝ) - 9 * ((r + 1 : ℤ) : ℝ) ^ 8) := by exact_mod_cast h2
  have hexp1 : Real.exp (((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
    have hle := (abs_le.mp hb1).2
    have hdiv : ((h2_P8 (r - 1) : ℝ) + 9 * ((r - 1 : ℤ) : ℝ) ^ 8) / (322560 * (h2_S7 : ℝ) ^ 8) ≤
        (a : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hD_pos hb']; linarith
    have hadd : (h2_P8 (r - 1) : ℝ) / (322560 * (h2_S7 : ℝ) ^ 8) +
        9 * ((r - 1 : ℤ) : ℝ) ^ 8 / (322560 * (h2_S7 : ℝ) ^ 8) =
        ((h2_P8 (r - 1) : ℝ) + 9 * ((r - 1 : ℤ) : ℝ) ^ 8) / (322560 * (h2_S7 : ℝ) ^ 8) := by ring
    linarith
  have hexp2 : (a : ℝ) / (b : ℝ) ≤ Real.exp (((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ)) := by
    have hle := (abs_le.mp hb2).1
    have hdiv : (a : ℝ) / (b : ℝ) ≤
        ((h2_P8 (r + 1) : ℝ) - 9 * ((r + 1 : ℤ) : ℝ) ^ 8) / (322560 * (h2_S7 : ℝ) ^ 8) := by
      rw [div_le_div_iff₀ hb' hD_pos]; linarith
    have hsub : (h2_P8 (r + 1) : ℝ) / (322560 * (h2_S7 : ℝ) ^ 8) -
        9 * ((r + 1 : ℤ) : ℝ) ^ 8 / (322560 * (h2_S7 : ℝ) ^ 8) =
        ((h2_P8 (r + 1) : ℝ) - 9 * ((r + 1 : ℤ) : ℝ) ^ 8) / (322560 * (h2_S7 : ℝ) ^ 8) := by ring
    linarith
  have hlog1 : ((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
    calc ((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ) = Real.log (Real.exp (((r - 1 : ℤ) : ℝ) / (h2_S7 : ℝ))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log ((a : ℝ) / (b : ℝ)) := Real.log_le_log (Real.exp_pos _) hexp1
  have hlog2 : Real.log ((a : ℝ) / (b : ℝ)) ≤ ((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ) := by
    calc Real.log ((a : ℝ) / (b : ℝ)) ≤ Real.log (Real.exp (((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ))) :=
          Real.log_le_log (div_pos ha' hb') hexp2
      _ = ((r + 1 : ℤ) : ℝ) / (h2_S7 : ℝ) := Real.log_exp _
  rw [hS7'] at hlog1 hlog2
  push_cast at hlog1 hlog2
  rw [abs_le]
  constructor <;> linarith [show ((r : ℝ) - 1) / (10 ^ 7 : ℝ) = (r : ℝ) / 10 ^ 7 - 1 / 10 ^ 7 by ring,
    show ((r : ℝ) + 1) / (10 ^ 7 : ℝ) = (r : ℝ) / 10 ^ 7 + 1 / 10 ^ 7 by ring]

private lemma h2_abs_inv_sqrt_sub_le_int (p : ℕ) (ri : ℤ) (hp : 0 < p) (hri : 1 ≤ ri)
    (h1 : (p : ℤ) * (ri - 1) ^ 2 ≤ (10 ^ 6 : ℤ) ^ 2)
    (h2 : (10 ^ 6 : ℤ) ^ 2 ≤ (p : ℤ) * (ri + 1) ^ 2) :
    |(Real.sqrt p)⁻¹ - (ri : ℝ) / (10 ^ 6 : ℝ)| ≤ 1 / (10 ^ 6 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsq_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have h1' : (p : ℝ) * (((ri : ℝ) - 1) / 10 ^ 6) ^ 2 ≤ 1 := by
    have hcast : (p : ℝ) * ((ri : ℝ) - 1) ^ 2 ≤ (10 ^ 6 : ℝ) ^ 2 := by exact_mod_cast h1
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]; exact hcast
  have h2' : 1 ≤ (p : ℝ) * (((ri : ℝ) + 1) / 10 ^ 6) ^ 2 := by
    have hcast : (10 ^ 6 : ℝ) ^ 2 ≤ (p : ℝ) * ((ri : ℝ) + 1) ^ 2 := by exact_mod_cast h2
    rw [div_pow, ← mul_div_assoc, one_le_div (by positivity)]; exact hcast
  have hnn1 : (0 : ℝ) ≤ ((ri : ℝ) - 1) / 10 ^ 6 := by
    have : (0 : ℝ) ≤ (ri : ℝ) - 1 := by
      have : (0 : ℤ) ≤ ri - 1 := by omega
      exact_mod_cast this
    positivity
  have hnn2 : (0 : ℝ) ≤ ((ri : ℝ) + 1) / 10 ^ 6 := by linarith
  have hlo : (((ri : ℝ) - 1) / 10 ^ 6) * Real.sqrt p ≤ 1 := by
    have hsq : ((((ri : ℝ) - 1) / 10 ^ 6) * Real.sqrt p) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hsq_sq]; linarith
    nlinarith [mul_nonneg hnn1 hsq_pos.le]
  have hhi : 1 ≤ (((ri : ℝ) + 1) / 10 ^ 6) * Real.sqrt p := by
    have hsq : 1 ^ 2 ≤ ((((ri : ℝ) + 1) / 10 ^ 6) * Real.sqrt p) ^ 2 := by
      rw [mul_pow, hsq_sq]; linarith
    nlinarith [mul_nonneg hnn2 hsq_pos.le]
  rw [abs_le]
  constructor
  · have : ((ri : ℝ) - 1) / 10 ^ 6 ≤ (Real.sqrt p)⁻¹ := by
      rw [← one_div, le_div_iff₀ hsq_pos]; linarith
    linarith [show ((ri : ℝ) - 1) / 10 ^ 6 = (ri : ℝ) / 10 ^ 6 - 1 / 10 ^ 6 by ring]
  · have : (Real.sqrt p)⁻¹ ≤ ((ri : ℝ) + 1) / 10 ^ 6 := by
      rw [inv_le_iff_one_le_mul₀ hsq_pos]; linarith
    linarith [show ((ri : ℝ) + 1) / 10 ^ 6 = (ri : ℝ) / 10 ^ 6 + 1 / 10 ^ 6 by ring]

private lemma h2_norm_exp_I_sub_one_le (t : ℝ) : ‖Complex.exp (-(t : ℂ) * I) - 1‖ ≤ |t| := by
  have heq : Complex.exp (-(t : ℂ) * I) = (Real.cos t : ℂ) + (-(Real.sin t) : ℂ) * I := by
    have h1 : -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hsq : ‖Complex.exp (-(t : ℂ) * I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [heq, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      add_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, sub_zero, neg_re, neg_im]
    have hcs := Real.cos_sq_add_sin_sq t
    have hcos2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2, Real.cos_sq'] at h
      linarith
    have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    rw [habs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (-(t : ℂ) * I) - 1), abs_nonneg t]

private lemma h2_norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (-(x : ℂ) * I) - Complex.exp (-(y : ℂ) * I)‖ ≤ |x - y| := by
  have hfac : Complex.exp (-(x : ℂ) * I) - Complex.exp (-(y : ℂ) * I) =
      Complex.exp (-(y : ℂ) * I) * (Complex.exp (-((x - y : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (-(y : ℂ) * I)‖ = 1 := by
    have : -(y : ℂ) * I = ((-y : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  exact h2_norm_exp_I_sub_one_le (x - y)

private lemma h2_cpow_neg_rho0_eq {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-rho0) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((14135 / 1000 : ℝ) * Real.log n : ℝ) : ℂ) * I) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Complex.cpow_def_of_ne_zero hn_ne]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  rw [hlog]
  have hsplit : (Real.log n : ℂ) * (-rho0) =
      ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) +
      (-(((14135 / 1000 : ℝ) * Real.log n : ℝ) : ℂ) * I) := by
    simp only [rho0]; push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  congr 2
  rw [neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hn_pos, ← Real.sqrt_eq_rpow]

private lemma h2_norm_cpow_neg_rho0_le_one {n : ℕ} (hn : 1 ≤ n) : ‖(n : ℂ) ^ (-rho0)‖ ≤ 1 := by
  rw [h2_cpow_neg_rho0_eq (by omega), norm_mul]
  have hunit : ‖Complex.exp (-(((14135 / 1000 : ℝ) * Real.log n : ℝ) : ℂ) * I)‖ = 1 := by
    have : -(((14135 / 1000 : ℝ) * Real.log n : ℝ) : ℂ) * I =
        ((-((14135 / 1000 : ℝ) * Real.log n) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

private lemma h2_taylor9_I_eq (δ : ℝ) :
    (∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ)) =
    ((1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720 + δ ^ 8 / 40320 : ℝ) : ℂ) +
    ((-δ + δ ^ 3 / 6 - δ ^ 5 / 120 + δ ^ 7 / 5040 : ℝ) : ℂ) * I := by
  have h2 : (-(δ : ℂ) * I) ^ 2 = -((δ : ℂ) ^ 2) := by
    rw [mul_pow, neg_sq, Complex.I_sq]; ring
  have h3 : (-(δ : ℂ) * I) ^ 3 = (δ : ℂ) ^ 3 * I := by
    rw [pow_succ, h2]; ring
  have h4 : (-(δ : ℂ) * I) ^ 4 = (δ : ℂ) ^ 4 := by
    rw [pow_succ, h3]; linear_combination -((δ : ℂ) ^ 4) * Complex.I_sq
  have h5 : (-(δ : ℂ) * I) ^ 5 = -((δ : ℂ) ^ 5 * I) := by
    rw [pow_succ, h4]; ring
  have h6 : (-(δ : ℂ) * I) ^ 6 = -((δ : ℂ) ^ 6) := by
    rw [pow_succ, h5]; linear_combination ((δ : ℂ) ^ 6) * Complex.I_sq
  have h7 : (-(δ : ℂ) * I) ^ 7 = (δ : ℂ) ^ 7 * I := by
    rw [pow_succ, h6]; ring
  have h8 : (-(δ : ℂ) * I) ^ 8 = (δ : ℂ) ^ 8 := by
    rw [pow_succ, h7]; linear_combination -((δ : ℂ) ^ 8) * Complex.I_sq
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  ring

private def h2_S6 : ℤ := 10 ^ 6
private def h2_Dtc : ℤ := 40320 * h2_S6 ^ 8

private def h2_TcZ (di : ℤ) : ℤ :=
  40320 * h2_S6 ^ 8 - 20160 * di ^ 2 * h2_S6 ^ 6 + 1680 * di ^ 4 * h2_S6 ^ 4 -
  56 * di ^ 6 * h2_S6 ^ 2 + di ^ 8

private def h2_TsZ (di : ℤ) : ℤ :=
  -40320 * di * h2_S6 ^ 7 + 6720 * di ^ 3 * h2_S6 ^ 5 - 336 * di ^ 5 * h2_S6 ^ 3 +
  8 * di ^ 7 * h2_S6

private lemma h2_prime_cpow_approx_int (p : ℕ) (hp : 0 < p) (lpn lpd epsLn ri : ℤ) (m : ℕ)
    (c1 c2 di bxi byi epsBn : ℤ)
    (hlpd : 0 < lpd) (hri : 1 ≤ ri) (hdi : |di| ≤ 800000)
    (hlog : |Real.log p - (lpn : ℝ) / (lpd : ℝ)| ≤ (epsLn : ℝ) / 10 ^ 7)
    (hsq1 : (p : ℤ) * (ri - 1) ^ 2 ≤ h2_S6 ^ 2)
    (hsq2 : h2_S6 ^ 2 ≤ (p : ℤ) * (ri + 1) ^ 2)
    (hc_rot : (-I) ^ m = ((c1 : ℝ) : ℂ) + ((c2 : ℝ) : ℂ) * I)
    (hround_z : (ri * (c1 * h2_TcZ di - c2 * h2_TsZ di) - bxi * h2_Dtc) ^ 2 +
      (ri * (c1 * h2_TsZ di + c2 * h2_TcZ di) - byi * h2_Dtc) ^ 2 ≤ h2_Dtc ^ 2)
    (hdiff_z : |282700000 * lpn - (m : ℤ) * 31415925 * lpd - 20 * di * lpd| ≤ 10 * lpd)
    (htot_z : 4 * 10 ^ 10 + ri * (28270 * epsLn + 5000 * (m : ℤ) + 20000) ≤ 2 * 10 ^ 10 * epsBn) :
    ‖(p : ℂ) ^ (-rho0) - (((bxi : ℝ) / 10 ^ 6 : ℝ) : ℂ) -
      (((byi : ℝ) / 10 ^ 6 : ℝ) : ℂ) * I‖ ≤ (epsBn : ℝ) / 10 ^ 6 := by
  have hS6' : (h2_S6 : ℝ) = (10 ^ 6 : ℝ) := by norm_num [h2_S6]
  have hDtc' : (h2_Dtc : ℝ) = 40320 * (10 ^ 6 : ℝ) ^ 8 := by simp only [h2_Dtc]; push_cast; rw [hS6']
  have hsq : |(Real.sqrt p)⁻¹ - (ri : ℝ) / 10 ^ 6| ≤ 1 / 10 ^ 6 :=
    h2_abs_inv_sqrt_sub_le_int p ri hp hri hsq1 hsq2
  have pi_approx : |Real.pi - (31415925 / 10000000 : ℝ)| ≤ 5 / 10 ^ 7 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have exp_neg_pi2 : Complex.exp (-(Real.pi / 2 : ℂ) * I) = -I := by
    have : -(Real.pi / 2 : ℂ) * I = -(Real.pi / 2 * I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  let r : ℝ := (ri : ℝ) / 10 ^ 6
  let δ : ℝ := (di : ℝ) / 10 ^ 6
  have hr : 0 ≤ r := by
    have : (0 : ℝ) ≤ (ri : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ ri by omega)
    positivity
  have hδ_8 : |δ| ≤ 8 / 10 := by
    have h1 : |(di : ℝ)| ≤ 800000 := by exact_mod_cast hdi
    simp only [δ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
    linarith
  have hδ1 : |δ| ≤ 1 := hδ_8.trans (by norm_num)
  have hTc_eq : 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720 + δ ^ 8 / 40320 =
      (h2_TcZ di : ℝ) / (h2_Dtc : ℝ) := by
    simp only [h2_TcZ, δ]; rw [hDtc']; push_cast; rw [hS6']; ring
  have hTs_eq : -δ + δ ^ 3 / 6 - δ ^ 5 / 120 + δ ^ 7 / 5040 =
      (h2_TsZ di : ℝ) / (h2_Dtc : ℝ) := by
    simp only [h2_TsZ, δ]; rw [hDtc']; push_cast; rw [hS6']; ring
  rw [h2_cpow_neg_rho0_eq hp]
  let θ : ℝ := (14135 / 1000 : ℝ) * Real.log p
  let T : ℂ := (-I) ^ m * ∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ)
  let Bp : ℂ := (((bxi : ℝ) / 10 ^ 6 : ℝ) : ℂ) + (((byi : ℝ) / 10 ^ 6 : ℝ) : ℂ) * I
  have hround : ‖(r : ℂ) * T - Bp‖ ≤ 1 / 10 ^ 6 := by
    apply h2_norm_le_of_sq (by norm_num)
    have hT_eq : (r : ℂ) * T =
        ((r * ((c1 : ℝ) * ((h2_TcZ di : ℝ) / (h2_Dtc : ℝ)) - (c2 : ℝ) * ((h2_TsZ di : ℝ) / (h2_Dtc : ℝ))) : ℝ) : ℂ) +
        ((r * ((c1 : ℝ) * ((h2_TsZ di : ℝ) / (h2_Dtc : ℝ)) + (c2 : ℝ) * ((h2_TcZ di : ℝ) / (h2_Dtc : ℝ))) : ℝ) : ℂ) * I := by
      simp only [T, hc_rot, h2_taylor9_I_eq, hTc_eq, hTs_eq]
      apply Complex.ext
      · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          add_zero, zero_add, sub_zero, mul_im, add_im]
        ring
      · simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          add_zero, zero_add, sub_zero, mul_re, add_re]
        ring
    rw [hT_eq]
    simp only [Bp, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
    have hcast :
        ((ri : ℝ) * ((c1 : ℝ) * (h2_TcZ di : ℝ) - (c2 : ℝ) * (h2_TsZ di : ℝ)) - (bxi : ℝ) * (h2_Dtc : ℝ)) ^ 2 +
        ((ri : ℝ) * ((c1 : ℝ) * (h2_TsZ di : ℝ) + (c2 : ℝ) * (h2_TcZ di : ℝ)) - (byi : ℝ) * (h2_Dtc : ℝ)) ^ 2 ≤
        (h2_Dtc : ℝ) ^ 2 := by exact_mod_cast hround_z
    have hDne : (h2_Dtc : ℝ) ≠ 0 := by rw [hDtc']; positivity
    have hrew :
        (r * ((c1 : ℝ) * ((h2_TcZ di : ℝ) / (h2_Dtc : ℝ)) - (c2 : ℝ) * ((h2_TsZ di : ℝ) / (h2_Dtc : ℝ))) - (bxi : ℝ) / 10 ^ 6) ^ 2 +
        (r * ((c1 : ℝ) * ((h2_TsZ di : ℝ) / (h2_Dtc : ℝ)) + (c2 : ℝ) * ((h2_TcZ di : ℝ) / (h2_Dtc : ℝ))) - (byi : ℝ) / 10 ^ 6) ^ 2 =
        (((ri : ℝ) * ((c1 : ℝ) * (h2_TcZ di : ℝ) - (c2 : ℝ) * (h2_TsZ di : ℝ)) - (bxi : ℝ) * (h2_Dtc : ℝ)) ^ 2 +
         ((ri : ℝ) * ((c1 : ℝ) * (h2_TsZ di : ℝ) + (c2 : ℝ) * (h2_TcZ di : ℝ)) - (byi : ℝ) * (h2_Dtc : ℝ)) ^ 2) /
        ((10 ^ 6 : ℝ) ^ 2 * (h2_Dtc : ℝ) ^ 2) := by
      simp only [r]; field_simp [hDne]
    rw [hrew, div_le_iff₀ (by positivity)]
    rw [show (1 / 10 ^ 6 : ℝ) ^ 2 * ((10 ^ 6 : ℝ) ^ 2 * (h2_Dtc : ℝ) ^ 2) = (h2_Dtc : ℝ) ^ 2 by ring]
    exact hcast
  have hunit : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
    have : -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hrot : Complex.exp (-(((m : ℝ) * (Real.pi / 2) + δ : ℝ) : ℂ) * I) =
      (-I) ^ m * Complex.exp (-(δ : ℂ) * I) := by
    have h1 : -(((m : ℝ) * (Real.pi / 2) + δ : ℝ) : ℂ) * I =
        (m : ℂ) * (-(Real.pi / 2 : ℂ) * I) + (-(δ : ℂ) * I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, exp_neg_pi2]
  have hexp_δ : ‖Complex.exp (-(δ : ℂ) * I) -
      ∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ)‖ ≤ 5 / 10 ^ 7 := by
    have hnorm : ‖-(δ : ℂ) * I‖ = |δ| := by simp
    have hb := Complex.exp_bound (x := -(δ : ℂ) * I) (by rwa [hnorm]) (n := 9) (by norm_num)
    rw [hnorm] at hb
    have hfac : ((Nat.succ 9 : ℕ) : ℝ) * (((Nat.factorial 9 : ℕ) * (9 : ℕ) : ℝ))⁻¹ =
        10 / (362880 * 9 : ℝ) := by norm_num [Nat.factorial]
    rw [hfac] at hb
    have h9 : |δ| ^ 9 ≤ (8 / 10 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hδ_8 9
    have hnum : (8 / 10 : ℝ) ^ 9 * (10 / (362880 * 9 : ℝ)) ≤ 5 / 10 ^ 7 := by norm_num
    linarith [mul_le_mul_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 10 / (362880 * 9))]
  have hdiff_r : |(14135 / 1000 : ℝ) * ((lpn : ℝ) / (lpd : ℝ)) -
      (m : ℝ) * (31415925 / 20000000 : ℝ) - δ| ≤ 5 / 10 ^ 7 := by
    have hlpd' : (0 : ℝ) < (lpd : ℝ) := by exact_mod_cast hlpd
    have hcast : |282700000 * (lpn : ℝ) - (m : ℝ) * 31415925 * (lpd : ℝ) -
        20 * (di : ℝ) * (lpd : ℝ)| ≤ 10 * (lpd : ℝ) := by exact_mod_cast hdiff_z
    have hrew : (14135 / 1000 : ℝ) * ((lpn : ℝ) / (lpd : ℝ)) -
        (m : ℝ) * (31415925 / 20000000 : ℝ) - δ =
        (282700000 * (lpn : ℝ) - (m : ℝ) * 31415925 * (lpd : ℝ) - 20 * (di : ℝ) * (lpd : ℝ)) /
        (20000000 * (lpd : ℝ)) := by
      simp only [δ]; field_simp [hlpd'.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 20000000 * (lpd : ℝ)),
      div_le_iff₀ (by positivity)]
    linarith
  have hT_err : ‖Complex.exp (-(θ : ℂ) * I) - T‖ ≤
      (14135 / 1000 : ℝ) * ((epsLn : ℝ) / 10 ^ 7) + (m : ℝ) / 2 * (5 / 10 ^ 7) + 1 / 10 ^ 6 := by
    have h1 : Complex.exp (-(θ : ℂ) * I) - T =
        (Complex.exp (-(θ : ℂ) * I) - Complex.exp (-(((m : ℝ) * (Real.pi / 2) + δ : ℝ) : ℂ) * I)) +
        (-I) ^ m * (Complex.exp (-(δ : ℂ) * I) -
          ∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ)) := by
      rw [hrot]; simp only [T]; ring
    have hang : |θ - ((m : ℝ) * (Real.pi / 2) + δ)| ≤
        (14135 / 1000 : ℝ) * ((epsLn : ℝ) / 10 ^ 7) + (m : ℝ) / 2 * (5 / 10 ^ 7) + 5 / 10 ^ 7 := by
      have heq : θ - ((m : ℝ) * (Real.pi / 2) + δ) =
          (14135 / 1000 : ℝ) * (Real.log p - (lpn : ℝ) / (lpd : ℝ)) +
          (-((m : ℝ) / 2) * (Real.pi - 31415925 / 10000000)) +
          ((14135 / 1000 : ℝ) * ((lpn : ℝ) / (lpd : ℝ)) -
            (m : ℝ) * (31415925 / 20000000 : ℝ) - δ) := by
        simp only [θ]; ring
      rw [heq]
      have htri : |(14135 / 1000 : ℝ) * (Real.log p - (lpn : ℝ) / (lpd : ℝ)) +
          (-((m : ℝ) / 2) * (Real.pi - 31415925 / 10000000)) +
          ((14135 / 1000 : ℝ) * ((lpn : ℝ) / (lpd : ℝ)) -
            (m : ℝ) * (31415925 / 20000000 : ℝ) - δ)| ≤
          |(14135 / 1000 : ℝ) * (Real.log p - (lpn : ℝ) / (lpd : ℝ))| +
          |-((m : ℝ) / 2) * (Real.pi - 31415925 / 10000000)| +
          |(14135 / 1000 : ℝ) * ((lpn : ℝ) / (lpd : ℝ)) -
            (m : ℝ) * (31415925 / 20000000 : ℝ) - δ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have ha1 : |(14135 / 1000 : ℝ) * (Real.log p - (lpn : ℝ) / (lpd : ℝ))| ≤
          (14135 / 1000 : ℝ) * ((epsLn : ℝ) / 10 ^ 7) := by
        rw [abs_mul, abs_of_pos (by norm_num)]; gcongr
      have ha2 : |-((m : ℝ) / 2) * (Real.pi - 31415925 / 10000000)| ≤
          (m : ℝ) / 2 * (5 / 10 ^ 7) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]; gcongr
      linarith
    rw [h1]
    have htri := norm_add_le
      (Complex.exp (-(θ : ℂ) * I) - Complex.exp (-(((m : ℝ) * (Real.pi / 2) + δ : ℝ) : ℂ) * I))
      ((-I) ^ m * (Complex.exp (-(δ : ℂ) * I) -
        ∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ)))
    have h2 : ‖(-I) ^ m * (Complex.exp (-(δ : ℂ) * I) -
        ∑ j ∈ Finset.range 9, (-(δ : ℂ) * I) ^ j / (j.factorial : ℂ))‖ ≤ 5 / 10 ^ 7 := by
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]; exact hexp_δ
    have h3 := h2_norm_exp_I_sub_exp_I_le θ ((m : ℝ) * (Real.pi / 2) + δ)
    linarith
  have hsplit2 : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * I) -
      (((bxi : ℝ) / 10 ^ 6 : ℝ) : ℂ) - (((byi : ℝ) / 10 ^ 6 : ℝ) : ℂ) * I =
      (((Real.sqrt p)⁻¹ - r : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * I) +
      (r : ℂ) * (Complex.exp (-(θ : ℂ) * I) - T) +
      ((r : ℂ) * T - Bp) := by simp only [Bp]; push_cast; ring
  rw [hsplit2]
  have htri3 := (norm_add_le
    ((((Real.sqrt p)⁻¹ - r : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * I) +
      (r : ℂ) * (Complex.exp (-(θ : ℂ) * I) - T)) ((r : ℂ) * T - Bp)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hA : ‖(((Real.sqrt p)⁻¹ - r : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * I)‖ ≤ 1 / 10 ^ 6 := by
    rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hsq
  have hB : ‖(r : ℂ) * (Complex.exp (-(θ : ℂ) * I) - T)‖ ≤
      r * ((14135 / 1000 : ℝ) * ((epsLn : ℝ) / 10 ^ 7) + (m : ℝ) / 2 * (5 / 10 ^ 7) + 1 / 10 ^ 6) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hT_err hr
  have htot_r : 1 / 10 ^ 6 +
      r * ((14135 / 1000 : ℝ) * ((epsLn : ℝ) / 10 ^ 7) + (m : ℝ) / 2 * (5 / 10 ^ 7) + 1 / 10 ^ 6) +
      1 / 10 ^ 6 ≤ (epsBn : ℝ) / 10 ^ 6 := by
    have hcast : 4 * (10 ^ 10 : ℝ) +
        (ri : ℝ) * (28270 * (epsLn : ℝ) + 5000 * (m : ℝ) + 20000) ≤
        2 * (10 ^ 10 : ℝ) * (epsBn : ℝ) := by exact_mod_cast htot_z
    simp only [r]
    linarith
  linarith

private lemma h2_log_primes :
    |Real.log 2 - 433217 / 625000| ≤ 2 / 10 ^ 7 ∧
    |Real.log 3 - 10986123 / 10 ^ 7| ≤ 3 / 10 ^ 7 ∧
    |Real.log 5 - 804719 / 500000| ≤ 5 / 10 ^ 7 ∧
    |Real.log 7 - 9729551 / 5000000| ≤ 6 / 10 ^ 7 ∧
    |Real.log 11 - 11989477 / 5000000| ≤ 8 / 10 ^ 7 ∧
    |Real.log 13 - 12824747 / 5000000| ≤ 8 / 10 ^ 7 ∧
    |Real.log 17 - 14166067 / 5000000| ≤ 9 / 10 ^ 7 ∧
    |Real.log 19 - 2944439 / 10 ^ 6| ≤ 9 / 10 ^ 7 ∧
    |Real.log 23 - 489921 / 156250| ≤ 11 / 10 ^ 7 := by
  have hlog_4_3 : |Real.log (4 / 3 : ℝ) - 2876821 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 4 3 2876821 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_3_2 : |Real.log (3 / 2 : ℝ) - 4054651 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 3 2 4054651 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_5_4 : |Real.log (5 / 4 : ℝ) - 2231436 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 5 4 2231436 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_7_6 : |Real.log (7 / 6 : ℝ) - 1541507 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 7 6 1541507 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_11_10 : |Real.log (11 / 10 : ℝ) - 953102 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 11 10 953102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_13_12 : |Real.log (13 / 12 : ℝ) - 800427 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 13 12 800427 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_17_16 : |Real.log (17 / 16 : ℝ) - 606246 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 17 16 606246 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_19_18 : |Real.log (19 / 18 : ℝ) - 540672 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 19 18 540672 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog_23_22 : |Real.log (23 / 22 : ℝ) - 444518 / 10 ^ 7| ≤ 1 / 10 ^ 7 := by
    simpa using h2_abs_log_sub_le_int 23 22 444518 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog2 : |Real.log 2 - 433217 / 625000| ≤ 2 / 10 ^ 7 := by
    have h : Real.log (2 : ℝ) = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h]; rw [abs_le] at hlog_4_3 hlog_3_2 ⊢; constructor <;> linarith
  have hlog3 : |Real.log 3 - 10986123 / 10 ^ 7| ≤ 3 / 10 ^ 7 := by
    have h : Real.log (3 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h]; rw [abs_le] at hlog_3_2 hlog2 ⊢; constructor <;> linarith
  have hlog5 : |Real.log 5 - 804719 / 500000| ≤ 5 / 10 ^ 7 := by
    have h : Real.log (5 : ℝ) = Real.log (5 / 4 : ℝ) + Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_5_4 hlog2 ⊢; constructor <;> linarith
  have hlog7 : |Real.log 7 - 9729551 / 5000000| ≤ 6 / 10 ^ 7 := by
    have h : Real.log (7 : ℝ) = Real.log (7 / 6 : ℝ) + Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_7_6 hlog2 hlog3 ⊢; constructor <;> linarith
  have hlog11 : |Real.log 11 - 11989477 / 5000000| ≤ 8 / 10 ^ 7 := by
    have h : Real.log (11 : ℝ) = Real.log (11 / 10 : ℝ) + Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_11_10 hlog2 hlog5 ⊢; constructor <;> linarith
  have hlog13 : |Real.log 13 - 12824747 / 5000000| ≤ 8 / 10 ^ 7 := by
    have h : Real.log (13 : ℝ) = Real.log (13 / 12 : ℝ) + Real.log 2 + Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_13_12 hlog2 hlog3 ⊢; constructor <;> linarith
  have hlog17 : |Real.log 17 - 14166067 / 5000000| ≤ 9 / 10 ^ 7 := by
    have h : Real.log (17 : ℝ) = Real.log (17 / 16 : ℝ) + Real.log 2 + Real.log 2 +
        Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_17_16 hlog2 ⊢; constructor <;> linarith
  have hlog19 : |Real.log 19 - 2944439 / 10 ^ 6| ≤ 9 / 10 ^ 7 := by
    have h : Real.log (19 : ℝ) = Real.log (19 / 18 : ℝ) + Real.log 2 + Real.log 3 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_19_18 hlog2 hlog3 ⊢; constructor <;> linarith
  have hlog23 : |Real.log 23 - 489921 / 156250| ≤ 11 / 10 ^ 7 := by
    have h : Real.log (23 : ℝ) = Real.log (23 / 22 : ℝ) + Real.log 2 + Real.log 11 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h]; rw [abs_le] at hlog_23_22 hlog2 hlog11 ⊢; constructor <;> linarith
  exact ⟨hlog2, hlog3, hlog5, hlog7, hlog11, hlog13, hlog17, hlog19, hlog23⟩

private lemma h2_B_norm_le_one (n : ℕ) (hn : n ∈ Finset.Icc 1 25) : ‖h2_B n‖ ≤ 1 := by
  apply h2_norm_le_of_sq zero_le_one
  have hsq_int : (h2_bx n) ^ 2 + (h2_by n) ^ 2 ≤ (10 ^ 6 : ℤ) ^ 2 := by revert n hn; decide
  have hre : (h2_B n).re = (h2_bx n : ℝ) / 10 ^ 6 := by
    rw [h2_B_eq_ri]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero]
  have him : (h2_B n).im = (h2_by n : ℝ) / 10 ^ 6 := by
    rw [h2_B_eq_ri]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
  rw [hre, him]
  have hcast : ((h2_bx n : ℝ) ^ 2 + (h2_by n : ℝ) ^ 2) ≤ (10 ^ 6 : ℝ) ^ 2 := by exact_mod_cast hsq_int
  linarith [show ((h2_bx n : ℝ) / 10 ^ 6) ^ 2 + ((h2_by n : ℝ) / 10 ^ 6) ^ 2 =
    ((h2_bx n : ℝ) ^ 2 + (h2_by n : ℝ) ^ 2) / (10 ^ 6 : ℝ) ^ 2 by ring,
    show ((h2_bx n : ℝ) ^ 2 + (h2_by n : ℝ) ^ 2) / (10 ^ 6 : ℝ) ^ 2 ≤ 1 by
      rw [div_le_one (by positivity)]; exact hcast]

private lemma h2_B_primes :
    ‖(2 : ℂ) ^ (-rho0) - h2_B 2‖ ≤ 6 / 10 ^ 6 ∧
    ‖(3 : ℂ) ^ (-rho0) - h2_B 3‖ ≤ 7 / 10 ^ 6 ∧
    ‖(5 : ℂ) ^ (-rho0) - h2_B 5‖ ≤ 8 / 10 ^ 6 ∧
    ‖(7 : ℂ) ^ (-rho0) - h2_B 7‖ ≤ 8 / 10 ^ 6 ∧
    ‖(11 : ℂ) ^ (-rho0) - h2_B 11‖ ≤ 8 / 10 ^ 6 ∧
    ‖(13 : ℂ) ^ (-rho0) - h2_B 13‖ ≤ 8 / 10 ^ 6 ∧
    ‖(17 : ℂ) ^ (-rho0) - h2_B 17‖ ≤ 7 / 10 ^ 6 ∧
    ‖(19 : ℂ) ^ (-rho0) - h2_B 19‖ ≤ 7 / 10 ^ 6 ∧
    ‖(23 : ℂ) ^ (-rho0) - h2_B 23‖ ≤ 7 / 10 ^ 6 := by
  obtain ⟨hlog2, hlog3, hlog5, hlog7, hlog11, hlog13, hlog17, hlog19, hlog23⟩ := h2_log_primes
  have hrot_mod4 : ∀ k : ℕ, (-I) ^ (4 * k) = ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
    intro k
    have h4 : (-I) ^ 4 = 1 := by
      calc (-I) ^ 4 = ((-I) ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
        _ = 1 := by norm_num
    rw [pow_mul, h4, one_pow]; simp
  have hrot_m2 : ∀ k : ℕ, (-I) ^ (4 * k + 2) = ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
    intro k; rw [pow_add, hrot_mod4]; simp [Complex.I_sq]
  have hrot_m1 : ∀ k : ℕ, (-I) ^ (4 * k + 1) = ((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I := by
    intro k; rw [pow_add, hrot_mod4]; simp
  have hrot_m3 : ∀ k : ℕ, (-I) ^ (4 * k + 3) = ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I := by
    intro k
    rw [pow_add, hrot_mod4]
    have h3 : (-I) ^ 3 = I := by
      calc (-I) ^ 3 = (-I) ^ 2 * (-I) := by ring
        _ = (-1 : ℂ) * (-I) := by rw [neg_sq, Complex.I_sq]
        _ = I := by ring
    simp [h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h2_prime_cpow_approx_int 2 (by decide) 433217 625000 2 707107 6 (-1) 0 372858
      (-658522) 257584 6 (by decide) (by decide) (by decide) (by simpa using hlog2)
      (by decide) (by decide) (by simpa using hrot_m2 1) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 2, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have hlog3' : |Real.log (3 : ℕ) - (10986123 : ℝ) / (10000000 : ℝ)| ≤ (3 : ℝ) / 10 ^ 7 := by
      convert hlog3 using 2; norm_num
    have h := h2_prime_cpow_approx_int 3 (by decide) 10986123 10000000 3 577350 10 (-1) 0 (-179078)
      (-568117) (-102839) 7 (by decide) (by decide) (by decide) (by simpa using hlog3')
      (by decide) (by decide) (by simpa using hrot_m2 2) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 3, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 5 (by decide) 804719 500000 5 447214 14 (-1) 0 758259
      (-324693) 307530 8 (by decide) (by decide) (by decide) (by simpa using hlog5)
      (by decide) (by decide) (by simpa using hrot_m2 3) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 5, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 7 (by decide) 9729551 5000000 6 377964 18 (-1) 0 (-768892)
      (-271636) (-262813) 8 (by decide) (by decide) (by decide) (by simpa using hlog7)
      (by decide) (by decide) (by simpa using hrot_m2 4) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 7, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 11 (by decide) 11989477 5000000 8 301511 22 (-1) 0 (-663266)
      (-237586) (-185638) 8 (by decide) (by decide) (by decide) (by simpa using hlog11)
      (by decide) (by decide) (by simpa using hrot_m2 5) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 11, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 13 (by decide) 12824747 5000000 8 277350 23 0 1 127246
      35197 275108 8 (by decide) (by decide) (by decide) (by simpa using hlog13)
      (by decide) (by decide) (by simpa using hrot_m3 5) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 13, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 17 (by decide) 14166067 5000000 9 242536 25 0 (-1) 777565
      (-170150) (-172837) 7 (by decide) (by decide) (by decide) (by simpa using hlog17)
      (by decide) (by decide) (by simpa using hrot_m1 6) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 17, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have hlog19' : |Real.log (19 : ℕ) - (2944439 : ℝ) / (1000000 : ℝ)| ≤ (9 : ℝ) / 10 ^ 7 := by
      convert hlog19 using 2; norm_num
    have h := h2_prime_cpow_approx_int 19 (by decide) 2944439 1000000 9 229416 26 (-1) 0 778943
      (-163265) 161171 7 (by decide) (by decide) (by decide) (by simpa using hlog19')
      (by decide) (by decide) (by simpa using hrot_m2 6) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 19, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h
  · have h := h2_prime_cpow_approx_int 23 (by decide) 489921 156250 11 208514 28 1 0 337918
      196722 (-69127) 7 (by decide) (by decide) (by decide) (by simpa using hlog23)
      (by decide) (by decide) (by simpa using hrot_mod4 7) (by decide) (by decide) (by decide)
    rw [h2_B_eq_ri 23, sub_add_eq_sub_sub]; simpa [h2_bx, h2_by] using h

private lemma h2_B_all (n : ℕ) (hn : n ∈ Finset.Icc 1 25) :
    ‖(n : ℂ) ^ (-rho0) - h2_B n‖ ≤ 3 / 10 ^ 5 := by
  obtain ⟨hB2, hB3, hB5, hB7, hB11, hB13, hB17, hB19, hB23⟩ := h2_B_primes
  have mul_cpow_approx : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {εa εb : ℝ},
      ‖(a : ℂ) ^ (-rho0) - h2_B a‖ ≤ εa →
      ‖(b : ℂ) ^ (-rho0) - h2_B b‖ ≤ εb →
      ‖h2_B b‖ ≤ 1 →
      ((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b)) ^ 2 +
       (h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b)) ^ 2 : ℤ) ≤
        (10 ^ 6 : ℤ) ^ 2 →
      ‖((a * b : ℕ) : ℂ) ^ (-rho0) - h2_B (a * b)‖ ≤ εb + εa + 1 / 10 ^ 6 := by
    intro a b ha hb εa εb hEa hEb hBb hint
    have hround : ‖h2_B a * h2_B b - h2_B (a * b)‖ ≤ 1 / 10 ^ 6 := by
      apply h2_norm_le_of_sq (by norm_num)
      have hre : (h2_B a * h2_B b - h2_B (a * b)).re =
          ((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b) : ℤ) : ℝ) / (10 ^ 12 : ℝ) := by
        rw [h2_B_eq_ri a, h2_B_eq_ri b, h2_B_eq_ri (a * b)]
        simp only [sub_re, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
          mul_one, add_zero, zero_add, sub_zero, mul_im]
        push_cast; ring
      have him : (h2_B a * h2_B b - h2_B (a * b)).im =
          ((h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b) : ℤ) : ℝ) / (10 ^ 12 : ℝ) := by
        rw [h2_B_eq_ri a, h2_B_eq_ri b, h2_B_eq_ri (a * b)]
        simp only [sub_im, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
          mul_one, add_zero, zero_add, sub_zero, mul_re]
        push_cast; ring
      rw [hre, him]
      have hcast :
          (((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b) : ℤ) : ℝ) ^ 2 +
           ((h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b) : ℤ) : ℝ) ^ 2) ≤
          (10 ^ 6 : ℝ) ^ 2 := by exact_mod_cast hint
      have hdiv :
          (((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b) : ℤ) : ℝ) / 10 ^ 12) ^ 2 +
          (((h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b) : ℤ) : ℝ) / 10 ^ 12) ^ 2 =
          ((((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b) : ℤ) : ℝ) ^ 2 +
            ((h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b) : ℤ) : ℝ) ^ 2)) / (10 ^ 24 : ℝ) := by
        ring
      rw [hdiv]
      linarith [show ((((h2_bx a * h2_bx b - h2_by a * h2_by b - 10 ^ 6 * h2_bx (a * b) : ℤ) : ℝ) ^ 2 +
          ((h2_bx a * h2_by b + h2_by a * h2_bx b - 10 ^ 6 * h2_by (a * b) : ℤ) : ℝ) ^ 2)) / (10 ^ 24 : ℝ) ≤
          (10 ^ 6 : ℝ) ^ 2 / (10 ^ 24 : ℝ) by gcongr]
    have hmul : ((a * b : ℕ) : ℂ) ^ (-rho0) = (a : ℂ) ^ (-rho0) * (b : ℂ) ^ (-rho0) := by
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hab0 : ((a * b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      rw [Complex.cpow_def_of_ne_zero hab0, Complex.cpow_def_of_ne_zero ha0,
        Complex.cpow_def_of_ne_zero hb0, ← Complex.exp_add]
      congr 1
      have h1 : Complex.log ((a * b : ℕ) : ℂ) = (Real.log ((a * b : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg (a * b))]
      have h2 : Complex.log (a : ℂ) = (Real.log (a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg a)]
      have h3 : Complex.log (b : ℂ) = (Real.log (b : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg b)]
      rw [h1, h2, h3, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega))]
      push_cast; ring
    rw [hmul]
    have hsplit : (a : ℂ) ^ (-rho0) * (b : ℂ) ^ (-rho0) - h2_B (a * b) =
        (a : ℂ) ^ (-rho0) * ((b : ℂ) ^ (-rho0) - h2_B b) +
        ((a : ℂ) ^ (-rho0) - h2_B a) * h2_B b +
        (h2_B a * h2_B b - h2_B (a * b)) := by ring
    rw [hsplit]
    have hna : ‖(a : ℂ) ^ (-rho0)‖ ≤ 1 := h2_norm_cpow_neg_rho0_le_one ha
    have htri := (norm_add_le
      ((a : ℂ) ^ (-rho0) * ((b : ℂ) ^ (-rho0) - h2_B b) + ((a : ℂ) ^ (-rho0) - h2_B a) * h2_B b)
      (h2_B a * h2_B b - h2_B (a * b))).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul, norm_mul] at htri
    have h1 : ‖(a : ℂ) ^ (-rho0)‖ * ‖(b : ℂ) ^ (-rho0) - h2_B b‖ ≤ 1 * εb :=
      mul_le_mul hna hEb (norm_nonneg _) zero_le_one
    have h2 : ‖(a : ℂ) ^ (-rho0) - h2_B a‖ * ‖h2_B b‖ ≤ εa * 1 :=
      mul_le_mul hEa hBb (norm_nonneg _) ((norm_nonneg _).trans hEa)
    linarith
  have hB1 : ‖(1 : ℂ) ^ (-rho0) - h2_B 1‖ ≤ 0 := by
    have : h2_B 1 = 1 := by simp [h2_B, h2_bx, h2_by]; norm_num
    rw [this, one_cpow, sub_self, norm_zero]
  have hB4 : ‖(4 : ℂ) ^ (-rho0) - h2_B 4‖ ≤ 13 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 2) (by decide) (by decide) hB2 hB2
      (h2_B_norm_le_one 2 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB6 : ‖(6 : ℂ) ^ (-rho0) - h2_B 6‖ ≤ 14 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 3) (by decide) (by decide) hB2 hB3
      (h2_B_norm_le_one 3 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB8 : ‖(8 : ℂ) ^ (-rho0) - h2_B 8‖ ≤ 20 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 4) (by decide) (by decide) hB2 hB4
      (h2_B_norm_le_one 4 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB9 : ‖(9 : ℂ) ^ (-rho0) - h2_B 9‖ ≤ 15 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 3) (b := 3) (by decide) (by decide) hB3 hB3
      (h2_B_norm_le_one 3 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB10 : ‖(10 : ℂ) ^ (-rho0) - h2_B 10‖ ≤ 15 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 5) (by decide) (by decide) hB2 hB5
      (h2_B_norm_le_one 5 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB12 : ‖(12 : ℂ) ^ (-rho0) - h2_B 12‖ ≤ 21 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 6) (by decide) (by decide) hB2 hB6
      (h2_B_norm_le_one 6 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB14 : ‖(14 : ℂ) ^ (-rho0) - h2_B 14‖ ≤ 15 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 7) (by decide) (by decide) hB2 hB7
      (h2_B_norm_le_one 7 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB15 : ‖(15 : ℂ) ^ (-rho0) - h2_B 15‖ ≤ 16 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 3) (b := 5) (by decide) (by decide) hB3 hB5
      (h2_B_norm_le_one 5 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB16 : ‖(16 : ℂ) ^ (-rho0) - h2_B 16‖ ≤ 27 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 8) (by decide) (by decide) hB2 hB8
      (h2_B_norm_le_one 8 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB18 : ‖(18 : ℂ) ^ (-rho0) - h2_B 18‖ ≤ 22 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 9) (by decide) (by decide) hB2 hB9
      (h2_B_norm_le_one 9 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB20 : ‖(20 : ℂ) ^ (-rho0) - h2_B 20‖ ≤ 22 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 10) (by decide) (by decide) hB2 hB10
      (h2_B_norm_le_one 10 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB21 : ‖(21 : ℂ) ^ (-rho0) - h2_B 21‖ ≤ 16 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 3) (b := 7) (by decide) (by decide) hB3 hB7
      (h2_B_norm_le_one 7 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB22 : ‖(22 : ℂ) ^ (-rho0) - h2_B 22‖ ≤ 15 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 11) (by decide) (by decide) hB2 hB11
      (h2_B_norm_le_one 11 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB24 : ‖(24 : ℂ) ^ (-rho0) - h2_B 24‖ ≤ 28 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 2) (b := 12) (by decide) (by decide) hB2 hB12
      (h2_B_norm_le_one 12 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  have hB25 : ‖(25 : ℂ) ^ (-rho0) - h2_B 25‖ ≤ 17 / 10 ^ 6 := by
    have h := mul_cpow_approx (a := 5) (b := 5) (by decide) (by decide) hB5 hB5
      (h2_B_norm_le_one 5 (by decide)) (by decide)
    norm_num at h ⊢; linarith
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · linarith [hB1]
  · linarith [hB2]
  · linarith [hB3]
  · linarith [hB4]
  · linarith [hB5]
  · linarith [hB6]
  · linarith [hB7]
  · linarith [hB8]
  · linarith [hB9]
  · linarith [hB10]
  · linarith [hB11]
  · linarith [hB12]
  · linarith [hB13]
  · linarith [hB14]
  · linarith [hB15]
  · linarith [hB16]
  · linarith [hB17]
  · linarith [hB18]
  · linarith [hB19]
  · linarith [hB20]
  · linarith [hB21]
  · linarith [hB22]
  · linarith [hB23]
  · linarith [hB24]
  · linarith [hB25]

private lemma h2_L_all (n : ℕ) (hn : n ∈ Finset.Icc 1 25) :
    |Real.log n - h2_L n| ≤ 6 / 10 ^ 6 := by
  obtain ⟨hlog2, hlog3, hlog5, hlog7, hlog11, hlog13, hlog17, hlog19, hlog23⟩ := h2_log_primes
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  rw [abs_le] at hlog2 hlog3 hlog5 hlog7 hlog11 hlog13 hlog17 hlog19 hlog23
  interval_cases n <;> simp only [h2_L, h2_bl, Int.cast_ofNat, Nat.cast_ofNat, Nat.cast_one,
    Real.log_one, abs_le]
  · constructor <;> norm_num
  · constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (8 : ℝ) = Real.log 2 + Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (9 : ℝ) = Real.log 3 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (12 : ℝ) = Real.log 2 + Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (16 : ℝ) = Real.log 2 + Real.log 2 + Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (18 : ℝ) = Real.log 2 + Real.log 3 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (20 : ℝ) = Real.log 2 + Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (22 : ℝ) = Real.log 2 + Real.log 11 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · constructor <;> linarith
  · have : Real.log (24 : ℝ) = Real.log 2 + Real.log 2 + Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith
  · have : Real.log (25 : ℝ) = Real.log 5 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [this]; constructor <;> linarith

private lemma h2_L_range (n : ℕ) (hn : n ∈ Finset.Icc 1 25) : 0 ≤ h2_L n ∧ h2_L n ≤ 325 / 100 := by
  have h1 : (0 : ℤ) ≤ h2_bl n ∧ h2_bl n ≤ 325000 := by revert n hn; decide
  have h1' : (0 : ℝ) ≤ (h2_bl n : ℝ) := by exact_mod_cast h1.1
  have h2' : (h2_bl n : ℝ) ≤ 325000 := by exact_mod_cast h1.2
  simp only [h2_L]
  constructor <;> linarith

private lemma h2_d_norm_ge : (141 / 10 : ℝ) ≤ ‖h2_d‖ := by
  have hsq : (141 / 10 : ℝ) ^ 2 ≤ ‖h2_d‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [h2_d, rho0, sub_re, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, add_zero, sub_im, add_im, div_ofNat_im, one_im,
      zero_div, mul_im, zero_add]
    norm_num
  nlinarith [norm_nonneg h2_d]

private def h2_Q : ℤ := 8001929
private def h2_d1 : ℤ × ℤ := (-20000, -565400)
private def h2_imul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def h2_iadd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def h2_iscale (s : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (s * a.1, s * a.2)
private def h2_d2 : ℤ × ℤ := h2_imul h2_d1 h2_d1
private def h2_d3 : ℤ × ℤ := h2_imul h2_d2 h2_d1
private def h2_Sx (k : ℕ) : ℤ := ∑ n ∈ Finset.Ico 1 25, h2_bx n * (-h2_bl n) ^ k
private def h2_Sy (k : ℕ) : ℤ := ∑ n ∈ Finset.Ico 1 25, h2_by n * (-h2_bl n) ^ k
private def h2_DenZ (k : ℕ) : ℤ := (10 ^ 6 : ℤ) * (10 ^ 5 : ℤ) ^ k * (k.factorial : ℤ) * 300000 * h2_Q ^ 3

private def h2_CZ (k : ℕ) : ℤ × ℤ :=
  let b25i : ℤ × ℤ := (h2_bx 25, h2_by 25)
  let l25 : ℤ := h2_bl 25
  let t1 := h2_iscale (300000 * h2_Q ^ 3) (h2_Sx k, h2_Sy k)
  let t2 := h2_iscale (25 * 300000 * h2_Q ^ 2 * (-l25) ^ k) (h2_imul b25i h2_d1)
  let t3 := if 1 ≤ k then
      h2_iscale (-25 * 300000 * (10 ^ 5 : ℤ) * (k : ℤ) * h2_Q * (-l25) ^ (k - 1)) (h2_imul b25i h2_d2)
    else (0, 0)
  let t4 := if 2 ≤ k then
      h2_iscale (25 * 300000 * (10 ^ 10 : ℤ) * (k : ℤ) * ((k - 1 : ℕ) : ℤ) * (-l25) ^ (k - 2)) (h2_imul b25i h2_d3)
    else (0, 0)
  let t5 := h2_iscale (150000 * h2_Q ^ 3 * (-l25) ^ k) b25i
  let t6 := h2_iscale (h2_Q ^ 3 * (-l25) ^ k) (h2_imul (500, 14135) b25i)
  let t7 := if 1 ≤ k then
      h2_iscale (1000 * (10 ^ 5 : ℤ) * (k : ℤ) * h2_Q ^ 3 * (-l25) ^ (k - 1)) b25i
    else (0, 0)
  let t8 := if k = 1 then h2_iscale (-3 * (10 ^ 13 : ℤ) * h2_Q ^ 3) (783, 125) else (0, 0)
  h2_iadd (h2_iadd (h2_iadd (h2_iadd (h2_iadd (h2_iadd (h2_iadd t1 t2) t3) t4) t5) t6) t7) t8

private lemma h2_Cterm_bound_int (k : ℕ) (Mk : ℤ) (hMk : 0 ≤ Mk)
    (hsq : (10000 : ℤ) ^ 2 * ((h2_CZ k).1 ^ 2 + (h2_CZ k).2 ^ 2) ≤ Mk ^ 2 * (h2_DenZ k) ^ 2) :
    ‖h2_Cterm k‖ ≤ (Mk : ℝ) / 10000 := by
  let toCi : ℤ × ℤ → ℂ := fun a => (a.1 : ℂ) + (a.2 : ℂ) * I
  have toCi_add : ∀ a b, toCi (h2_iadd a b) = toCi a + toCi b := by
    intro a b; simp only [toCi, h2_iadd]; push_cast; ring
  have toCi_scale : ∀ s a, toCi (h2_iscale s a) = (s : ℂ) * toCi a := by
    intro s a; simp only [toCi, h2_iscale]; push_cast; ring
  have toCi_mul : ∀ a b, toCi (h2_imul a b) = toCi a * toCi b := by
    intro a b; simp only [toCi, h2_imul]; push_cast
    linear_combination -((a.2 : ℂ) * (b.2 : ℂ)) * Complex.I_sq
  have hQne : (h2_Q : ℂ) ≠ 0 := by norm_num [h2_Q]
  have hd_inv : h2_d⁻¹ = toCi h2_d1 / (h2_Q : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_div_assoc', div_eq_one_iff_eq hQne]
    apply Complex.ext
    · simp only [h2_d, rho0, toCi, h2_d1, h2_Q, mul_re, sub_re, add_re, div_ofNat_re, one_re,
        ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero, sub_im, add_im,
        div_ofNat_im, one_im, zero_div, mul_im, zero_add, Int.cast_neg, Int.cast_ofNat]
      norm_num
    · simp only [h2_d, rho0, toCi, h2_d1, h2_Q, mul_im, sub_re, add_re, div_ofNat_re, one_re,
        ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero, sub_im, add_im,
        div_ofNat_im, one_im, zero_div, mul_re, zero_add, Int.cast_neg, Int.cast_ofNat]
      norm_num
  have hCterm_eq : h2_Cterm k = toCi (h2_CZ k) / (h2_DenZ k : ℂ) := by
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hDen_ne : (h2_DenZ k : ℂ) ≠ 0 := by
      simp only [h2_DenZ]; push_cast
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero k (by norm_num))) hfk) (by norm_num)) (pow_ne_zero 3 hQne)
    have hsum_eq : (∑ n ∈ Finset.Ico 1 25, h2_B n * (-(h2_L n : ℂ)) ^ k / (k.factorial : ℂ)) =
        toCi (h2_Sx k, h2_Sy k) / ((10 ^ 6 : ℂ) * (10 ^ 5 : ℂ) ^ k * (k.factorial : ℂ)) := by
      have hterm : ∀ n ∈ Finset.Ico 1 25,
          h2_B n * (-(h2_L n : ℂ)) ^ k / (k.factorial : ℂ) =
          (((h2_bx n * (-h2_bl n) ^ k : ℤ) : ℂ) + ((h2_by n * (-h2_bl n) ^ k : ℤ) : ℂ) * I) /
            ((10 ^ 6 : ℂ) * (10 ^ 5 : ℂ) ^ k * (k.factorial : ℂ)) := by
        intro n _
        simp only [h2_B, h2_L]
        push_cast
        rw [show -((h2_bl n : ℂ) / 10 ^ 5) = (-(h2_bl n : ℂ)) / 10 ^ 5 by ring, div_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [h2_Sx, h2_Sy, Int.cast_sum, toCi]
    have hB25_eq : h2_B 25 = toCi (h2_bx 25, h2_by 25) / (10 ^ 6 : ℂ) := by simp [h2_B, toCi]
    have hw25_k : ∀ j, h2_w25 j = ((-h2_bl 25 : ℂ) ^ j) / ((10 ^ 5 : ℂ) ^ j * (j.factorial : ℂ)) := by
      intro j; simp only [h2_w25, h2_L]; push_cast
      rw [show -((h2_bl 25 : ℂ) / 10 ^ 5) = (-(h2_bl 25 : ℂ)) / 10 ^ 5 by ring, div_pow]; ring
    have hd2_eq : h2_d⁻¹ ^ 2 = toCi h2_d2 / (h2_Q : ℂ) ^ 2 := by
      rw [hd_inv, div_pow, sq (toCi h2_d1), ← toCi_mul]; rfl
    have hd3_eq : h2_d⁻¹ ^ 3 = toCi h2_d3 / (h2_Q : ℂ) ^ 3 := by
      rw [pow_succ, hd2_eq, hd_inv, div_mul_div_comm, ← toCi_mul, ← pow_succ]; rfl
    have hrho0_eq : rho0 = toCi (500, 14135) / (1000 : ℂ) := by
      simp only [rho0, toCi]; push_cast; ring
    have ha0_eq : a0 = toCi (783, 125) / (1000 : ℂ) := by
      simp only [a0, toCi]; push_cast; ring
    have htoCi0 : toCi (0, 0) = 0 := by simp [toCi]
    have hDenC : (h2_DenZ k : ℂ) =
        (10 ^ 6 : ℂ) * (10 ^ 5 : ℂ) ^ k * (k.factorial : ℂ) * 300000 * (h2_Q : ℂ) ^ 3 := by
      simp only [h2_DenZ]; push_cast; ring
    rw [eq_div_iff hDen_ne]
    simp only [h2_CZ, toCi_add, toCi_scale, toCi_mul]
    have ht3 : toCi (if 1 ≤ k then
        h2_iscale (-25 * 300000 * (10 ^ 5 : ℤ) * (k : ℤ) * h2_Q * (-h2_bl 25) ^ (k - 1))
          (h2_imul (h2_bx 25, h2_by 25) h2_d2)
        else (0, 0)) =
        (25 : ℂ) * h2_B 25 * (if 1 ≤ k then h2_w25 (k - 1) * (-h2_d⁻¹ ^ 2) else 0) * (h2_DenZ k : ℂ) := by
      split_ifs with hk1
      · rw [toCi_scale, toCi_mul, hB25_eq, hw25_k (k - 1), hd2_eq, hDenC]
        have hfac1 : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
          have : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
          exact_mod_cast this
        have hpow1 : (10 ^ 5 : ℂ) ^ k = (10 ^ 5 : ℂ) * (10 ^ 5 : ℂ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hfne1 : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac1, hpow1]; push_cast
        field_simp [hQne, hfne1]; ring
      · simp [htoCi0]
    have ht4 : toCi (if 2 ≤ k then
        h2_iscale (25 * 300000 * (10 ^ 10 : ℤ) * (k : ℤ) * ((k - 1 : ℕ) : ℤ) * (-h2_bl 25) ^ (k - 2))
          (h2_imul (h2_bx 25, h2_by 25) h2_d3)
        else (0, 0)) =
        (25 : ℂ) * h2_B 25 * (if 2 ≤ k then h2_w25 (k - 2) * (h2_d⁻¹ ^ 3) else 0) * (h2_DenZ k : ℂ) := by
      split_ifs with hk2
      · rw [toCi_scale, toCi_mul, hB25_eq, hw25_k (k - 2), hd3_eq, hDenC]
        have hfac2 : (k.factorial : ℂ) = (k : ℂ) * ((k - 1 : ℕ) : ℂ) * ((k - 2).factorial : ℂ) := by
          have h1 : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
          have h2 : (k - 1).factorial = (k - 1) * (k - 2).factorial :=
            (Nat.mul_factorial_pred (by omega)).symm
          have : k.factorial = k * (k - 1) * (k - 2).factorial := by rw [h1, h2]; ring
          exact_mod_cast this
        have hpow2 : (10 ^ 5 : ℂ) ^ k = (10 ^ 10 : ℂ) * (10 ^ 5 : ℂ) ^ (k - 2) := by
          have h1 : k = (k - 2) + 2 := by omega
          conv_lhs => rw [h1, pow_add]
          ring
        have hfne2 : ((k - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac2, hpow2]; push_cast
        field_simp [hQne, hfne2]; ring
      · simp [htoCi0]
    have ht7 : toCi (if 1 ≤ k then
        h2_iscale (1000 * (10 ^ 5 : ℤ) * (k : ℤ) * h2_Q ^ 3 * (-h2_bl 25) ^ (k - 1)) (h2_bx 25, h2_by 25)
        else (0, 0)) =
        (if 1 ≤ k then (1 / 12 : ℂ) * ((1 / 25 : ℂ) * h2_B 25) * h2_w25 (k - 1) else 0) * (h2_DenZ k : ℂ) := by
      split_ifs with hk1
      · rw [toCi_scale, hB25_eq, hw25_k (k - 1), hDenC]
        have hfac1 : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
          have : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
          exact_mod_cast this
        have hpow1 : (10 ^ 5 : ℂ) ^ k = (10 ^ 5 : ℂ) * (10 ^ 5 : ℂ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hfne1 : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac1, hpow1]; push_cast
        field_simp [hQne, hfne1]; ring
      · simp [htoCi0]
    have ht8 : toCi (if k = 1 then h2_iscale (-3 * (10 ^ 13 : ℤ) * h2_Q ^ 3) (783, 125) else (0, 0)) =
        -(if k = 1 then a0 else 0) * (h2_DenZ k : ℂ) := by
      split_ifs with hk1
      · subst hk1
        rw [toCi_scale, ha0_eq, hDenC]
        simp only [Nat.factorial, pow_one, Nat.cast_one, mul_one]
        push_cast; ring
      · simp [htoCi0]
    rw [ht3, ht4, ht7, ht8]
    simp only [h2_Cterm]
    rw [hsum_eq, hB25_eq, hw25_k k, hd_inv, hrho0_eq, hDenC]
    push_cast
    field_simp [hQne, hfk]
    ring
  rw [hCterm_eq]
  apply h2_norm_le_of_sq (div_nonneg (by exact_mod_cast hMk) (by norm_num))
  have hDen_pos : (0 : ℝ) < (h2_DenZ k : ℝ) := by
    simp only [h2_DenZ, h2_Q]; push_cast
    have : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hre : (toCi (h2_CZ k) / (h2_DenZ k : ℂ)).re = ((h2_CZ k).1 : ℝ) / (h2_DenZ k : ℝ) := by
    have : toCi (h2_CZ k) / (h2_DenZ k : ℂ) =
        ((((h2_CZ k).1 : ℝ) / (h2_DenZ k : ℝ) : ℝ) : ℂ) +
        ((((h2_CZ k).2 : ℝ) / (h2_DenZ k : ℝ) : ℝ) : ℂ) * I := by
      simp only [toCi]; push_cast; ring
    rw [this]; simp
  have him : (toCi (h2_CZ k) / (h2_DenZ k : ℂ)).im = ((h2_CZ k).2 : ℝ) / (h2_DenZ k : ℝ) := by
    have : toCi (h2_CZ k) / (h2_DenZ k : ℂ) =
        ((((h2_CZ k).1 : ℝ) / (h2_DenZ k : ℝ) : ℝ) : ℂ) +
        ((((h2_CZ k).2 : ℝ) / (h2_DenZ k : ℝ) : ℝ) : ℂ) * I := by
      simp only [toCi]; push_cast; ring
    rw [this]; simp
  rw [hre, him]
  have hcast : (10000 : ℝ) ^ 2 * (((h2_CZ k).1 : ℝ) ^ 2 + ((h2_CZ k).2 : ℝ) ^ 2) ≤
      (Mk : ℝ) ^ 2 * (h2_DenZ k : ℝ) ^ 2 := by exact_mod_cast hsq
  have hrew : (((h2_CZ k).1 : ℝ) / (h2_DenZ k : ℝ)) ^ 2 + (((h2_CZ k).2 : ℝ) / (h2_DenZ k : ℝ)) ^ 2 =
      (((h2_CZ k).1 : ℝ) ^ 2 + ((h2_CZ k).2 : ℝ) ^ 2) / (h2_DenZ k : ℝ) ^ 2 := by ring
  rw [hrew, div_pow, div_le_div_iff₀ (sq_pos_of_pos hDen_pos) (by positivity)]
  linarith

private lemma h2_Cterm_bounds :
    ‖h2_Cterm 0‖ ≤ 4 / 10000 ∧ ‖h2_Cterm 1‖ ≤ 9 / 10000 ∧ ‖h2_Cterm 2‖ ≤ 3284 / 10000 ∧
    ‖h2_Cterm 3‖ ≤ 952 / 10000 ∧ ‖h2_Cterm 4‖ ≤ 217 / 10000 ∧ ‖h2_Cterm 5‖ ≤ 38 / 10000 ∧
    ‖h2_Cterm 6‖ ≤ 2 / 10000 ∧ ‖h2_Cterm 7‖ ≤ 6 / 10000 ∧ ‖h2_Cterm 8‖ ≤ 5 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h2_Cterm_bound_int 0 4 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 1 9 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 2 3284 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 3 952 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 4 217 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 5 38 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 6 2 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 7 6 (by decide) (by decide)
  · simpa using h2_Cterm_bound_int 8 5 (by decide) (by decide)

private lemma h2_part1 : ‖riemannZeta rho0‖ ≤ 1 / 100 := by
  have hC0 : ‖h2_Cterm 0‖ ≤ 4 / 10000 := h2_Cterm_bounds.1
  have hrho0_re : rho0.re = 1 / 2 := by simp [rho0]
  have hrho0_ne1 : rho0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [rho0] at this
  have hem := euler_maclaurin_zeta 25 (by norm_num) rho0 (by linarith) hrho0_ne1
  have hn0 : ‖rho0‖ ≤ 1415 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    simp only [rho0, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, add_zero, add_im, div_ofNat_im, one_im, zero_div, mul_im, zero_add]
    norm_num
  have hn1 : ‖rho0 + 1‖ ≤ 1422 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    simp only [rho0, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, add_zero, add_im, div_ofNat_im, one_im, zero_div, mul_im, zero_add]
    norm_num
  have hn2 : ‖rho0 + 2‖ ≤ 1436 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    simp only [rho0, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, add_zero, add_im, div_ofNat_im, one_im, zero_div, mul_im, zero_add,
      re_ofNat, im_ofNat]
    norm_num
  have h24pow : ((25 : ℕ) - 1 : ℝ) ^ (-(rho0.re + 2)) ≤ (576 * (48 / 10 : ℝ))⁻¹ := by
    rw [hrho0_re]
    have h24 : ((25 : ℕ) - 1 : ℝ) = 24 := by norm_num
    rw [h24, Real.rpow_neg (by norm_num)]
    have h52 : (24 : ℝ) ^ (1 / 2 + 2 : ℝ) = 576 * Real.sqrt 24 := by
      rw [show (1 / 2 + 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 24), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h52]
    have hsq24 : (48 / 10 : ℝ) ≤ Real.sqrt 24 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact inv_anti₀ (by positivity) (by linarith)
  have hem_bd : ‖riemannZeta rho0 - emZeta 25 rho0‖ ≤ 70 / 10000 := by
    have hprod : ‖rho0‖ * ‖rho0 + 1‖ * ‖rho0 + 2‖ ≤ (1415 / 100) * (1422 / 100) * (1436 / 100) := by
      have h12 : ‖rho0‖ * ‖rho0 + 1‖ ≤ (1415 / 100) * (1422 / 100) :=
        mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
      exact mul_le_mul h12 hn2 (norm_nonneg _) (by norm_num)
    have hdiv : ((25 : ℕ) - 1 : ℝ) ^ (-(rho0.re + 2)) / (rho0.re + 2) ≤
        (576 * (48 / 10 : ℝ))⁻¹ / (5 / 2 : ℝ) := by
      rw [hrho0_re] at h24pow ⊢
      have : (1 / 2 + 2 : ℝ) = 5 / 2 := by norm_num
      rw [this] at h24pow ⊢
      exact div_le_div_of_nonneg_right h24pow (by norm_num)
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 60))
      hdiv (by rw [hrho0_re]; positivity) (by norm_num)
    linarith
  have h25_1 : (25 : ℂ) ^ (1 - rho0) = (25 : ℂ) * (25 : ℂ) ^ (-rho0) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (25 : ℂ) * (1 - rho0) = Complex.log (25 : ℂ) + Complex.log (25 : ℂ) * (-rho0) by ring,
      Complex.exp_add, Complex.exp_log (by norm_num)]
  have h25_m1 : (25 : ℂ) ^ (-rho0 - 1) = (1 / 25 : ℂ) * (25 : ℂ) ^ (-rho0) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (25 : ℂ) * (-rho0 - 1) = -Complex.log (25 : ℂ) + Complex.log (25 : ℂ) * (-rho0) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_log (by norm_num), one_div]
  have hdiff0 : emZeta 25 rho0 - h2_Cterm 0 =
      (∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-rho0) - h2_B n)) +
      ((25 : ℂ) * h2_d⁻¹ + 1 / 2 + rho0 / 12 * (1 / 25 : ℂ)) * ((25 : ℂ) ^ (-rho0) - h2_B 25) := by
    simp only [emZeta, h2_Cterm, h2_w25, pow_zero, Nat.factorial, Nat.cast_one, div_one, mul_one,
      ↓reduceIte, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide, zero_ne_one, add_zero, sub_zero,
      Nat.cast_ofNat, h25_1, h25_m1, Finset.sum_sub_distrib]
    simp only [h2_d, div_eq_mul_inv]
    ring
  have hdiff0_bd : ‖emZeta 25 rho0 - h2_Cterm 0‖ ≤ 81 / 10 ^ 5 := by
    rw [hdiff0]
    have hsum_bd : ‖∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-rho0) - h2_B n)‖ ≤ 72 / 10 ^ 5 := by
      calc ‖∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-rho0) - h2_B n)‖
          ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 25, ‖(n : ℂ) ^ (-rho0) - h2_B n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico (1 : ℕ) 25, (3 / 10 ^ 5 : ℝ) :=
            Finset.sum_le_sum fun n hn =>
              h2_B_all n (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, by have := (Finset.mem_Ico.mp hn).2; omega⟩)
        _ = 72 / 10 ^ 5 := by simp [Nat.card_Ico]; norm_num
    have hcoeff_bd : ‖(25 : ℂ) * h2_d⁻¹ + 1 / 2 + rho0 / 12 * (1 / 25 : ℂ)‖ ≤ 3 := by
      have hd_inv_le : ‖h2_d⁻¹‖ ≤ 10 / 141 := by
        rw [norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [h2_d_norm_ge])
      have htri : ‖(25 : ℂ) * h2_d⁻¹ + 1 / 2 + rho0 / 12 * (1 / 25 : ℂ)‖ ≤
          ‖(25 : ℂ) * h2_d⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖rho0 / 12 * (1 / 25 : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      simp only [norm_mul, norm_div, norm_one,
        show ‖(25 : ℂ)‖ = 25 by norm_num,
        show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖(12 : ℂ)‖ = 12 by norm_num] at htri
      linarith
    have h25_bd : ‖((25 : ℂ) * h2_d⁻¹ + 1 / 2 + rho0 / 12 * (1 / 25 : ℂ)) *
        ((25 : ℂ) ^ (-rho0) - h2_B 25)‖ ≤ 9 / 10 ^ 5 := by
      rw [norm_mul]
      calc _ ≤ 3 * (3 / 10 ^ 5) := mul_le_mul hcoeff_bd (h2_B_all 25 (by decide)) (norm_nonneg _) (by norm_num)
        _ = 9 / 10 ^ 5 := by norm_num
    exact (norm_add_le _ _).trans (by linarith)
  have htri : ‖riemannZeta rho0‖ ≤ ‖riemannZeta rho0 - emZeta 25 rho0‖ +
      ‖emZeta 25 rho0 - h2_Cterm 0‖ + ‖h2_Cterm 0‖ := by
    calc ‖riemannZeta rho0‖
        = ‖(riemannZeta rho0 - emZeta 25 rho0) + (emZeta 25 rho0 - h2_Cterm 0) + h2_Cterm 0‖ := by
          ring_nf
      _ ≤ ‖(riemannZeta rho0 - emZeta 25 rho0) + (emZeta 25 rho0 - h2_Cterm 0)‖ + ‖h2_Cterm 0‖ :=
          norm_add_le _ _
      _ ≤ ‖riemannZeta rho0 - emZeta 25 rho0‖ + ‖emZeta 25 rho0 - h2_Cterm 0‖ + ‖h2_Cterm 0‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  linarith

private noncomputable def h2_T8 (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 9, z ^ k / (k.factorial : ℂ)

private noncomputable def h2_G3 (z : ℂ) : ℂ :=
  h2_d⁻¹ + (-h2_d⁻¹ ^ 2) * z + (h2_d⁻¹ ^ 3) * z ^ 2

private noncomputable def h2_Praw (w : ℂ) : ℂ :=
  let u := w - rho0
  let A25 := h2_B 25 * h2_T8 (-(h2_L 25 : ℂ) * u)
  (∑ n ∈ Finset.Ico 1 25, h2_B n * h2_T8 (-(h2_L n : ℂ) * u)) +
    (25 : ℂ) * A25 * h2_G3 u +
    (1 / 2 : ℂ) * A25 +
    (w / 12) * ((1 / 25 : ℂ) * A25) - a0 * u

private noncomputable def h2_Ppoly (u : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 9, h2_Cterm k * u ^ k

private noncomputable def h2_Cross (u : ℂ) : ℂ :=
  (25 : ℂ) * h2_B 25 * (h2_w25 8 * (-h2_d⁻¹ ^ 2) * u ^ 9 + h2_w25 7 * (h2_d⁻¹ ^ 3) * u ^ 9 +
      h2_w25 8 * (h2_d⁻¹ ^ 3) * u ^ 10) +
    (1 / 12 : ℂ) * ((1 / 25 : ℂ) * h2_B 25) * h2_w25 8 * u ^ 9

private lemma h2_exp_33_25 : Real.exp (33 / 25 : ℝ) ≤ 4 := by
  have h1 := Real.exp_bound' (x := 33 / 50) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  have hhalf : Real.exp (33 / 50 : ℝ) ≤ 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hsq : Real.exp (33 / 25 : ℝ) = Real.exp (33 / 50 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (33 / 50 : ℝ)]

private lemma h2_w_bounds {w : ℂ} (hw : ‖w - rho0‖ ≤ 2 / 5) :
    (1 / 10 : ℝ) ≤ w.re ∧ w.re ≤ 9 / 10 ∧ (13735 / 1000 : ℝ) ≤ w.im ∧ w.im ≤ 14535 / 1000 := by
  let u : ℂ := w - rho0
  have hw_eq : w = rho0 + u := by simp [u]
  have hu_re : |u.re| ≤ 2 / 5 := (Complex.abs_re_le_norm u).trans hw
  have hu_im : |u.im| ≤ 2 / 5 := (Complex.abs_im_le_norm u).trans hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw_eq, add_re]; simp only [rho0, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one]
    linarith [(abs_le.mp hu_re).1]
  · rw [hw_eq, add_re]; simp only [rho0, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one]
    linarith [(abs_le.mp hu_re).2]
  · rw [hw_eq, add_im]; simp only [rho0, add_im, div_ofNat_im, one_im, zero_div, ofReal_im,
      mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    linarith [(abs_le.mp hu_im).1]
  · rw [hw_eq, add_im]; simp only [rho0, add_im, div_ofNat_im, one_im, zero_div, ofReal_im,
      mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    linarith [(abs_le.mp hu_im).2]

private lemma h2_em_disk {w : ℂ} (hw : ‖w - rho0‖ ≤ 2 / 5) :
    ‖riemannZeta w - emZeta 25 w‖ ≤ 44 / 1000 := by
  obtain ⟨hw_re_lo, hw_re_hi, hw_im_lo, hw_im_hi⟩ := h2_w_bounds hw
  have hw_ne1 : w ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hem := euler_maclaurin_zeta 25 (by norm_num) w (by linarith) hw_ne1
  have hnw : ‖w‖ ≤ 1457 / 100 := by
    apply h2_norm_le_of_sq (by norm_num); nlinarith
  have hnw1 : ‖w + 1‖ ≤ 1466 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    simp only [add_re, one_re, add_im, one_im, add_zero]; nlinarith
  have hnw2 : ‖w + 2‖ ≤ 1483 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero]; nlinarith
  have h24_le : ((25 : ℕ) - 1 : ℝ) ^ (-(w.re + 2)) ≤ 1 / 576 := by
    have h24 : ((25 : ℕ) - 1 : ℝ) = 24 := by norm_num
    rw [h24]
    calc (24 : ℝ) ^ (-(w.re + 2)) ≤ (24 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 576 := by
          rw [Real.rpow_neg (by norm_num), show (24 : ℝ) ^ (2 : ℝ) = (24 : ℝ) ^ (2 : ℕ) by
            exact_mod_cast Real.rpow_natCast (24 : ℝ) 2]
          norm_num
  have hdiv : ((25 : ℕ) - 1 : ℝ) ^ (-(w.re + 2)) / (w.re + 2) ≤ (1 / 576) * (10 / 21) := by
    calc ((25 : ℕ) - 1 : ℝ) ^ (-(w.re + 2)) / (w.re + 2)
        ≤ (1 / 576) / (21 / 10) := div_le_div₀ (by norm_num) h24_le (by norm_num) (by linarith)
      _ = (1 / 576) * (10 / 21) := by ring
  have hprod : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ ≤ (1457 / 100) * (1466 / 100) * (1483 / 100) := by
    have h12 : ‖w‖ * ‖w + 1‖ ≤ (1457 / 100) * (1466 / 100) :=
      mul_le_mul hnw hnw1 (norm_nonneg _) (by norm_num)
    exact mul_le_mul h12 hnw2 (norm_nonneg _) (by norm_num)
  have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 60))
    hdiv (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) (by norm_num)
  linarith

private lemma h2_term_approx {w : ℂ} (hw : ‖w - rho0‖ ≤ 2 / 5) :
    ∀ n ∈ Finset.Icc (1 : ℕ) 25,
      ‖(n : ℂ) ^ (-w) - h2_B n * h2_T8 (-(h2_L n : ℂ) * (w - rho0))‖ ≤ 21 / 10 ^ 5 := by
  let u : ℂ := w - rho0
  have hu : ‖u‖ ≤ 2 / 5 := hw
  have hw_eq : w = rho0 + u := by simp [u]
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcpow_split : (n : ℂ) ^ (-w) = (n : ℂ) ^ (-rho0) * Complex.exp (-(Real.log n : ℂ) * u) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hw_eq, Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
      ← Complex.exp_add]
    congr 1
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    rw [hlog]; ring
  rw [hcpow_split]
  have hLr := h2_L_range n hn
  have hLe := h2_L_all n hn
  have hlog_bd : |Real.log n| ≤ 33 / 10 := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    rw [abs_of_nonneg h1]
    linarith [(abs_le.mp hLe).2]
  have hz1_norm : ‖-(Real.log n : ℂ) * u‖ ≤ 33 / 25 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.log n| * ‖u‖ ≤ (33 / 10) * (2 / 5) :=
          mul_le_mul hlog_bd hu (norm_nonneg _) (by norm_num)
      _ = 33 / 25 := by norm_num
  have hz2_norm : ‖-(h2_L n : ℂ) * u‖ ≤ 33 / 25 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hLr.1]
    calc h2_L n * ‖u‖ ≤ (33 / 10) * (2 / 5) :=
          mul_le_mul (by linarith) hu (norm_nonneg _) (by norm_num)
      _ = 33 / 25 := by norm_num
  have hexp1_le : ‖Complex.exp (-(Real.log n : ℂ) * u)‖ ≤ 4 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz1_norm)).trans h2_exp_33_25
  have hexp2_le : ‖Complex.exp (-(h2_L n : ℂ) * u)‖ ≤ 4 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz2_norm)).trans h2_exp_33_25
  have hstepA : ‖((n : ℂ) ^ (-rho0) - h2_B n) * Complex.exp (-(Real.log n : ℂ) * u)‖ ≤ 12 / 10 ^ 5 := by
    rw [norm_mul]
    calc _ ≤ (3 / 10 ^ 5) * 4 := mul_le_mul (h2_B_all n hn) hexp1_le (norm_nonneg _) (by norm_num)
      _ = 12 / 10 ^ 5 := by norm_num
  have hstepB : ‖h2_B n * (Complex.exp (-(Real.log n : ℂ) * u) - Complex.exp (-(h2_L n : ℂ) * u))‖ ≤
      2 / 10 ^ 5 := by
    have hfac : Complex.exp (-(Real.log n : ℂ) * u) - Complex.exp (-(h2_L n : ℂ) * u) =
        Complex.exp (-(h2_L n : ℂ) * u) *
          (Complex.exp (-((Real.log n - h2_L n : ℝ) : ℂ) * u) - 1) := by
      symm; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hδ_norm : ‖-((Real.log n - h2_L n : ℝ) : ℂ) * u‖ ≤ 24 / 10 ^ 7 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc |Real.log n - h2_L n| * ‖u‖ ≤ (6 / 10 ^ 6) * (2 / 5) :=
            mul_le_mul hLe hu (norm_nonneg _) (by norm_num)
        _ = 24 / 10 ^ 7 := by norm_num
    have hexp_sub1 : ‖Complex.exp (-((Real.log n - h2_L n : ℝ) : ℂ) * u) - 1‖ ≤ 48 / 10 ^ 7 := by
      have hb := Complex.exp_bound (x := -((Real.log n - h2_L n : ℝ) : ℂ) * u)
        (hδ_norm.trans (by norm_num)) (n := 1) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one,
        Nat.succ_eq_add_one, Nat.reduceAdd, mul_one, inv_one, Nat.cast_ofNat] at hb
      linarith
    rw [hfac, norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-(h2_L n : ℂ) * u)‖ *
        ‖Complex.exp (-((Real.log n - h2_L n : ℝ) : ℂ) * u) - 1‖ ≤ 4 * (48 / 10 ^ 7) :=
      mul_le_mul hexp2_le hexp_sub1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul (h2_B_norm_le_one n hn) h1 (by positivity) zero_le_one
    linarith
  have hstepC : ‖h2_B n * (Complex.exp (-(h2_L n : ℂ) * u) - h2_T8 (-(h2_L n : ℂ) * u))‖ ≤ 7 / 10 ^ 5 := by
    have hb := Complex.exp_bound' (x := -(h2_L n : ℂ) * u) (n := 9) (by linarith)
    have hpow : ‖-(h2_L n : ℂ) * u‖ ^ 9 / ((Nat.factorial 9 : ℕ) : ℝ) * 2 ≤ 7 / 10 ^ 5 := by
      have h9 : ‖-(h2_L n : ℂ) * u‖ ^ 9 ≤ (33 / 25 : ℝ) ^ 9 :=
        pow_le_pow_left₀ (norm_nonneg _) hz2_norm 9
      have hnum : (33 / 25 : ℝ) ^ 9 / (362880 : ℝ) * 2 ≤ 7 / 10 ^ 5 := by norm_num
      have hfac : ((Nat.factorial 9 : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
      rw [hfac]
      linarith [div_le_div_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 362880)]
    rw [norm_mul]
    have := mul_le_mul (h2_B_norm_le_one n hn) (hb.trans hpow) (norm_nonneg _) zero_le_one
    simp only [h2_T8]
    linarith
  have hsplit : (n : ℂ) ^ (-rho0) * Complex.exp (-(Real.log n : ℂ) * u) -
      h2_B n * h2_T8 (-(h2_L n : ℂ) * u) =
      ((n : ℂ) ^ (-rho0) - h2_B n) * Complex.exp (-(Real.log n : ℂ) * u) +
      h2_B n * (Complex.exp (-(Real.log n : ℂ) * u) - Complex.exp (-(h2_L n : ℂ) * u)) +
      h2_B n * (Complex.exp (-(h2_L n : ℂ) * u) - h2_T8 (-(h2_L n : ℂ) * u)) := by ring
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

private lemma h2_em_Praw_approx {w : ℂ} (hw : ‖w - rho0‖ ≤ 2 / 5) :
    ‖(emZeta 25 w - a0 * (w - rho0)) - h2_Praw w‖ ≤ 590 / 10 ^ 5 := by
  let u : ℂ := w - rho0
  have hu : ‖u‖ ≤ 2 / 5 := hw
  obtain ⟨hw_re_lo, hw_re_hi, hw_im_lo, hw_im_hi⟩ := h2_w_bounds hw
  have hd_ne : h2_d ≠ 0 := by
    intro h; have := h2_d_norm_ge; rw [h, norm_zero] at this; norm_num at this
  have hdu_norm_ge : (137 / 10 : ℝ) ≤ ‖h2_d + u‖ := by
    have htri : ‖h2_d‖ ≤ ‖h2_d + u‖ + ‖u‖ := by
      simpa [add_sub_cancel_right] using norm_add_le (h2_d + u) (-u)
    linarith [h2_d_norm_ge]
  have hdu_ne : h2_d + u ≠ 0 := by
    intro h; rw [h, norm_zero] at hdu_norm_ge; norm_num at hdu_norm_ge
  have hG3_err : ‖(h2_d + u)⁻¹ - h2_G3 u‖ ≤ 1 / 10 ^ 5 := by
    have hid : (h2_d + u)⁻¹ - h2_G3 u = -(u / h2_d) ^ 3 / (h2_d + u) := by
      simp only [h2_G3]
      field_simp [hd_ne, hdu_ne]
      ring
    rw [hid, norm_div, norm_neg, norm_pow, norm_div]
    have hud : ‖u‖ / ‖h2_d‖ ≤ (2 / 5) / (141 / 10) :=
      div_le_div₀ (by norm_num) hu (by norm_num) h2_d_norm_ge
    have hud3 : (‖u‖ / ‖h2_d‖) ^ 3 ≤ ((2 / 5) / (141 / 10)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hud 3
    calc (‖u‖ / ‖h2_d‖) ^ 3 / ‖h2_d + u‖
        ≤ ((2 / 5) / (141 / 10)) ^ 3 / (137 / 10) :=
          div_le_div₀ (by positivity) hud3 (by norm_num) hdu_norm_ge
      _ ≤ 1 / 10 ^ 5 := by norm_num
  let E25 : ℂ := (25 : ℂ) ^ (-w)
  let A25 : ℂ := h2_B 25 * h2_T8 (-(h2_L 25 : ℂ) * u)
  have hE25_diff : ‖E25 - A25‖ ≤ 21 / 10 ^ 5 := h2_term_approx hw 25 (by decide)
  have hA25_norm : ‖A25‖ ≤ 21 / 20 := by
    have hB25_norm : ‖h2_B 25‖ ≤ 21 / 100 := by
      apply h2_norm_le_of_sq (by norm_num)
      rw [h2_B_eq_ri 25]; simp [h2_bx, h2_by]; norm_num
    have hT8_25 : ‖h2_T8 (-(h2_L 25 : ℂ) * u)‖ ≤ 5 := by
      have hz25 : ‖-(h2_L 25 : ℂ) * u‖ ≤ 33 / 25 := by
        rw [norm_mul, norm_neg, Complex.norm_real]
        have hL25 := h2_L_range 25 (by decide)
        rw [Real.norm_of_nonneg hL25.1]
        calc h2_L 25 * ‖u‖ ≤ (33 / 10) * (2 / 5) :=
              mul_le_mul (by linarith) hu (norm_nonneg _) (by norm_num)
          _ = 33 / 25 := by norm_num
      have hexp25 : ‖Complex.exp (-(h2_L 25 : ℂ) * u)‖ ≤ 4 := by
        rw [Complex.norm_exp]
        exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz25)).trans h2_exp_33_25
      have hb := Complex.exp_bound' (x := -(h2_L 25 : ℂ) * u) (n := 9) (by linarith)
      have h9 : ‖-(h2_L 25 : ℂ) * u‖ ^ 9 / ((Nat.factorial 9 : ℕ) : ℝ) * 2 ≤ 1 := by
        have hp : ‖-(h2_L 25 : ℂ) * u‖ ^ 9 ≤ (33 / 25 : ℝ) ^ 9 :=
          pow_le_pow_left₀ (norm_nonneg _) hz25 9
        have hf : ((Nat.factorial 9 : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
        rw [hf]
        linarith [div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 362880),
          show (33 / 25 : ℝ) ^ 9 / 362880 * 2 ≤ 1 by norm_num]
      calc ‖h2_T8 (-(h2_L 25 : ℂ) * u)‖
          = ‖Complex.exp (-(h2_L 25 : ℂ) * u) -
              (Complex.exp (-(h2_L 25 : ℂ) * u) - h2_T8 (-(h2_L 25 : ℂ) * u))‖ := by ring_nf
        _ ≤ ‖Complex.exp (-(h2_L 25 : ℂ) * u)‖ +
            ‖Complex.exp (-(h2_L 25 : ℂ) * u) - h2_T8 (-(h2_L 25 : ℂ) * u)‖ := norm_sub_le _ _
        _ ≤ 4 + 1 := add_le_add hexp25 (hb.trans h9)
        _ = 5 := by norm_num
    rw [show A25 = h2_B 25 * h2_T8 (-(h2_L 25 : ℂ) * u) from rfl, norm_mul]
    calc _ ≤ (21 / 100) * 5 := mul_le_mul hB25_norm hT8_25 (norm_nonneg _) (by norm_num)
      _ = 21 / 20 := by norm_num
  have h25_1w : (25 : ℂ) ^ (1 - w) = (25 : ℂ) * E25 := by
    simp only [E25]
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (25 : ℂ) * (1 - w) = Complex.log (25 : ℂ) + Complex.log (25 : ℂ) * (-w) by ring,
      Complex.exp_add, Complex.exp_log (by norm_num)]
  have h25_m1w : (25 : ℂ) ^ (-w - 1) = (1 / 25 : ℂ) * E25 := by
    simp only [E25]
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (25 : ℂ) * (-w - 1) = -Complex.log (25 : ℂ) + Complex.log (25 : ℂ) * (-w) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_log (by norm_num), one_div]
  have hsplit : (emZeta 25 w - a0 * u) - h2_Praw w =
      (∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-w) - h2_B n * h2_T8 (-(h2_L n : ℂ) * u))) +
      ((25 : ℂ) * (E25 - A25) * (h2_d + u)⁻¹ + (25 : ℂ) * A25 * ((h2_d + u)⁻¹ - h2_G3 u)) +
      (1 / 2 : ℂ) * (E25 - A25) +
      (w / 12) * ((1 / 25 : ℂ) * (E25 - A25)) := by
    simp only [emZeta, h2_Praw, Nat.cast_ofNat, h25_1w, h25_m1w, Finset.sum_sub_distrib]
    have hws1 : w - 1 = h2_d + u := by simp [h2_d, u]
    rw [hws1, div_eq_mul_inv]
    ring
  change ‖(emZeta 25 w - a0 * u) - h2_Praw w‖ ≤ 590 / 10 ^ 5
  rw [hsplit]
  have hS : ‖∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-w) - h2_B n * h2_T8 (-(h2_L n : ℂ) * u))‖ ≤ 504 / 10 ^ 5 := by
    calc _ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 25, ‖(n : ℂ) ^ (-w) - h2_B n * h2_T8 (-(h2_L n : ℂ) * u)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (1 : ℕ) 25, (21 / 10 ^ 5 : ℝ) :=
          Finset.sum_le_sum fun n hn =>
            h2_term_approx hw n (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, by have := (Finset.mem_Ico.mp hn).2; omega⟩)
      _ = 504 / 10 ^ 5 := by simp [Nat.card_Ico]; norm_num
  have hT2 : ‖(25 : ℂ) * (E25 - A25) * (h2_d + u)⁻¹ + (25 : ℂ) * A25 * ((h2_d + u)⁻¹ - h2_G3 u)‖ ≤
      67 / 10 ^ 5 := by
    have hdu_inv : ‖(h2_d + u)⁻¹‖ ≤ 10 / 137 := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h2a : ‖(25 : ℂ) * (E25 - A25) * (h2_d + u)⁻¹‖ ≤ 40 / 10 ^ 5 := by
      rw [norm_mul, norm_mul, show ‖(25 : ℂ)‖ = 25 by norm_num]
      have h1 : 25 * ‖E25 - A25‖ ≤ 25 * (21 / 10 ^ 5) := by linarith
      have h2 := mul_le_mul h1 hdu_inv (norm_nonneg _) (by norm_num)
      linarith
    have h2b : ‖(25 : ℂ) * A25 * ((h2_d + u)⁻¹ - h2_G3 u)‖ ≤ 27 / 10 ^ 5 := by
      rw [norm_mul, norm_mul, show ‖(25 : ℂ)‖ = 25 by norm_num]
      have h1 : 25 * ‖A25‖ ≤ 25 * (21 / 20) := by linarith
      have h2 := mul_le_mul h1 hG3_err (norm_nonneg _) (by norm_num)
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hT3 : ‖(1 / 2 : ℂ) * (E25 - A25)‖ ≤ 11 / 10 ^ 5 := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; linarith
  have hT4 : ‖(w / 12) * ((1 / 25 : ℂ) * (E25 - A25))‖ ≤ 2 / 10 ^ 5 := by
    have hnw : ‖w‖ ≤ 15 := by
      have : ‖w‖ ≤ 1457 / 100 := by apply h2_norm_le_of_sq (by norm_num); nlinarith
      linarith
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have h1 : ‖w‖ / 12 ≤ 15 / 12 := by linarith
    have h2 : (1 / 25 : ℝ) * ‖E25 - A25‖ ≤ (1 / 25 : ℝ) * (21 / 10 ^ 5) := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith
  have htri4 := (norm_add_le
    ((∑ n ∈ Finset.Ico (1 : ℕ) 25, ((n : ℂ) ^ (-w) - h2_B n * h2_T8 (-(h2_L n : ℂ) * u))) +
      ((25 : ℂ) * (E25 - A25) * (h2_d + u)⁻¹ + (25 : ℂ) * A25 * ((h2_d + u)⁻¹ - h2_G3 u)) +
      (1 / 2 : ℂ) * (E25 - A25)) ((w / 12) * ((1 / 25 : ℂ) * (E25 - A25)))).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

private lemma h2_Praw_eq_poly_cross (w : ℂ) :
    h2_Praw w = h2_Ppoly (w - rho0) + h2_Cross (w - rho0) := by
  let u : ℂ := w - rho0
  have hw_eq : w = rho0 + u := by simp [u]
  have hpoly_alg : ∀ (S wv : ℕ → ℂ) (b di r a z : ℂ),
      (∑ k ∈ Finset.range 9, S k * z ^ k) +
      (25 : ℂ) * (b * ∑ k ∈ Finset.range 9, wv k * z ^ k) * (di + (-di ^ 2) * z + di ^ 3 * z ^ 2) +
      (1 / 2 : ℂ) * (b * ∑ k ∈ Finset.range 9, wv k * z ^ k) +
      ((r + z) / 12) * ((1 / 25 : ℂ) * (b * ∑ k ∈ Finset.range 9, wv k * z ^ k)) - a * z =
      (∑ k ∈ Finset.range 9,
        (S k + (25 : ℂ) * b * (wv k * di +
            (if 1 ≤ k then wv (k - 1) * (-di ^ 2) else 0) +
            (if 2 ≤ k then wv (k - 2) * (di ^ 3) else 0)) +
          (1 / 2 : ℂ) * b * wv k +
          (r / 12) * ((1 / 25 : ℂ) * b) * wv k +
          (if 1 ≤ k then (1 / 12 : ℂ) * ((1 / 25 : ℂ) * b) * wv (k - 1) else 0) -
          (if k = 1 then a else 0)) * z ^ k) +
      ((25 : ℂ) * b * (wv 8 * (-di ^ 2) * z ^ 9 + wv 7 * (di ^ 3) * z ^ 9 +
          wv 8 * (di ^ 3) * z ^ 10) +
        (1 / 12 : ℂ) * ((1 / 25 : ℂ) * b) * wv 8 * z ^ 9) := by
    intro S wv b di r a z
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  have hsum_swap : (∑ n ∈ Finset.Ico 1 25, h2_B n * h2_T8 (-(h2_L n : ℂ) * u)) =
      ∑ k ∈ Finset.range 9,
        (∑ n ∈ Finset.Ico 1 25, h2_B n * (-(h2_L n : ℂ)) ^ k / (k.factorial : ℂ)) * u ^ k := by
    simp only [h2_T8, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_pow]; ring
  have hT8_25 : h2_T8 (-(h2_L 25 : ℂ) * u) = ∑ k ∈ Finset.range 9, h2_w25 k * u ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [h2_w25, mul_pow]; ring
  change h2_Praw w = h2_Ppoly u + h2_Cross u
  simp only [h2_Praw, h2_Ppoly, h2_Cross, h2_Cterm, h2_G3]
  rw [show w - rho0 = u from rfl, hsum_swap, hT8_25, hw_eq]
  exact hpoly_alg (fun k => ∑ n ∈ Finset.Ico 1 25, h2_B n * (-(h2_L n : ℂ)) ^ k / (k.factorial : ℂ))
    h2_w25 (h2_B 25) h2_d⁻¹ rho0 a0 u

private lemma h2_Cross_bound {u : ℂ} (hu : ‖u‖ ≤ 2 / 5) : ‖h2_Cross u‖ ≤ 10 / 10 ^ 5 := by
  have hB25_norm : ‖h2_B 25‖ ≤ 21 / 100 := by
    apply h2_norm_le_of_sq (by norm_num)
    rw [h2_B_eq_ri 25]; simp [h2_bx, h2_by]; norm_num
  have hd_inv_le : ‖h2_d⁻¹‖ ≤ 10 / 141 := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [h2_d_norm_ge])
  have hw25_7 : ‖h2_w25 7‖ ≤ (33 / 10) ^ 7 / 5040 := by
    simp only [h2_w25, norm_div, norm_pow, norm_neg, Complex.norm_real]
    have hL25 := h2_L_range 25 (by decide)
    rw [Real.norm_of_nonneg hL25.1, show ‖((Nat.factorial 7 : ℕ) : ℂ)‖ = 5040 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hL25.1 (by linarith) 7) (by norm_num)
  have hw25_8 : ‖h2_w25 8‖ ≤ (33 / 10) ^ 8 / 40320 := by
    simp only [h2_w25, norm_div, norm_pow, norm_neg, Complex.norm_real]
    have hL25 := h2_L_range 25 (by decide)
    rw [Real.norm_of_nonneg hL25.1, show ‖((Nat.factorial 8 : ℕ) : ℂ)‖ = 40320 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hL25.1 (by linarith) 8) (by norm_num)
  have hu9 : ‖u‖ ^ 9 ≤ (2 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ (norm_nonneg _) hu 9
  have hu10 : ‖u‖ ^ 10 ≤ (2 / 5 : ℝ) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) hu 10
  have hd2 : ‖h2_d⁻¹‖ ^ 2 ≤ (10 / 141 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_inv_le 2
  have hd3 : ‖h2_d⁻¹‖ ^ 3 ≤ (10 / 141 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd_inv_le 3
  have hc1 : ‖h2_w25 8 * (-h2_d⁻¹ ^ 2) * u ^ 9‖ ≤ ((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 2 * (2 / 5) ^ 9 := by
    rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
    exact mul_le_mul (mul_le_mul hw25_8 hd2 (by positivity) (by positivity)) hu9 (by positivity) (by positivity)
  have hc2 : ‖h2_w25 7 * (h2_d⁻¹ ^ 3) * u ^ 9‖ ≤ ((33 / 10) ^ 7 / 5040) * (10 / 141) ^ 3 * (2 / 5) ^ 9 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (mul_le_mul hw25_7 hd3 (by positivity) (by positivity)) hu9 (by positivity) (by positivity)
  have hc3 : ‖h2_w25 8 * (h2_d⁻¹ ^ 3) * u ^ 10‖ ≤ ((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 3 * (2 / 5) ^ 10 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (mul_le_mul hw25_8 hd3 (by positivity) (by positivity)) hu10 (by positivity) (by positivity)
  have hc4 : ‖(1 / 12 : ℂ) * ((1 / 25 : ℂ) * h2_B 25) * h2_w25 8 * u ^ 9‖ ≤
      (1 / 12) * ((1 / 25) * (21 / 100)) * ((33 / 10) ^ 8 / 40320) * (2 / 5) ^ 9 := by
    simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
    have h1 : (1 / 25 : ℝ) * ‖h2_B 25‖ ≤ (1 / 25) * (21 / 100) := by linarith
    have h2 : (1 / 12) * ((1 / 25 : ℝ) * ‖h2_B 25‖) ≤ (1 / 12) * ((1 / 25) * (21 / 100)) := by linarith
    have h3 := mul_le_mul h2 hw25_8 (norm_nonneg _) (by positivity)
    exact mul_le_mul h3 hu9 (by positivity) (by positivity)
  have h25B : ‖(25 : ℂ) * h2_B 25‖ ≤ 25 * (21 / 100) := by
    rw [norm_mul, show ‖(25 : ℂ)‖ = 25 by norm_num]; linarith
  have hsum123 : ‖h2_w25 8 * (-h2_d⁻¹ ^ 2) * u ^ 9 + h2_w25 7 * (h2_d⁻¹ ^ 3) * u ^ 9 +
      h2_w25 8 * (h2_d⁻¹ ^ 3) * u ^ 10‖ ≤
      ((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 2 * (2 / 5) ^ 9 +
      ((33 / 10) ^ 7 / 5040) * (10 / 141) ^ 3 * (2 / 5) ^ 9 +
      ((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 3 * (2 / 5) ^ 10 :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  simp only [h2_Cross]
  have hfirst : ‖(25 : ℂ) * h2_B 25 * (h2_w25 8 * (-h2_d⁻¹ ^ 2) * u ^ 9 + h2_w25 7 * (h2_d⁻¹ ^ 3) * u ^ 9 +
      h2_w25 8 * (h2_d⁻¹ ^ 3) * u ^ 10)‖ ≤
      (25 * (21 / 100)) * (((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 2 * (2 / 5) ^ 9 +
        ((33 / 10) ^ 7 / 5040) * (10 / 141) ^ 3 * (2 / 5) ^ 9 +
        ((33 / 10) ^ 8 / 40320) * (10 / 141) ^ 3 * (2 / 5) ^ 10) := by
    rw [norm_mul]
    exact mul_le_mul h25B hsum123 (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (by norm_num at hfirst hc4 ⊢; linarith)

/-- Verified bounds on `riemannZeta` near `rho0 = 1/2 + 14.135i`:
1. `‖ζ(rho0)‖ ≤ 1/100` (actual value `≈ 0.00022`),
2. `‖ζ(w) - a0 * (w - rho0)‖ ≤ 3/25` for all `w ∈ closedBall rho0 (2/5)` (actual max `≈ 0.0594`).
Provable from `euler_maclaurin_zeta` (e.g. `N = 25` or `30`) plus degree-7 Taylor polynomial
triangle inequality around `rho0` (no grid needed). -/
lemma zeta_linear_approx_on_disk :
    ‖riemannZeta rho0‖ ≤ 1 / 100 ∧
    ∀ w ∈ Metric.closedBall rho0 (2 / 5),
      ‖riemannZeta w - a0 * (w - rho0)‖ ≤ 3 / 25 := by
  refine ⟨h2_part1, ?_⟩
  obtain ⟨hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩ := h2_Cterm_bounds
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hem_disk := h2_em_disk hw
  have hem_Praw := h2_em_Praw_approx hw
  have hPraw_eq := h2_Praw_eq_poly_cross w
  have hCross_bd := h2_Cross_bound hw
  have hPpoly_bd : ‖h2_Ppoly (w - rho0)‖ ≤ 6 / 100 := by
    have hle : ‖h2_Ppoly (w - rho0)‖ ≤ ∑ k ∈ Finset.range 9, ‖h2_Cterm k‖ * (2 / 5 : ℝ) ^ k := by
      calc ‖h2_Ppoly (w - rho0)‖
          ≤ ∑ k ∈ Finset.range 9, ‖h2_Cterm k * (w - rho0) ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range 9, ‖h2_Cterm k‖ * ‖w - rho0‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_; rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range 9, ‖h2_Cterm k‖ * (2 / 5 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw k) (norm_nonneg _)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hle
    norm_num at hle hC0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 ⊢
    linarith
  have hfinal : ‖riemannZeta w - a0 * (w - rho0)‖ ≤ ‖riemannZeta w - emZeta 25 w‖ +
      ‖(emZeta 25 w - a0 * (w - rho0)) - h2_Praw w‖ + ‖h2_Ppoly (w - rho0)‖ + ‖h2_Cross (w - rho0)‖ := by
    have hrew : riemannZeta w - a0 * (w - rho0) =
        (riemannZeta w - emZeta 25 w) + ((emZeta 25 w - a0 * (w - rho0)) - h2_Praw w) +
          (h2_Ppoly (w - rho0) + h2_Cross (w - rho0)) := by
      rw [← hPraw_eq]; ring
    rw [hrew]
    have h1 := norm_add_le
      ((riemannZeta w - emZeta 25 w) + ((emZeta 25 w - a0 * (w - rho0)) - h2_Praw w))
      (h2_Ppoly (w - rho0) + h2_Cross (w - rho0))
    have h2 := norm_add_le (riemannZeta w - emZeta 25 w)
      ((emZeta 25 w - a0 * (w - rho0)) - h2_Praw w)
    have h3 := norm_add_le (h2_Ppoly (w - rho0)) (h2_Cross (w - rho0))
    linarith
  linarith

/-! ### Hole 3: Nonvanishing of `riemannZeta` on `[1/2, 1] × [12.5, 15.5]` outside `closedBall rho0 (1/5)` -/

section HalfBoxCert

private def S : ℤ := 100000000

private lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private def fdiv (a b : ℤ) : ℤ := Int.ediv a b
private def cdiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

private lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h3 : Int.ediv a b * b ≤ a := Int.ediv_mul_le a hb.ne'
  exact_mod_cast h3

private lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h1 : Int.ediv (-a) b * b ≤ -a := Int.ediv_mul_le (-a) hb.ne'
  have h3 : a ≤ (-Int.ediv (-a) b) * b := by linarith
  exact_mod_cast h3

private structure RInt where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

private def RInt.mem (I : RInt) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

private def RInt.add (a b : RInt) : RInt := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def RInt.neg (a : RInt) : RInt := ⟨-a.hi, -a.lo⟩
private def RInt.sub (a b : RInt) : RInt := ⟨a.lo - b.hi, a.hi - b.lo⟩

private def RInt.mul (a b : RInt) : RInt :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S⟩

private def RInt.divPos (a : RInt) (d : ℤ) : RInt :=
  ⟨fdiv a.lo d, cdiv a.hi d⟩

private def RInt.mulInt (a : RInt) (k : ℤ) : RInt :=
  if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

private def RInt.scaleRat (a : RInt) (p q : ℤ) : RInt :=
  (a.mulInt p).divPos q

private def RInt.constRat (p q : ℤ) : RInt :=
  ⟨fdiv (p * S) q, cdiv (p * S) q⟩

private def RInt.one : RInt := ⟨S, S⟩
private def RInt.zero : RInt := ⟨0, 0⟩

private def RInt.absMax (a : RInt) : ℤ :=
  max (Int.natAbs a.lo : ℤ) (Int.natAbs a.hi : ℤ)

private def RInt.absMin (a : RInt) : ℤ :=
  if 0 ≤ a.lo then a.lo else if a.hi ≤ 0 then -a.hi else 0

private lemma RInt.mem_add {a b : RInt} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.add b).mem (x + y) := by
  simp only [RInt.mem, RInt.add, Int.cast_add, add_div]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

private lemma RInt.mem_neg {a : RInt} {x : ℝ} (ha : a.mem x) :
    a.neg.mem (-x) := by
  simp only [RInt.mem, RInt.neg, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

private lemma RInt.mem_sub {a b : RInt} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.sub b).mem (x - y) := by
  simp only [RInt.mem, RInt.sub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

private lemma RInt.mem_mul {a b : RInt} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hS : (0 : ℝ) < S := S_pos
  have hS_int : (0 : ℤ) < S := by decide
  have hx1 : (a.lo : ℝ) ≤ x * S := (div_le_iff₀ hS).mp ha.1
  have hx2 : x * S ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp ha.2
  have hy1 : (b.lo : ℝ) ≤ y * S := (div_le_iff₀ hS).mp hb.1
  have hy2 : y * S ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hb.2
  -- (x*S)*(y*S) lies between min and max of the 4 corner products
  have hcorners :
      ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) ≤
        (x * S) * (y * S) ∧
      (x * S) * (y * S) ≤
        ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) := by
    have hxy_min : ∀ u v : ℝ, (a.lo : ℝ) ≤ u → u ≤ (a.hi : ℝ) → (b.lo : ℝ) ≤ v → v ≤ (b.hi : ℝ) →
        min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ u * v ∧
        u * v ≤
        max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
      intro u v hu1 hu2 hv1 hv2
      constructor
      · by_cases hv : 0 ≤ v
        · have h1 : (a.lo : ℝ) * v ≤ u * v := mul_le_mul_of_nonneg_right hu1 hv
          by_cases ha0 : 0 ≤ (a.lo : ℝ)
          · have h2 : (a.lo : ℝ) * b.lo ≤ (a.lo : ℝ) * v := mul_le_mul_of_nonneg_left hv1 ha0
            exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans h2 h1)
          · have h2 : (a.lo : ℝ) * b.hi ≤ (a.lo : ℝ) * v := mul_le_mul_of_nonpos_left hv2 (by linarith)
            exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans h2 h1)
        · have h1 : (a.hi : ℝ) * v ≤ u * v := mul_le_mul_of_nonpos_right hu2 (by linarith)
          by_cases ha0 : 0 ≤ (a.hi : ℝ)
          · have h2 : (a.hi : ℝ) * b.lo ≤ (a.hi : ℝ) * v := mul_le_mul_of_nonneg_left hv1 ha0
            exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans h2 h1)
          · have h2 : (a.hi : ℝ) * b.hi ≤ (a.hi : ℝ) * v := mul_le_mul_of_nonpos_left hv2 (by linarith)
            exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans h2 h1)
      · by_cases hv : 0 ≤ v
        · have h1 : u * v ≤ (a.hi : ℝ) * v := mul_le_mul_of_nonneg_right hu2 hv
          by_cases ha0 : 0 ≤ (a.hi : ℝ)
          · have h2 : (a.hi : ℝ) * v ≤ (a.hi : ℝ) * b.hi := mul_le_mul_of_nonneg_left hv2 ha0
            exact le_trans (le_trans h1 h2) (le_max_of_le_right (le_max_right _ _))
          · have h2 : (a.hi : ℝ) * v ≤ (a.hi : ℝ) * b.lo := mul_le_mul_of_nonpos_left hv1 (by linarith)
            exact le_trans (le_trans h1 h2) (le_max_of_le_right (le_max_left _ _))
        · have h1 : u * v ≤ (a.lo : ℝ) * v := mul_le_mul_of_nonpos_right hu1 (by linarith)
          by_cases ha0 : 0 ≤ (a.lo : ℝ)
          · have h2 : (a.lo : ℝ) * v ≤ (a.lo : ℝ) * b.hi := mul_le_mul_of_nonneg_left hv2 ha0
            exact le_trans (le_trans h1 h2) (le_max_of_le_left (le_max_right _ _))
          · have h2 : (a.lo : ℝ) * v ≤ (a.lo : ℝ) * b.lo := mul_le_mul_of_nonpos_left hv1 (by linarith)
            exact le_trans (le_trans h1 h2) (le_max_of_le_left (le_max_left _ _))
    simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
    exact hxy_min (x * S) (y * S) hx1 hx2 hy1 hy2
  simp only [RInt.mem, RInt.mul]
  constructor
  · have hfd := fdiv_le_div (a := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) hS_int
    calc ((fdiv _ S : ℤ) : ℝ) / S
        ≤ (((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / S) / S :=
          div_le_div_of_nonneg_right hfd hS.le
      _ ≤ ((x * S) * (y * S) / S) / S :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcorners.1 hS.le) hS.le
      _ = x * y := by field_simp [hS.ne']
  · have hcd := div_le_cdiv (a := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) hS_int
    calc x * y
        = ((x * S) * (y * S) / S) / S := by field_simp [hS.ne']
      _ ≤ (((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / S) / S :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcorners.2 hS.le) hS.le
      _ ≤ ((cdiv _ S : ℤ) : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le

private lemma RInt.mem_divPos {a : RInt} {x : ℝ} (ha : a.mem x) (d : ℤ) (hd : 0 < d) :
    (a.divPos d).mem (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hS : (0 : ℝ) < S := S_pos
  simp only [RInt.mem, RInt.divPos]
  constructor
  · calc ((fdiv a.lo d : ℤ) : ℝ) / S
        ≤ ((a.lo : ℝ) / d) / S := div_le_div_of_nonneg_right (fdiv_le_div hd) hS.le
      _ = ((a.lo : ℝ) / S) / d := by ring
      _ ≤ x / d := div_le_div_of_nonneg_right ha.1 hdR.le
  · calc x / d
        ≤ ((a.hi : ℝ) / S) / d := div_le_div_of_nonneg_right ha.2 hdR.le
      _ = ((a.hi : ℝ) / d) / S := by ring
      _ ≤ ((cdiv a.hi d : ℤ) : ℝ) / S := div_le_div_of_nonneg_right (div_le_cdiv hd) hS.le

private lemma RInt.mem_mulInt {a : RInt} {x : ℝ} (ha : a.mem x) (k : ℤ) :
    (a.mulInt k).mem (x * (k : ℝ)) := by
  simp only [RInt.mem, RInt.mulInt]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right ha.1 hkR, mul_le_mul_of_nonneg_right ha.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    simp only [Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonpos_right ha.2 hkR, mul_le_mul_of_nonpos_right ha.1 hkR⟩

private lemma RInt.mem_scaleRat {a : RInt} {x : ℝ} (ha : a.mem x) (p q : ℤ) (hq : 0 < q) :
    (a.scaleRat p q).mem (x * ((p : ℝ) / (q : ℝ))) := by
  have : x * ((p : ℝ) / (q : ℝ)) = (x * (p : ℝ)) / (q : ℝ) := by ring
  rw [this]
  exact RInt.mem_divPos (RInt.mem_mulInt ha p) q hq

private lemma RInt.mem_constRat (p q : ℤ) (hq : 0 < q) :
    (RInt.constRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  have hS : (0 : ℝ) < S := S_pos
  simp only [RInt.mem, RInt.constRat]
  constructor
  · calc ((fdiv (p * S) q : ℤ) : ℝ) / S
        ≤ (((p * S : ℤ) : ℝ) / q) / S := div_le_div_of_nonneg_right (fdiv_le_div hq) hS.le
      _ = (p : ℝ) / q := by push_cast; field_simp [hS.ne']
  · calc (p : ℝ) / q
        = (((p * S : ℤ) : ℝ) / q) / S := by push_cast; field_simp [hS.ne']
      _ ≤ ((cdiv (p * S) q : ℤ) : ℝ) / S := div_le_div_of_nonneg_right (div_le_cdiv hq) hS.le

private lemma RInt.mem_one : RInt.one.mem 1 := by
  simp [RInt.mem, RInt.one, S_pos.ne']

private lemma RInt.mem_zero : RInt.zero.mem 0 := by
  simp [RInt.mem, RInt.zero]

private lemma RInt.abs_le_absMax {a : RInt} {x : ℝ} (ha : a.mem x) :
    |x| ≤ (a.absMax : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < S := S_pos
  rw [abs_le]
  have hlo : -(a.absMax : ℝ) ≤ (a.lo : ℝ) := by
    have : -(Int.natAbs a.lo : ℤ) ≤ a.lo := by omega
    have h1 : (Int.natAbs a.lo : ℤ) ≤ a.absMax := le_max_left _ _
    have h2 : -a.absMax ≤ a.lo := by omega
    exact_mod_cast h2
  have hhi : (a.hi : ℝ) ≤ (a.absMax : ℝ) := by
    have : a.hi ≤ (Int.natAbs a.hi : ℤ) := by omega
    have h1 : (Int.natAbs a.hi : ℤ) ≤ a.absMax := le_max_right _ _
    have h2 : a.hi ≤ a.absMax := by omega
    exact_mod_cast h2
  constructor
  · calc -((a.absMax : ℝ) / S) = (-(a.absMax : ℝ)) / S := by ring
      _ ≤ (a.lo : ℝ) / S := div_le_div_of_nonneg_right hlo hS.le
      _ ≤ x := ha.1
  · exact ha.2.trans (div_le_div_of_nonneg_right hhi hS.le)

private lemma RInt.absMin_nonneg (a : RInt) : 0 ≤ a.absMin := by
  unfold RInt.absMin
  split_ifs <;> omega

private lemma RInt.absMin_le_abs {a : RInt} {x : ℝ} (ha : a.mem x) :
    (a.absMin : ℝ) / (S : ℝ) ≤ |x| := by
  have hS : (0 : ℝ) < S := S_pos
  unfold RInt.absMin
  split_ifs with h1 h2
  · have hx : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hS.le) ha.1
    rw [abs_of_nonneg hx]; exact ha.1
  · have hx : x ≤ 0 := le_trans ha.2 (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h2) hS.le)
    rw [abs_of_nonpos hx, Int.cast_neg, neg_div]
    exact neg_le_neg ha.2
  · simp [abs_nonneg]

private lemma RInt.absMax_nonneg (a : RInt) : 0 ≤ a.absMax := by
  unfold RInt.absMax
  exact le_trans (Int.natCast_nonneg _) (le_max_left _ _)

private def rPow16 (a : RInt) : RInt :=
  let a2 := a.mul a
  let a4 := a2.mul a2
  let a8 := a4.mul a4
  a8.mul a8

private lemma rPow16_mem {a : RInt} {x : ℝ} (ha : a.mem x) : (rPow16 a).mem (x ^ 16) := by
  unfold rPow16
  have h2 := RInt.mem_mul ha ha
  have h4 := RInt.mem_mul h2 h2
  have h8 := RInt.mem_mul h4 h4
  have h16 := RInt.mem_mul h8 h8
  convert h16 using 1
  ring

private def rExpSmall (a : RInt) : RInt :=
  let p1 := a
  let p2 := p1.mul a
  let p3 := p2.mul a
  let p4 := p3.mul a
  let p5 := p4.mul a
  let p6 := p5.mul a
  let p7 := p6.mul a
  let acc := ((((((RInt.one.add p1).add (p2.divPos 2)).add (p3.divPos 6)).add
    (p4.divPos 24)).add (p5.divPos 120)).add (p6.divPos 720)).add (p7.divPos 5040)
  let r := a.absMax
  let r2 := cdiv (r * r) S
  let r4 := cdiv (r2 * r2) S
  let r8 := cdiv (r4 * r4) S
  let err := cdiv r8 20160
  ⟨acc.lo - err, acc.hi + err⟩

private lemma cdiv_sq_bound {r : ℤ} {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (r : ℝ) / S) :
    x ^ 2 ≤ ((cdiv (r * r) S : ℤ) : ℝ) / S := by
  have hS : (0 : ℝ) < S := S_pos
  have hS_int : (0 : ℤ) < S := by decide
  have h1 : x ^ 2 ≤ ((r : ℝ) / S) ^ 2 := by nlinarith
  have h2 : ((r : ℝ) / S) ^ 2 = (((r * r : ℤ) : ℝ) / S) / S := by push_cast; ring
  have h3 := div_le_cdiv (a := r * r) hS_int
  calc x ^ 2 ≤ (((r * r : ℤ) : ℝ) / S) / S := h2 ▸ h1
    _ ≤ ((cdiv (r * r) S : ℤ) : ℝ) / S := div_le_div_of_nonneg_right h3 hS.le

private lemma cdiv_nonneg_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ cdiv a b := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h : (0 : ℝ) ≤ (cdiv a b : ℝ) :=
    le_trans (div_nonneg haR (Int.cast_pos.mpr hb).le) (div_le_cdiv hb)
  exact_mod_cast h

private lemma err_pow8_bound {a : RInt} {x : ℝ} (ha : a.mem x) :
    let r := a.absMax
    let r2 := cdiv (r * r) S
    let r4 := cdiv (r2 * r2) S
    let r8 := cdiv (r4 * r4) S
    let err := cdiv r8 20160
    |x| ^ 8 / 40320 * 2 ≤ (err : ℝ) / S := by
  intro r r2 r4 r8 err
  have hS : (0 : ℝ) < S := S_pos
  have hx1 : |x| ≤ (r : ℝ) / S := a.abs_le_absMax ha
  have hx2 : |x| ^ 2 ≤ (r2 : ℝ) / S := cdiv_sq_bound (abs_nonneg x) hx1
  have hx4 : (|x| ^ 2) ^ 2 ≤ (r4 : ℝ) / S := cdiv_sq_bound (sq_nonneg _) hx2
  have hx8 : ((|x| ^ 2) ^ 2) ^ 2 ≤ (r8 : ℝ) / S := cdiv_sq_bound (sq_nonneg _) hx4
  have h8 : |x| ^ 8 ≤ (r8 : ℝ) / S := by convert hx8 using 1; ring
  have h20160 : (0 : ℤ) < 20160 := by decide
  have hcd := div_le_cdiv (a := r8) h20160
  calc |x| ^ 8 / 40320 * 2 = |x| ^ 8 / ((20160 : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((r8 : ℝ) / S) / ((20160 : ℤ) : ℝ) := div_le_div_of_nonneg_right h8 (by norm_num)
    _ = ((r8 : ℝ) / ((20160 : ℤ) : ℝ)) / S := by ring
    _ ≤ (err : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le

private lemma rExpSmall_mem {a : RInt} {x : ℝ} (ha : a.mem x) (hx : a.absMax ≤ S) :
    (rExpSmall a).mem (Real.exp x) := by
  have hS : (0 : ℝ) < S := S_pos
  have habs : |x| ≤ 1 := by
    have h1 := a.abs_le_absMax ha
    have h2 : (a.absMax : ℝ) / S ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hx)
    exact h1.trans h2
  have hxc : ‖(x : ℂ)‖ / (Nat.succ 8 : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hbd := Complex.exp_bound' (x := (x : ℂ)) (n := 8) hxc
  have hre_bd :
      |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040)| ≤ |x| ^ 8 / 40320 * 2 := by
    have hsum : (∑ m ∈ Finset.range 8, (x : ℂ) ^ m / (m.factorial : ℂ)) =
        ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
          x ^ 6 / 720 + x ^ 7 / 5040 : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs] at hbd
    simpa [Nat.factorial] using hbd
  have hpoly :
      (((((((RInt.one.add a).add ((a.mul a).divPos 2)).add
        (((a.mul a).mul a).divPos 6)).add
        ((((a.mul a).mul a).mul a).divPos 24)).add
        (((((a.mul a).mul a).mul a).mul a).divPos 120)).add
        ((((((a.mul a).mul a).mul a).mul a).mul a).divPos 720)).add
        (((((((a.mul a).mul a).mul a).mul a).mul a).mul a).divPos 5040)).mem
        (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
          x ^ 6 / 720 + x ^ 7 / 5040) := by
    have h2 := RInt.mem_mul ha ha
    have h3 := RInt.mem_mul h2 ha
    have h4 := RInt.mem_mul h3 ha
    have h5 := RInt.mem_mul h4 ha
    have h6 := RInt.mem_mul h5 ha
    have h7 := RInt.mem_mul h6 ha
    have hm := RInt.mem_add (RInt.mem_add (RInt.mem_add (RInt.mem_add (RInt.mem_add
      (RInt.mem_add (RInt.mem_add RInt.mem_one ha) (RInt.mem_divPos h2 2 (by decide)))
      (RInt.mem_divPos h3 6 (by decide))) (RInt.mem_divPos h4 24 (by decide)))
      (RInt.mem_divPos h5 120 (by decide))) (RInt.mem_divPos h6 720 (by decide)))
      (RInt.mem_divPos h7 5040 (by decide))
    convert hm using 1
    push_cast; ring
  have herr := err_pow8_bound ha
  have hdiff := abs_le.mp (hre_bd.trans herr)
  simp only [RInt.mem, rExpSmall, Int.cast_sub, Int.cast_add, sub_div, add_div] at hpoly ⊢
  constructor <;> linarith [hpoly.1, hpoly.2, hdiff.1, hdiff.2]

private def rExpVia16 (a : RInt) : RInt :=
  rPow16 (rExpSmall (a.divPos 16))

private lemma rExpVia16_mem {a : RInt} {x : ℝ} (ha : a.mem x)
    (hx : (a.divPos 16).absMax ≤ S) : (rExpVia16 a).mem (Real.exp x) := by
  have h1 : Real.exp x = (Real.exp (x / 16)) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1]
  have hdiv : (a.divPos 16).mem (x / 16) := by
    simpa using RInt.mem_divPos ha 16 (by decide)
  exact rPow16_mem (rExpSmall_mem hdiv hx)

private lemma log_mem_of_cert (p : ℕ) (hp : 0 < p) (lo hi : ℤ)
    (h1 : (RInt.mk lo lo |>.divPos 16).absMax ≤ S)
    (h2 : (RInt.mk hi hi |>.divPos 16).absMax ≤ S)
    (hlo : (rExpVia16 ⟨lo, lo⟩).hi ≤ (p : ℤ) * S)
    (hhi : (p : ℤ) * S ≤ (rExpVia16 ⟨hi, hi⟩).lo) :
    (RInt.mk lo hi).mem (Real.log p) := by
  have hS : (0 : ℝ) < S := S_pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmem_lo : (RInt.mk lo lo).mem ((lo : ℝ) / S) := ⟨le_rfl, le_rfl⟩
  have hmem_hi : (RInt.mk hi hi).mem ((hi : ℝ) / S) := ⟨le_rfl, le_rfl⟩
  have he_lo := rExpVia16_mem hmem_lo h1
  have he_hi := rExpVia16_mem hmem_hi h2
  have hloR : ((rExpVia16 ⟨lo, lo⟩).hi : ℝ) / S ≤ p := by
    rw [div_le_iff₀ hS]; exact_mod_cast hlo
  have hhiR : (p : ℝ) ≤ ((rExpVia16 ⟨hi, hi⟩).lo : ℝ) / S := by
    rw [le_div_iff₀ hS]; exact_mod_cast hhi
  constructor
  · exact (Real.le_log_iff_exp_le hp_pos).mpr (he_lo.2.trans hloR)
  · exact (Real.log_le_iff_le_exp hp_pos).mpr (hhiR.trans he_hi.1)

private lemma rpow_neg_three_fourths_mem_of_cert (p : ℕ) (hp : 0 < p) (lo hi : ℤ)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 4 * (p : ℤ) ^ 3 ≤ S ^ 4)
    (hhi : S ^ 4 ≤ hi ^ 4 * (p : ℤ) ^ 3) :
    (RInt.mk lo hi).mem ((p : ℝ) ^ (-(3 / 4 : ℝ))) := by
  have hS : (0 : ℝ) < S := S_pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  have hpow4 : ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) * (p : ℝ) ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
    field_simp [hp_pos.ne']
  constructor
  · have h1 : ((lo : ℝ) / S) ^ 4 * (p : ℝ) ^ 3 ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast hlo
    have h2 : ((lo : ℝ) / S) ^ 4 ≤ ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 := by
      have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
      nlinarith
    have hlo_nn : 0 ≤ (lo : ℝ) / S := div_nonneg (by exact_mod_cast hlo0) hS.le
    by_contra hlt
    push Not at hlt
    have h4 : ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 < ((lo : ℝ) / S) ^ 4 :=
      pow_lt_pow_left₀ hlt hpow_pos.le (by norm_num)
    linarith
  · have h1 : 1 ≤ ((hi : ℝ) / S) ^ 4 * (p : ℝ) ^ 3 := by
      rw [div_pow, div_mul_eq_mul_div, one_le_div (by positivity)]
      exact_mod_cast hhi
    have h2 : ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ ((hi : ℝ) / S) ^ 4 := by
      have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
      nlinarith
    have hhi_nn : 0 ≤ (hi : ℝ) / S := div_nonneg (by exact_mod_cast hhi0) hS.le
    by_contra hlt
    push Not at hlt
    have h4 : ((hi : ℝ) / S) ^ 4 < ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 :=
      pow_lt_pow_left₀ hlt hhi_nn (by norm_num)
    linarith

/-! Complex interval arithmetic -/

private structure CInt where
  re : RInt
  im : RInt
  deriving DecidableEq

private def CInt.mem (B : CInt) (z : ℂ) : Prop :=
  B.re.mem z.re ∧ B.im.mem z.im

private def CInt.add (a b : CInt) : CInt := ⟨a.re.add b.re, a.im.add b.im⟩
private def CInt.sub (a b : CInt) : CInt := ⟨a.re.sub b.re, a.im.sub b.im⟩
private def CInt.mul (a b : CInt) : CInt :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
private def CInt.scaleR (r : RInt) (c : CInt) : CInt := ⟨r.mul c.re, r.mul c.im⟩
private def CInt.divPos (c : CInt) (d : ℤ) : CInt := ⟨c.re.divPos d, c.im.divPos d⟩
private def CInt.mulInt (c : CInt) (k : ℤ) : CInt := ⟨c.re.mulInt k, c.im.mulInt k⟩
private def CInt.constRat (pr qr pi qi : ℤ) : CInt := ⟨RInt.constRat pr qr, RInt.constRat pi qi⟩
private def CInt.one : CInt := ⟨RInt.one, RInt.zero⟩
private def CInt.zero : CInt := ⟨RInt.zero, RInt.zero⟩

private def CInt.pow : CInt → ℕ → CInt
  | _, 0 => CInt.one
  | c, n + 1 => (CInt.pow c n).mul c

private def CInt.mulIPow (k : ℤ) (c : CInt) : CInt :=
  match Int.emod k 4 with
  | 0 => c
  | 1 => ⟨c.im.neg, c.re⟩
  | 2 => ⟨c.re.neg, c.im.neg⟩
  | _ => ⟨c.im, c.re.neg⟩

private lemma CInt.mem_add {a b : CInt} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) :
    (a.add b).mem (z + w) :=
  ⟨RInt.mem_add ha.1 hb.1, RInt.mem_add ha.2 hb.2⟩

private lemma CInt.mem_mul {a b : CInt} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) :
    (a.mul b).mem (z * w) := by
  refine ⟨?_, ?_⟩
  · dsimp only [CInt.mul]; simpa [Complex.mul_re] using RInt.mem_sub (RInt.mem_mul ha.1 hb.1) (RInt.mem_mul ha.2 hb.2)
  · dsimp only [CInt.mul]; simpa [Complex.mul_im] using RInt.mem_add (RInt.mem_mul ha.1 hb.2) (RInt.mem_mul ha.2 hb.1)

private lemma CInt.mem_scaleR {r : RInt} {x : ℝ} {c : CInt} {z : ℂ}
    (hr : r.mem x) (hc : c.mem z) : (CInt.scaleR r c).mem ((x : ℂ) * z) := by
  refine ⟨?_, ?_⟩
  · dsimp only [CInt.scaleR]; simpa [Complex.mul_re] using RInt.mem_mul hr hc.1
  · dsimp only [CInt.scaleR]; simpa [Complex.mul_im] using RInt.mem_mul hr hc.2

private lemma CInt.mem_divPos {c : CInt} {z : ℂ} (hc : c.mem z) (d : ℤ) (hd : 0 < d) :
    (c.divPos d).mem (z / (d : ℂ)) := by
  have hdR : (d : ℂ) = ((d : ℝ) : ℂ) := by simp
  rw [hdR]
  refine ⟨?_, ?_⟩
  · dsimp only [CInt.divPos]; simpa [Complex.div_ofReal_re] using RInt.mem_divPos hc.1 d hd
  · dsimp only [CInt.divPos]; simpa [Complex.div_ofReal_im] using RInt.mem_divPos hc.2 d hd

private lemma CInt.mem_mulInt {c : CInt} {z : ℂ} (hc : c.mem z) (k : ℤ) :
    (c.mulInt k).mem (z * (k : ℂ)) := by
  have hkR : (k : ℂ) = ((k : ℝ) : ℂ) := by simp
  rw [hkR]
  refine ⟨?_, ?_⟩
  · dsimp only [CInt.mulInt]; simpa [Complex.mul_re] using RInt.mem_mulInt hc.1 k
  · dsimp only [CInt.mulInt]; simpa [Complex.mul_im] using RInt.mem_mulInt hc.2 k

private lemma CInt.mem_constRat (pr qr : ℤ) (hqr : 0 < qr) (pi qi : ℤ) (hqi : 0 < qi) :
    (CInt.constRat pr qr pi qi).mem (((pr : ℝ) / (qr : ℝ) : ℂ) + ((pi : ℝ) / (qi : ℝ) : ℂ) * I) := by
  refine ⟨?_, ?_⟩
  · dsimp only [CInt.constRat]
    have hre : (((pr : ℝ) / (qr : ℝ) : ℂ) + ((pi : ℝ) / (qi : ℝ) : ℂ) * I).re = (pr : ℝ) / (qr : ℝ) := by simp
    rw [hre]; exact RInt.mem_constRat pr qr hqr
  · dsimp only [CInt.constRat]
    have him : (((pr : ℝ) / (qr : ℝ) : ℂ) + ((pi : ℝ) / (qi : ℝ) : ℂ) * I).im = (pi : ℝ) / (qi : ℝ) := by simp
    rw [him]; exact RInt.mem_constRat pi qi hqi

private lemma CInt.mem_one : CInt.one.mem 1 := ⟨RInt.mem_one, RInt.mem_zero⟩
private lemma CInt.mem_zero : CInt.zero.mem 0 := ⟨RInt.mem_zero, RInt.mem_zero⟩

private lemma CInt.mem_pow {c : CInt} {z : ℂ} (hc : c.mem z) : ∀ n : ℕ, (c.pow n).mem (z ^ n)
  | 0 => by simpa [CInt.pow] using CInt.mem_one
  | n + 1 => by
    rw [pow_succ]
    exact CInt.mem_mul (CInt.mem_pow hc n) hc

private lemma CInt.mem_mulIPow (k : ℤ) {c : CInt} {z : ℂ} (hc : c.mem z) :
    (CInt.mulIPow k c).mem (I ^ k * z) := by
  have hk : k = 4 * (k / 4) + k % 4 := by omega
  have hIk : (I : ℂ) ^ k = (I : ℂ) ^ (k % 4) := by
    conv_lhs => rw [hk]
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, show (I : ℂ) ^ (4 : ℤ) = 1 by norm_num,
      one_zpow, one_mul]
  rw [hIk]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold CInt.mulIPow
  change (match k % 4 with
    | 0 => c
    | 1 => ⟨c.im.neg, c.re⟩
    | 2 => ⟨c.re.neg, c.im.neg⟩
    | _ => ⟨c.im, c.re.neg⟩).mem _
  rcases hmod with h | h | h | h <;> rw [h]
  · simpa using hc
  · refine ⟨?_, ?_⟩
    · simpa [Complex.mul_re] using RInt.mem_neg hc.2
    · simpa [Complex.mul_im] using hc.1
  · refine ⟨?_, ?_⟩
    · simpa [show (I : ℂ) ^ (2 : ℤ) = -1 by norm_num] using RInt.mem_neg hc.1
    · simpa [show (I : ℂ) ^ (2 : ℤ) = -1 by norm_num] using RInt.mem_neg hc.2
  · refine ⟨?_, ?_⟩
    · have hI3 : (I : ℂ) ^ (3 : ℤ) = -I := by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add₀ Complex.I_ne_zero]
        norm_num
      simpa [hI3, Complex.mul_re] using hc.2
    · have hI3 : (I : ℂ) ^ (3 : ℤ) = -I := by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add₀ Complex.I_ne_zero]
        norm_num
      simpa [hI3, Complex.mul_im] using RInt.mem_neg hc.1

private def cExpISmall (t : RInt) : CInt :=
  let t2 := t.mul t
  let t3 := t2.mul t
  let t4 := t2.mul t2
  let t5 := t4.mul t
  let t6 := t4.mul t2
  let t7 := t6.mul t
  let re := (((RInt.one.sub (t2.divPos 2)).add (t4.divPos 24)).sub (t6.divPos 720))
  let im := (((t.sub (t3.divPos 6)).add (t5.divPos 120)).sub (t7.divPos 5040))
  let r := t.absMax
  let r2 := cdiv (r * r) S
  let r4 := cdiv (r2 * r2) S
  let r8 := cdiv (r4 * r4) S
  let err := cdiv r8 20160
  ⟨⟨re.lo - err, re.hi + err⟩, ⟨im.lo - err, im.hi + err⟩⟩

private lemma cExpISmall_mem {t : RInt} {θ : ℝ} (ht : t.mem θ) (habs : t.absMax ≤ S) :
    (cExpISmall t).mem (Complex.exp ((θ : ℂ) * I)) := by
  have hS : (0 : ℝ) < S := S_pos
  have hθ : |θ| ≤ 1 :=
    (t.abs_le_absMax ht).trans ((div_le_one hS).mpr (by exact_mod_cast habs))
  have hnorm : ‖(θ : ℂ) * I‖ = |θ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hxc : ‖(θ : ℂ) * I‖ / (Nat.succ 8 : ℝ) ≤ 1 / 2 := by rw [hnorm]; linarith
  have hbd := Complex.exp_bound' (x := (θ : ℂ) * I) (n := 8) hxc
  rw [hnorm] at hbd
  have herr := err_pow8_bound ht
  have hsum : (∑ m ∈ Finset.range 8, ((θ : ℂ) * I) ^ m / (m.factorial : ℂ)) =
      ((1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 : ℝ) : ℂ) +
      ((θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 : ℝ) : ℂ) * I := by
    simp [Finset.sum_range_succ, Nat.factorial]
    apply Complex.ext
    · simp [pow_succ]; ring
    · simp [pow_succ]; ring
  rw [hsum] at hbd
  have hnorm_le : ‖Complex.exp ((θ : ℂ) * I) -
      (((1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 : ℝ) : ℂ) +
       ((θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 : ℝ) : ℂ) * I)‖ ≤
      ((cdiv (cdiv (cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S *
        cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S) S) 20160 : ℤ) : ℝ) / S := by
    have hfac : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac] at hbd
    exact hbd.trans herr
  let pR : ℝ := 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720
  let pI : ℝ := θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040
  have hre_diff :
      |(Complex.exp ((θ : ℂ) * I)).re - pR| ≤
      ((cdiv (cdiv (cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S *
        cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S) S) 20160 : ℤ) : ℝ) / S := by
    have h1 := Complex.abs_re_le_norm (Complex.exp ((θ : ℂ) * I) - ((pR : ℂ) + (pI : ℂ) * I))
    have hre_eq : (Complex.exp ((θ : ℂ) * I) - ((pR : ℂ) + (pI : ℂ) * I)).re =
        (Complex.exp ((θ : ℂ) * I)).re - pR := by simp
    rw [← hre_eq]
    exact h1.trans hnorm_le
  have him_diff :
      |(Complex.exp ((θ : ℂ) * I)).im - pI| ≤
      ((cdiv (cdiv (cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S *
        cdiv (cdiv (t.absMax * t.absMax) S * cdiv (t.absMax * t.absMax) S) S) S) 20160 : ℤ) : ℝ) / S := by
    have h1 := Complex.abs_im_le_norm (Complex.exp ((θ : ℂ) * I) - ((pR : ℂ) + (pI : ℂ) * I))
    have him_eq : (Complex.exp ((θ : ℂ) * I) - ((pR : ℂ) + (pI : ℂ) * I)).im =
        (Complex.exp ((θ : ℂ) * I)).im - pI := by simp
    rw [← him_eq]
    exact h1.trans hnorm_le
  have ht2 := RInt.mem_mul ht ht
  have ht3 := RInt.mem_mul ht2 ht
  have ht4 := RInt.mem_mul ht2 ht2
  have ht5 := RInt.mem_mul ht4 ht
  have ht6 := RInt.mem_mul ht4 ht2
  have ht7 := RInt.mem_mul ht6 ht
  have hre_mem :
      (((RInt.one.sub ((t.mul t).divPos 2)).add (((t.mul t).mul (t.mul t)).divPos 24)).sub
        ((((t.mul t).mul (t.mul t)).mul (t.mul t)).divPos 720)).mem pR := by
    have h := RInt.mem_sub (RInt.mem_add (RInt.mem_sub RInt.mem_one (RInt.mem_divPos ht2 2 (by decide)))
      (RInt.mem_divPos ht4 24 (by decide))) (RInt.mem_divPos ht6 720 (by decide))
    convert h using 1; simp only [pR]; push_cast; ring
  have him_mem :
      (((t.sub (((t.mul t).mul t).divPos 6)).add
        ((((t.mul t).mul (t.mul t)).mul t).divPos 120)).sub
        (((((t.mul t).mul (t.mul t)).mul (t.mul t)).mul t).divPos 5040)).mem pI := by
    have h := RInt.mem_sub (RInt.mem_add (RInt.mem_sub ht (RInt.mem_divPos ht3 6 (by decide)))
      (RInt.mem_divPos ht5 120 (by decide))) (RInt.mem_divPos ht7 5040 (by decide))
    convert h using 1; simp only [pI]; push_cast; ring
  have hr_abs := abs_le.mp hre_diff
  have hi_abs := abs_le.mp him_diff
  refine ⟨?_, ?_⟩
  · simp only [RInt.mem, cExpISmall, Int.cast_sub, Int.cast_add, sub_div, add_div] at hre_mem ⊢
    constructor <;> linarith [hre_mem.1, hre_mem.2, hr_abs.1, hr_abs.2]
  · simp only [RInt.mem, cExpISmall, Int.cast_sub, Int.cast_add, sub_div, add_div] at him_mem ⊢
    constructor <;> linarith [him_mem.1, him_mem.2, hi_abs.1, hi_abs.2]

private def piI : RInt := ⟨314159265, 314159266⟩
private def piHalfI : RInt := piI.divPos 2

private lemma piHalfI_mem : piHalfI.mem (Real.pi / 2) := by
  have hpi : piI.mem Real.pi := by
    simp only [RInt.mem, piI, S]
    constructor
    · linarith [Real.pi_gt_d20]
    · linarith [Real.pi_lt_d20]
  unfold piHalfI
  simpa using RInt.mem_divPos hpi 2 (by decide)

private def cExpIShift (theta : RInt) (k : ℤ) : CInt :=
  CInt.mulIPow k (cExpISmall (theta.sub (piHalfI.mulInt k)))

private lemma cExpIShift_mem {theta : RInt} {θ : ℝ} (ht : theta.mem θ) (k : ℤ)
    (habs : (theta.sub (piHalfI.mulInt k)).absMax ≤ S) :
    (cExpIShift theta k).mem (Complex.exp ((θ : ℂ) * I)) := by
  have hrem : (theta.sub (piHalfI.mulInt k)).mem (θ - (Real.pi / 2) * (k : ℝ)) :=
    RInt.mem_sub ht (RInt.mem_mulInt piHalfI_mem k)
  have hexp_split : Complex.exp ((θ : ℂ) * I) =
      (I : ℂ) ^ k * Complex.exp (((θ - (Real.pi / 2) * (k : ℝ) : ℝ) : ℂ) * I) := by
    have hI : Complex.exp ((Real.pi / 2 : ℂ) * I) = I := by
      rw [Complex.exp_mul_I]; simp
    have hIk : (I : ℂ) ^ k = Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℂ) * I)) := by
      rw [Complex.exp_int_mul, hI]
    rw [hIk, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_split]
  exact CInt.mem_mulIPow k (cExpISmall_mem hrem habs)

private def isqrtStep (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if x = 0 then 0 else isqrtStep n k ((x + n / x) / 2)

private def fastSqrtLo (n : ℕ) : ℕ :=
  let r := isqrtStep n 25 100000000
  if r * r ≤ n then r else 0

private def fastSqrtHi (n : ℕ) : ℕ :=
  let r := isqrtStep n 25 100000000 + 1
  if n ≤ r * r then r else n + 1

private lemma fastSqrtLo_sq_le (n : ℕ) : fastSqrtLo n * fastSqrtLo n ≤ n := by
  unfold fastSqrtLo; dsimp only; split_ifs with h
  · exact h
  · simp

private lemma le_fastSqrtHi_sq (n : ℕ) : n ≤ fastSqrtHi n * fastSqrtHi n := by
  unfold fastSqrtHi; dsimp only; split_ifs with h
  · exact h
  · nlinarith

private def cNormLo (c : CInt) : ℤ :=
  let ax := c.re.absMin
  let ay := c.im.absMin
  (fastSqrtLo (ax * ax + ay * ay).toNat : ℤ)

private def cNormHi (c : CInt) : ℤ :=
  let ax := c.re.absMax
  let ay := c.im.absMax
  (fastSqrtHi (ax * ax + ay * ay).toNat : ℤ)

private lemma cNormLo_le_norm {c : CInt} {z : ℂ} (hc : c.mem z) :
    (cNormLo c : ℝ) / S ≤ ‖z‖ := by
  have hS : (0 : ℝ) < S := S_pos
  have hax := c.re.absMin_le_abs hc.1
  have hay := c.im.absMin_le_abs hc.2
  have hax0 : 0 ≤ c.re.absMin := c.re.absMin_nonneg
  have hay0 : 0 ≤ c.im.absMin := c.im.absMin_nonneg
  have hsq_nn : 0 ≤ c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin := by positivity
  have hnat : ((fastSqrtLo (c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat : ℤ) : ℝ) ^ 2 ≤
      ((c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin : ℤ) : ℝ) := by
    have h1 : fastSqrtLo (c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat ^ 2 ≤
        (c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat := by
      simpa [sq] using fastSqrtLo_sq_le (c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat
    have h2 : (((c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat : ℤ) : ℝ) =
        ((c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hsq_nn
    rw [← h2]
    exact_mod_cast h1
  have hnorm_sq : ((cNormLo c : ℝ) / S) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hx_sq : ((c.re.absMin : ℝ) / S) ^ 2 ≤ z.re * z.re := by
      have : |z.re| ^ 2 = z.re * z.re := by rw [sq_abs]; ring
      rw [← this]; nlinarith [div_nonneg (show (0 : ℝ) ≤ (c.re.absMin : ℝ) by exact_mod_cast hax0) hS.le]
    have hy_sq : ((c.im.absMin : ℝ) / S) ^ 2 ≤ z.im * z.im := by
      have : |z.im| ^ 2 = z.im * z.im := by rw [sq_abs]; ring
      rw [← this]; nlinarith [div_nonneg (show (0 : ℝ) ≤ (c.im.absMin : ℝ) by exact_mod_cast hay0) hS.le]
    calc ((cNormLo c : ℝ) / S) ^ 2
        = ((fastSqrtLo (c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin).toNat : ℤ) : ℝ) ^ 2 / S ^ 2 := by
          simp [cNormLo, div_pow]
      _ ≤ ((c.re.absMin * c.re.absMin + c.im.absMin * c.im.absMin : ℤ) : ℝ) / S ^ 2 :=
          div_le_div_of_nonneg_right hnat (by positivity)
      _ = ((c.re.absMin : ℝ) / S) ^ 2 + ((c.im.absMin : ℝ) / S) ^ 2 := by push_cast; ring
      _ ≤ z.re * z.re + z.im * z.im := add_le_add hx_sq hy_sq
  have hlo_nn : 0 ≤ (cNormLo c : ℝ) / S := by
    unfold cNormLo; positivity
  nlinarith [norm_nonneg z]

private lemma norm_le_cNormHi {c : CInt} {z : ℂ} (hc : c.mem z) :
    ‖z‖ ≤ (cNormHi c : ℝ) / S := by
  have hS : (0 : ℝ) < S := S_pos
  have hax := c.re.abs_le_absMax hc.1
  have hay := c.im.abs_le_absMax hc.2
  have hax0 : 0 ≤ c.re.absMax := c.re.absMax_nonneg
  have hay0 : 0 ≤ c.im.absMax := c.im.absMax_nonneg
  have hsq_nn : 0 ≤ c.re.absMax * c.re.absMax + c.im.absMax * c.im.absMax := by positivity
  have hnat : ((c.re.absMax * c.re.absMax + c.im.absMax * c.im.absMax : ℤ) : ℝ) ≤
      (cNormHi c : ℝ) ^ 2 := by
    unfold cNormHi
    dsimp only
    set sqN := (c.re.absMax * c.re.absMax + c.im.absMax * c.im.absMax).toNat
    have h2 : ((sqN : ℤ) : ℝ) =
        ((c.re.absMax * c.re.absMax + c.im.absMax * c.im.absMax : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hsq_nn
    rw [← h2]
    have h1 : sqN ≤ fastSqrtHi sqN ^ 2 := by simpa [sq] using le_fastSqrtHi_sq sqN
    exact_mod_cast h1
  have hhi_nn : 0 ≤ (cNormHi c : ℝ) / S := by
    unfold cNormHi; positivity
  have hnorm_sq : ‖z‖ ^ 2 ≤ ((cNormHi c : ℝ) / S) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hx_sq : z.re * z.re ≤ ((c.re.absMax : ℝ) / S) ^ 2 := by
      have : |z.re| ^ 2 = z.re * z.re := by rw [sq_abs]; ring
      rw [← this]; nlinarith [abs_nonneg z.re]
    have hy_sq : z.im * z.im ≤ ((c.im.absMax : ℝ) / S) ^ 2 := by
      have : |z.im| ^ 2 = z.im * z.im := by rw [sq_abs]; ring
      rw [← this]; nlinarith [abs_nonneg z.im]
    calc z.re * z.re + z.im * z.im
        ≤ ((c.re.absMax : ℝ) / S) ^ 2 + ((c.im.absMax : ℝ) / S) ^ 2 := add_le_add hx_sq hy_sq
      _ = ((c.re.absMax * c.re.absMax + c.im.absMax * c.im.absMax : ℤ) : ℝ) / S ^ 2 := by
          push_cast; ring
      _ ≤ (cNormHi c : ℝ) ^ 2 / S ^ 2 := div_le_div_of_nonneg_right hnat (by positivity)
      _ = ((cNormHi c : ℝ) / S) ^ 2 := by ring
  nlinarith [norm_nonneg z]

/-! Certified prime intervals for `p ∈ {2, 3, 5, 7, 11, 13}` -/

private def logI2 : RInt := ⟨69314518, 69314919⟩
private def logI3 : RInt := ⟨109861028, 109861429⟩
private def logI5 : RInt := ⟨160943591, 160943992⟩
private def logI7 : RInt := ⟨194590814, 194591215⟩
private def logI11 : RInt := ⟨239789327, 239789728⟩
private def logI13 : RInt := ⟨256494735, 256495136⟩

private def magI2 : RInt := ⟨59460355, 59460356⟩
private def magI3 : RInt := ⟨43869133, 43869134⟩
private def magI5 : RInt := ⟨29906975, 29906976⟩
private def magI7 : RInt := ⟨23236808, 23236809⟩
private def magI11 : RInt := ⟨16556002, 16556003⟩
private def magI13 : RInt := ⟨14606376, 14606377⟩

private def phase0I2 : CInt := ⟨⟨-83253847, -83250521⟩, ⟨-55402254, -55396081⟩⟩
private def phase0I3 : CInt := ⟨⟨12946975, 12952145⟩, ⟨-99158335, -99157663⟩⟩
private def phase0I5 : CInt := ⟨⟨-9984048, -9978891⟩, ⟨-99500863, -99500344⟩⟩
private def phase0I7 : CInt := ⟨⟨94847344, 94849033⟩, ⟨31680432, 31685836⟩⟩
private def phase0I11 : CInt := ⟨⟨66536690, 66544031⟩, ⟨74645739, 74650600⟩⟩
private def phase0I13 : CInt := ⟨⟨27980473, 27985819⟩, ⟨-96005654, -96004173⟩⟩

private def stepI2 : CInt := ⟨⟨94054171, 94054249⟩, ⟨-33967823, -33967603⟩⟩
private def stepI3 : CInt := ⟨⟨85288576, 85288780⟩, ⟨-52209715, -52209397⟩⟩
private def stepI5 : CInt := ⟨⟨69330631, 69332077⟩, ⟨-72063966, -72062613⟩⟩
private def stepI7 : CInt := ⟨⟨56285742, 56286146⟩, ⟨-82655367, -82655074⟩⟩
private def stepI11 : CInt := ⟨⟨36333728, 36333951⟩, ⟨-93165765, -93165681⟩⟩
private def stepI13 : CInt := ⟨⟨28434248, 28434463⟩, ⟨-95872278, -95872214⟩⟩

private def logI : ℕ → RInt
  | 1 => RInt.zero
  | 2 => logI2
  | 3 => logI3
  | 4 => logI2.add logI2
  | 5 => logI5
  | 6 => logI2.add logI3
  | 7 => logI7
  | 8 => (logI2.add logI2).add logI2
  | 9 => logI3.add logI3
  | 10 => logI2.add logI5
  | 11 => logI11
  | 12 => (logI2.add logI2).add logI3
  | 13 => logI13
  | 14 => logI2.add logI7
  | 15 => logI3.add logI5
  | 16 => ((logI2.add logI2).add logI2).add logI2
  | _ => RInt.zero

private def pPowI (j : ℕ) (mag : RInt) (ph0 st : CInt) : CInt :=
  CInt.scaleR mag (ph0.mul (st.pow j))

private def nPowI (j : ℕ) : ℕ → CInt
  | 1 => CInt.one
  | 2 => pPowI j magI2 phase0I2 stepI2
  | 3 => pPowI j magI3 phase0I3 stepI3
  | 4 => let p2 := pPowI j magI2 phase0I2 stepI2; p2.mul p2
  | 5 => pPowI j magI5 phase0I5 stepI5
  | 6 => (pPowI j magI2 phase0I2 stepI2).mul (pPowI j magI3 phase0I3 stepI3)
  | 7 => pPowI j magI7 phase0I7 stepI7
  | 8 => let p2 := pPowI j magI2 phase0I2 stepI2; (p2.mul p2).mul p2
  | 9 => let p3 := pPowI j magI3 phase0I3 stepI3; p3.mul p3
  | 10 => (pPowI j magI2 phase0I2 stepI2).mul (pPowI j magI5 phase0I5 stepI5)
  | 11 => pPowI j magI11 phase0I11 stepI11
  | 12 => let p2 := pPowI j magI2 phase0I2 stepI2; (p2.mul p2).mul (pPowI j magI3 phase0I3 stepI3)
  | 13 => pPowI j magI13 phase0I13 stepI13
  | 14 => (pPowI j magI2 phase0I2 stepI2).mul (pPowI j magI7 phase0I7 stepI7)
  | 15 => (pPowI j magI3 phase0I3 stepI3).mul (pPowI j magI5 phase0I5 stepI5)
  | 16 => let p2 := pPowI j magI2 phase0I2 stepI2; let p4 := p2.mul p2; p4.mul p4
  | _ => CInt.zero

private def rPow : RInt → ℕ → RInt
  | _, 0 => RInt.one
  | a, n + 1 => (rPow a n).mul a

private lemma RInt.mem_rPow {a : RInt} {x : ℝ} (ha : a.mem x) : ∀ n : ℕ, (rPow a n).mem (x ^ n)
  | 0 => by simpa [rPow] using RInt.mem_one
  | n + 1 => by rw [pow_succ]; exact RInt.mem_mul (RInt.mem_rPow ha n) ha

private def factZ : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | 5 => 120
  | 6 => 720
  | 7 => 5040
  | _ => 1

private lemma factZ_eq (k : ℕ) (hk : k ≤ 7) : (factZ k : ℝ) = (k.factorial : ℝ) := by
  interval_cases k <;> norm_num [factZ, Nat.factorial]

private lemma factZ_pos (k : ℕ) : 0 < factZ k := by
  unfold factZ; split <;> decide

private def eTermI (n k : ℕ) : RInt :=
  (rPow (logI n).neg k).divPos (factZ k)

private noncomputable def centerJ (j : ℕ) : ℂ :=
  (3 / 4 : ℝ) + ((51 + 2 * (j : ℝ)) / 4 : ℝ) * I

private noncomputable def exactCoeff (j k : ℕ) : ℂ :=
  let c := centerJ j
  let e16 (i : ℕ) : ℂ := ((-(Real.log 16)) ^ i / (i.factorial : ℝ) : ℝ)
  (∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-c) * (((-(Real.log n)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) +
  ((1 / 2 : ℂ) * (16 : ℂ) ^ (-c)) * e16 k +
  ((c / 12) * (16 : ℂ) ^ (-c - 1)) * e16 k +
  (if k = 0 then 0 else ((1 / 12 : ℂ) * (16 : ℂ) ^ (-c - 1)) * e16 (k - 1)) +
  ((16 : ℂ) ^ (1 - c) * (c - 1)⁻¹) *
    (∑ m ∈ Finset.range (min 4 (k + 1)), e16 (k - m) * (-(c - 1)⁻¹) ^ m)

private def sumCInt : List CInt → CInt
  | [] => CInt.zero
  | x :: xs => x.add (sumCInt xs)

private def coeffI (j k : ℕ) : CInt :=
  let p1 := sumCInt ((List.range 15).map fun i =>
    let n := i + 1
    CInt.scaleR (eTermI n k) (nPowI j n))
  let n16 := nPowI j 16
  let half16 := n16.divPos 2
  let p2 := CInt.scaleR (eTermI 16 k) half16
  let inv16 := n16.divPos 16
  let bInt : ℤ := 51 + 2 * (j : ℤ)
  let cVal := CInt.constRat 3 4 bInt 4
  let term3a := (cVal.divPos 12).mul inv16
  let p3a := CInt.scaleR (eTermI 16 k) term3a
  let term3b := inv16.divPos 12
  let p3b := if k = 0 then CInt.zero else CInt.scaleR (eTermI 16 (k - 1)) term3b
  let mul16 := n16.mulInt 16
  let denom : ℤ := 1 + bInt * bInt
  let invCm1 := CInt.constRat (-4) denom (-4 * bInt) denom
  let negInvCm1 := CInt.constRat 4 denom (4 * bInt) denom
  let pref := mul16.mul invCm1
  let inner := sumCInt ((List.range (min 4 (k + 1))).map fun m =>
    CInt.scaleR (eTermI 16 (k - m)) (negInvCm1.pow m))
  let p4 := pref.mul inner
  (((p1.add p2).add p3a).add p3b).add p4

private def coeffsV : ℕ → ℕ → CInt
  | 0, 0 => ⟨⟨63630230, 63665822⟩, ⟨-58806926, -58771165⟩⟩
  | 0, 1 => ⟨⟨18762562, 18837753⟩, ⟨47865319, 47941806⟩⟩
  | 0, 2 => ⟨⟨-2860589, -2773979⟩, ⟨-19690255, -19600762⟩⟩
  | 0, 3 => ⟨⟨-787088, -716712⟩, ⟨5261886, 5335322⟩⟩
  | 0, 4 => ⟨⟨499798, 544298⟩, ⟨-1043333, -996689⟩⟩
  | 0, 5 => ⟨⟨-169268, -146184⟩, ⟨125689, 149905⟩⟩
  | 0, 6 => ⟨⟨27485, 37648⟩, ⟨-15402, -4754⟩⟩
  | 0, 7 => ⟨⟨-6315, -2425⟩, ⟨-2603, 1468⟩⟩
  | 1, 0 => ⟨⟨41067506, 41114001⟩, ⟨-44476147, -44428163⟩⟩
  | 1, 1 => ⟨⟨38403090, 38501780⟩, ⟨40850213, 40950824⟩⟩
  | 1, 2 => ⟨⟨-11402049, -11288173⟩, ⟨-19115722, -18999948⟩⟩
  | 1, 3 => ⟨⟨1602340, 1694617⟩, ⟨5867108, 5960856⟩⟩
  | 1, 4 => ⟨⟨19672, 77678⟩, ⟨-1383785, -1324882⟩⟩
  | 1, 5 => ⟨⟨-110010, -80152⟩, ⟨224431, 254733⟩⟩
  | 1, 6 => ⟨⟨23395, 36426⟩, ⟨-39317, -26096⟩⟩
  | 1, 7 => ⟨⟨-8634, -3690⟩, ⟨231, 5240⟩⟩
  | 2, 0 => ⟨⟨24187421, 24234803⟩, ⟨-20780239, -20729034⟩⟩
  | 2, 1 => ⟨⟨55524153, 55623403⟩, ⟨25123546, 25228222⟩⟩
  | 2, 2 => ⟨⟨-20019916, -19906385⟩, ⟨-14528440, -14410424⟩⟩
  | 2, 3 => ⟨⟨4452548, 4543859⟩, ⟨5296913, 5390983⟩⟩
  | 2, 4 => ⟨⟨-674025, -617026⟩, ⟨-1467065, -1408673⟩⟩
  | 2, 5 => ⟨⟨24010, 53159⟩, ⟨287532, 317288⟩⟩
  | 2, 6 => ⟨⟨2317, 14958⟩, ⟨-58633, -45754⟩⟩
  | 2, 7 => ⟨⟨-6173, -1400⟩, ⟨5107, 9958⟩⟩
  | 3, 0 => ⟨⟨17202521, 17261644⟩, ⟨9968649, 10030391⟩⟩
  | 3, 1 => ⟨⟨65910360, 66035451⟩, ⟨1558216, 1687504⟩⟩
  | 3, 2 => ⟨⟨-26701894, -26557681⟩, ⟨-5738891, -5591196⟩⟩
  | 3, 3 => ⟨⟨7080746, 7197543⟩, ⟨3234694, 3353370⟩⟩
  | 3, 4 => ⟨⟨-1430465, -1357075⟩, ⟨-1170447, -1096383⟩⟩
  | 3, 5 => ⟨⟨184759, 222523⟩, ⟨260981, 298865⟩⟩
  | 3, 6 => ⟨⟨-30265, -13791⟩, ⟨-62026, -45585⟩⟩
  | 3, 7 => ⟨⟨-1516, 4727⟩, ⟨5531, 11732⟩⟩
  | 4, 0 => ⟨⟨23361493, 23427384⟩, ⟨43413886, 43478435⟩⟩
  | 4, 1 => ⟨⟨65722897, 65857854⟩, ⟨-26765580, -26630763⟩⟩
  | 4, 2 => ⟨⟨-29232250, -29081419⟩, ⟨6364063, 6516161⟩⟩
  | 4, 3 => ⟨⟨8708986, 8827746⟩, ⟨-178606, -58297⟩⟩
  | 4, 4 => ⟨⟨-2009675, -1936915⟩, ⟨-474675, -400796⟩⟩
  | 4, 5 => ⟨⟨326680, 363283⟩, ⟨154234, 191441⟩⟩
  | 4, 6 => ⟨⟨-54866, -39218⟩, ⟨-48123, -32209⟩⟩
  | 4, 7 => ⟨⟨2095, 7919⟩, ⟨3574, 9503⟩⟩
  | 5, 0 => ⟨⟨43850281, 43929617⟩, ⟨73580591, 73657819⟩⟩
  | 5, 1 => ⟨⟨52587181, 52752553⟩, ⟨-54816428, -54653468⟩⟩
  | 5, 2 => ⟨⟨-25945395, -25757884⟩, ⟨19691592, 19876608⟩⟩
  | 5, 3 => ⟨⟨8619488, 8768823⟩, ⟨-4439585, -4292536⟩⟩
  | 5, 4 => ⟨⟨-2250705, -2158381⟩, ⟨504031, 594707⟩⟩
  | 5, 5 => ⟨⟨412818, 459603⟩, ⟨-19344, 26495⟩⟩
  | 5, 6 => ⟨⟨-76622, -56502⟩, ⟨-30469, -10797⟩⟩
  | 5, 7 => ⟨⟨3347, 10871⟩, ⟨1970, 9314⟩⟩
  | _, _ => CInt.zero

private lemma coeffsV_eq (j : ℕ) (hj : j ≤ 5) (k : ℕ) (hk : k ≤ 7) :
    coeffsV j k = coeffI j k := by
  interval_cases j <;> interval_cases k <;> decide

private def recenterCoeff (C : ℕ → CInt) (m : CInt) (k : ℕ) : CInt :=
  sumCInt ((List.range (8 - k)).map fun d =>
    let i := k + d
    let comb : ℤ := (Nat.choose i k : ℤ)
    ((C i).mul (m.pow d)).mulInt comb)

private def checkSubBox (j : ℕ) (mx_n mx_d my_n my_d rS : ℤ) : Bool :=
  let C := coeffsV j
  let m := CInt.constRat mx_n mx_d my_n my_d
  let b0 := recenterCoeff C m 0
  let lo0 := cNormLo b0
  let r1 := rS
  let r2 := cdiv (r1 * rS) S
  let r3 := cdiv (r2 * rS) S
  let r4 := cdiv (r3 * rS) S
  let r5 := cdiv (r4 * rS) S
  let r6 := cdiv (r5 * rS) S
  let r7 := cdiv (r6 * rS) S
  let err :=
    cdiv (cNormHi (recenterCoeff C m 1) * r1) S +
    cdiv (cNormHi (recenterCoeff C m 2) * r2) S +
    cdiv (cNormHi (recenterCoeff C m 3) * r3) S +
    cdiv (cNormHi (recenterCoeff C m 4) * r4) S +
    cdiv (cNormHi (recenterCoeff C m 5) * r5) S +
    cdiv (cNormHi (recenterCoeff C m 6) * r6) S +
    cdiv (cNormHi (recenterCoeff C m 7) * r7) S
  3200000 < lo0 - err

private lemma logI2_mem : logI2.mem (Real.log 2) :=
  log_mem_of_cert 2 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma logI3_mem : logI3.mem (Real.log 3) :=
  log_mem_of_cert 3 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma logI5_mem : logI5.mem (Real.log 5) :=
  log_mem_of_cert 5 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma logI7_mem : logI7.mem (Real.log 7) :=
  log_mem_of_cert 7 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma logI11_mem : logI11.mem (Real.log 11) :=
  log_mem_of_cert 11 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma logI13_mem : logI13.mem (Real.log 13) :=
  log_mem_of_cert 13 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma magI2_mem : magI2.mem ((2 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 2 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma magI3_mem : magI3.mem ((3 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 3 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma magI5_mem : magI5.mem ((5 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 5 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma magI7_mem : magI7.mem ((7 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 7 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma magI11_mem : magI11.mem ((11 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 11 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)
private lemma magI13_mem : magI13.mem ((13 : ℝ) ^ (-(3 / 4 : ℝ))) :=
  rpow_neg_three_fourths_mem_of_cert 13 (by norm_num) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma phase0I2_mem : phase0I2.mem (Complex.exp (((Real.log 2 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I2 = cExpIShift (logI2.scaleRat (-51) 4) (-6) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI2_mem (-51) 4 (by decide)) (-6) (by decide)
private lemma phase0I3_mem : phase0I3.mem (Complex.exp (((Real.log 3 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I3 = cExpIShift (logI3.scaleRat (-51) 4) (-9) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI3_mem (-51) 4 (by decide)) (-9) (by decide)
private lemma phase0I5_mem : phase0I5.mem (Complex.exp (((Real.log 5 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I5 = cExpIShift (logI5.scaleRat (-51) 4) (-13) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI5_mem (-51) 4 (by decide)) (-13) (by decide)
private lemma phase0I7_mem : phase0I7.mem (Complex.exp (((Real.log 7 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I7 = cExpIShift (logI7.scaleRat (-51) 4) (-16) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI7_mem (-51) 4 (by decide)) (-16) (by decide)
private lemma phase0I11_mem : phase0I11.mem (Complex.exp (((Real.log 11 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I11 = cExpIShift (logI11.scaleRat (-51) 4) (-19) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI11_mem (-51) 4 (by decide)) (-19) (by decide)
private lemma phase0I13_mem : phase0I13.mem (Complex.exp (((Real.log 13 * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)) := by
  rw [show phase0I13 = cExpIShift (logI13.scaleRat (-51) 4) (-21) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI13_mem (-51) 4 (by decide)) (-21) (by decide)

private lemma stepI2_mem : stepI2.mem (Complex.exp (((Real.log 2 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI2 = cExpIShift (logI2.scaleRat (-1) 2) 0 by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI2_mem (-1) 2 (by decide)) 0 (by decide)
private lemma stepI3_mem : stepI3.mem (Complex.exp (((Real.log 3 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI3 = cExpIShift (logI3.scaleRat (-1) 2) 0 by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI3_mem (-1) 2 (by decide)) 0 (by decide)
private lemma stepI5_mem : stepI5.mem (Complex.exp (((Real.log 5 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI5 = cExpIShift (logI5.scaleRat (-1) 2) (-1) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI5_mem (-1) 2 (by decide)) (-1) (by decide)
private lemma stepI7_mem : stepI7.mem (Complex.exp (((Real.log 7 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI7 = cExpIShift (logI7.scaleRat (-1) 2) (-1) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI7_mem (-1) 2 (by decide)) (-1) (by decide)
private lemma stepI11_mem : stepI11.mem (Complex.exp (((Real.log 11 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI11 = cExpIShift (logI11.scaleRat (-1) 2) (-1) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI11_mem (-1) 2 (by decide)) (-1) (by decide)
private lemma stepI13_mem : stepI13.mem (Complex.exp (((Real.log 13 * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) := by
  rw [show stepI13 = cExpIShift (logI13.scaleRat (-1) 2) (-1) by decide]
  exact cExpIShift_mem (by simpa using RInt.mem_scaleRat logI13_mem (-1) 2 (by decide)) (-1) (by decide)

private lemma logI_mem (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) : (logI n).mem (Real.log n) := by
  have hlm : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → Real.log (a * b) = Real.log a + Real.log b :=
    fun a b ha hb => Real.log_mul ha hb
  interval_cases n
  · simp [logI]; exact RInt.mem_zero
  · simpa [logI] using logI2_mem
  · simpa [logI] using logI3_mem
  · simpa [logI, show (4 : ℝ) = 2 * 2 by norm_num, hlm 2 2 (by norm_num) (by norm_num)] using
      RInt.mem_add logI2_mem logI2_mem
  · simpa [logI] using logI5_mem
  · simpa [logI, show (6 : ℝ) = 2 * 3 by norm_num, hlm 2 3 (by norm_num) (by norm_num)] using
      RInt.mem_add logI2_mem logI3_mem
  · simpa [logI] using logI7_mem
  · have h8 : Real.log 8 = Real.log 2 + Real.log 2 + Real.log 2 := by
      rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, hlm (2 * 2) 2 (by norm_num) (by norm_num),
        hlm 2 2 (by norm_num) (by norm_num)]
    simpa [logI, h8] using RInt.mem_add (RInt.mem_add logI2_mem logI2_mem) logI2_mem
  · simpa [logI, show (9 : ℝ) = 3 * 3 by norm_num, hlm 3 3 (by norm_num) (by norm_num)] using
      RInt.mem_add logI3_mem logI3_mem
  · simpa [logI, show (10 : ℝ) = 2 * 5 by norm_num, hlm 2 5 (by norm_num) (by norm_num)] using
      RInt.mem_add logI2_mem logI5_mem
  · simpa [logI] using logI11_mem
  · have h12 : Real.log 12 = Real.log 2 + Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 * 2 * 3 by norm_num, hlm (2 * 2) 3 (by norm_num) (by norm_num),
        hlm 2 2 (by norm_num) (by norm_num)]
    simpa [logI, h12] using RInt.mem_add (RInt.mem_add logI2_mem logI2_mem) logI3_mem
  · simpa [logI] using logI13_mem
  · simpa [logI, show (14 : ℝ) = 2 * 7 by norm_num, hlm 2 7 (by norm_num) (by norm_num)] using
      RInt.mem_add logI2_mem logI7_mem
  · simpa [logI, show (15 : ℝ) = 3 * 5 by norm_num, hlm 3 5 (by norm_num) (by norm_num)] using
      RInt.mem_add logI3_mem logI5_mem
  · have h16 : Real.log 16 = Real.log 2 + Real.log 2 + Real.log 2 + Real.log 2 := by
      rw [show (16 : ℝ) = 2 * 2 * 2 * 2 by norm_num,
        hlm (2 * 2 * 2) 2 (by norm_num) (by norm_num),
        hlm (2 * 2) 2 (by norm_num) (by norm_num),
        hlm 2 2 (by norm_num) (by norm_num)]
    simpa [logI, h16] using RInt.mem_add (RInt.mem_add (RInt.mem_add logI2_mem logI2_mem) logI2_mem) logI2_mem

private lemma pPowI_mem (j : ℕ) (p : ℕ) (hp : 0 < p) {mag : RInt} {ph0 st : CInt}
    (hmag : mag.mem ((p : ℝ) ^ (-(3 / 4 : ℝ))))
    (hph0 : ph0.mem (Complex.exp (((Real.log p * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I)))
    (hst : st.mem (Complex.exp (((Real.log p * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I))) :
    (pPowI j mag ph0 st).mem ((p : ℂ) ^ (-centerJ j)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (p : ℂ) ^ (-centerJ j) =
      (((p : ℝ) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (((Real.log p * ((-51 : ℝ) / 4) : ℝ) : ℂ) * I) *
          (Complex.exp (((Real.log p * ((-1 : ℝ) / 2) : ℝ) : ℂ) * I)) ^ j) := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [centerJ]
    push_cast
    ring
  rw [heq]
  exact CInt.mem_scaleR hmag (CInt.mem_mul hph0 (CInt.mem_pow hst j))

private lemma nat_mul_cpow (a b : ℕ) (s : ℂ) :
    ((a * b : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
    Complex.mul_cpow_ofReal_nonneg ha hb]

private lemma nPowI_mem (j : ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    (nPowI j n).mem ((n : ℂ) ^ (-centerJ j)) := by
  have h2 := pPowI_mem j 2 (by norm_num) magI2_mem phase0I2_mem stepI2_mem
  have h3 := pPowI_mem j 3 (by norm_num) magI3_mem phase0I3_mem stepI3_mem
  have h5 := pPowI_mem j 5 (by norm_num) magI5_mem phase0I5_mem stepI5_mem
  have h7 := pPowI_mem j 7 (by norm_num) magI7_mem phase0I7_mem stepI7_mem
  have h11 := pPowI_mem j 11 (by norm_num) magI11_mem phase0I11_mem stepI11_mem
  have h13 := pPowI_mem j 13 (by norm_num) magI13_mem phase0I13_mem stepI13_mem
  interval_cases n
  · simp only [nPowI, Nat.cast_one, Complex.one_cpow]; exact CInt.mem_one
  · exact h2
  · exact h3
  · rw [show ((4 : ℕ) : ℂ) = ((2 * 2 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h2 h2
  · exact h5
  · rw [show ((6 : ℕ) : ℂ) = ((2 * 3 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h2 h3
  · exact h7
  · rw [show ((8 : ℕ) : ℂ) = (((2 * 2) * 2 : ℕ) : ℂ) by norm_num, nat_mul_cpow, nat_mul_cpow]
    exact CInt.mem_mul (CInt.mem_mul h2 h2) h2
  · rw [show ((9 : ℕ) : ℂ) = ((3 * 3 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h3 h3
  · rw [show ((10 : ℕ) : ℂ) = ((2 * 5 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h2 h5
  · exact h11
  · rw [show ((12 : ℕ) : ℂ) = (((2 * 2) * 3 : ℕ) : ℂ) by norm_num, nat_mul_cpow, nat_mul_cpow]
    exact CInt.mem_mul (CInt.mem_mul h2 h2) h3
  · exact h13
  · rw [show ((14 : ℕ) : ℂ) = ((2 * 7 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h2 h7
  · rw [show ((15 : ℕ) : ℂ) = ((3 * 5 : ℕ) : ℂ) by norm_num, nat_mul_cpow]; exact CInt.mem_mul h3 h5
  · rw [show ((16 : ℕ) : ℂ) = (((2 * 2) * (2 * 2) : ℕ) : ℂ) by norm_num, nat_mul_cpow, nat_mul_cpow]
    exact CInt.mem_mul (CInt.mem_mul h2 h2) (CInt.mem_mul h2 h2)

private lemma eTermI_mem (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (k : ℕ) (hk : k ≤ 7) :
    (eTermI n k).mem ((-(Real.log n)) ^ k / (k.factorial : ℝ)) := by
  have h1 := RInt.mem_divPos (RInt.mem_rPow (RInt.mem_neg (logI_mem n hn1 hn16)) k) (factZ k) (factZ_pos k)
  simpa [eTermI, factZ_eq k hk] using h1

private lemma list_range_map_sum (f : ℕ → ℂ) : ∀ m : ℕ,
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, list_range_map_sum f m]

private lemma sumCInt_range_mem (m : ℕ) (fI : ℕ → CInt) (f : ℕ → ℂ)
    (hf : ∀ i < m, (fI i).mem (f i)) :
    (sumCInt ((List.range m).map fI)).mem (∑ i ∈ Finset.range m, f i) := by
  have haux : ∀ l : List ℕ, (∀ i ∈ l, (fI i).mem (f i)) →
      (sumCInt (l.map fI)).mem (l.map f).sum := by
    intro l hl
    induction l with
    | nil => simpa [sumCInt] using CInt.mem_zero
    | cons a t ih =>
      simp only [List.map_cons, sumCInt, List.sum_cons]
      exact CInt.mem_add (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))
  have hmem := haux (List.range m) (fun i hi => hf i (List.mem_range.mp hi))
  rwa [list_range_map_sum f m] at hmem

private lemma coeffI_mem (j k : ℕ) (hk : k ≤ 7) :
    (coeffI j k).mem (exactCoeff j k) := by
  unfold coeffI exactCoeff
  dsimp only
  -- Part 1: sum_{n=1}^{15}
  have hp1 :
      (sumCInt ((List.range 15).map fun i => CInt.scaleR (eTermI (i + 1) k) (nPowI j (i + 1)))).mem
        (∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-centerJ j) * (((-(Real.log n)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) := by
    have hsum_eq :
        ∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-centerJ j) * (((-(Real.log n)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
        ∑ i ∈ Finset.range 15, ((((-(Real.log ((i + 1 : ℕ) : ℝ))) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-centerJ j)) := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at h; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        simp only [hsub, mul_comm]
    rw [hsum_eq]
    refine sumCInt_range_mem 15 _ _ fun i hi => ?_
    exact CInt.mem_scaleR (eTermI_mem (i + 1) (by omega) (by omega) k hk)
      (nPowI_mem j (i + 1) (by omega) (by omega))
  -- Common 16^(-centerJ j)
  have h16 := nPowI_mem j 16 (by norm_num) (by norm_num)
  have he16 : ∀ i ≤ 7, (eTermI 16 i).mem ((-(Real.log 16)) ^ i / (i.factorial : ℝ)) :=
    fun i hi => by simpa using eTermI_mem 16 (by norm_num) (by norm_num) i hi
  -- Part 2: (1/2) * 16^(-c) * e16 k
  have hp2 :
      (CInt.scaleR (eTermI 16 k) ((nPowI j 16).divPos 2)).mem
        (((1 / 2 : ℂ) * (16 : ℂ) ^ (-centerJ j)) * (((-(Real.log 16)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) := by
    have hhalf : ((nPowI j 16).divPos 2).mem ((1 / 2 : ℂ) * (16 : ℂ) ^ (-centerJ j)) := by
      have h := CInt.mem_divPos h16 2 (by decide)
      convert h using 1; norm_num; ring
    have h := CInt.mem_scaleR (he16 k hk) hhalf
    convert h using 1; ring
  -- 16^(-c - 1) = 16^(-c) / 16
  have h16_inv : ((nPowI j 16).divPos 16).mem ((16 : ℂ) ^ (-centerJ j - 1)) := by
    have heq : (16 : ℂ) ^ (-centerJ j - 1) = (16 : ℂ) ^ (-centerJ j) / (16 : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one, div_eq_mul_inv]
    rw [heq]
    simpa using CInt.mem_divPos h16 16 (by decide)
  -- c = centerJ j
  let bInt : ℤ := 51 + 2 * (j : ℤ)
  have hcVal : (CInt.constRat 3 4 bInt 4).mem (centerJ j) := by
    have h := CInt.mem_constRat 3 4 (by decide) bInt 4 (by decide)
    convert h using 1
    simp [centerJ, bInt]
  -- Part 3a
  have hp3a :
      (CInt.scaleR (eTermI 16 k) (((CInt.constRat 3 4 bInt 4).divPos 12).mul ((nPowI j 16).divPos 16))).mem
        (((centerJ j / 12) * (16 : ℂ) ^ (-centerJ j - 1)) * (((-(Real.log 16)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) := by
    have hc12 : ((CInt.constRat 3 4 bInt 4).divPos 12).mem (centerJ j / 12) := by
      simpa using CInt.mem_divPos hcVal 12 (by decide)
    have h := CInt.mem_scaleR (he16 k hk) (CInt.mem_mul hc12 h16_inv)
    convert h using 1; ring
  -- Part 3b
  have hp3b :
      (if k = 0 then CInt.zero else CInt.scaleR (eTermI 16 (k - 1)) (((nPowI j 16).divPos 16).divPos 12)).mem
        (if k = 0 then 0 else ((1 / 12 : ℂ) * (16 : ℂ) ^ (-centerJ j - 1)) * (((-(Real.log 16)) ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ)) := by
    split_ifs with hk0
    · exact CInt.mem_zero
    · have h12 : (((nPowI j 16).divPos 16).divPos 12).mem ((1 / 12 : ℂ) * (16 : ℂ) ^ (-centerJ j - 1)) := by
        have h := CInt.mem_divPos h16_inv 12 (by decide)
        convert h using 1; norm_num; ring
      have h := CInt.mem_scaleR (he16 (k - 1) (by omega)) h12
      convert h using 1; ring
  -- Part 4
  have h16_mul : ((nPowI j 16).mulInt 16).mem ((16 : ℂ) ^ (1 - centerJ j)) := by
    have heq : (16 : ℂ) ^ (1 - centerJ j) = (16 : ℂ) ^ (-centerJ j) * (16 : ℂ) := by
      rw [sub_eq_add_neg, add_comm, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [heq]
    simpa using CInt.mem_mulInt h16 16
  let denom : ℤ := 1 + bInt * bInt
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hcm1_ne : centerJ j - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [centerJ] at this
    linarith
  have hinv_eq : (centerJ j - 1)⁻¹ =
      ((((-4 : ℤ) : ℝ) / (denom : ℝ) : ℂ) + ((((-4 * bInt : ℤ) : ℝ) / (denom : ℝ) : ℂ) * I)) := by
    have hdenom_ne : (denom : ℂ) ≠ 0 := by exact_mod_cast hdenom_pos.ne'
    have hmul : (centerJ j - 1) *
        (((((-4 : ℤ) : ℝ) / (denom : ℝ) : ℂ) + ((((-4 * bInt : ℤ) : ℝ) / (denom : ℝ) : ℂ) * I))) = 1 := by
      have hb : (bInt : ℂ) = 51 + 2 * (j : ℂ) := by simp [bInt]
      have hd : (denom : ℂ) = 1 + (bInt : ℂ) ^ 2 := by simp [denom, sq]
      simp only [centerJ]
      push_cast
      rw [hd, hb]
      have hd2 : (1 + (51 + 2 * (j : ℂ)) ^ 2) ≠ 0 := by
        rw [← hb, ← hd]; exact hdenom_ne
      field_simp [hd2]
      ring_nf
      simp [Complex.I_sq]
      ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hinv_mem : (CInt.constRat (-4) denom (-4 * bInt) denom).mem ((centerJ j - 1)⁻¹) := by
    rw [hinv_eq]
    exact CInt.mem_constRat (-4) denom hdenom_pos (-4 * bInt) denom hdenom_pos
  have hneginv_mem : (CInt.constRat 4 denom (4 * bInt) denom).mem (-(centerJ j - 1)⁻¹) := by
    have hneg_eq : -(centerJ j - 1)⁻¹ =
        ((((4 : ℤ) : ℝ) / (denom : ℝ) : ℂ) + ((((4 * bInt : ℤ) : ℝ) / (denom : ℝ) : ℂ) * I)) := by
      rw [hinv_eq]; push_cast; ring
    rw [hneg_eq]
    exact CInt.mem_constRat 4 denom hdenom_pos (4 * bInt) denom hdenom_pos
  have hinner :
      (sumCInt ((List.range (min 4 (k + 1))).map fun m =>
        CInt.scaleR (eTermI 16 (k - m)) ((CInt.constRat 4 denom (4 * bInt) denom).pow m))).mem
        (∑ m ∈ Finset.range (min 4 (k + 1)),
          (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(centerJ j - 1)⁻¹) ^ m) := by
    refine sumCInt_range_mem (min 4 (k + 1)) _ _ fun m hm => ?_
    exact CInt.mem_scaleR (he16 (k - m) (by omega)) (CInt.mem_pow hneginv_mem m)
  have hp4 := CInt.mem_mul (CInt.mem_mul h16_mul hinv_mem) hinner
  exact CInt.mem_add (CInt.mem_add (CInt.mem_add (CInt.mem_add hp1 hp2) hp3a) hp3b) hp4

/-! Analytic truncation error: `‖emZeta 16 (centerJ j + h) - exactPoly7 j h‖ ≤ 2 / 1000` -/

private lemma norm_exp_sub_poly7 {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - ∑ k ∈ Finset.range 8, w ^ k / (k.factorial : ℂ)‖ ≤ 1 / 20160 := by
  have h1 : ‖w‖ / (Nat.succ 8 : ℝ) ≤ 1 / 2 := by linarith
  have hbd := Complex.exp_bound' (x := w) (n := 8) h1
  have hpow : ‖w‖ ^ 8 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  have hfac : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac] at hbd
  linarith

private lemma norm_exp_sub_poly6 {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - ∑ k ∈ Finset.range 7, w ^ k / (k.factorial : ℂ)‖ ≤ 1 / 2520 := by
  have h1 : ‖w‖ / (Nat.succ 7 : ℝ) ≤ 1 / 2 := by linarith
  have hbd := Complex.exp_bound' (x := w) (n := 7) h1
  have hpow : ‖w‖ ^ 7 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac] at hbd
  linarith

private lemma real_log_le_of_le16 {n : ℕ} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    0 ≤ Real.log n ∧ Real.log n ≤ 28 / 10 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h16 : (n : ℝ) ≤ 16 := by exact_mod_cast hn16
  constructor
  · exact Real.log_nonneg h1
  · have hlog16 : Real.log 16 ≤ 28 / 10 := by
      have h := (logI_mem 16 (by norm_num) (by norm_num)).2
      simp only [logI, logI2, RInt.add, S] at h
      norm_num at h
      linarith
    exact (Real.log_le_log (by linarith) h16).trans hlog16

private lemma nat_cpow_shift (n : ℕ) (hn : 1 ≤ n) (c h : ℂ) :
    (n : ℂ) ^ (-(c + h)) = (n : ℂ) ^ (-c) * Complex.exp (-(Real.log n : ℂ) * h) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
    ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_nn]
  congr 1; ring

private lemma norm_nat_cpow_re (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]

private lemma emZeta16_approx_exactPoly7 (j : ℕ) (hj : j ≤ 5) (h : ℂ) (hh : ‖h‖ ≤ 354 / 1000) :
    ‖emZeta 16 (centerJ j + h) - ∑ k ∈ Finset.range 8, exactCoeff j k * h ^ k‖ ≤ 2 / 1000 := by
  set c := centerJ j
  have hc_re : c.re = 3 / 4 := by simp [c, centerJ]
  have hc_im_lo : (51 / 4 : ℝ) ≤ c.im := by
    simp only [c, centerJ, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hc_im_hi : c.im ≤ 61 / 4 := by
    simp only [c, centerJ, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    have : (j : ℝ) ≤ 5 := by exact_mod_cast hj
    linarith
  -- Helper: norm of -(log n) * h <= 1 for 1 <= n <= 16
  have hw_le : ∀ n : ℕ, 1 ≤ n → n ≤ 16 → ‖-(Real.log n : ℂ) * h‖ ≤ 1 := by
    intro n hn1 hn16
    have ⟨h0, h28⟩ := real_log_le_of_le16 hn1 hn16
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    nlinarith [norm_nonneg h]
  -- Split exactPoly7 into the 4 matching parts
  let P1 : ℂ := ∑ n ∈ Finset.Ico (1 : ℕ) 16,
    (n : ℂ) ^ (-c) * ∑ k ∈ Finset.range 8, (-(Real.log n : ℂ) * h) ^ k / (k.factorial : ℂ)
  let e16h7 : ℂ := ∑ k ∈ Finset.range 8, (-(Real.log 16 : ℂ) * h) ^ k / (k.factorial : ℂ)
  let e16h6 : ℂ := ∑ k ∈ Finset.range 7, (-(Real.log 16 : ℂ) * h) ^ k / (k.factorial : ℂ)
  let P2 : ℂ := (1 / 2 : ℂ) * (16 : ℂ) ^ (-c) * e16h7
  let P3 : ℂ := (c / 12) * (16 : ℂ) ^ (-c - 1) * e16h7 + (h / 12) * (16 : ℂ) ^ (-c - 1) * e16h6
  let u : ℂ := -h * (c - 1)⁻¹
  let P4 : ℂ := ((16 : ℂ) ^ (1 - c) * (c - 1)⁻¹) *
    ∑ k ∈ Finset.range 8,
      (∑ m ∈ Finset.range (min 4 (k + 1)),
        (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(c - 1)⁻¹) ^ m) * h ^ k
  have hpoly_split : ∑ k ∈ Finset.range 8, exactCoeff j k * h ^ k = P1 + P4 + P2 + P3 := by
    simp only [exactCoeff, P1, P2, P3, P4, e16h7, e16h6, c]
    have hterm_eq : ∀ (x : ℝ) (k : ℕ),
        (((-x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * h ^ k =
        (-(x : ℂ) * h) ^ k / (k.factorial : ℂ) := by
      intro x k; push_cast; rw [mul_pow]; ring
    have hP1 :
        ∑ k ∈ Finset.range 8,
          (∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-centerJ j) * (((-(Real.log n)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) * h ^ k =
        ∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-centerJ j) *
          ∑ k ∈ Finset.range 8, (-(Real.log n : ℂ) * h) ^ k / (k.factorial : ℂ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, hterm_eq]
    have hP2 :
        ∑ k ∈ Finset.range 8,
          (((1 / 2 : ℂ) * (16 : ℂ) ^ (-centerJ j)) * (((-(Real.log 16)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) * h ^ k =
        (1 / 2 : ℂ) * (16 : ℂ) ^ (-centerJ j) *
          ∑ k ∈ Finset.range 8, (-(Real.log 16 : ℂ) * h) ^ k / (k.factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, hterm_eq]
    have hP3a :
        ∑ k ∈ Finset.range 8,
          (((centerJ j / 12) * (16 : ℂ) ^ (-centerJ j - 1)) * (((-(Real.log 16)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) * h ^ k =
        (centerJ j / 12) * (16 : ℂ) ^ (-centerJ j - 1) *
          ∑ k ∈ Finset.range 8, (-(Real.log 16 : ℂ) * h) ^ k / (k.factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, hterm_eq]
    have hP3b :
        ∑ k ∈ Finset.range 8,
          (if k = 0 then (0 : ℂ) else ((1 / 12 : ℂ) * (16 : ℂ) ^ (-centerJ j - 1)) *
            (((-(Real.log 16)) ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ)) * h ^ k =
        (h / 12) * (16 : ℂ) ^ (-centerJ j - 1) *
          ∑ k ∈ Finset.range 7, (-(Real.log 16 : ℂ) * h) ^ k / (k.factorial : ℂ) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, ← hterm_eq (Real.log 16) k]
      ring
    have hP4 :
        ∑ k ∈ Finset.range 8,
          (((16 : ℂ) ^ (1 - centerJ j) * (centerJ j - 1)⁻¹) *
            ∑ m ∈ Finset.range (min 4 (k + 1)),
              (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(centerJ j - 1)⁻¹) ^ m) * h ^ k =
        ((16 : ℂ) ^ (1 - centerJ j) * (centerJ j - 1)⁻¹) *
          ∑ k ∈ Finset.range 8,
            (∑ m ∈ Finset.range (min 4 (k + 1)),
              (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(centerJ j - 1)⁻¹) ^ m) * h ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hP1, hP2, hP3a, hP3b, hP4]
    ring
  rw [hpoly_split]
  unfold emZeta
  -- Bound each of the 4 differences!
  -- Diff 1
  have hD1 : ‖(∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) - P1‖ ≤ 15 / 20160 := by
    simp only [P1, ← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℂ) ^ (-(c + h)) -
            (n : ℂ) ^ (-c) * ∑ k ∈ Finset.range 8, (-(Real.log n : ℂ) * h) ^ k / (k.factorial : ℂ))‖
        ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 16, ‖(n : ℂ) ^ (-(c + h)) -
            (n : ℂ) ^ (-c) * ∑ k ∈ Finset.range 8, (-(Real.log n : ℂ) * h) ^ k / (k.factorial : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (1 : ℕ) 16, (1 / 20160 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have ⟨hn1, hn16⟩ := Finset.mem_Ico.mp hn
          rw [nat_cpow_shift n hn1 c h, ← mul_sub, norm_mul, norm_nat_cpow_re n hn1 (-c)]
          have hnc : (n : ℝ) ^ (-c).re ≤ 1 := by
            rw [neg_re, hc_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
          have hbd := norm_exp_sub_poly7 (hw_le n hn1 (by omega))
          calc (n : ℝ) ^ (-c).re * ‖Complex.exp (-(Real.log n : ℂ) * h) - _‖
              ≤ 1 * (1 / 20160) := mul_le_mul hnc hbd (norm_nonneg _) (by norm_num)
            _ = 1 / 20160 := one_mul _
      _ = 15 / 20160 := by simp; norm_num
  -- Norms of powers of 16
  have h16_neg : ‖(16 : ℂ) ^ (-c)‖ = 1 / 8 := by
    have h1 := norm_nat_cpow_re 16 (by norm_num) (-c)
    simp only [Nat.cast_ofNat, neg_re, hc_re] at h1
    rw [h1]
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
  have h16_neg1 : ‖(16 : ℂ) ^ (-c - 1)‖ = 1 / 128 := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one,
      norm_mul, h16_neg, norm_inv]
    norm_num
  have h16_1sub : ‖(16 : ℂ) ^ (1 - c)‖ = 2 := by
    rw [sub_eq_add_neg, add_comm, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one,
      norm_mul, h16_neg]
    norm_num
  have h16_exp : (16 : ℂ) ^ (-h) = Complex.exp (-(Real.log 16 : ℂ) * h) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (16 : ℂ) ≠ 0)]
    have : Complex.log (16 : ℂ) = (Real.log 16 : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
    rw [this]; congr 1; ring
  have h16w : ‖-(Real.log 16 : ℂ) * h‖ ≤ 1 := by
    have h1 := hw_le 16 (by norm_num) (by norm_num)
    simpa [Nat.cast_ofNat] using h1
  -- Diff 2
  have hD2 : ‖(1 / 2 : ℂ) * (16 : ℂ) ^ (-(c + h)) - P2‖ ≤ 1 / 322560 := by
    simp only [P2, e16h7]
    have h16sh : (16 : ℂ) ^ (-(c + h)) = (16 : ℂ) ^ (-c) * Complex.exp (-(Real.log 16 : ℂ) * h) := by
      rw [show -(c + h) = -c + (-h) by ring, Complex.cpow_add _ _ (by norm_num), h16_exp]
    rw [h16sh, ← mul_assoc, ← mul_sub, norm_mul, norm_mul, h16_neg]
    have hbd := norm_exp_sub_poly7 h16w
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith
  -- Diff 3
  have hD3 : ‖((c + h) / 12) * (16 : ℂ) ^ (-(c + h) - 1) - P3‖ ≤ 1 / 100000 := by
    have hshift : (16 : ℂ) ^ (-(c + h) - 1) = (16 : ℂ) ^ (-c - 1) * Complex.exp (-(Real.log 16 : ℂ) * h) := by
      rw [show -(c + h) - 1 = -c - 1 + (-h) by ring, Complex.cpow_add _ _ (by norm_num), h16_exp]
    have hsplit3 :
        ((c + h) / 12) * (16 : ℂ) ^ (-(c + h) - 1) - P3 =
        (c / 12) * (16 : ℂ) ^ (-c - 1) * (Complex.exp (-(Real.log 16 : ℂ) * h) - e16h7) +
        (h / 12) * (16 : ℂ) ^ (-c - 1) * (Complex.exp (-(Real.log 16 : ℂ) * h) - e16h6) := by
      simp only [P3]; rw [hshift]; ring
    rw [hsplit3]
    have hc_norm : ‖c‖ ≤ 16 := by
      have hsq : ‖c‖ ^ 2 ≤ 16 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hc_re]
        nlinarith
      nlinarith [norm_nonneg c]
    have h1 := norm_exp_sub_poly7 (hw_le 16 (by norm_num) (by norm_num))
    have h2 := norm_exp_sub_poly6 (hw_le 16 (by norm_num) (by norm_num))
    have ht1 : ‖(c / 12) * (16 : ℂ) ^ (-c - 1) * (Complex.exp (-(Real.log 16 : ℂ) * h) - e16h7)‖ ≤
        (16 / 12) * (1 / 128) * (1 / 20160) := by
      rw [norm_mul, norm_mul, norm_div, h16_neg1, show ‖(12 : ℂ)‖ = 12 by norm_num]
      have ha : ‖c‖ / 12 * (1 / 128) ≤ 16 / 12 * (1 / 128) := by linarith
      exact mul_le_mul ha h1 (norm_nonneg _) (by norm_num)
    have ht2 : ‖(h / 12) * (16 : ℂ) ^ (-c - 1) * (Complex.exp (-(Real.log 16 : ℂ) * h) - e16h6)‖ ≤
        (354 / 1000 / 12) * (1 / 128) * (1 / 2520) := by
      rw [norm_mul, norm_mul, norm_div, h16_neg1, show ‖(12 : ℂ)‖ = 12 by norm_num]
      have ha : ‖h‖ / 12 * (1 / 128) ≤ 354 / 1000 / 12 * (1 / 128) := by linarith
      exact mul_le_mul ha h2 (norm_nonneg _) (by norm_num)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (16 / 12) * (1 / 128) * (1 / 20160) + (354 / 1000 / 12) * (1 / 128) * (1 / 2520) :=
          add_le_add ht1 ht2
      _ ≤ 1 / 100000 := by norm_num
  -- Diff 4
  have hD4 : ‖(16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4‖ ≤ 1 / 10000 := by
    have hcm1_norm : (12 : ℝ) ≤ ‖c - 1‖ := by
      have him : |(c - 1).im| ≤ ‖c - 1‖ := Complex.abs_im_le_norm _
      have h1 : (c - 1).im = c.im := by simp
      rw [h1, abs_of_nonneg (by linarith)] at him
      linarith
    have hcm1_ne : c - 1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hcm1_norm; linarith
    have hinv_norm : ‖(c - 1)⁻¹‖ ≤ 1 / 12 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hu_norm : ‖u‖ ≤ 3 / 100 := by
      simp only [u, norm_mul, norm_neg]
      calc ‖h‖ * ‖(c - 1)⁻¹‖ ≤ (354 / 1000) * (1 / 12) :=
            mul_le_mul hh hinv_norm (norm_nonneg _) (by norm_num)
        _ ≤ 3 / 100 := by norm_num
    have h1mu_norm : (1 / 2 : ℝ) ≤ ‖1 - u‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (1 - u) u
      rw [norm_one] at htri
      linarith
    have h1mu_ne : 1 - u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1mu_norm; linarith
    have hch1_eq : c + h - 1 = (c - 1) * (1 - u) := by
      simp only [u]; field_simp [hcm1_ne]; ring
    have h16_shift : (16 : ℂ) ^ (1 - (c + h)) = (16 : ℂ) ^ (1 - c) * Complex.exp (-(Real.log 16 : ℂ) * h) := by
      rw [show 1 - (c + h) = (1 - c) + (-h) by ring, Complex.cpow_add _ _ (by norm_num), h16_exp]
    set w := -(Real.log 16 : ℂ) * h
    have hw1 : ‖w‖ ≤ 1 := by simpa [w] using hw_le 16 (by norm_num) (by norm_num)
    let G : ℂ := 1 + u + u ^ 2 + u ^ 3
    let rem6 : ℂ :=
      w ^ 7 / (7 : ℕ).factorial * u +
      w ^ 6 / (6 : ℕ).factorial * u ^ 2 +
      w ^ 7 / (7 : ℕ).factorial * u ^ 2 +
      w ^ 5 / (5 : ℕ).factorial * u ^ 3 +
      w ^ 6 / (6 : ℕ).factorial * u ^ 3 +
      w ^ 7 / (7 : ℕ).factorial * u ^ 3
    have hP4_alg :
        ∑ k ∈ Finset.range 8,
          (∑ m ∈ Finset.range (min 4 (k + 1)),
            (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(c - 1)⁻¹) ^ m) * h ^ k =
        e16h7 * G - rem6 := by
      simp only [e16h7, G, rem6, u, w]
      have hgen : ∀ (l v : ℂ),
          ∑ k ∈ Finset.range 8,
            (∑ m ∈ Finset.range (min 4 (k + 1)),
              (l ^ (k - m) / ((k - m).factorial : ℂ)) * v ^ m) * h ^ k =
          (∑ k ∈ Finset.range 8, (l * h) ^ k / (k.factorial : ℂ)) *
            (1 + (h * v) + (h * v) ^ 2 + (h * v) ^ 3) -
          ((l * h) ^ 7 / (7 : ℕ).factorial * (h * v) +
           (l * h) ^ 6 / (6 : ℕ).factorial * (h * v) ^ 2 +
           (l * h) ^ 7 / (7 : ℕ).factorial * (h * v) ^ 2 +
           (l * h) ^ 5 / (5 : ℕ).factorial * (h * v) ^ 3 +
           (l * h) ^ 6 / (6 : ℕ).factorial * (h * v) ^ 3 +
           (l * h) ^ 7 / (7 : ℕ).factorial * (h * v) ^ 3) := by
        intro l v
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [min_def]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [Nat.factorial]
        ring
      have hv := hgen (-(Real.log 16 : ℂ)) (-(c - 1)⁻¹)
      have hlhs :
          ∑ k ∈ Finset.range 8,
            (∑ m ∈ Finset.range (min 4 (k + 1)),
              (((-(Real.log 16)) ^ (k - m) / ((k - m).factorial : ℝ) : ℝ) : ℂ) * (-(c - 1)⁻¹) ^ m) * h ^ k =
          ∑ k ∈ Finset.range 8,
            (∑ m ∈ Finset.range (min 4 (k + 1)),
              ((-(Real.log 16 : ℂ)) ^ (k - m) / ((k - m).factorial : ℂ)) * (-(c - 1)⁻¹) ^ m) * h ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_; push_cast; ring
      rw [hlhs, hv]
      have hu_eq : -h * (c - 1)⁻¹ = h * (-(c - 1)⁻¹) := by ring
      rw [hu_eq]
    have hdiff4_eq :
        (16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4 =
        ((16 : ℂ) ^ (1 - c) * (c - 1)⁻¹) *
          ((Complex.exp w - e16h7) * (1 - u)⁻¹ + e16h7 * (u ^ 4 * (1 - u)⁻¹) + rem6) := by
      simp only [P4]
      rw [hP4_alg, h16_shift, hch1_eq]
      have hgeo : (1 - u)⁻¹ - G = u ^ 4 * (1 - u)⁻¹ := by
        simp only [G]; field_simp [h1mu_ne]; ring
      have : (16 : ℂ) ^ (1 - c) * Complex.exp w / ((c - 1) * (1 - u)) =
          ((16 : ℂ) ^ (1 - c) * (c - 1)⁻¹) * (Complex.exp w * (1 - u)⁻¹) := by
        field_simp [hcm1_ne, h1mu_ne]
      rw [this]
      linear_combination ((16 : ℂ) ^ (1 - c) * (c - 1)⁻¹) * e16h7 * hgeo
    rw [hdiff4_eq, norm_mul]
    have hpref : ‖(16 : ℂ) ^ (1 - c) * (c - 1)⁻¹‖ ≤ 1 / 6 := by
      rw [norm_mul, h16_1sub]; linarith
    have h1mu_inv : ‖(1 - u)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have he16h7_norm : ‖e16h7‖ ≤ 3 := by
      calc ‖e16h7‖ ≤ ∑ k ∈ Finset.range 8, ‖w ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range 8, (1 : ℝ) / (k.factorial : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_div, norm_pow, Complex.norm_natCast]
            exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw1) (by positivity)
        _ ≤ 3 := by simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have ha : ‖(Complex.exp w - e16h7) * (1 - u)⁻¹‖ ≤ (1 / 20160) * 2 := by
      rw [norm_mul]
      exact mul_le_mul (norm_exp_sub_poly7 hw1) h1mu_inv (norm_nonneg _) (by norm_num)
    have hb : ‖e16h7 * (u ^ 4 * (1 - u)⁻¹)‖ ≤ 3 * ((3 / 100) ^ 4 * 2) := by
      rw [norm_mul, norm_mul, norm_pow]
      have hu4 : ‖u‖ ^ 4 ≤ (3 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 4
      exact mul_le_mul he16h7_norm (mul_le_mul hu4 h1mu_inv (norm_nonneg _) (by norm_num))
        (by positivity) (by norm_num)
    have hterm_le : ∀ (i m : ℕ), ‖w ^ i / (i.factorial : ℂ) * u ^ m‖ ≤
        (1 : ℝ) / (i.factorial : ℝ) * (3 / 100 : ℝ) ^ m := by
      intro i m
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw1) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg u) hu_norm m) (by positivity) (by positivity)
    have hc : ‖rem6‖ ≤ 1 / 10000 := by
      simp only [rem6]
      have h1 : ‖w ^ 7 / (7 : ℕ).factorial * u‖ ≤ 1 / 168000 :=
        (by simpa using hterm_le 7 1 : _ ≤ _).trans (by norm_num [Nat.factorial])
      have h2 : ‖w ^ 6 / (6 : ℕ).factorial * u ^ 2‖ ≤ 1 / 800000 :=
        (hterm_le 6 2).trans (by norm_num [Nat.factorial])
      have h3 : ‖w ^ 7 / (7 : ℕ).factorial * u ^ 2‖ ≤ 1 / 5600000 :=
        (hterm_le 7 2).trans (by norm_num [Nat.factorial])
      have h4 : ‖w ^ 5 / (5 : ℕ).factorial * u ^ 3‖ ≤ 9 / 40000000 :=
        (hterm_le 5 3).trans (by norm_num [Nat.factorial])
      have h5 : ‖w ^ 6 / (6 : ℕ).factorial * u ^ 3‖ ≤ 3 / 80000000 :=
        (hterm_le 6 3).trans (by norm_num [Nat.factorial])
      have h6 : ‖w ^ 7 / (7 : ℕ).factorial * u ^ 3‖ ≤ 3 / 560000000 :=
        (hterm_le 7 3).trans (by norm_num [Nat.factorial])
      have htri := norm_add_le
        (w ^ 7 / (7 : ℕ).factorial * u + w ^ 6 / (6 : ℕ).factorial * u ^ 2 +
         w ^ 7 / (7 : ℕ).factorial * u ^ 2 + w ^ 5 / (5 : ℕ).factorial * u ^ 3 +
         w ^ 6 / (6 : ℕ).factorial * u ^ 3)
        (w ^ 7 / (7 : ℕ).factorial * u ^ 3)
      have htri2 := norm_add_le
        (w ^ 7 / (7 : ℕ).factorial * u + w ^ 6 / (6 : ℕ).factorial * u ^ 2 +
         w ^ 7 / (7 : ℕ).factorial * u ^ 2 + w ^ 5 / (5 : ℕ).factorial * u ^ 3)
        (w ^ 6 / (6 : ℕ).factorial * u ^ 3)
      have htri3 := norm_add_le
        (w ^ 7 / (7 : ℕ).factorial * u + w ^ 6 / (6 : ℕ).factorial * u ^ 2 +
         w ^ 7 / (7 : ℕ).factorial * u ^ 2)
        (w ^ 5 / (5 : ℕ).factorial * u ^ 3)
      have htri4 := norm_add_le
        (w ^ 7 / (7 : ℕ).factorial * u + w ^ 6 / (6 : ℕ).factorial * u ^ 2)
        (w ^ 7 / (7 : ℕ).factorial * u ^ 2)
      have htri5 := norm_add_le
        (w ^ 7 / (7 : ℕ).factorial * u)
        (w ^ 6 / (6 : ℕ).factorial * u ^ 2)
      linarith
    have hsum_in : ‖(Complex.exp w - e16h7) * (1 - u)⁻¹ + e16h7 * (u ^ 4 * (1 - u)⁻¹) + rem6‖ ≤
        (1 / 20160) * 2 + 3 * ((3 / 100) ^ 4 * 2) + 1 / 10000 := by
      have h1 := norm_add_le ((Complex.exp w - e16h7) * (1 - u)⁻¹ + e16h7 * (u ^ 4 * (1 - u)⁻¹)) rem6
      have h2 := norm_add_le ((Complex.exp w - e16h7) * (1 - u)⁻¹) (e16h7 * (u ^ 4 * (1 - u)⁻¹))
      linarith
    calc ‖(16 : ℂ) ^ (1 - c) * (c - 1)⁻¹‖ * ‖_‖
        ≤ (1 / 6) * ((1 / 20160) * 2 + 3 * ((3 / 100) ^ 4 * 2) + 1 / 10000) :=
          mul_le_mul hpref hsum_in (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  -- Combine all 4 diffs
  have h16c : ((16 : ℕ) : ℂ) = (16 : ℂ) := by norm_num
  rw [h16c]
  have hcomb :
      ((∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) +
        (16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) +
        (1 / 2 : ℂ) * (16 : ℂ) ^ (-(c + h)) +
        ((c + h) / 12) * (16 : ℂ) ^ (-(c + h) - 1)) - (P1 + P4 + P2 + P3) =
      ((∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) - P1) +
      ((16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4) +
      ((1 / 2 : ℂ) * (16 : ℂ) ^ (-(c + h)) - P2) +
      (((c + h) / 12) * (16 : ℂ) ^ (-(c + h) - 1) - P3) := by ring
  rw [hcomb]
  have t1 := norm_add_le (((∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) - P1) +
    ((16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4) +
    ((1 / 2 : ℂ) * (16 : ℂ) ^ (-(c + h)) - P2))
    (((c + h) / 12) * (16 : ℂ) ^ (-(c + h) - 1) - P3)
  have t2 := norm_add_le (((∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) - P1) +
    ((16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4))
    ((1 / 2 : ℂ) * (16 : ℂ) ^ (-(c + h)) - P2)
  have t3 := norm_add_le ((∑ n ∈ Finset.Ico (1 : ℕ) 16, (n : ℂ) ^ (-(c + h))) - P1)
    ((16 : ℂ) ^ (1 - (c + h)) / (c + h - 1) - P4)
  linarith

/-! Re-centering and sub-box nonvanishing from `checkSubBox` -/

private lemma recenter_poly_eq (C : ℕ → ℂ) (m δ : ℂ) :
    ∑ k ∈ Finset.range 8, C k * (m + δ) ^ k =
    ∑ k ∈ Finset.range 8,
      (∑ d ∈ Finset.range (8 - k), C (k + d) * m ^ d * ((Nat.choose (k + d) k : ℤ) : ℂ)) * δ ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

private lemma recenterCoeff_mem (j : ℕ) (hj : j ≤ 5) {mI : CInt} {m : ℂ} (hm : mI.mem m)
    (k : ℕ) (hk : k ≤ 7) :
    (recenterCoeff (coeffsV j) mI k).mem
      (∑ d ∈ Finset.range (8 - k), exactCoeff j (k + d) * m ^ d * ((Nat.choose (k + d) k : ℤ) : ℂ)) := by
  unfold recenterCoeff
  refine sumCInt_range_mem (8 - k) _ _ fun d hd => ?_
  have hkd : k + d ≤ 7 := by omega
  dsimp only
  rw [coeffsV_eq j hj (k + d) hkd]
  exact CInt.mem_mulInt (CInt.mem_mul (coeffI_mem j (k + d) hkd) (CInt.mem_pow hm d)) (Nat.choose (k + d) k : ℤ)

private lemma cdiv_mul_bound {a b : ℤ} {x y : ℝ} (ha : 0 ≤ a)
    (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / S) (hy : y ≤ (b : ℝ) / S) :
    x * y ≤ ((cdiv (a * b) S : ℤ) : ℝ) / S := by
  have hS : (0 : ℝ) < S := S_pos
  have hS_int : (0 : ℤ) < S := by decide
  have h1 : x * y ≤ ((a : ℝ) / S) * ((b : ℝ) / S) := mul_le_mul hx hy hy0 (by positivity)
  have h2 : ((a : ℝ) / S) * ((b : ℝ) / S) = (((a * b : ℤ) : ℝ) / S) / S := by push_cast; ring
  have h3 := div_le_cdiv (a := a * b) hS_int
  calc x * y ≤ (((a * b : ℤ) : ℝ) / S) / S := h2 ▸ h1
    _ ≤ ((cdiv (a * b) S : ℤ) : ℝ) / S := div_le_div_of_nonneg_right h3 hS.le

private lemma cNormHi_nonneg (c : CInt) : 0 ≤ cNormHi c := by
  unfold cNormHi; positivity

private lemma norm_poly_gt_of_checkSubBox (j : ℕ) (hj : j ≤ 5) (mx_n mx_d my_n my_d rS : ℤ)
    (hmx : 0 < mx_d) (hmy : 0 < my_d) (hr0 : 0 ≤ rS)
    (hcheck : checkSubBox j mx_n mx_d my_n my_d rS = true)
    (δ : ℂ) (hδ : ‖δ‖ ≤ (rS : ℝ) / S) :
    let m : ℂ := ((mx_n : ℝ) / (mx_d : ℝ) : ℂ) + ((my_n : ℝ) / (my_d : ℝ) : ℂ) * I
    (32 / 1000 : ℝ) < ‖∑ k ∈ Finset.range 8, exactCoeff j k * (m + δ) ^ k‖ := by
  intro m
  have hS : (0 : ℝ) < S := S_pos
  have hS_int : (0 : ℤ) < S := by decide
  let mI := CInt.constRat mx_n mx_d my_n my_d
  have hm : mI.mem m := CInt.mem_constRat mx_n mx_d hmx my_n my_d hmy
  let B : ℕ → ℂ := fun k =>
    ∑ d ∈ Finset.range (8 - k), exactCoeff j (k + d) * m ^ d * ((Nat.choose (k + d) k : ℤ) : ℂ)
  have hB : ∀ k ≤ 7, (recenterCoeff (coeffsV j) mI k).mem (B k) :=
    fun k hk => recenterCoeff_mem j hj hm k hk
  rw [recenter_poly_eq]
  change (32 / 1000 : ℝ) < ‖∑ k ∈ Finset.range 8, B k * δ ^ k‖
  have hsplit : ∑ k ∈ Finset.range 8, B k * δ ^ k =
      B 0 + (B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3 + B 4 * δ ^ 4 +
             B 5 * δ ^ 5 + B 6 * δ ^ 6 + B 7 * δ ^ 7) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  rw [hsplit]
  have hlo0 : (cNormLo (recenterCoeff (coeffsV j) mI 0) : ℝ) / S ≤ ‖B 0‖ :=
    cNormLo_le_norm (hB 0 (by norm_num))
  -- Bounds on r^k
  let r1 := rS
  let r2 := cdiv (r1 * rS) S
  let r3 := cdiv (r2 * rS) S
  let r4 := cdiv (r3 * rS) S
  let r5 := cdiv (r4 * rS) S
  let r6 := cdiv (r5 * rS) S
  let r7 := cdiv (r6 * rS) S
  have hr1_nn : 0 ≤ r1 := hr0
  have hr2_nn : 0 ≤ r2 := cdiv_nonneg_of_nonneg (mul_nonneg hr1_nn hr0) hS_int
  have hr3_nn : 0 ≤ r3 := cdiv_nonneg_of_nonneg (mul_nonneg hr2_nn hr0) hS_int
  have hr4_nn : 0 ≤ r4 := cdiv_nonneg_of_nonneg (mul_nonneg hr3_nn hr0) hS_int
  have hr5_nn : 0 ≤ r5 := cdiv_nonneg_of_nonneg (mul_nonneg hr4_nn hr0) hS_int
  have hr6_nn : 0 ≤ r6 := cdiv_nonneg_of_nonneg (mul_nonneg hr5_nn hr0) hS_int
  have hd1 : ‖δ‖ ≤ (r1 : ℝ) / S := hδ
  have hd2 : ‖δ‖ ^ 2 ≤ (r2 : ℝ) / S := by
    rw [sq]; exact cdiv_mul_bound hr1_nn (norm_nonneg δ) hd1 hδ
  have hd3 : ‖δ‖ ^ 3 ≤ (r3 : ℝ) / S := by
    rw [pow_succ]; exact cdiv_mul_bound hr2_nn (norm_nonneg δ) hd2 hδ
  have hd4 : ‖δ‖ ^ 4 ≤ (r4 : ℝ) / S := by
    rw [pow_succ]; exact cdiv_mul_bound hr3_nn (norm_nonneg δ) hd3 hδ
  have hd5 : ‖δ‖ ^ 5 ≤ (r5 : ℝ) / S := by
    rw [pow_succ]; exact cdiv_mul_bound hr4_nn (norm_nonneg δ) hd4 hδ
  have hd6 : ‖δ‖ ^ 6 ≤ (r6 : ℝ) / S := by
    rw [pow_succ]; exact cdiv_mul_bound hr5_nn (norm_nonneg δ) hd5 hδ
  have hd7 : ‖δ‖ ^ 7 ≤ (r7 : ℝ) / S := by
    rw [pow_succ]; exact cdiv_mul_bound hr6_nn (norm_nonneg δ) hd6 hδ
  have ht1 : ‖B 1 * δ‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 1) * r1) S : ℤ) : ℝ) / S := by
    rw [norm_mul]
    exact cdiv_mul_bound (cNormHi_nonneg _) (norm_nonneg _)
      (norm_le_cNormHi (hB 1 (by norm_num))) hd1
  have ht2 : ‖B 2 * δ ^ 2‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 2) * r2) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 2 (by norm_num))) hd2
  have ht3 : ‖B 3 * δ ^ 3‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 3) * r3) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 3 (by norm_num))) hd3
  have ht4 : ‖B 4 * δ ^ 4‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 4) * r4) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 4 (by norm_num))) hd4
  have ht5 : ‖B 5 * δ ^ 5‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 5) * r5) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 5 (by norm_num))) hd5
  have ht6 : ‖B 6 * δ ^ 6‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 6) * r6) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 6 (by norm_num))) hd6
  have ht7 : ‖B 7 * δ ^ 7‖ ≤ ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 7) * r7) S : ℤ) : ℝ) / S := by
    rw [norm_mul, norm_pow]
    exact cdiv_mul_bound (cNormHi_nonneg _) (by positivity)
      (norm_le_cNormHi (hB 7 (by norm_num))) hd7
  -- Reverse triangle inequality
  set tail := B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3 + B 4 * δ ^ 4 + B 5 * δ ^ 5 + B 6 * δ ^ 6 + B 7 * δ ^ 7
  have htail : ‖tail‖ ≤
      ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 1) * r1) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 2) * r2) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 3) * r3) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 4) * r4) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 5) * r5) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 6) * r6) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 7) * r7) S : ℤ) : ℝ) / S := by
    push_cast
    simp only [add_div]
    have n1 := norm_add_le (B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3 + B 4 * δ ^ 4 + B 5 * δ ^ 5 + B 6 * δ ^ 6) (B 7 * δ ^ 7)
    have n2 := norm_add_le (B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3 + B 4 * δ ^ 4 + B 5 * δ ^ 5) (B 6 * δ ^ 6)
    have n3 := norm_add_le (B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3 + B 4 * δ ^ 4) (B 5 * δ ^ 5)
    have n4 := norm_add_le (B 1 * δ + B 2 * δ ^ 2 + B 3 * δ ^ 3) (B 4 * δ ^ 4)
    have n5 := norm_add_le (B 1 * δ + B 2 * δ ^ 2) (B 3 * δ ^ 3)
    have n6 := norm_add_le (B 1 * δ) (B 2 * δ ^ 2)
    linarith
  have htri : ‖B 0‖ ≤ ‖B 0 + tail‖ + ‖tail‖ := by
    have := norm_add_le (B 0 + tail) (-tail)
    simpa [add_neg_cancel_right, norm_neg] using this
  unfold checkSubBox at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hcheckR : (3200000 : ℝ) / S <
      (cNormLo (recenterCoeff (coeffsV j) mI 0) : ℝ) / S -
      ((cdiv (cNormHi (recenterCoeff (coeffsV j) mI 1) * r1) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 2) * r2) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 3) * r3) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 4) * r4) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 5) * r5) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 6) * r6) S +
        cdiv (cNormHi (recenterCoeff (coeffsV j) mI 7) * r7) S : ℤ) : ℝ) / S := by
    rw [← sub_div]
    apply div_lt_div_of_pos_right _ hS
    exact_mod_cast hcheck
  have h32 : (32 / 1000 : ℝ) = (3200000 : ℝ) / S := by norm_num [S]
  linarith

private lemma euler_maclaurin_16_bound {z : ℂ}
    (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 1) (hy1 : 25 / 2 ≤ z.im) (hy2 : z.im ≤ 31 / 2) :
    ‖riemannZeta z - emZeta 16 z‖ ≤ 30 / 1000 := by
  have hz_ne1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hem := euler_maclaurin_zeta 16 (by norm_num) z (by linarith) hz_ne1
  have hnz : ‖z‖ ≤ 156 / 10 := by
    have hsq : ‖z‖ ^ 2 ≤ (156 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  have hnz1 : ‖z + 1‖ ≤ 157 / 10 := by
    have hsq : ‖z + 1‖ ^ 2 ≤ (157 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  have hnz2 : ‖z + 2‖ ≤ 158 / 10 := by
    have hsq : ‖z + 2‖ ^ 2 ≤ (158 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  have h15_mono : (15 : ℝ) ^ (-(z.re + 2)) ≤ (15 : ℝ) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h15_val : (15 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 / 870 := by
    rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
    have hsq : (870 : ℝ) ^ (2 : ℕ) ≤ ((15 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 15) (5 / 2 : ℝ)]
  have hden : (15 : ℝ) ^ (-(z.re + 2)) / (z.re + 2) ≤ (1 / 870) / (5 / 2) := by
    have h1 : (15 : ℝ) ^ (-(z.re + 2)) ≤ 1 / 870 := h15_mono.trans h15_val
    calc (15 : ℝ) ^ (-(z.re + 2)) / (z.re + 2)
        ≤ (1 / 870) / (z.re + 2) := div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ (1 / 870) / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hprod : ‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60 ≤ (156 / 10) * (157 / 10) * (158 / 10) / 60 := by
    have h12 : ‖z‖ * ‖z + 1‖ ≤ (156 / 10) * (157 / 10) :=
      mul_le_mul hnz hnz1 (norm_nonneg _) (by norm_num)
    have h123 : ‖z‖ * ‖z + 1‖ * ‖z + 2‖ ≤ (156 / 10) * (157 / 10) * (158 / 10) :=
      mul_le_mul h12 hnz2 (norm_nonneg _) (by norm_num)
    linarith
  have h15_eq : ((16 : ℕ) : ℝ) - 1 = 15 := by norm_num
  rw [h15_eq] at hem
  calc ‖riemannZeta z - emZeta 16 z‖
      ≤ (‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 60) * ((15 : ℝ) ^ (-(z.re + 2)) / (z.re + 2)) := hem
    _ ≤ ((156 / 10) * (157 / 10) * (158 / 10) / 60) * ((1 / 870) / (5 / 2)) :=
        mul_le_mul hprod hden (by positivity) (by norm_num)
    _ ≤ 30 / 1000 := by norm_num

private lemma zeta_ne_zero_of_subBox {z : ℂ}
    (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 1) (hy1 : 25 / 2 ≤ z.im) (hy2 : z.im ≤ 31 / 2)
    (j : ℕ) (hj : j ≤ 5) (mx_n mx_d my_n my_d rS : ℤ)
    (hmx : 0 < mx_d) (hmy : 0 < my_d) (hr0 : 0 ≤ rS)
    (hcheck : checkSubBox j mx_n mx_d my_n my_d rS = true)
    (hh : ‖z - centerJ j‖ ≤ 354 / 1000)
    (hδ : ‖z - centerJ j - (((mx_n : ℝ) / (mx_d : ℝ) : ℂ) + ((my_n : ℝ) / (my_d : ℝ) : ℂ) * I)‖ ≤
      (rS : ℝ) / S) :
    riemannZeta z ≠ 0 := by
  let m : ℂ := ((mx_n : ℝ) / (mx_d : ℝ) : ℂ) + ((my_n : ℝ) / (my_d : ℝ) : ℂ) * I
  let δ : ℂ := z - centerJ j - m
  have hz_eq : z = centerJ j + (m + δ) := by simp only [δ]; ring
  have hpoly_gt := norm_poly_gt_of_checkSubBox j hj mx_n mx_d my_n my_d rS hmx hmy hr0 hcheck δ hδ
  have hem := euler_maclaurin_16_bound hx1 hx2 hy1 hy2
  have htrunc := emZeta16_approx_exactPoly7 j hj (m + δ) (by
    have : m + δ = z - centerJ j := by simp only [δ]; ring
    rwa [this])
  rw [← hz_eq] at htrunc
  have htot : ‖riemannZeta z - ∑ k ∈ Finset.range 8, exactCoeff j k * (m + δ) ^ k‖ ≤ 32 / 1000 := by
    calc ‖riemannZeta z - ∑ k ∈ Finset.range 8, exactCoeff j k * (m + δ) ^ k‖
        = ‖(riemannZeta z - emZeta 16 z) + (emZeta 16 z - ∑ k ∈ Finset.range 8, exactCoeff j k * (m + δ) ^ k)‖ := by
          ring_nf
      _ ≤ ‖riemannZeta z - emZeta 16 z‖ + ‖emZeta 16 z - ∑ k ∈ Finset.range 8, exactCoeff j k * (m + δ) ^ k‖ :=
          norm_add_le _ _
      _ ≤ 30 / 1000 + 2 / 1000 := add_le_add hem htrunc
      _ = 32 / 1000 := by norm_num
  intro hz0
  rw [hz0, zero_sub, norm_neg] at htot
  linarith

private lemma cert_j0 : checkSubBox 0 0 1 0 1 35400000 = true := by decide
private lemma cert_j1 : checkSubBox 1 0 1 0 1 35400000 = true := by decide
private lemma cert_j2 : checkSubBox 2 0 1 0 1 35400000 = true := by decide
private lemma cert_j4 : checkSubBox 4 0 1 0 1 35400000 = true := by decide
private lemma cert_j5 : checkSubBox 5 0 1 0 1 35400000 = true := by decide
private lemma cert_j3_BR : checkSubBox 3 1 8 (-1) 8 17700000 = true := by decide
private lemma cert_j3_TL : checkSubBox 3 (-1) 8 1 8 17700000 = true := by decide
private lemma cert_j3_TR : checkSubBox 3 1 8 1 8 17700000 = true := by decide

private lemma norm_le_of_re_im {w : ℂ} {rx ry r : ℝ}
    (hr : 0 ≤ r) (hx1 : -rx ≤ w.re) (hx2 : w.re ≤ rx)
    (hy1 : -ry ≤ w.im) (hy2 : w.im ≤ ry) (hsq : rx ^ 2 + ry ^ 2 ≤ r ^ 2) :
    ‖w‖ ≤ r := by
  have h1 : ‖w‖ ^ 2 ≤ r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg w]

end HalfBoxCert

/-- Verified nonvanishing of `riemannZeta` on the right half-box `[1/2, 1] × [25/2, 31/2]`
outside `closedBall rho0 (1/5)` (actual `min |ζ| ≈ 0.1466`).
Provable from `euler_maclaurin_zeta` (`N = 20`) using 6 degree-7 Taylor polynomials centered at
`3/4 + (12.75 + 0.5*j)*I` (`j = 0..5`), covering the box with 11 verified sub-boxes. -/
lemma zeta_ne_zero_half_box :
    ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 25 / 2 ≤ z.im → z.im ≤ 31 / 2 →
      1 / 5 < ‖z - rho0‖ → riemannZeta z ≠ 0 := by
  intro z hx1 hx2 hy1 hy2 hdist
  -- Step 1: Annulus 1/5 < ‖z - rho0‖ ≤ 2/5 cleared immediately by `zeta_linear_approx_on_disk`
  by_cases hball : ‖z - rho0‖ ≤ 2 / 5
  · have hlin := zeta_linear_approx_on_disk.2 z (by rwa [Metric.mem_closedBall, dist_eq_norm])
    have ha0_ge : (79 / 100 : ℝ) ≤ ‖a0‖ := by
      have hsq : (79 / 100 : ℝ) ^ 2 ≤ ‖a0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [a0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        norm_num
      nlinarith [norm_nonneg a0]
    have hmul : (79 / 500 : ℝ) < ‖a0 * (z - rho0)‖ := by
      rw [norm_mul]
      nlinarith
    intro hz0
    rw [hz0, zero_sub, norm_neg] at hlin
    linarith
  · push Not at hball
    -- Helper for whole box j (re ∈ [1/2, 1], im ∈ [25/2 + j/2, 26/2 + j/2])
    have hwhole : ∀ (j : ℕ), j ≤ 5 → checkSubBox j 0 1 0 1 35400000 = true →
        (51 + 2 * (j : ℝ)) / 4 - 1 / 4 ≤ z.im → z.im ≤ (51 + 2 * (j : ℝ)) / 4 + 1 / 4 →
        riemannZeta z ≠ 0 := by
      intro j hj hcert hylo hyhi
      have hrad : ‖z - centerJ j‖ ≤ 354 / 1000 := by
        refine norm_le_of_re_im (rx := 1 / 4) (ry := 1 / 4) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
        · simp [centerJ]; linarith
        · simp [centerJ]; linarith
        · simp [centerJ]; linarith
        · simp [centerJ]; linarith
      refine zeta_ne_zero_of_subBox hx1 hx2 hy1 hy2 j hj 0 1 0 1 35400000
        (by decide) (by decide) (by decide) hcert hrad ?_
      simpa [S] using hrad.trans (by norm_num [S])
    -- Split z.im into the 6 bands of height 1/2
    by_cases h13 : z.im ≤ 13
    · exact hwhole 0 (by norm_num) cert_j0 (by norm_num; linarith) (by norm_num; linarith)
    · by_cases h135 : z.im ≤ 27 / 2
      · exact hwhole 1 (by norm_num) cert_j1 (by norm_num; linarith) (by norm_num; linarith)
      · by_cases h14 : z.im ≤ 14
        · exact hwhole 2 (by norm_num) cert_j2 (by norm_num; linarith) (by norm_num; linarith)
        · by_cases h145 : z.im ≤ 29 / 2
          · -- Band j = 3: [1/2, 1] × [14, 29/2], split into 4 quarters
            have hrad3 : ‖z - centerJ 3‖ ≤ 354 / 1000 := by
              refine norm_le_of_re_im (rx := 1 / 4) (ry := 1 / 4) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
              · simp [centerJ]; linarith
              · simp [centerJ]; linarith
              · simp [centerJ]; linarith
              · simp [centerJ]; linarith
            by_cases hx34 : z.re ≤ 3 / 4
            · by_cases hy1425 : z.im ≤ 57 / 4
              · -- Bottom-left quarter [1/2, 3/4] × [14, 14.25] ⊆ closedBall rho0 (2/5)!
                exfalso
                have hle : ‖z - rho0‖ ≤ 2 / 5 := by
                  refine norm_le_of_re_im (rx := 1 / 4) (ry := 1 / 4) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
                  · simp [rho0]; linarith
                  · simp [rho0]; linarith
                  · simp [rho0]; linarith
                  · simp [rho0]; linarith
                linarith
              · -- Top-left quarter [1/2, 3/4] × [14.25, 14.5]
                refine zeta_ne_zero_of_subBox hx1 hx2 hy1 hy2 3 (by norm_num) (-1) 8 1 8 17700000
                  (by decide) (by decide) (by decide) cert_j3_TL hrad3 ?_
                have hsub : ‖z - centerJ 3 - (((-1 : ℤ) : ℝ) / (8 : ℝ) + ((1 : ℤ) : ℝ) / (8 : ℝ) * I)‖ ≤
                    177 / 1000 := by
                  refine norm_le_of_re_im (rx := 1 / 8) (ry := 1 / 8) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                simpa [S] using hsub.trans (by norm_num [S])
            · by_cases hy1425 : z.im ≤ 57 / 4
              · -- Bottom-right quarter [3/4, 1] × [14, 14.25]
                refine zeta_ne_zero_of_subBox hx1 hx2 hy1 hy2 3 (by norm_num) 1 8 (-1) 8 17700000
                  (by decide) (by decide) (by decide) cert_j3_BR hrad3 ?_
                have hsub : ‖z - centerJ 3 - (((1 : ℤ) : ℝ) / (8 : ℝ) + ((-1 : ℤ) : ℝ) / (8 : ℝ) * I)‖ ≤
                    177 / 1000 := by
                  refine norm_le_of_re_im (rx := 1 / 8) (ry := 1 / 8) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                simpa [S] using hsub.trans (by norm_num [S])
              · -- Top-right quarter [3/4, 1] × [14.25, 14.5]
                refine zeta_ne_zero_of_subBox hx1 hx2 hy1 hy2 3 (by norm_num) 1 8 1 8 17700000
                  (by decide) (by decide) (by decide) cert_j3_TR hrad3 ?_
                have hsub : ‖z - centerJ 3 - (((1 : ℤ) : ℝ) / (8 : ℝ) + ((1 : ℤ) : ℝ) / (8 : ℝ) * I)‖ ≤
                    177 / 1000 := by
                  refine norm_le_of_re_im (rx := 1 / 8) (ry := 1 / 8) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                  · simp [centerJ]; linarith
                simpa [S] using hsub.trans (by norm_num [S])
          · by_cases h15 : z.im ≤ 15
            · exact hwhole 4 (by norm_num) cert_j4 (by norm_num; linarith) (by norm_num; linarith)
            · exact hwhole 5 (by norm_num) cert_j5 (by norm_num; linarith) (by norm_num; linarith)

/-! ### Part 1: Functional Equation + Reflection Symmetry of Zeta Zeros -/

private lemma gammaR_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  apply mul_ne_zero
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  · apply Complex.Gamma_ne_zero
    intro m hm
    have him : (s / 2).im = (-(m : ℂ)).im := congrArg Complex.im hm
    simp only [div_ofNat_im, neg_im, natCast_im, neg_zero] at him
    exact hs (by linarith)

/-- For `z.im ≠ 0`, `ζ(z) = 0 ↔ ζ(1 - conj z) = 0`. -/
lemma zeta_zero_symm {z : ℂ} (hz : z.im ≠ 0) :
    riemannZeta z = 0 ↔ riemannZeta (1 - starRingEnd ℂ z) = 0 := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have h1z_im : (1 - z).im ≠ 0 := by simp [hz]
  have h1z0 : 1 - z ≠ 0 := fun h => h1z_im (by simp [h])
  have hcz : 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) := by simp
  rw [hcz, riemannZeta_conj, map_eq_zero]
  rw [riemannZeta_def_of_ne_zero hz0, riemannZeta_def_of_ne_zero h1z0]
  rw [div_eq_zero_iff, div_eq_zero_iff]
  have hg1 := gammaR_ne_zero_of_im_ne_zero hz
  have hg2 := gammaR_ne_zero_of_im_ne_zero h1z_im
  simp only [hg1, hg2, or_false, completedRiemannZeta_one_sub]

/-! ### Part 2: Contraction Mapping on `closedBall rho0 (1/5)` -/

private lemma norm_a0_ge : (79 / 100 : ℝ) ≤ ‖a0‖ := by
  have hsq : (79 / 100 : ℝ) ^ 2 ≤ ‖a0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    norm_num
  nlinarith [norm_nonneg a0]

private lemma a0_ne_zero : a0 ≠ 0 := by
  intro h
  have := norm_a0_ge
  rw [h, norm_zero] at this
  norm_num at this

/-- From `zeta_linear_approx_on_disk`, Banach's fixed-point theorem on `F z = z - ζ(z) / a0`
yields a unique simple zero `ρ ∈ closedBall rho0 (1/5)` with `‖ρ - rho0‖ ≤ 1/10` and `ρ.re = 1/2`. -/
lemma exists_unique_simple_zero_in_ball :
    ∃ ρ ∈ Metric.closedBall rho0 (1 / 5),
      riemannZeta ρ = 0 ∧
      deriv riemannZeta ρ ≠ 0 ∧
      ‖ρ - rho0‖ ≤ 1 / 10 ∧
      ρ.re = 1 / 2 ∧
      ∀ z ∈ Metric.closedBall rho0 (1 / 5), riemannZeta z = 0 → z = ρ := by
  obtain ⟨hval, hlin⟩ := zeta_linear_approx_on_disk
  have ha0_pos : (0 : ℝ) < ‖a0‖ := norm_pos_iff.mpr a0_ne_zero
  have ha0_ge : (79 / 100 : ℝ) ≤ ‖a0‖ := norm_a0_ge
  -- Auxiliary holomorphic function h w = ζ(w) - a0 * (w - rho0)
  let h : ℂ → ℂ := fun w => riemannZeta w - a0 * (w - rho0)
  have h_ne_one : ∀ w ∈ Metric.closedBall rho0 (2 / 5), w ≠ 1 := by
    intro w hw h1
    rw [Metric.mem_closedBall, dist_eq_norm, h1] at hw
    have him : |(1 - rho0).im| ≤ ‖1 - rho0‖ := Complex.abs_im_le_norm _
    have h1r : (1 - rho0).im = -(14135 / 1000 : ℝ) := by
      simp [rho0]
    rw [h1r, abs_neg, abs_of_pos (by norm_num)] at him
    linarith
  have h_diff : ∀ w ∈ Metric.closedBall rho0 (2 / 5), DifferentiableAt ℂ h w := by
    intro w hw
    exact (differentiableAt_riemannZeta (h_ne_one w hw)).sub
      ((differentiableAt_id.sub (differentiableAt_const rho0)).const_mul a0)
  -- Cauchy bound: ∀ z ∈ closedBall rho0 (1/5), ‖deriv h z‖ ≤ 3/5
  have h_deriv_bound : ∀ z ∈ Metric.closedBall rho0 (1 / 5), ‖deriv h z‖ ≤ 3 / 5 := by
    intro z hz
    have hsub : Metric.closedBall z (1 / 5) ⊆ Metric.closedBall rho0 (2 / 5) := by
      intro w hw
      rw [Metric.mem_closedBall] at hw hz ⊢
      calc dist w rho0 ≤ dist w z + dist z rho0 := dist_triangle w z rho0
        _ ≤ 1 / 5 + 1 / 5 := add_le_add hw hz
        _ = 2 / 5 := by norm_num
    have hdc : DiffContOnCl ℂ h (Metric.ball z (1 / 5)) := by
      constructor
      · intro w hw
        exact (h_diff w (hsub (Metric.ball_subset_closedBall hw))).differentiableWithinAt
      · intro w hw
        rw [closure_ball z (by norm_num)] at hw
        exact (h_diff w (hsub hw)).continuousAt.continuousWithinAt
    have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1 / 5)
      (C := 3 / 25) (by norm_num) hdc (fun w hw => hlin w (hsub (Metric.sphere_subset_closedBall hw)))
    linarith
  -- Newton map F z = z - ζ(z) / a0
  let F : ℂ → ℂ := fun z => z - riemannZeta z / a0
  have hF_diff : ∀ z ∈ Metric.closedBall rho0 (1 / 5), DifferentiableAt ℂ F z := by
    intro z hz
    have hz2 : z ∈ Metric.closedBall rho0 (2 / 5) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    exact differentiableAt_id.sub ((differentiableAt_riemannZeta (h_ne_one z hz2)).div_const a0)
  have hF_deriv : ∀ z ∈ Metric.closedBall rho0 (1 / 5), deriv F z = -(deriv h z / a0) := by
    intro z hz
    have hz2 : z ∈ Metric.closedBall rho0 (2 / 5) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    have hζ := (differentiableAt_riemannZeta (h_ne_one z hz2)).hasDerivAt
    have hh : HasDerivAt h (deriv riemannZeta z - a0) z := by
      have h1 : HasDerivAt (fun w => a0 * (w - rho0)) a0 z := by
        simpa using ((hasDerivAt_id z).sub_const rho0).const_mul a0
      exact hζ.sub h1
    have hF : HasDerivAt F (1 - deriv riemannZeta z / a0) z :=
      (hasDerivAt_id z).sub (hζ.div_const a0)
    rw [hF.deriv, hh.deriv]
    field_simp [a0_ne_zero]
    ring
  have hF_deriv_le : ∀ z ∈ Metric.closedBall rho0 (1 / 5), ‖deriv F z‖ ≤ 4 / 5 := by
    intro z hz
    rw [hF_deriv z hz, norm_neg, norm_div]
    rw [div_le_iff₀ ha0_pos]
    have hd := h_deriv_bound z hz
    linarith
  -- Lipschitz bound on closedBall rho0 (1/5) via MVT
  have hF_lip : ∀ x ∈ Metric.closedBall rho0 (1 / 5), ∀ y ∈ Metric.closedBall rho0 (1 / 5),
      ‖F y - F x‖ ≤ (4 / 5 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le hF_diff hF_deriv_le
      (convex_closedBall rho0 (1 / 5)) hx hy
  have hF_rho0 : ‖F rho0 - rho0‖ ≤ 1 / 79 := by
    have hsub : F rho0 - rho0 = -(riemannZeta rho0 / a0) := by simp [F]
    rw [hsub, norm_neg, norm_div, div_le_iff₀ ha0_pos]
    linarith
  -- MapsTo F (closedBall rho0 (1/5)) (closedBall rho0 (1/5))
  have h_maps : MapsTo F (Metric.closedBall rho0 (1 / 5)) (Metric.closedBall rho0 (1 / 5)) := by
    intro x hx
    have hx_norm : ‖x - rho0‖ ≤ 1 / 5 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hrho0_mem : rho0 ∈ Metric.closedBall rho0 (1 / 5) :=
      Metric.mem_closedBall_self (by norm_num)
    calc ‖F x - rho0‖ = ‖(F x - F rho0) + (F rho0 - rho0)‖ := by ring_nf
      _ ≤ ‖F x - F rho0‖ + ‖F rho0 - rho0‖ := norm_add_le _ _
      _ ≤ (4 / 5) * ‖x - rho0‖ + 1 / 79 := add_le_add (hF_lip rho0 hrho0_mem x hx) hF_rho0
      _ ≤ (4 / 5) * (1 / 5) + 1 / 79 := by linarith
      _ ≤ 1 / 5 := by norm_num
  -- Apply Banach fixed point theorem on the closed ball
  let K : NNReal := ⟨4 / 5, by norm_num⟩
  have hK : K < 1 := by
    show (4 / 5 : ℝ) < 1
    norm_num
  have h_contr : ContractingWith K (h_maps.restrict F _ _) := by
    refine ⟨hK, ?_⟩
    intro x y
    rw [edist_dist, edist_dist]
    have hle : dist (F x) (F y) ≤ (K : ℝ) * dist x y := by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      change ‖F x.1 - F y.1‖ ≤ (4 / 5 : ℝ) * ‖x.1 - y.1‖
      exact hF_lip y.1 y.2 x.1 x.2
    rw [← ENNReal.ofReal_coe_nnreal]
    calc ENNReal.ofReal (dist (F x) (F y))
        ≤ ENNReal.ofReal ((K : ℝ) * dist x y) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (dist x y) :=
          ENNReal.ofReal_mul K.coe_nonneg
  have hrho0_mem : rho0 ∈ Metric.closedBall rho0 (1 / 5) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨ρ, hρ_mem, hρ_fix, _, hρ_dist⟩ :=
    ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) h_maps h_contr
      hrho0_mem (edist_ne_top _ _)
  have hζ_zero : riemannZeta ρ = 0 := by
    have : ρ - riemannZeta ρ / a0 = ρ := hρ_fix
    have hdiv : riemannZeta ρ / a0 = 0 := by
      have := sub_eq_zero.mpr this.symm
      simpa [sub_sub_cancel_left] using this
    exact (div_eq_zero_iff.mp hdiv).resolve_right a0_ne_zero
  -- Uniqueness of fixed point / zero in closedBall rho0 (1/5)
  have h_uniq : ∀ z ∈ Metric.closedBall rho0 (1 / 5), riemannZeta z = 0 → z = ρ := by
    intro z hz hzz
    have hz_fix : F z = z := by simp [F, hzz]
    have hle : ‖z - ρ‖ ≤ (4 / 5 : ℝ) * ‖z - ρ‖ := by
      calc ‖z - ρ‖ = ‖F z - F ρ‖ := by rw [hz_fix, hρ_fix]
        _ ≤ (4 / 5 : ℝ) * ‖z - ρ‖ := hF_lip ρ hρ_mem z hz
    have h0 : ‖z - ρ‖ = 0 := by linarith [norm_nonneg (z - ρ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  -- Simplicity: deriv riemannZeta ρ ≠ 0
  have h_simple : deriv riemannZeta ρ ≠ 0 := by
    intro h0
    have hρ2 : ρ ∈ Metric.closedBall rho0 (2 / 5) :=
      Metric.closedBall_subset_closedBall (by norm_num) hρ_mem
    have hζ := (differentiableAt_riemannZeta (h_ne_one ρ hρ2)).hasDerivAt
    have hh : HasDerivAt h (deriv riemannZeta ρ - a0) ρ := by
      have h1 : HasDerivAt (fun w => a0 * (w - rho0)) a0 ρ := by
        simpa using ((hasDerivAt_id ρ).sub_const rho0).const_mul a0
      exact hζ.sub h1
    have hd := h_deriv_bound ρ hρ_mem
    rw [hh.deriv, h0, zero_sub, norm_neg] at hd
    linarith
  -- Distance bound: ‖ρ - rho0‖ ≤ 1/10
  have h_close : ‖ρ - rho0‖ ≤ 1 / 10 := by
    have h1 : ‖ρ - rho0‖ ≤ (4 / 5 : ℝ) * ‖ρ - rho0‖ + 1 / 79 := by
      calc ‖ρ - rho0‖ = ‖(F ρ - F rho0) + (F rho0 - rho0)‖ := by rw [hρ_fix]; ring_nf
        _ ≤ ‖F ρ - F rho0‖ + ‖F rho0 - rho0‖ := norm_add_le _ _
        _ ≤ (4 / 5 : ℝ) * ‖ρ - rho0‖ + 1 / 79 :=
            add_le_add (hF_lip rho0 hrho0_mem ρ hρ_mem) hF_rho0
    linarith
  -- Critical line: ρ.re = 1/2 by reflection symmetry + uniqueness!
  have h_re : ρ.re = 1 / 2 := by
    let ρ' : ℂ := 1 - starRingEnd ℂ ρ
    have hρ_im : ρ.im ≠ 0 := by
      have him : |(ρ - rho0).im| ≤ ‖ρ - rho0‖ := Complex.abs_im_le_norm _
      have hsub : (ρ - rho0).im = ρ.im - 14135 / 1000 := by simp [rho0]
      rw [hsub] at him
      have := abs_le.mp (him.trans h_close)
      linarith
    have hρ'_zero : riemannZeta ρ' = 0 := (zeta_zero_symm hρ_im).mp hζ_zero
    have hρ'_mem : ρ' ∈ Metric.closedBall rho0 (1 / 5) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hρ_mem ⊢
      have hsym : ρ' - rho0 = -starRingEnd ℂ (ρ - rho0) := by
        have hre_rho0 : rho0.re = 1 / 2 := by simp [rho0]
        have him_rho0 : rho0.im = 14135 / 1000 := by simp [rho0]
        apply Complex.ext
        · simp [ρ', hre_rho0]; ring
        · simp [ρ', him_rho0]; ring
      rw [hsym, norm_neg, Complex.norm_conj]
      exact hρ_mem
    have heq : ρ' = ρ := h_uniq ρ' hρ'_mem hρ'_zero
    have hre := congrArg Complex.re heq
    simp only [ρ', sub_re, one_re, conj_re] at hre
    linarith
  exact ⟨ρ, hρ_mem, hζ_zero, h_simple, h_close, h_re, h_uniq⟩

/-! ### Part 3: Unique Simple Zero on the Entire Cauchy Disk `closedBall c0 (3/2)` -/

lemma zeta_unique_simple_zero_on_disk :
    ∃ ρ : ℂ,
      riemannZeta ρ = 0 ∧
      deriv riemannZeta ρ ≠ 0 ∧
      ‖ρ - rho0‖ ≤ 1 / 10 ∧
      ρ.re = 1 / 2 ∧
      ∀ z ∈ Metric.closedBall c0 (3 / 2), z ≠ ρ → riemannZeta z ≠ 0 := by
  obtain ⟨ρ, hρ_mem, hζ0, hsimple, hclose, hre, huniq⟩ := exists_unique_simple_zero_in_ball
  refine ⟨ρ, hζ0, hsimple, hclose, hre, ?_⟩
  intro z hz hne
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him_le : |(z - c0).im| ≤ 3 / 2 := (Complex.abs_im_le_norm _).trans hz
  have hz_im_sub : (z - c0).im = z.im - 14 := by simp [c0]
  rw [hz_im_sub] at him_le
  have ⟨hz_im_lo, hz_im_hi⟩ := abs_le.mp him_le
  have hz_im_ne : z.im ≠ 0 := by linarith
  by_cases h1 : 1 ≤ z.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · push Not at h1
    by_cases h0 : z.re ≤ 0
    · intro hzz
      have hsym := (zeta_zero_symm hz_im_ne).mp hzz
      have hre1 : 1 ≤ (1 - starRingEnd ℂ z).re := by simp; linarith
      exact riemannZeta_ne_zero_of_one_le_re hre1 hsym
    · push Not at h0
      by_cases hhalf : 1 / 2 ≤ z.re
      · by_cases hball : ‖z - rho0‖ ≤ 1 / 5
        · intro hzz
          exact hne (huniq z (by rwa [Metric.mem_closedBall, dist_eq_norm]) hzz)
        · push Not at hball
          exact zeta_ne_zero_half_box z hhalf h1.le (by linarith) (by linarith) hball
      · push Not at hhalf
        -- Reflect across Re = 1/2 to w = 1 - conj z
        intro hzz
        let w : ℂ := 1 - starRingEnd ℂ z
        have hw0 : riemannZeta w = 0 := (zeta_zero_symm hz_im_ne).mp hzz
        have hw_re_lo : 1 / 2 < w.re := by simp [w]; linarith
        have hw_re_hi : w.re < 1 := by simp [w]; linarith
        have hw_im : w.im = z.im := by simp [w]
        by_cases hball : ‖w - rho0‖ ≤ 1 / 5
        · have heq : w = ρ := huniq w (by rwa [Metric.mem_closedBall, dist_eq_norm]) hw0
          have := congrArg Complex.re heq
          linarith
        · push Not at hball
          exact zeta_ne_zero_half_box w hw_re_lo.le hw_re_hi.le (by linarith) (by linarith)
            hball hw0

/-! ### Part 4: Exact Finite-Difference Formula for Simple Poles -/

/-- Partial-fraction / finite-difference identity:
`∑_{j=0}^m (-1)^j C(m, j) / (x + j) = m! / ∏_{j=0}^m (x + j)`. -/
lemma altSum_inv_linear (m : ℕ) :
    ∀ x : ℂ, (∀ j ≤ m, x + (j : ℂ) ≠ 0) →
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ) / (x + j) =
        (m.factorial : ℂ) / ∏ j ∈ Finset.range (m + 1), (x + j) := by
  induction m with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    intro x hx
    have hprod1 : (∏ j ∈ Finset.range (m + 1), (x + j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact hx j (by have := Finset.mem_range.mp hj; omega)
    have hprod2 : (∏ j ∈ Finset.range (m + 1), (x + 1 + j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have h := hx (j + 1) (by have := Finset.mem_range.mp hj; omega)
      convert h using 1
      push_cast; ring
    have ih1 := ih x (fun j hj => hx j (by omega))
    have ih2 := ih (x + 1) (fun j hj => by
      have h := hx (j + 1) (by omega)
      convert h using 1; push_cast; ring)
    -- Split LHS using Pascal's identity: C(m+1, j) = C(m, j) + C(m, j-1)
    have hsplit :
        ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j * ((m + 1).choose j : ℂ) / (x + j) =
        (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ) / (x + j)) -
        (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ) / (x + 1 + j)) := by
      rw [Finset.sum_range_succ']
      have hsub :
          ∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℂ) / (x + ↑(k + 1)) =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * (m.choose (k + 1) : ℂ) / (x + ↑(k + 1))) -
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ k * (m.choose k : ℂ) / (x + 1 + k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ]
        push_cast
        have : x + (↑k + 1) = x + 1 + ↑k := by ring
        rw [this]
        ring
      rw [hsub]
      have hshift :
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * (m.choose (k + 1) : ℂ) / (x + ↑(k + 1))) +
            (-1 : ℂ) ^ 0 * ((m + 1).choose 0 : ℂ) / (x + ↑(0 : ℕ)) =
          ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ) / (x + j) := by
        have hlast : (-1 : ℂ) ^ (m + 1) * (m.choose (m + 1) : ℂ) / (x + ↑(m + 1)) = 0 := by
          simp
        have h1 := Finset.sum_range_succ'
          (fun j => (-1 : ℂ) ^ j * (m.choose j : ℂ) / (x + j)) (m + 1)
        rw [Finset.sum_range_succ, hlast, add_zero] at h1
        rw [h1]
        simp
      linear_combination hshift
    rw [hsplit, ih1, ih2]
    -- Combine the two fractions
    have hprod_succ :
        ∏ j ∈ Finset.range (m + 2), (x + j) =
          (∏ j ∈ Finset.range (m + 1), (x + j)) * (x + (m + 1 : ℕ)) := by
      rw [Finset.prod_range_succ]
    have hprod_succ' :
        ∏ j ∈ Finset.range (m + 2), (x + j) =
          x * ∏ j ∈ Finset.range (m + 1), (x + 1 + j) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    have hx_ne : x ≠ 0 := by simpa using hx 0 (Nat.zero_le _)
    have hxm_ne : x + (m + 1 : ℕ) ≠ 0 := hx (m + 1) le_rfl
    have hprod_ne : (∏ j ∈ Finset.range (m + 1), (x + j)) * (x + ↑(m + 1)) ≠ 0 :=
      mul_ne_zero hprod1 hxm_ne
    rw [hprod_succ, div_sub_div _ _ hprod1 hprod2, div_eq_div_iff (mul_ne_zero hprod1 hprod2) hprod_ne]
    have h_eq :
        (∏ j ∈ Finset.range (m + 1), (x + j)) * (x + ↑(m + 1)) =
          x * ∏ j ∈ Finset.range (m + 1), (x + 1 + j) := by
      rw [← hprod_succ, hprod_succ']
    rw [Nat.factorial_succ]
    push_cast at h_eq ⊢
    linear_combination -(m.factorial : ℂ) * (∏ j ∈ Finset.range (m + 1), (x + j)) * h_eq

/-- Alternating binomial sum applied to `k ↦ 1 / (k / n + t - w)`. -/
lemma altSum_inv_node (n : ℕ) (hn : 1 ≤ n) (t w : ℂ)
    (hnode : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t - w ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) / ((k : ℂ) / n + t - w) =
      (n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  -- Reindex Finset.Icc 1 n via j ↦ j + 1 on Finset.range n
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) / ((k : ℂ) / n + t - w) =
      (n : ℂ) * ∑ j ∈ Finset.range (n - 1 + 1),
        (-1 : ℂ) ^ j * ((n - 1).choose j : ℂ) / ((n * (t - w) + 1) + j) := by
    rw [hm, Finset.mul_sum]
    refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]; omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
      dsimp at heq; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk1]; simp
      rw [hcast]
      have hdenom : (k : ℂ) / n + t - w = (n * (t - w) + 1 + ((k : ℂ) - 1)) / n := by
        field_simp [hn0]; ring
      rw [hdenom, div_div_eq_mul_div]
      ring
  rw [hsum]
  have hlin := altSum_inv_linear (n - 1) (n * (t - w) + 1) (fun j hj => by
    have hk : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h0 := hnode (j + 1) hk
    intro hzero
    apply h0
    have : ((j + 1 : ℕ) : ℂ) / n + t - w = ((n * (t - w) + 1) + j) / n := by
      push_cast; field_simp [hn0]; ring
    rw [this, hzero, zero_div])
  rw [hlin]
  have hprod :
      ∏ j ∈ Finset.range (n - 1 + 1), ((n * (t - w) + 1) + j) =
        (n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w) := by
    rw [hm]
    have hpow : (n : ℂ) ^ n = ∏ _k ∈ Finset.Icc 1 n, (n : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j1 _ j2 _ heq; dsimp at heq; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j _
      push_cast
      field_simp [hn0]
      ring
  rw [hprod]
  have hfac : (n : ℂ) * ((n - 1).factorial : ℂ) = (n.factorial : ℂ) := by
    have : n * (n - 1).factorial = n.factorial := by
      conv_rhs => rw [← hm, Nat.factorial_succ, hm]
    exact_mod_cast this
  rw [mul_div_assoc', hfac]

/-! ### Part 5: Cauchy Integral Remainder Bound and Final Convergence -/

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ w in C(c, R), ∑ i ∈ s, f i w) = ∑ i ∈ s, ∮ w in C(c, R), f i w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [circleIntegral]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have hfs : CircleIntegrable (fun w => ∑ i ∈ s, f i w) c R := by
      have h := CircleIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      convert h using 1
      ext w
      simp [Finset.sum_apply]
    rw [circleIntegral.integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Main convergence theorem from the existence of a unique simple zero `ρ` in `closedBall c0 (3/2)`. -/
lemma tendsto_z_of_unique_simple_zero (ρ : ℂ)
    (hζ0 : riemannZeta ρ = 0)
    (hsimple : deriv riemannZeta ρ ≠ 0)
    (hclose : ‖ρ - rho0‖ ≤ 1 / 10)
    (hre : ρ.re = 1 / 2)
    (huniq : ∀ z ∈ Metric.closedBall c0 (3 / 2), z ≠ ρ → riemannZeta z ≠ 0) :
    Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds ρ) := by
  -- 1. Define the holomorphic remainder g(z) = 1/ζ(z) - 1/(ζ'(ρ)*(z - ρ)) via dslope
  let q : ℂ → ℂ := dslope riemannZeta ρ
  let c : ℂ := (deriv riemannZeta ρ)⁻¹
  let g : ℂ → ℂ := fun z => -(dslope q ρ z) / (q z * deriv riemannZeta ρ)
  have hc_ne : c ≠ 0 := inv_ne_zero hsimple
  -- `riemannZeta` is differentiable on `U = {z | z ≠ 1}` which is open and contains `closedBall c0 (3/2)`
  let U : Set ℂ := {1}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hdisk_sub_U : Metric.closedBall c0 (3 / 2) ⊆ U := by
    intro w hw h1
    rw [Set.mem_singleton_iff] at h1
    rw [Metric.mem_closedBall, dist_eq_norm, h1] at hw
    have him : |(1 - c0).im| ≤ ‖1 - c0‖ := Complex.abs_im_le_norm _
    have : (1 - c0).im = -14 := by simp [c0]
    rw [this, abs_neg, abs_of_pos (by norm_num)] at him
    linarith
  have hρ_in_disk : ρ ∈ Metric.closedBall c0 (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖rho0 - c0‖ ≤ 1 := by
      have hsq : ‖rho0 - c0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [rho0, c0, sub_re, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_im, add_im, div_ofNat_im,
          one_im, zero_div, mul_im, zero_add, re_ofNat, im_ofNat]
        norm_num
      nlinarith [norm_nonneg (rho0 - c0)]
    calc ‖ρ - c0‖ = ‖(ρ - rho0) + (rho0 - c0)‖ := by ring_nf
      _ ≤ ‖ρ - rho0‖ + ‖rho0 - c0‖ := norm_add_le _ _
      _ ≤ 1 / 10 + 1 := add_le_add hclose h1
      _ ≤ 3 / 2 := by norm_num
  have hρ_mem_U : U ∈ 𝓝 ρ := hU_open.mem_nhds (hdisk_sub_U hρ_in_disk)
  have hζ_diff_U : DifferentiableOn ℂ riemannZeta U := fun w hw =>
    (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hq_diff_U : DifferentiableOn ℂ q U :=
    (Complex.differentiableOn_dslope hρ_mem_U).mpr hζ_diff_U
  have hdq_diff_U : DifferentiableOn ℂ (dslope q ρ) U :=
    (Complex.differentiableOn_dslope hρ_mem_U).mpr hq_diff_U
  have hq_ne_zero : ∀ w ∈ Metric.closedBall c0 (3 / 2), q w ≠ 0 := by
    intro w hw
    by_cases hwr : w = ρ
    · rw [hwr]; simp [q, dslope_same, hsimple]
    · simp only [q, dslope_of_ne _ hwr, slope_def_field, hζ0, sub_zero]
      exact div_ne_zero (huniq w hw hwr) (sub_ne_zero.mpr hwr)
  have hg_diff_on : ∀ w ∈ Metric.closedBall c0 (3 / 2), DifferentiableAt ℂ g w := by
    intro w hw
    have hwU : U ∈ 𝓝 w := hU_open.mem_nhds (hdisk_sub_U hw)
    have h1 := (hdq_diff_U.differentiableAt hwU).neg
    have h2 := (hq_diff_U.differentiableAt hwU).mul_const (deriv riemannZeta ρ)
    exact h1.div h2 (mul_ne_zero (hq_ne_zero w hw) hsimple)
  have hg_cont : ContinuousOn g (Metric.closedBall c0 (3 / 2)) := fun w hw =>
    (hg_diff_on w hw).continuousAt.continuousWithinAt
  have hg_eq : ∀ w ∈ Metric.closedBall c0 (3 / 2), w ≠ ρ →
      (riemannZeta w)⁻¹ = c / (w - ρ) + g w := by
    intro w hw hwr
    have hζ_eq : riemannZeta w = (w - ρ) * q w := by
      have := sub_smul_dslope riemannZeta ρ w
      simpa [q, hζ0] using this.symm
    have hq_eq : q w - deriv riemannZeta ρ = (w - ρ) * dslope q ρ w := by
      have := sub_smul_dslope q ρ w
      have hqρ : q ρ = deriv riemannZeta ρ := by simp [q, dslope_same]
      simpa [hqρ] using this.symm
    have hqw : q w ≠ 0 := hq_ne_zero w hw
    have hwr' : w - ρ ≠ 0 := sub_ne_zero.mpr hwr
    rw [hζ_eq]
    simp only [c, g]
    field_simp [hwr', hqw, hsimple]
    linear_combination -hq_eq
  -- 2. Compactness bound on g over sphere c0 (3/2)
  have hcomp : IsCompact (Metric.sphere c0 (3 / 2)) := isCompact_sphere c0 (3 / 2)
  have hcont_sph : ContinuousOn (fun w => ‖g w‖) (Metric.sphere c0 (3 / 2)) :=
    (hg_cont.mono Metric.sphere_subset_closedBall).norm
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hg_cont.mono Metric.sphere_subset_closedBall)
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bound : ∀ w ∈ Metric.sphere c0 (3 / 2), ‖g w‖ ≤ M₀ := fun w hw =>
    (hM w hw).trans (le_max_left M 0)
  -- 3. Geometry of the interpolation nodes for n ≥ 50 and shift δ ∈ {0, 1/n}
  have hρ_im_lo : (14035 / 1000 : ℝ) ≤ ρ.im := by
    have him : |(ρ - rho0).im| ≤ 1 / 10 := (Complex.abs_im_le_norm _).trans hclose
    have : (ρ - rho0).im = ρ.im - 14135 / 1000 := by simp [rho0]
    rw [this] at him
    linarith [(abs_le.mp him).1]
  have hρ_im_hi : ρ.im ≤ (14235 / 1000 : ℝ) := by
    have him : |(ρ - rho0).im| ≤ 1 / 10 := (Complex.abs_im_le_norm _).trans hclose
    have : (ρ - rho0).im = ρ.im - 14135 / 1000 := by simp [rho0]
    rw [this] at him
    linarith [(abs_le.mp him).2]
  -- Helper: for any t with t.im = 14 and 1/3 ≤ t.re ≤ 1/3 + 1/50, the remainder ratio is ≤ C * (19/20)^n
  let P : ℕ → ℂ → ℂ := fun n t =>
    (n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - ρ))
  have hrem_bound : ∀ (n : ℕ), 50 ≤ n → ∀ (t : ℂ),
      t.im = 14 → (1 / 3 : ℝ) ≤ t.re → t.re ≤ 1 / 3 + 1 / 50 →
      P n t ≠ 0 ∧
      ‖OMA.S_mo_375886.altSum n t / (c * P n t) - 1‖ ≤
        (3 / 2 * M₀ / ‖c‖) * (19 / 20 : ℝ) ^ n := by
    intro n hn t ht_im ht_lo ht_hi
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Node estimates for k ∈ [1, n]
    have hnode_im : ∀ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t).im = 14 := by
      intro k _; simp [ht_im]
    have hnode_re_lo : ∀ k ∈ Finset.Icc 1 n, (1 / 3 : ℝ) ≤ ((k : ℂ) / n + t).re := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn_pos.le
      simp only [add_re, div_natCast_re, natCast_re]
      linarith
    have hnode_re_hi : ∀ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t).re ≤ 4 / 3 + 1 / 50 := by
      intro k hk
      have hkn : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)
      simp only [add_re, div_natCast_re, natCast_re]
      linarith
    have hnode_c0 : ∀ k ∈ Finset.Icc 1 n, ‖((k : ℂ) / n + t) - c0‖ ≤ 52 / 100 := by
      intro k hk
      have hlo := hnode_re_lo k hk
      have hhi := hnode_re_hi k hk
      have him := hnode_im k hk
      have hc0_re : c0.re = 5 / 6 := by simp [c0]
      have hsub_im : (((k : ℂ) / n + t) - c0).im = 0 := by simp [c0, him]
      have hsub_re1 : -(52 / 100 : ℝ) ≤ (((k : ℂ) / n + t) - c0).re := by
        rw [sub_re, hc0_re]; linarith
      have hsub_re2 : (((k : ℂ) / n + t) - c0).re ≤ 52 / 100 := by
        rw [sub_re, hc0_re]; linarith
      have hsq : ‖((k : ℂ) / n + t) - c0‖ ^ 2 ≤ (52 / 100 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hsub_im]
        nlinarith
      nlinarith [norm_nonneg (((k : ℂ) / n + t) - c0)]
    have hnode_in_ball : ∀ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t) ∈ Metric.ball c0 (3 / 2) := by
      intro k hk
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hnode_c0 k hk]
    have hnode_ne_ρ : ∀ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t) ≠ ρ := by
      intro k hk heq
      have := congrArg Complex.im heq
      rw [hnode_im k hk] at this
      linarith
    have hnode_ρ : ∀ k ∈ Finset.Icc 1 n, ‖((k : ℂ) / n + t) - ρ‖ ≤ 9 / 10 := by
      intro k hk
      have hlo := hnode_re_lo k hk
      have hhi := hnode_re_hi k hk
      have him := hnode_im k hk
      have hre1 : -(86 / 100 : ℝ) ≤ (((k : ℂ) / n + t) - ρ).re := by rw [sub_re, hre]; linarith
      have hre2 : (((k : ℂ) / n + t) - ρ).re ≤ 86 / 100 := by rw [sub_re, hre]; linarith
      have him1 : -(24 / 100 : ℝ) ≤ (((k : ℂ) / n + t) - ρ).im := by rw [sub_im, him]; linarith
      have him2 : (((k : ℂ) / n + t) - ρ).im ≤ 24 / 100 := by rw [sub_im, him]; linarith
      have hsq : ‖((k : ℂ) / n + t) - ρ‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      nlinarith [norm_nonneg (((k : ℂ) / n + t) - ρ)]
    -- P n t ≠ 0
    have hP_ne : P n t ≠ 0 := by
      simp only [P]
      apply div_ne_zero
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      · apply mul_ne_zero (pow_ne_zero n hn_ne)
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        exact sub_ne_zero.mpr (hnode_ne_ρ k hk)
    refine ⟨hP_ne, ?_⟩
    -- Decompose altSum n t = c * P n t + Λ_g
    let Λg : ℂ := ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) * g ((k : ℂ) / n + t)
    have halt_split : OMA.S_mo_375886.altSum n t = c * P n t + Λg := by
      unfold OMA.S_mo_375886.altSum
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) / riemannZeta ((k : ℂ) / n + t) =
          c * ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) / ((k : ℂ) / n + t - ρ)) +
          (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) * g ((k : ℂ) / n + t) := by
        intro k hk
        rw [div_eq_mul_inv, hg_eq _ (Metric.ball_subset_closedBall (hnode_in_ball k hk))
          (hnode_ne_ρ k hk)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [altSum_inv_node n hn1 t ρ (fun k hk => sub_ne_zero.mpr (hnode_ne_ρ k hk))]
    -- Rewrite altSum / (c * P) - 1 = Λg / (c * P)
    have hsub1 : OMA.S_mo_375886.altSum n t / (c * P n t) - 1 = Λg / (c * P n t) := by
      rw [halt_split, add_div, div_self (mul_ne_zero hc_ne hP_ne), add_sub_cancel_left]
    rw [hsub1]
    -- Represent each g(x_k) via Cauchy's integral formula on C(c0, 3/2)
    have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hΛg_int : Λg = (2 * π * I : ℂ)⁻¹ *
        ∮ w in C(c0, (3 / 2 : ℝ)),
          g w * (-(n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w))) := by
      have hterm_int : ∀ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) * g ((k : ℂ) / n + t) =
          (2 * π * I : ℂ)⁻¹ *
            ∮ w in C(c0, (3 / 2 : ℝ)),
              ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
                (g w / (w - ((k : ℂ) / n + t))) := by
        intro k hk
        have hcauchy := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
          (s := ∅) Set.countable_empty (hnode_in_ball k hk) hg_cont
          (fun w hw => hg_diff_on w (Metric.ball_subset_closedBall hw.1))
        -- circleIntegral_div_sub gives: (2*π*I)⁻¹ * ∮ g w / (w - x) = g x, or ∮ = (2*π*I) • g x
        rw [circleIntegral.integral_const_mul]
        have : (2 * π * I : ℂ)⁻¹ * (∮ w in C(c0, (3 / 2 : ℝ)), g w / (w - ((k : ℂ) / n + t))) =
            g ((k : ℂ) / n + t) := by
          rw [hcauchy]
          exact inv_mul_cancel_left₀ h2pi_ne _
        rw [← mul_left_comm, this]
      have hci : ∀ k ∈ Finset.Icc 1 n,
          CircleIntegrable
            (fun w => ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
              (g w / (w - ((k : ℂ) / n + t)))) c0 (3 / 2) := by
        intro k hk
        apply ContinuousOn.circleIntegrable (by norm_num)
        refine ContinuousOn.mul continuousOn_const ?_
        refine (hg_cont.mono Metric.sphere_subset_closedBall).div
          (continuousOn_id.sub continuousOn_const) ?_
        intro w hw heq
        have hwx : w = (k : ℂ) / n + t := sub_eq_zero.mp heq
        have h1 : ‖w - c0‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have h2 := hnode_c0 k hk
        rw [hwx] at h1; linarith
      calc Λg = ∑ k ∈ Finset.Icc 1 n, (2 * π * I : ℂ)⁻¹ *
              ∮ w in C(c0, (3 / 2 : ℝ)),
                ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
                  (g w / (w - ((k : ℂ) / n + t))) := Finset.sum_congr rfl hterm_int
        _ = (2 * π * I : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
              ∮ w in C(c0, (3 / 2 : ℝ)),
                ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
                  (g w / (w - ((k : ℂ) / n + t))) := by rw [← Finset.mul_sum]
        _ = (2 * π * I : ℂ)⁻¹ * ∮ w in C(c0, (3 / 2 : ℝ)),
              ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
                  (g w / (w - ((k : ℂ) / n + t))) := by
              rw [circleIntegral_finset_sum _ _ hci]
        _ = (2 * π * I : ℂ)⁻¹ * ∮ w in C(c0, (3 / 2 : ℝ)),
              g w * (-(n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w))) := by
              congr 1
              refine circleIntegral.integral_congr (by norm_num) fun w hw => ?_
              have hw_ne : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t - w ≠ 0 := by
                intro k hk heq
                have hwx : w = (k : ℂ) / n + t := (sub_eq_zero.mp heq).symm
                have h1 : ‖w - c0‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
                have h2 := hnode_c0 k hk
                rw [hwx] at h1; linarith
              have hinner :
                  ∑ k ∈ Finset.Icc 1 n,
                    ((-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ)) *
                      (g w / (w - ((k : ℂ) / n + t))) =
                  -g w * ∑ k ∈ Finset.Icc 1 n,
                    (-1 : ℂ) ^ (k - 1) * ((n - 1).choose (k - 1) : ℂ) / ((k : ℂ) / n + t - w) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                have : w - ((k : ℂ) / n + t) = -(((k : ℂ) / n + t) - w) := by ring
                rw [this, div_neg]; ring
              rw [hinner, altSum_inv_node n hn1 t w hw_ne]
              ring
    -- Divide by c * P n t and bound the integrand on the sphere!
    have hdiv_int : Λg / (c * P n t) =
        ((2 * π * I : ℂ) * c)⁻¹ *
          ∮ w in C(c0, (3 / 2 : ℝ)),
            g w * (-(∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)))) := by
      have hcancel : ∀ w ∈ Metric.sphere c0 (3 / 2),
          (P n t)⁻¹ * (g w * (-(n.factorial : ℂ) /
            ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)))) =
          g w * (-(∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)))) := by
        intro w hw
        have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hpow_ne : (n : ℂ) ^ n ≠ 0 := pow_ne_zero n hn_ne
        have hpw_ne : (∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro k hk heq
          have hwx : w = (k : ℂ) / n + t := (sub_eq_zero.mp heq).symm
          have h1 : ‖w - c0‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
          have h2 := hnode_c0 k hk
          rw [hwx] at h1; linarith
        rw [Finset.prod_div_distrib]
        simp only [P]
        field_simp [hfac_ne, hpow_ne, hpw_ne]
      calc Λg / (c * P n t)
          = ((2 * π * I : ℂ) * c)⁻¹ *
              ((P n t)⁻¹ * ∮ w in C(c0, (3 / 2 : ℝ)),
                g w * (-(n.factorial : ℂ) /
                  ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)))) := by
            rw [hΛg_int, div_eq_mul_inv, mul_inv, mul_inv]
            ring
        _ = ((2 * π * I : ℂ) * c)⁻¹ *
              ∮ w in C(c0, (3 / 2 : ℝ)),
                (P n t)⁻¹ * (g w * (-(n.factorial : ℂ) /
                  ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)))) := by
            rw [circleIntegral.integral_const_mul]
        _ = ((2 * π * I : ℂ) * c)⁻¹ *
              ∮ w in C(c0, (3 / 2 : ℝ)),
                g w * (-(∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)))) := by
            congr 1
            exact circleIntegral.integral_congr (by norm_num) hcancel
    rw [hdiv_int, norm_mul, norm_inv, norm_mul]
    have h2pi_norm : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2pi_norm]
    -- Bound the circle integral using norm_integral_le_of_norm_le_const
    have hint_bound :
        ‖∮ w in C(c0, (3 / 2 : ℝ)),
          g w * (-(∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w))))‖ ≤
        2 * π * (3 / 2) * (M₀ * (19 / 20 : ℝ) ^ n) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun w hw => ?_
      rw [norm_mul, norm_neg, norm_prod]
      have hprod_le :
          ∏ k ∈ Finset.Icc 1 n, ‖((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)‖ ≤
            (19 / 20 : ℝ) ^ n := by
        have hpow19 : (19 / 20 : ℝ) ^ n = ∏ _k ∈ Finset.Icc 1 n, (19 / 20 : ℝ) := by
          rw [Finset.prod_const, Nat.card_Icc]; simp
        rw [hpow19]
        refine Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k hk => ?_
        rw [norm_div]
        have hw_dist : (98 / 100 : ℝ) ≤ ‖(k : ℂ) / n + t - w‖ := by
          have h1 : ‖w - c0‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
          have h2 := hnode_c0 k hk
          have htri : ‖w - c0‖ ≤ ‖w - ((k : ℂ) / n + t)‖ + ‖((k : ℂ) / n + t) - c0‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (w - ((k : ℂ) / n + t)) (((k : ℂ) / n + t) - c0)
          rw [norm_sub_rev w ((k : ℂ) / n + t)] at htri
          linarith
        have hnum : ‖(k : ℂ) / n + t - ρ‖ ≤ 9 / 10 := hnode_ρ k hk
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact mul_le_mul (hM₀_bound w hw) hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM₀_nonneg
    calc (2 * π * ‖c‖)⁻¹ * ‖∮ w in C(c0, (3 / 2 : ℝ)), _‖
        ≤ (2 * π * ‖c‖)⁻¹ * (2 * π * (3 / 2) * (M₀ * (19 / 20 : ℝ) ^ n)) := by
          exact mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (by positivity))
      _ = (3 / 2 * M₀ / ‖c‖) * (19 / 20 : ℝ) ^ n := by
          have hpi : (2 * π : ℝ) ≠ 0 := by positivity
          have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc_ne
          field_simp [hpi, hc']
  -- 4. Deduce convergence of A_n / (c * P_n(s0)) → 1 and B_n / (c * P_n(s0 + 1/n)) → 1
  have hgeom : Filter.Tendsto (fun n : ℕ => (3 / 2 * M₀ / ‖c‖) * (19 / 20 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 19 / 20)
      (by norm_num : (19 / 20 : ℝ) < 1)).const_mul (3 / 2 * M₀ / ‖c‖)
  have hA_ratio : Filter.Tendsto (fun n : ℕ =>
      OMA.S_mo_375886.altSum n OMA.S_mo_375886.s0 / (c * P n OMA.S_mo_375886.s0)) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [Filter.eventually_ge_atTop 50] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hs0_im : OMA.S_mo_375886.s0.im = 14 := by simp [OMA.S_mo_375886.s0]
    have hs0_re : OMA.S_mo_375886.s0.re = 1 / 3 := by simp [OMA.S_mo_375886.s0]
    exact (hrem_bound n hn OMA.S_mo_375886.s0 hs0_im (by linarith) (by linarith)).2
  have hB_ratio : Filter.Tendsto (fun n : ℕ =>
      OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) /
        (c * P n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)))) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [Filter.eventually_ge_atTop 50] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have ht_im : (OMA.S_mo_375886.s0 + 1 / (n : ℂ)).im = 14 := by
      simp [OMA.S_mo_375886.s0]
    have ht_re : (OMA.S_mo_375886.s0 + 1 / (n : ℂ)).re = 1 / 3 + 1 / (n : ℝ) := by
      simp [OMA.S_mo_375886.s0]
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hinv_le : 1 / (n : ℝ) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) hn50
    exact (hrem_bound n hn _ ht_im (by linarith) (by linarith)).2
  -- 5. Exact ratio P n s0 / P n (s0 + 1/n) = (s0 - ρ + 1 + 1/n) / (s0 - ρ + 1/n) → (s0 - ρ + 1)/(s0 - ρ)
  have hs0_ne_ρ : OMA.S_mo_375886.s0 - ρ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, zero_im, OMA.S_mo_375886.s0, add_im, div_ofNat_im, one_im, zero_div,
      mul_im, re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_add] at this
    linarith
  have hP_ratio_eq : ∀ᶠ n : ℕ in atTop,
      P n OMA.S_mo_375886.s0 / P n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) =
        (OMA.S_mo_375886.s0 - ρ + 1 + 1 / (n : ℂ)) / (OMA.S_mo_375886.s0 - ρ + 1 / (n : ℂ)) := by
    filter_upwards [Filter.eventually_ge_atTop 50] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow_ne : (n : ℂ) ^ n ≠ 0 := pow_ne_zero n hn0
    have hne1 : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + OMA.S_mo_375886.s0 - ρ ≠ 0 := by
      intro k _ heq
      have := congrArg Complex.im heq
      simp only [sub_im, add_im, div_natCast_im, natCast_im, zero_div, zero_add,
        OMA.S_mo_375886.s0, div_ofNat_im, one_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
        I_re, mul_zero, add_zero, zero_im] at this
      linarith
    have hprod1_ne : (∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + OMA.S_mo_375886.s0 - ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne1
    have hne2 : ∀ k ∈ Finset.Icc 1 n,
        (k : ℂ) / n + (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) - ρ ≠ 0 := by
      intro k _ heq
      have := congrArg Complex.im heq
      simp only [sub_im, add_im, div_natCast_im, natCast_im, zero_div, zero_add,
        OMA.S_mo_375886.s0, div_ofNat_im, one_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
        I_re, mul_zero, add_zero, zero_im] at this
      linarith
    have hprod2_ne :
        (∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) - ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne2
    -- Telescoping product: ∏_{k=1}^n (a + (k+1)/n) / ∏_{k=1}^n (a + k/n) = (a + (n+1)/n) / (a + 1/n)
    let f : ℕ → ℂ := fun k => (k : ℂ) / n + OMA.S_mo_375886.s0 - ρ
    have hprod_shift :
        (∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) - ρ)) =
          ∏ k ∈ Finset.Icc 1 n, f (k + 1) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [f]; push_cast; ring
    have htele :
        (∏ k ∈ Finset.Icc 1 n, f (k + 1)) * f 1 =
          f (n + 1) * ∏ k ∈ Finset.Icc 1 n, f k := by
      have h1 : ∏ k ∈ Finset.Icc 1 n, f (k + 1) = ∏ j ∈ Finset.Icc 2 (n + 1), f j := by
        refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ heq; dsimp at heq; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
        · intro k _; rfl
      rw [h1]
      have hL : insert 1 (Finset.Icc 2 (n + 1)) = Finset.Icc 1 (n + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hR : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [mul_comm, ← Finset.prod_insert (by simp), hL,
        ← Finset.prod_insert (by simp), hR]
    have hf1 : f 1 = OMA.S_mo_375886.s0 - ρ + 1 / (n : ℂ) := by
      simp only [f]; push_cast; ring
    have hfn1 : f (n + 1) = OMA.S_mo_375886.s0 - ρ + 1 + 1 / (n : ℂ) := by
      simp only [f]; push_cast; field_simp [hn0]; ring
    have hf1_ne : f 1 ≠ 0 := hne1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hprod2_ne' : (∏ k ∈ Finset.Icc 1 n, f (k + 1)) ≠ 0 := by rwa [← hprod_shift]
    have hprod1_ne' : (∏ k ∈ Finset.Icc 1 n, f k) ≠ 0 := hprod1_ne
    simp only [P]
    rw [hprod_shift]
    change ((n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, f k)) /
        ((n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, f (k + 1))) =
      (OMA.S_mo_375886.s0 - ρ + 1 + 1 / (n : ℂ)) / (OMA.S_mo_375886.s0 - ρ + 1 / (n : ℂ))
    rw [← hf1, ← hfn1]
    have h1 : ((n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, f k)) /
        ((n.factorial : ℂ) / ((n : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, f (k + 1))) =
        (∏ k ∈ Finset.Icc 1 n, f (k + 1)) / (∏ k ∈ Finset.Icc 1 n, f k) := by
      field_simp [hfac_ne, hpow_ne, hprod1_ne', hprod2_ne']
    rw [h1, div_eq_div_iff hprod1_ne' hf1_ne]
    exact htele
  have hinv_n : Filter.Tendsto (fun n : ℕ => (1 : ℂ) / (n : ℂ)) atTop (nhds 0) := by
    have h1 : Filter.Tendsto (Complex.ofReal ∘ fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop
        (nhds (Complex.ofReal 0)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h1
  have hP_ratio : Filter.Tendsto (fun n : ℕ =>
      P n OMA.S_mo_375886.s0 / P n (OMA.S_mo_375886.s0 + 1 / (n : ℂ))) atTop
      (nhds ((OMA.S_mo_375886.s0 - ρ + 1) / (OMA.S_mo_375886.s0 - ρ))) := by
    refine Filter.Tendsto.congr' (hP_ratio_eq.mono fun _ h => h.symm) ?_
    have hnum : Filter.Tendsto (fun n : ℕ => OMA.S_mo_375886.s0 - ρ + 1 + 1 / (n : ℂ))
        atTop (nhds (OMA.S_mo_375886.s0 - ρ + 1)) := by
      simpa using (tendsto_const_nhds (x := OMA.S_mo_375886.s0 - ρ + 1)).add hinv_n
    have hden : Filter.Tendsto (fun n : ℕ => OMA.S_mo_375886.s0 - ρ + 1 / (n : ℂ))
        atTop (nhds (OMA.S_mo_375886.s0 - ρ)) := by
      simpa using (tendsto_const_nhds (x := OMA.S_mo_375886.s0 - ρ)).add hinv_n
    exact hnum.div hden hs0_ne_ρ
  -- 6. Combine A_n / B_n = (P_A / P_B) * (A_n / (c*P_A)) / (B_n / (c*P_B))
  have hAB_eq : ∀ᶠ n : ℕ in atTop,
      OMA.S_mo_375886.altSum n OMA.S_mo_375886.s0 /
        OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) =
      (P n OMA.S_mo_375886.s0 / P n (OMA.S_mo_375886.s0 + 1 / (n : ℂ))) *
        ((OMA.S_mo_375886.altSum n OMA.S_mo_375886.s0 / (c * P n OMA.S_mo_375886.s0)) /
          (OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) /
            (c * P n (OMA.S_mo_375886.s0 + 1 / (n : ℂ))))) := by
    filter_upwards [Filter.eventually_ge_atTop 50,
      hB_ratio.eventually_ne one_ne_zero] with n hn hBne
    have hs0_im : OMA.S_mo_375886.s0.im = 14 := by simp [OMA.S_mo_375886.s0]
    have hs0_re : OMA.S_mo_375886.s0.re = 1 / 3 := by simp [OMA.S_mo_375886.s0]
    have hPA_ne := (hrem_bound n hn OMA.S_mo_375886.s0 hs0_im (by linarith) (by linarith)).1
    have ht_im : (OMA.S_mo_375886.s0 + 1 / (n : ℂ)).im = 14 := by simp [OMA.S_mo_375886.s0]
    have ht_re : (OMA.S_mo_375886.s0 + 1 / (n : ℂ)).re = 1 / 3 + 1 / (n : ℝ) := by
      simp [OMA.S_mo_375886.s0]
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hinv_le : 1 / (n : ℝ) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) hn50
    have hPB_ne := (hrem_bound n hn _ ht_im (by linarith) (by linarith)).1
    have hB_ne : OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ)) ≠ 0 := by
      intro h0; apply hBne; rw [h0, zero_div]
    field_simp [hc_ne, hPA_ne, hPB_ne, hB_ne]
  have hAB : Filter.Tendsto (fun n : ℕ =>
      OMA.S_mo_375886.altSum n OMA.S_mo_375886.s0 /
        OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ))) atTop
      (nhds ((OMA.S_mo_375886.s0 - ρ + 1) / (OMA.S_mo_375886.s0 - ρ))) := by
    refine Filter.Tendsto.congr' (hAB_eq.mono fun _ h => h.symm) ?_
    simpa using hP_ratio.mul (hA_ratio.div hB_ratio one_ne_zero)
  -- 7. Conclude z n → ρ
  have h1sub : Filter.Tendsto (fun n : ℕ =>
      1 - OMA.S_mo_375886.altSum n OMA.S_mo_375886.s0 /
        OMA.S_mo_375886.altSum n (OMA.S_mo_375886.s0 + 1 / (n : ℂ))) atTop
      (nhds ((ρ - OMA.S_mo_375886.s0)⁻¹)) := by
    have hlim : 1 - (OMA.S_mo_375886.s0 - ρ + 1) / (OMA.S_mo_375886.s0 - ρ) =
        (ρ - OMA.S_mo_375886.s0)⁻¹ := by
      have hρs : ρ - OMA.S_mo_375886.s0 ≠ 0 := by
        intro h; exact hs0_ne_ρ (by linear_combination -h)
      field_simp [hs0_ne_ρ, hρs]
      ring
    rw [← hlim]
    exact tendsto_const_nhds.sub hAB
  have hinv_ne : (ρ - OMA.S_mo_375886.s0)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    intro h; exact hs0_ne_ρ (by linear_combination -h)
  have hz_lim : Filter.Tendsto OMA.S_mo_375886.z atTop
      (nhds (((ρ - OMA.S_mo_375886.s0)⁻¹)⁻¹ + 0 + OMA.S_mo_375886.s0)) := by
    unfold OMA.S_mo_375886.z
    exact ((h1sub.inv₀ hinv_ne).add hinv_n).add tendsto_const_nhds
  simpa [inv_inv, sub_add_cancel] using hz_lim

end MO375886

theorem OMA.solution : OMA.R_mo_375886_R1.H2 := by
  intro L hL
  obtain ⟨ρ, hζ0, hsimple, hclose, hre, huniq⟩ := MO375886.zeta_unique_simple_zero_on_disk
  have hρ : Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds ρ) :=
    MO375886.tendsto_z_of_unique_simple_zero ρ hζ0 hsimple hclose hre huniq
  rw [tendsto_nhds_unique hL hρ]
  exact hre
