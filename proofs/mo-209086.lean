import OMAStatements.S_mo_209086
import Mathlib

/-!
# Analyticity and Fourier decay of the symbol for mo-209086

Establishes the entire extension `gEntire` of `OMA.S_mo_209086.symbol`, its exact Fourier cosine
coefficients `ghat`, positivity on `[0, π]`, holomorphic logarithm on a horizontal strip,
exponential decay of `OMA.S_mo_209086.ell`, and the zero-point sum identity
`ell 0 + 2 * ∑' k, ell (k + 1) = 0`.
-/

namespace MO209086

open MeasureTheory Real Complex Filter Topology
open scoped BigOperators Real FourierTransform

/-! ### Elementary `tsum` splitting helpers -/

lemma tsum_nat_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun x => by cases x with
        | inl m => simp
        | inr m => simp [Nat.add_mod]; omega
      right_inv := fun n => by dsimp; split_ifs with h <;> simp <;> omega }
  have h1 : ∑' n : ℕ, f n = ∑' x : ℕ ⊕ ℕ, f (e x) := (Equiv.tsum_eq e f).symm
  have hs : Summable (fun x : ℕ ⊕ ℕ => f (e x)) := (Equiv.summable_iff e).mpr hf
  rw [h1, Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => f (e x))
    (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)]
  rfl

lemma tsum_int_eq_nat_add_negSucc {f : ℤ → ℝ} (hpos : Summable fun k : ℕ => f k)
    (hneg : Summable fun k : ℕ => f (-(k + 1 : ℕ))) :
    ∑' k : ℤ, f k = (∑' k : ℕ, f k) + ∑' k : ℕ, f (-(k + 1 : ℕ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k => (k : ℤ)) (fun k => -((k + 1 : ℕ) : ℤ))
      invFun := fun z => match z with
        | Int.ofNat k => Sum.inl k
        | Int.negSucc k => Sum.inr k
      left_inv := fun x => by cases x with
        | inl k => rfl
        | inr k => rfl
      right_inv := fun z => by cases z with
        | ofNat k => rfl
        | negSucc k => rfl }
  have h1 : ∑' k : ℤ, f k = ∑' x : ℕ ⊕ ℕ, f (e x) := (Equiv.tsum_eq e f).symm
  rw [h1, Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => f (e x)) hpos hneg]
  rfl

lemma tsum_int_eq_zero_add_pos_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
  have hpos : Summable fun k : ℕ => f (k : ℤ) := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun k : ℕ => f (-((k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  rw [tsum_int_eq_nat_add_negSucc hpos hneg, hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_assoc]

/-! ### Error function increments `dCoeff` and Fourier coefficients `ghat` -/

/-- Scaled error function `erf(α / √2) = √(2/π) ∫_0^α e^{-x^2/2} dx`. -/
noncomputable def erfS (α : ℝ) : ℝ :=
  √(2 / π) * ∫ x in (0 : ℝ)..α, Real.exp (-x ^ 2 / 2)

/-- Increments `d_k = erf((k+1)/√2) - erf(k/√2)`. -/
noncomputable def dCoeff (k : ℕ) : ℝ :=
  √(2 / π) * ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-x ^ 2 / 2)

/-- Alternating series defining the Fourier cosine coefficients `ĝ_k`. -/
noncomputable def ghat (k : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * dCoeff (k + j)

/-- Even extension of `ghat` to `ℤ`. -/
noncomputable def ghatZ (k : ℤ) : ℝ :=
  ghat k.natAbs

/-- Entire complex extension of `OMA.S_mo_209086.symbol`. -/
noncomputable def gEntire (z : ℂ) : ℂ :=
  (ghat 0 : ℂ) + 2 * ∑' k : ℕ, (ghat (k + 1) : ℂ) * Complex.cos ((k + 1 : ℂ) * z)

/-- Real restriction of `gEntire`. -/
noncomputable def gReal (t : ℝ) : ℝ :=
  ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) * Real.cos ((k + 1 : ℝ) * t)

lemma sqrt_two_div_pi_pos : 0 < √(2 / π) :=
  Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)

lemma continuous_exp_neg_half_sq : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2) := by
  fun_prop

lemma dCoeff_eq_erfS_sub (k : ℕ) : dCoeff k = erfS (k + 1) - erfS k := by
  unfold dCoeff erfS
  rw [← mul_sub]
  congr 1
  have h := intervalIntegral.integral_add_adjacent_intervals
    (continuous_exp_neg_half_sq.intervalIntegrable (μ := volume) (0 : ℝ) (k : ℝ))
    (continuous_exp_neg_half_sq.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1))
  linarith

lemma erfS_neg (α : ℝ) : erfS (-α) = -erfS α := by
  unfold erfS
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := α)
    (fun x : ℝ => Real.exp (-x ^ 2 / 2))
  simp only [neg_zero, neg_sq] at h
  rw [intervalIntegral.integral_symm (a := -α) (b := 0), ← h]; ring

lemma erfS_zero : erfS 0 = 0 := by
  simp [erfS]

lemma dCoeff_pos (k : ℕ) : 0 < dCoeff k := by
  unfold dCoeff
  apply mul_pos sqrt_two_div_pi_pos
  apply intervalIntegral.integral_pos (by linarith : (k : ℝ) < (k : ℝ) + 1)
    continuous_exp_neg_half_sq.continuousOn
  · intro x _; exact (Real.exp_pos _).le
  · exact ⟨k, Set.left_mem_Icc.mpr (by linarith), Real.exp_pos _⟩

lemma dCoeff_le_exp (k : ℕ) : dCoeff k ≤ √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2) := by
  unfold dCoeff
  apply mul_le_mul_of_nonneg_left _ sqrt_two_div_pi_pos.le
  have hle : ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-x ^ 2 / 2) ≤
      ∫ _x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-(k : ℝ) ^ 2 / 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_exp_neg_half_sq.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
    intro x hx
    apply Real.exp_le_exp.mpr
    have hx0 : (k : ℝ) ≤ x := hx.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  simpa using hle

lemma dCoeff_strictAnti : StrictAnti dCoeff := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  unfold dCoeff
  apply mul_lt_mul_of_pos_left _ sqrt_two_div_pi_pos
  have hshift : ∫ x in ((k + 1 : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ) + 1), Real.exp (-x ^ 2 / 2) =
      ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-(x + 1) ^ 2 / 2) := by
    have h := intervalIntegral.integral_comp_add_right (a := (k : ℝ)) (b := (k : ℝ) + 1)
      (fun x : ℝ => Real.exp (-x ^ 2 / 2)) 1
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h.symm
  rw [hshift]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (by fun_prop) continuous_exp_neg_half_sq.continuousOn
  · intro x hx
    apply Real.exp_le_exp.mpr
    have hk0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx.1.le
    nlinarith
  · refine ⟨k, Set.left_mem_Icc.mpr (by linarith), ?_⟩
    apply Real.exp_lt_exp.mpr
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

lemma summable_exp_neg_half_sq_mul (R : ℝ) :
    Summable fun k : ℕ => Real.exp (-(k : ℝ) ^ 2 / 2 + R * (k : ℝ)) := by
  have hgeom : Summable fun k : ℕ => (Real.exp (-1)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (hgeom.mul_left (Real.exp ((R + 1) ^ 2 / 2)))
  intro k
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ((k : ℝ) - (R + 1))]

lemma summable_dCoeff : Summable dCoeff := by
  refine Summable.of_nonneg_of_le (fun k => (dCoeff_pos k).le) dCoeff_le_exp ?_
  simpa using (summable_exp_neg_half_sq_mul 0).mul_left √(2 / π)

lemma summable_ghat_term (k : ℕ) : Summable fun j : ℕ => (-1 : ℝ) ^ j * dCoeff (k + j) := by
  refine Summable.of_norm ?_
  have h : (fun j : ℕ => ‖(-1 : ℝ) ^ j * dCoeff (k + j)‖) = fun j => dCoeff (j + k) := by
    ext j
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (dCoeff_pos _).le, add_comm]
  rw [h]
  exact (summable_nat_add_iff k).mpr summable_dCoeff

lemma ghat_add_succ (k : ℕ) : ghat k + ghat (k + 1) = dCoeff k := by
  unfold ghat
  rw [(summable_ghat_term k).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, add_zero]
  have hneg : (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) * dCoeff (k + (j + 1))) =
      -(∑' j : ℕ, (-1 : ℝ) ^ j * dCoeff (k + 1 + j)) := by
    rw [← tsum_neg]
    exact tsum_congr fun j => by
      rw [pow_succ, show k + (j + 1) = k + 1 + j by omega]; ring
  rw [hneg]; ring

lemma ghat_pos (k : ℕ) : 0 < ghat k := by
  unfold ghat
  have hs := summable_ghat_term k
  have hev : Summable fun m : ℕ => (-1 : ℝ) ^ (2 * m) * dCoeff (k + 2 * m) :=
    hs.comp_injective (fun a b h => by omega)
  have hod : Summable fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) * dCoeff (k + (2 * m + 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hpair : ∑' j : ℕ, (-1 : ℝ) ^ j * dCoeff (k + j) =
      ∑' m : ℕ, (dCoeff (k + 2 * m) - dCoeff (k + (2 * m + 1))) := by
    rw [tsum_nat_even_add_odd hs, ← hev.tsum_add hod]
    exact tsum_congr fun m => by simp [pow_mul, pow_succ]; ring
  rw [hpair]
  have hterm_pos : ∀ m : ℕ, 0 < dCoeff (k + 2 * m) - dCoeff (k + (2 * m + 1)) := fun m =>
    sub_pos.mpr (dCoeff_strictAnti (by omega))
  have hinj : Function.Injective (fun m : ℕ => k + 2 * m) := fun a b h => by dsimp at h; omega
  have hdom : Summable fun m : ℕ => dCoeff (k + 2 * m) := summable_dCoeff.comp_injective hinj
  have hs_pair : Summable fun m : ℕ => dCoeff (k + 2 * m) - dCoeff (k + (2 * m + 1)) :=
    Summable.of_nonneg_of_le (fun m => (hterm_pos m).le)
      (fun m => by linarith [dCoeff_pos (k + (2 * m + 1))]) hdom
  exact lt_of_lt_of_le (hterm_pos 0) (hs_pair.le_tsum 0 fun m _ => (hterm_pos m).le)

lemma ghat_le_dCoeff (k : ℕ) : ghat k ≤ dCoeff k := by
  linarith [ghat_add_succ k, ghat_pos (k + 1)]

lemma ghat_le_exp (k : ℕ) : ghat k ≤ √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2) :=
  (ghat_le_dCoeff k).trans (dCoeff_le_exp k)

lemma summable_ghat : Summable ghat :=
  Summable.of_nonneg_of_le (fun k => (ghat_pos k).le) ghat_le_dCoeff summable_dCoeff

lemma sum_dCoeff_eq_one : ∑' k : ℕ, dCoeff k = 1 := by
  have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) = √(π / (1 / 2)) / 2 :=
    integral_gaussian_Ioi (1 / 2)
  have hval : √(2 / π) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = 1 := by
    have heq : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; ring_nf
    rw [heq, hgauss]
    have hpi : 0 < π := Real.pi_pos
    rw [show π / (1 / 2 : ℝ) = 2 * π by ring]
    rw [show √(2 / π) * (√(2 * π) / 2) = √((2 / π) * (2 * π)) / 2 by
      rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]]
    rw [show (2 / π) * (2 * π) = (2 : ℝ) ^ 2 by field_simp]
    rw [Real.sqrt_sq (by norm_num)]; norm_num
  have htel : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, dCoeff k) atTop (𝓝 1) := by
    have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, dCoeff k = erfS N := by
      intro N; induction N with
      | zero => simp [erfS_zero]
      | succ N ih => rw [Finset.sum_range_succ, ih, dCoeff_eq_erfS_sub]; push_cast; ring
    simp_rw [hsum]
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) volume := by
      have h : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi 0) volume :=
        (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
    have htend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_natCast_atTop_atTop
    have hmul := htend.const_mul √(2 / π)
    simpa only [erfS, hval] using hmul
  exact tendsto_nhds_unique summable_dCoeff.hasSum.tendsto_sum_nat htel

lemma gReal_zero : gReal 0 = 1 := by
  unfold gReal
  simp only [mul_zero, Real.cos_zero, mul_one]
  have h1 : ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) = ∑' k : ℕ, (ghat k + ghat (k + 1)) := by
    have hs1 : Summable fun k : ℕ => ghat (k + 1) := (summable_nat_add_iff 1).mpr summable_ghat
    rw [summable_ghat.tsum_add hs1, summable_ghat.tsum_eq_zero_add]; ring
  rw [h1]
  simp_rw [ghat_add_succ]
  exact sum_dCoeff_eq_one

lemma norm_complex_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have hneg : -z * Complex.I = -(z * Complex.I) := by ring
  rw [hneg]
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-(z * Complex.I))‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by
        simp [Complex.norm_exp]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact neg_le_abs z.im
        · exact le_abs_self z.im
    _ = Real.exp |z.im| := by ring

lemma norm_complex_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have hneg : -z * Complex.I = -(z * Complex.I) := by ring
  rw [hneg]
  calc ‖(Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-(z * Complex.I))‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        simp [Complex.norm_exp]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact le_abs_self z.im
        · exact neg_le_abs z.im
    _ = Real.exp |z.im| := by ring

lemma summable_gEntire_term (z : ℂ) :
    Summable fun k : ℕ => (ghat (k + 1) : ℂ) * Complex.cos ((k + 1 : ℂ) * z) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ =>
      √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + |z.im| * (k : ℝ)) * Real.exp |z.im|) ?_ ?_
  · exact ((summable_exp_neg_half_sq_mul |z.im|).mul_left √(2 / π)).mul_right (Real.exp |z.im|)
  · intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ghat_pos _).le]
    have hcos : ‖Complex.cos ((k + 1 : ℂ) * z)‖ ≤ Real.exp ((k + 1 : ℝ) * |z.im|) := by
      have him : (((k + 1 : ℂ) * z).im) = (k + 1 : ℝ) * z.im := by
        have h : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc ‖Complex.cos ((k + 1 : ℂ) * z)‖
          ≤ Real.exp |((k + 1 : ℂ) * z).im| := norm_complex_cos_le _
        _ = Real.exp ((k + 1 : ℝ) * |z.im|) := by
            rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    calc ghat (k + 1) * ‖Complex.cos ((k + 1 : ℂ) * z)‖
        ≤ (√(2 / π) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 2)) * Real.exp ((k + 1 : ℝ) * |z.im|) := by
          gcongr; exact ghat_le_exp (k + 1)
      _ ≤ √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + |z.im| * (k : ℝ)) * Real.exp |z.im| := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ sqrt_two_div_pi_pos.le
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith

lemma gEntire_ofReal (t : ℝ) : gEntire (t : ℂ) = (gReal t : ℂ) := by
  unfold gEntire gReal
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
  congr 2
  exact tsum_congr fun k => by push_cast; rfl

lemma differentiable_gEntire : Differentiable ℂ gEntire := by
  intro z₀
  let R : ℝ := |z₀.im| + 1
  let s : Set ℂ := {z : ℂ | |z.im| < R}
  have hs_open : IsOpen s :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hs_conv : Convex ℝ s := by
    intro a ha b hb u v hu hv huv
    have ha' : |a.im| < R := ha
    have hb' : |b.im| < R := hb
    change |((u : ℂ) * a + (v : ℂ) * b).im| < R
    have him : ((u : ℂ) * a + (v : ℂ) * b).im = u * a.im + v * b.im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    calc |u * a.im + v * b.im|
        ≤ |u * a.im| + |v * b.im| := abs_add_le _ _
      _ = u * |a.im| + v * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * R + v * R := by
          rcases hu.eq_or_lt with rfl | hu'
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · have h1 : u * |a.im| < u * R := mul_lt_mul_of_pos_left ha' hu'
            have h2 : v * |b.im| ≤ v * R := mul_le_mul_of_nonneg_left hb'.le hv
            linarith
      _ = R := by linear_combination R * huv
  have hz₀s : z₀ ∈ s := show |z₀.im| < |z₀.im| + 1 by linarith
  let u : ℕ → ℝ := fun k =>
    √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + (R + 1) * (k : ℝ)) * Real.exp (R + 1)
  have hu : Summable u :=
    ((summable_exp_neg_half_sq_mul (R + 1)).mul_left √(2 / π)).mul_right (Real.exp (R + 1))
  have hderiv : HasDerivAt
      (fun z : ℂ => ∑' k : ℕ, (ghat (k + 1) : ℂ) * Complex.cos ((k + 1 : ℂ) * z))
      (∑' k : ℕ, (ghat (k + 1) : ℂ) * (-Complex.sin ((k + 1 : ℂ) * z₀) * (k + 1 : ℂ))) z₀ := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k z => (ghat (k + 1) : ℂ) * Complex.cos ((k + 1 : ℂ) * z))
      (g' := fun k z => (ghat (k + 1) : ℂ) * (-Complex.sin ((k + 1 : ℂ) * z) * (k + 1 : ℂ)))
      hu hs_open hs_conv.isPreconnected ?_ ?_ hz₀s (summable_gEntire_term z₀) hz₀s
    · intro k z _
      have h1 : HasDerivAt (fun w : ℂ => (k + 1 : ℂ) * w) (k + 1 : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (k + 1 : ℂ)
      exact ((Complex.hasDerivAt_cos ((k + 1 : ℂ) * z)).comp z h1).const_mul (ghat (k + 1) : ℂ)
    · intro k z hz
      have hz' : |z.im| < R := hz
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ghat_pos _).le]
      have hk_norm : ‖(k + 1 : ℂ)‖ = (k : ℝ) + 1 := by
        have h : (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hk_norm]
      have hsin : ‖Complex.sin ((k + 1 : ℂ) * z)‖ ≤ Real.exp ((k + 1 : ℝ) * R) := by
        have him : (((k + 1 : ℂ) * z).im) = (k + 1 : ℝ) * z.im := by
          have h : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        calc ‖Complex.sin ((k + 1 : ℂ) * z)‖
            ≤ Real.exp |((k + 1 : ℂ) * z).im| := norm_complex_sin_le _
          _ = Real.exp ((k + 1 : ℝ) * |z.im|) := by
              rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          _ ≤ Real.exp ((k + 1 : ℝ) * R) := Real.exp_le_exp.mpr (by nlinarith)
      have hkp1_le : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) + 1) := by
        linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
      have h1 : ghat (k + 1) * (‖Complex.sin ((k + 1 : ℂ) * z)‖ * ((k : ℝ) + 1)) ≤
          (√(2 / π) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 2)) *
            (Real.exp ((k + 1 : ℝ) * R) * Real.exp ((k : ℝ) + 1)) := by
        exact mul_le_mul (ghat_le_exp (k + 1))
          (mul_le_mul hsin hkp1_le (by positivity) (Real.exp_pos _).le)
          (by positivity) (by positivity)
      refine h1.trans ?_
      dsimp only [u]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ sqrt_two_div_pi_pos.le
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith
  exact ((hderiv.const_mul 2).const_add (ghat 0 : ℂ)).differentiableAt

lemma gEntire_periodic (z : ℂ) : gEntire (z + 2 * π) = gEntire z := by
  unfold gEntire
  congr 2
  exact tsum_congr fun k => by
    congr 1
    have h : (k + 1 : ℂ) * (z + 2 * π) = (k + 1 : ℂ) * z + ((k + 1 : ℕ) : ℂ) * (2 * π) := by
      push_cast; ring
    rw [h, Complex.cos_add_nat_mul_two_pi]

lemma gEntire_even (z : ℂ) : gEntire (-z) = gEntire z := by
  unfold gEntire
  congr 2
  exact tsum_congr fun k => by rw [mul_neg, Complex.cos_neg]

lemma gReal_periodic (t : ℝ) : gReal (t + 2 * π) = gReal t := by
  have h := congrArg Complex.re (gEntire_periodic (t : ℂ))
  have h1 : (t : ℂ) + 2 * (π : ℂ) = ((t + 2 * π : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, gEntire_ofReal, gEntire_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

lemma gReal_even (t : ℝ) : gReal (-t) = gReal t := by
  have h := congrArg Complex.re (gEntire_even (t : ℂ))
  have h1 : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, gEntire_ofReal, gEntire_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

lemma continuous_gReal : Continuous gReal := by
  have h : gReal = fun t : ℝ => (gEntire (t : ℂ)).re := by
    ext t; rw [gEntire_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (differentiable_gEntire.continuous.comp Complex.continuous_ofReal)

/-! ### Gaussian Fourier transform and sinc integral -/

lemma integral_exp_neg_half_sq_mul_cos (α : ℝ) :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * Real.cos (α * u) = √(2 * π) * Real.exp (-α ^ 2 / 2) := by
  have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-α)
  have hpi : ((π : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * π) : ℝ) : ℂ) := by
    have h1 : (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [h1, h2, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * π), ← Real.sqrt_eq_rpow]
  rw [hpi] at h
  have hfact : (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * ((x : ℂ) + (-α : ℝ) * Complex.I) ^ 2)) =
      fun x : ℝ => ((Real.exp (α ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (-(x ^ 2 / 2 : ℝ) + ((α * x : ℝ) : ℂ) * Complex.I) := by
    ext x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hfact, integral_const_mul] at h
  have hmul : ∫ x : ℝ, Complex.exp (-(x ^ 2 / 2 : ℝ) + ((α * x : ℝ) : ℂ) * Complex.I) =
      ((√(2 * π) * Real.exp (-α ^ 2 / 2) : ℝ) : ℂ) := by
    have hne : ((Real.exp (α ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    apply mul_left_cancel₀ hne
    rw [h, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_assoc, mul_comm (Real.exp (α ^ 2 / 2)) (√(2 * π)), mul_assoc,
      ← Real.exp_add, show α ^ 2 / 2 + -α ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  have hint : Integrable (fun x : ℝ => Complex.exp (-(x ^ 2 / 2 : ℝ) + ((α * x : ℝ) : ℂ) * Complex.I)) := by
    have h0 : Integrable fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine h0.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp]
    have hre_arg : (-(x ^ 2 / 2 : ℂ) + ((α * x : ℝ) : ℂ) * Complex.I).re = -(1 / 2 : ℝ) * x ^ 2 := by
      simp [sq]; ring
    have hcast : (-(x ^ 2 / 2 : ℝ) : ℂ) = -(x ^ 2 / 2 : ℂ) := by push_cast; rfl
    rw [hcast, hre_arg]
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  congr 1; ext x
  rw [Complex.exp_add, Complex.mul_re]
  have h1 : (Complex.exp (-(x ^ 2 / 2 : ℝ) : ℂ)).re = Real.exp (-x ^ 2 / 2) := by
    have : (-(x ^ 2 / 2 : ℝ) : ℂ) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
  have h2 : (Complex.exp (-(x ^ 2 / 2 : ℝ) : ℂ)).im = 0 := by
    have : (-(x ^ 2 / 2 : ℝ) : ℂ) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, Complex.ofReal_im]
  rw [h1, h2, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

lemma hasDerivAt_mul_sinc (u α : ℝ) :
    HasDerivAt (fun a : ℝ => a * Real.sinc (a * u)) (Real.cos (α * u)) α := by
  by_cases hu : u = 0
  · subst hu
    have heq : (fun a : ℝ => a * Real.sinc (a * 0)) = id := by ext a; simp [Real.sinc]
    rw [heq, mul_zero, Real.cos_zero]
    exact hasDerivAt_id α
  · have heq : (fun a : ℝ => a * Real.sinc (a * u)) = fun a : ℝ => Real.sin (a * u) / u := by
      ext a
      by_cases ha : a = 0
      · subst ha; simp [Real.sinc]
      · simp [Real.sinc, mul_ne_zero ha hu]; field_simp
    rw [heq]
    have h1 : HasDerivAt (fun a : ℝ => a * u) u α := by
      simpa using (hasDerivAt_id α).mul_const u
    have h2 := (Real.hasDerivAt_sin (α * u)).comp α h1
    simpa [mul_div_cancel_right₀ _ hu] using h2.div_const u

lemma integral_exp_neg_half_sq_mul_sinc (α : ℝ) :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * (α * Real.sinc (α * u)) = π * erfS α := by
  let F : ℝ → ℝ := fun a => ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * (a * Real.sinc (a * u))
  have hbound_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    exact h.congr (Filter.Eventually.of_forall fun x => by ring_nf)
  have hF_deriv : ∀ a : ℝ, HasDerivAt F (√(2 * π) * Real.exp (-a ^ 2 / 2)) a := by
    intro a
    rw [← integral_exp_neg_half_sq_mul_cos a]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun a u => Real.exp (-u ^ 2 / 2) * (a * Real.sinc (a * u)))
      (F' := fun a u => Real.exp (-u ^ 2 / 2) * Real.cos (a * u))
      (bound := fun u => Real.exp (-u ^ 2 / 2))
      (s := Set.univ) (x₀ := a) Filter.univ_mem
      (Filter.Eventually.of_forall fun b =>
        (continuous_exp_neg_half_sq.mul (continuous_const.mul
          (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (by
        refine (hbound_int.const_mul |a|).mono'
          (continuous_exp_neg_half_sq.mul (continuous_const.mul
            (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |a| * |Real.sinc (a * u)| ≤ |a| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg a)
        nlinarith [Real.exp_pos (-u ^ 2 / 2)])
      (continuous_exp_neg_half_sq.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u b _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _))
      hbound_int
      (Filter.Eventually.of_forall fun u b _ => (hasDerivAt_mul_sinc u b).const_mul _)
    exact h.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hF_deriv a)
    ((continuous_const.mul continuous_exp_neg_half_sq).intervalIntegrable (μ := volume) 0 α)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  change F α = π * erfS α
  rw [← hftc]
  unfold erfS
  rw [← mul_assoc]
  congr 1
  have hpi : 0 < π := Real.pi_pos
  rw [show π * √(2 / π) = √(π ^ 2 * (2 / π)) by
    rw [Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq hpi.le]]
  congr 1
  field_simp

/-! ### Identification `gReal t = symbol t` on `(0, π)` via Poisson summation -/

/-- Regularized `2π`-periodic function `2 ∑'_{k : ℤ} e^{-(t + 2π k)^2 / 2} sinc(t + 2π k)`. -/
noncomputable def symReg (t : ℝ) : ℝ :=
  2 * ∑' k : ℤ, Real.exp (-(t + 2 * π * k) ^ 2 / 2) * Real.sinc (t + 2 * π * k)

lemma symReg_eq_mul_symbol {t : ℝ} (ht0 : 0 < t) (htpi : t < π) :
    symReg t = (1 + Real.cos t) * OMA.S_mo_209086.symbol t := by
  unfold symReg OMA.S_mo_209086.symbol
  have htrig : (1 + Real.cos t) * (2 * Real.tan (t / 2)) = 2 * Real.sin t := by
    have hcos_ne : Real.cos (t / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have h1 : 1 + Real.cos t = 2 * (Real.cos (t / 2)) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      exact this
    rw [h1, h2, Real.tan_eq_sin_div_cos]
    field_simp
  rw [← mul_assoc, htrig, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hne : t + 2 * π * k ≠ 0 := by
    intro h
    have h1 : (k : ℝ) = -(t / (2 * π)) := by
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp at h ⊢; linarith
    have hlt0 : (k : ℝ) < 0 := by rw [h1]; linarith [div_pos ht0 (by positivity : (0 : ℝ) < 2 * π)]
    have hgt : (-1 : ℝ) < (k : ℝ) := by
      rw [h1]
      have : t / (2 * π) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hk1 : k < 0 := by exact_mod_cast hlt0
    have hk2 : -1 < k := by exact_mod_cast hgt
    omega
  rw [Real.sinc, if_neg hne]
  have hsin : Real.sin (t + 2 * π * k) = Real.sin t := by
    rw [show t + 2 * π * k = t + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  rw [hsin]; ring

private noncomputable def sincGaussMap : C(ℝ, ℂ) :=
  ⟨fun x => ((Real.exp (-(2 * π * x) ^ 2 / 2) * Real.sinc (2 * π * x) : ℝ) : ℂ), by fun_prop⟩

private lemma sincGaussMap_norm_summable (K : TopologicalSpace.Compacts ℝ) :
    Summable fun n : ℤ => ‖(sincGaussMap.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := by
  obtain ⟨B, hB⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max B 0
  have hK_le : ∀ x ∈ (K : Set ℝ), |x| ≤ M := fun x hx => by
    have h1 : ‖x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hx
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B 0)
  have hterm : ∀ n : ℤ,
      ‖(sincGaussMap.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ ≤
        Real.exp (-(2 * π * (n.natAbs : ℝ)) ^ 2 / 2 + (4 * π ^ 2 * M) * (n.natAbs : ℝ)) := by
    intro n
    rw [ContinuousMap.norm_le _ (Real.exp_pos _).le]
    intro x
    change ‖((Real.exp (-(2 * π * ((x : ℝ) + n)) ^ 2 / 2) * Real.sinc (2 * π * ((x : ℝ) + n)) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(2 * π * ((x : ℝ) + n)) ^ 2 / 2) * |Real.sinc (2 * π * ((x : ℝ) + n))| ≤
        Real.exp (-(2 * π * ((x : ℝ) + n)) ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hxm : |(x : ℝ)| ≤ M := hK_le x.1 x.2
    have hxn : -((x : ℝ) * (n : ℝ)) ≤ M * (n.natAbs : ℝ) := by
      calc -((x : ℝ) * (n : ℝ)) ≤ |((x : ℝ) * (n : ℝ))| := neg_le_abs _
        _ = |(x : ℝ)| * |(n : ℝ)| := abs_mul _ _
        _ = |(x : ℝ)| * (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        _ ≤ M * (n.natAbs : ℝ) := mul_le_mul_of_nonneg_right hxm (Nat.cast_nonneg _)
    have hn2 : ((n : ℝ)) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
    nlinarith [sq_nonneg (x : ℝ)]
  have hsum_nat : Summable fun k : ℕ =>
      Real.exp (-(2 * π * (k : ℝ)) ^ 2 / 2 + (4 * π ^ 2 * M) * (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      (summable_exp_neg_half_sq_mul (4 * π ^ 2 * M))
    apply Real.exp_le_exp.mpr
    have h1 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg (k : ℝ)]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ?_
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hsum_nat, by simpa using hsum_nat⟩

private lemma fourier_sincGaussMap (m : ℤ) :
    𝓕 (sincGaussMap : ℝ → ℂ) m =
      (((1 / 4 : ℝ) * (erfS ((m : ℝ) + 1) - erfS ((m : ℝ) - 1)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hexp : (fun x : ℝ => Complex.exp (↑(-2 * π * x * (m : ℝ)) * Complex.I) • sincGaussMap x) =
      fun x : ℝ => Complex.exp (-((m : ℂ) * ((2 * π * x : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(2 * π * x) ^ 2 / 2) * Real.sinc (2 * π * x) : ℝ) : ℂ) := by
    ext x
    rw [smul_eq_mul]
    change Complex.exp _ * ((Real.exp _ * Real.sinc _ : ℝ) : ℂ) = _
    congr 2; push_cast; ring
  rw [hexp]
  have hsub := Measure.integral_comp_mul_left (g := fun u : ℝ =>
    Complex.exp (-((m : ℂ) * (u : ℂ) * Complex.I)) *
      ((Real.exp (-u ^ 2 / 2) * Real.sinc u : ℝ) : ℂ)) (2 * π)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π))] at hsub
  rw [hsub]
  -- Evaluate the `u`-integral
  have hint_base : Integrable fun u : ℝ => Real.exp (-u ^ 2 / 2) :=
    (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).congr
      (Filter.Eventually.of_forall fun x => by ring_nf)
  have hint_re : Integrable fun u : ℝ =>
      Real.cos ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) := by
    refine hint_base.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.cos ((m : ℝ) * u)| * (Real.exp (-u ^ 2 / 2) * |Real.sinc u|) ≤
        1 * (Real.exp (-u ^ 2 / 2) * 1) :=
      mul_le_mul (Real.abs_cos_le_one _)
        (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (Real.exp_pos _).le)
        (by positivity) zero_le_one
    linarith
  have hint_im : Integrable fun u : ℝ =>
      -Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) := by
    refine hint_base.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.sin ((m : ℝ) * u)| * (Real.exp (-u ^ 2 / 2) * |Real.sinc u|) ≤
        1 * (Real.exp (-u ^ 2 / 2) * 1) :=
      mul_le_mul (Real.abs_sin_le_one _)
        (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (Real.exp_pos _).le)
        (by positivity) zero_le_one
    linarith
  have hodd : ∫ u : ℝ, -Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) = 0 := by
    have hcomp := Measure.integral_comp_mul_left (g := fun u : ℝ =>
      -Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u)) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    have hneg_fn : (fun u : ℝ => -Real.sin ((m : ℝ) * (-u)) * (Real.exp (-(-u) ^ 2 / 2) * Real.sinc (-u))) =
        fun u : ℝ => -(-Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u)) := by
      ext u; rw [mul_neg, Real.sin_neg, neg_sq, Real.sinc_neg]; ring
    rw [hneg_fn, integral_neg] at hcomp
    linarith
  have hdecomp : (fun u : ℝ => Complex.exp (-((m : ℂ) * (u : ℂ) * Complex.I)) *
        ((Real.exp (-u ^ 2 / 2) * Real.sinc u : ℝ) : ℂ)) =
      fun u : ℝ =>
        ((Real.cos ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) : ℝ) : ℂ) +
        (((-Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) : ℝ) : ℂ) * Complex.I) := by
    ext u
    have he : Complex.exp (-((m : ℂ) * (u : ℂ) * Complex.I)) =
        ((Real.cos ((m : ℝ) * u) : ℝ) : ℂ) + ((-Real.sin ((m : ℝ) * u) : ℝ) : ℂ) * Complex.I := by
      rw [show -((m : ℂ) * (u : ℂ) * Complex.I) = (((-(m : ℝ) * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
    rw [he]; push_cast; ring
  have hint_reC : Integrable (fun u : ℝ =>
      ((Real.cos ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_re
  have hint_imC : Integrable (fun u : ℝ =>
      ((-Real.sin ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_im
  rw [hdecomp, integral_add hint_reC (hint_imC.mul_const Complex.I), integral_mul_const]
  have hcomm_re := Complex.ofRealCLM.integral_comp_comm hint_re
  have hcomm_im := Complex.ofRealCLM.integral_comp_comm hint_im
  simp only [Complex.ofRealCLM_apply] at hcomm_re hcomm_im
  rw [hcomm_re, hcomm_im]
  simp only [hodd, Complex.ofReal_zero, zero_mul, add_zero]
  -- Evaluate the real cosine-sinc integral via `integral_exp_neg_half_sq_mul_sinc`
  have htrig_sinc : ∀ u : ℝ,
      Real.cos ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * Real.sinc u) =
      (1 / 2 : ℝ) * (Real.exp (-u ^ 2 / 2) * (((m : ℝ) + 1) * Real.sinc (((m : ℝ) + 1) * u)) -
        Real.exp (-u ^ 2 / 2) * (((m : ℝ) - 1) * Real.sinc (((m : ℝ) - 1) * u))) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [Real.sinc]; ring
    · have h1 : ∀ a : ℝ, a * Real.sinc (a * u) = Real.sin (a * u) / u := fun a => by
        by_cases ha : a = 0
        · subst ha; simp [Real.sinc]
        · simp [Real.sinc, mul_ne_zero ha hu]; field_simp
      rw [h1, h1, Real.sinc, if_neg hu]
      have hprod : Real.sin (((m : ℝ) + 1) * u) - Real.sin (((m : ℝ) - 1) * u) =
          2 * Real.cos ((m : ℝ) * u) * Real.sin u := by
        have ha := Real.sin_add ((m : ℝ) * u) u
        have hs := Real.sin_sub ((m : ℝ) * u) u
        rw [show ((m : ℝ) + 1) * u = (m : ℝ) * u + u by ring,
          show ((m : ℝ) - 1) * u = (m : ℝ) * u - u by ring, ha, hs]
        ring
      calc Real.cos ((m : ℝ) * u) * (Real.exp (-u ^ 2 / 2) * (Real.sin u / u))
          = Real.exp (-u ^ 2 / 2) * ((2 * Real.cos ((m : ℝ) * u) * Real.sin u) / (2 * u)) := by ring
        _ = Real.exp (-u ^ 2 / 2) * ((Real.sin (((m : ℝ) + 1) * u) - Real.sin (((m : ℝ) - 1) * u)) / (2 * u)) := by
            rw [hprod]
        _ = (1 / 2 : ℝ) * (Real.exp (-u ^ 2 / 2) * (Real.sin (((m : ℝ) + 1) * u) / u) -
              Real.exp (-u ^ 2 / 2) * (Real.sin (((m : ℝ) - 1) * u) / u)) := by ring
  have hint_s : ∀ a : ℝ, Integrable fun u : ℝ => Real.exp (-u ^ 2 / 2) * (a * Real.sinc (a * u)) := by
    intro a
    refine (hint_base.const_mul |a|).mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |a| * |Real.sinc (a * u)| ≤ |a| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg a)
    nlinarith [Real.exp_pos (-u ^ 2 / 2)]
  simp_rw [htrig_sinc]
  rw [integral_const_mul, integral_sub (hint_s _) (hint_s _),
    integral_exp_neg_half_sq_mul_sinc, integral_exp_neg_half_sq_mul_sinc]
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

private lemma fourier_coeff_eval_nat (k : ℕ) :
    (1 / 4 : ℝ) * (erfS ((k : ℝ) + 1) - erfS ((k : ℝ) - 1)) =
      if k = 0 then (1 / 2 : ℝ) * (ghat 0 + ghat 1)
      else (1 / 2 : ℝ) * (ghat k + (1 / 2 : ℝ) * ghat (k + 1) + (1 / 2 : ℝ) * ghat (k - 1)) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_sub, erfS_neg, ↓reduceIte]
    have h0 := dCoeff_eq_erfS_sub 0
    simp only [Nat.cast_zero, zero_add, erfS_zero, sub_zero] at h0
    linarith [ghat_add_succ 0]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := dCoeff_eq_erfS_sub (k + 1)
    have h2 := dCoeff_eq_erfS_sub k
    have hg1 := ghat_add_succ (k + 1)
    have hg2 := ghat_add_succ k
    push_cast at h1 h2 ⊢
    rw [show ((k : ℝ) + 1) - 1 = (k : ℝ) by ring]
    linarith

private lemma fourier_coeff_even (m : ℤ) :
    (1 / 4 : ℝ) * (erfS ((m : ℝ) + 1) - erfS ((m : ℝ) - 1)) =
      (1 / 4 : ℝ) * (erfS ((m.natAbs : ℝ) + 1) - erfS ((m.natAbs : ℝ) - 1)) := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm]
    rw [Int.cast_natCast]
  · conv_lhs => rw [hm]
    rw [Int.cast_neg, Int.cast_natCast]
    rw [show (-(m.natAbs : ℝ)) + 1 = -((m.natAbs : ℝ) - 1) by ring,
      show (-(m.natAbs : ℝ)) - 1 = -((m.natAbs : ℝ) + 1) by ring, erfS_neg, erfS_neg]
    ring

private lemma summable_ghat_mul_cos (d : ℕ) (c : ℕ) (t : ℝ) :
    Summable fun k : ℕ => ghat (k + d) * Real.cos (((k + c : ℕ) : ℝ) * t) := by
  refine Summable.of_norm_bounded (g := fun k => ghat (k + d))
    ((summable_nat_add_iff d).mpr summable_ghat) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ghat_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (ghat_pos _).le).trans_eq (mul_one _)

private lemma symReg_eq_one_add_cos_mul_gReal (t : ℝ) :
    symReg t = (1 + Real.cos t) * gReal t := by
  let a : ℕ → ℝ := fun k => (1 / 4 : ℝ) * (erfS ((k : ℝ) + 1) - erfS ((k : ℝ) - 1))
  have ha_nat : Summable a := by
    have hs1 : Summable fun k : ℕ => ghat (k + 1) := (summable_nat_add_iff 1).mpr summable_ghat
    have hs2 : Summable fun k : ℕ => ghat (k + 2) := (summable_nat_add_iff 2).mpr summable_ghat
    have hshift : Summable fun k : ℕ => a (k + 1) := by
      have heq : (fun k : ℕ => a (k + 1)) = fun k =>
          (1 / 2 : ℝ) * (ghat (k + 1) + (1 / 2 : ℝ) * ghat (k + 2) + (1 / 2 : ℝ) * ghat k) := by
        ext k; simpa [a] using fourier_coeff_eval_nat (k + 1)
      rw [heq]
      exact ((hs1.add (hs2.mul_left _)).add (summable_ghat.mul_left _)).mul_left _
    exact (summable_nat_add_iff 1).mp hshift
  have ha_int : Summable fun m : ℤ => a m.natAbs :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using ha_nat, by simpa using ha_nat⟩
  have h_sum : Summable fun m : ℤ => 𝓕 (sincGaussMap : ℝ → ℂ) m := by
    have heq : (fun m : ℤ => 𝓕 (sincGaussMap : ℝ → ℂ) m) = fun m => ((a m.natAbs : ℝ) : ℂ) := by
      ext m; rw [fourier_sincGaussMap, fourier_coeff_even]
    rw [heq]; exact Complex.ofRealCLM.summable ha_int
  have hpois := Real.tsum_eq_tsum_fourier sincGaussMap_norm_summable h_sum (t / (2 * π))
  have hlhs : (2 * ∑' n : ℤ, sincGaussMap (t / (2 * π) + n)).re = symReg t := by
    have h1 : (2 : ℂ) * ∑' n : ℤ, sincGaussMap (t / (2 * π) + n) = ((symReg t : ℝ) : ℂ) := by
      unfold symReg
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
      congr 1
      refine tsum_congr fun n => ?_
      change ((Real.exp (-(2 * π * (t / (2 * π) + (n : ℝ))) ^ 2 / 2) *
        Real.sinc (2 * π * (t / (2 * π) + (n : ℝ))) : ℝ) : ℂ) = _
      have hu : 2 * π * (t / (2 * π) + (n : ℝ)) = t + 2 * π * (n : ℝ) := by
        have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hu]
    rw [h1, Complex.ofReal_re]
  rw [← hlhs, hpois]
  have hsum_c : Summable fun m : ℤ =>
      𝓕 (sincGaussMap : ℝ → ℂ) m * fourier m ((t / (2 * π) : ℝ) : UnitAddCircle) := by
    refine Summable.of_norm_bounded (g := fun m : ℤ => ‖𝓕 (sincGaussMap : ℝ → ℂ) m‖) h_sum.norm fun m => ?_
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have h2re : (2 * ∑' m : ℤ, 𝓕 (sincGaussMap : ℝ → ℂ) m *
        fourier m ((t / (2 * π) : ℝ) : UnitAddCircle)).re =
      2 * ∑' m : ℤ, a m.natAbs * Real.cos ((m : ℝ) * t) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Complex.re_tsum hsum_c]
    congr 1
    refine tsum_congr fun m => ?_
    rw [fourier_sincGaussMap, fourier_coeff_even, fourier_coe_apply]
    have harg : 2 * π * Complex.I * (m : ℂ) * ((t / (2 * π) : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp
    rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [h2re]
  have hsum_cos_int : Summable fun m : ℤ => a m.natAbs * Real.cos ((m : ℝ) * t) := by
    refine Summable.of_norm_bounded (g := fun m => ‖a m.natAbs‖) ha_int.norm fun m => ?_
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (mul_one _)
  rw [tsum_int_eq_zero_add_pos_add_neg hsum_cos_int]
  simp only [Int.natAbs_zero, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hpos_eq : (∑' k : ℕ, a ((k + 1 : ℕ) : ℤ).natAbs * Real.cos ((Int.cast ((k + 1 : ℕ) : ℤ) : ℝ) * t)) =
      ∑' k : ℕ, a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t) :=
    tsum_congr fun k => by rw [Int.natAbs_natCast, Int.cast_natCast]
  have hneg_eq : (∑' k : ℕ, a (-((k + 1 : ℕ) : ℤ)).natAbs * Real.cos ((Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ) * t)) =
      ∑' k : ℕ, a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t) :=
    tsum_congr fun k => by rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
  rw [hpos_eq, hneg_eq]
  -- Expand both sides in terms of the three cosine series
  have hs11 := summable_ghat_mul_cos 1 1 t
  have hs21 := summable_ghat_mul_cos 2 1 t
  have hs01 : Summable fun k : ℕ => ghat k * Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    simpa using summable_ghat_mul_cos 0 1 t
  have hs12 := summable_ghat_mul_cos 1 2 t
  have hs10 : Summable fun k : ℕ => ghat (k + 1) * Real.cos (((k : ℕ) : ℝ) * t) := by
    simpa using summable_ghat_mul_cos 1 0 t
  have ha_split : ∑' k : ℕ, a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t) =
      (1 / 2 : ℝ) * (∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) +
      (1 / 4 : ℝ) * (∑' k : ℕ, ghat (k + 2) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) +
      (1 / 4 : ℝ) * (∑' k : ℕ, ghat k * Real.cos (((k + 1 : ℕ) : ℝ) * t)) := by
    have heq : (fun k : ℕ => a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) = fun k =>
        (1 / 2 : ℝ) * (ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) +
        (1 / 4 : ℝ) * (ghat (k + 2) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) +
        (1 / 4 : ℝ) * (ghat k * Real.cos (((k + 1 : ℕ) : ℝ) * t)) := by
      ext k
      have h := fourier_coeff_eval_nat (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
      change a (k + 1) * _ = _; dsimp only [a]; rw [h]; ring
    rw [heq, ((hs11.mul_left _).add (hs21.mul_left _)).tsum_add (hs01.mul_left _),
      (hs11.mul_left _).tsum_add (hs21.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have ha0 : a 0 = (1 / 2 : ℝ) * (ghat 0 + ghat 1) := by simpa [a] using fourier_coeff_eval_nat 0
  have hcos_mul : Real.cos t * (∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) =
      (1 / 2 : ℝ) * (∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 2 : ℕ) : ℝ) * t)) +
      (1 / 2 : ℝ) * (∑' k : ℕ, ghat (k + 1) * Real.cos (((k : ℕ) : ℝ) * t)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← (hs12.mul_left _).tsum_add (hs10.mul_left _)]
    refine tsum_congr fun k => ?_
    have ha := Real.cos_add (((k + 1 : ℕ) : ℝ) * t) t
    have hs := Real.cos_sub (((k + 1 : ℕ) : ℝ) * t) t
    rw [show (((k + 2 : ℕ) : ℝ) * t) = (((k + 1 : ℕ) : ℝ) * t) + t by push_cast; ring,
      show (((k : ℕ) : ℝ) * t) = (((k + 1 : ℕ) : ℝ) * t) - t by push_cast; ring, ha, hs]
    ring
  have hshiftA : ∑' k : ℕ, ghat k * Real.cos (((k + 1 : ℕ) : ℝ) * t) =
      ghat 0 * Real.cos t + ∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 2 : ℕ) : ℝ) * t) := by
    rw [hs01.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, one_mul]
  have hshiftB : ∑' k : ℕ, ghat (k + 1) * Real.cos (((k : ℕ) : ℝ) * t) =
      ghat 1 + ∑' k : ℕ, ghat (k + 2) * Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    have h0 := hs10.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    exact h0
  have hgR : gReal t = ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    unfold gReal; congr 2; exact tsum_congr fun k => by push_cast; rfl
  rw [ha_split, ha0, hgR]
  have hmul2 : (1 + Real.cos t) * (ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) =
      ghat 0 + 2 * (∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) +
      Real.cos t * ghat 0 +
      2 * (Real.cos t * ∑' k : ℕ, ghat (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) := by ring
  rw [hmul2, hcos_mul, hshiftA, hshiftB]
  ring

lemma gReal_eq_symbol {t : ℝ} (ht0 : 0 < t) (htpi : t < π) :
    gReal t = OMA.S_mo_209086.symbol t := by
  have h := symReg_eq_one_add_cos_mul_gReal t
  rw [symReg_eq_mul_symbol ht0 htpi] at h
  have hpos : 1 + Real.cos t ≠ 0 := by
    have hlt : -1 < Real.cos t := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨ht0.le, htpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ htpi
    linarith
  exact (mul_left_cancel₀ hpos h).symm

/-! ### Strict positivity of `gReal` on `[0, π]` and strip analyticity of `logG` -/

private lemma symbol_sum_pair {t : ℝ} (ht0 : 0 < t) (htpi : t < π) :
    (∑' k : ℤ, Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) =
      ∑' k : ℕ, (Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) -
        Real.exp (-(2 * π * ((k : ℝ) + 1) - t) ^ 2 / 2) / (2 * π * ((k : ℝ) + 1) - t))) ∧
    Summable (fun k : ℕ => Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) -
      Real.exp (-(2 * π * ((k : ℝ) + 1) - t) ^ 2 / 2) / (2 * π * ((k : ℝ) + 1) - t)) := by
  let F : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 2) / u
  have hsum_pos : Summable fun k : ℕ => F (t + 2 * π * (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (Real.exp_pos _).le (by positivity))
      (fun k => ?_) ((summable_exp_neg_half_sq_mul 0).mul_right (1 / t))
    dsimp only [F]
    have h1 : t ≤ t + 2 * π * (k : ℝ) := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (Nat.cast_nonneg (α := ℝ) k)]
    have h2 : (k : ℝ) ^ 2 ≤ (t + 2 * π * (k : ℝ)) ^ 2 := by
      have : (k : ℝ) ≤ t + 2 * π * (k : ℝ) := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc Real.exp (-(t + 2 * π * (k : ℝ)) ^ 2 / 2) / (t + 2 * π * (k : ℝ))
        ≤ Real.exp (-(k : ℝ) ^ 2 / 2) / t :=
          div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) ht0 h1
      _ = Real.exp (-(k : ℝ) ^ 2 / 2 + 0 * (k : ℝ)) * (1 / t) := by ring
  have hsum_neg : Summable fun k : ℕ => F (2 * π * ((k : ℝ) + 1) - t) := by
    refine Summable.of_nonneg_of_le
      (fun k => div_nonneg (Real.exp_pos _).le (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]))
      (fun k => ?_) ((summable_exp_neg_half_sq_mul 0).mul_right (1 / π))
    dsimp only [F]
    have h1 : π ≤ 2 * π * ((k : ℝ) + 1) - t := by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) ^ 2 ≤ (2 * π * ((k : ℝ) + 1) - t) ^ 2 := by
      have : (k : ℝ) ≤ 2 * π * ((k : ℝ) + 1) - t := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc Real.exp (-(2 * π * ((k : ℝ) + 1) - t) ^ 2 / 2) / (2 * π * ((k : ℝ) + 1) - t)
        ≤ Real.exp (-(k : ℝ) ^ 2 / 2) / π :=
          div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos h1
      _ = Real.exp (-(k : ℝ) ^ 2 / 2 + 0 * (k : ℝ)) * (1 / π) := by ring
  have hneg_eq : (fun k : ℕ =>
      Real.exp (-(t + 2 * π * (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ)) ^ 2 / 2) /
        (t + 2 * π * (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ))) =
      fun k : ℕ => -F (2 * π * ((k : ℝ) + 1) - t) := by
    ext k; dsimp only [F]
    have hu : t + 2 * π * (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ) = -(2 * π * ((k : ℝ) + 1) - t) := by
      rw [Int.cast_neg, Int.cast_natCast]; push_cast; ring
    rw [hu, neg_sq, div_neg]
  have hsplit := tsum_int_eq_nat_add_negSucc (f := fun k : ℤ =>
    Real.exp (-(t + 2 * π * (k : ℝ)) ^ 2 / 2) / (t + 2 * π * (k : ℝ)))
    (by simpa [F] using hsum_pos)
    (by rw [hneg_eq]; exact hsum_neg.neg)
  refine ⟨?_, hsum_pos.sub hsum_neg⟩
  rw [hsplit]
  have hpos_tsum : (∑' k : ℕ, Real.exp (-(t + 2 * π * (Int.cast ((k : ℕ) : ℤ) : ℝ)) ^ 2 / 2) /
      (t + 2 * π * (Int.cast ((k : ℕ) : ℤ) : ℝ))) = ∑' k : ℕ, F (t + 2 * π * (k : ℝ)) :=
    tsum_congr fun k => by rw [Int.cast_natCast]
  have hneg_tsum : (∑' k : ℕ, Real.exp (-(t + 2 * π * (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ)) ^ 2 / 2) /
      (t + 2 * π * (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ))) = -∑' k : ℕ, F (2 * π * ((k : ℝ) + 1) - t) := by
    rw [hneg_eq, tsum_neg]
  rw [hpos_tsum, hneg_tsum, ← sub_eq_add_neg, ← hsum_pos.tsum_sub hsum_neg]

private lemma exp_div_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp (-b ^ 2 / 2) / b < Real.exp (-a ^ 2 / 2) / a :=
  (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith)) (ha.trans hab)).trans
    (div_lt_div_of_pos_left (Real.exp_pos _) ha hab)

lemma symbol_pos_on_Ioo {t : ℝ} (ht0 : 0 < t) (htpi : t < π) :
    0 < OMA.S_mo_209086.symbol t := by
  unfold OMA.S_mo_209086.symbol
  have htan : 0 < 2 * Real.tan (t / 2) := by
    apply mul_pos two_pos
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  apply mul_pos htan
  obtain ⟨hpair, hs_pair⟩ := symbol_sum_pair ht0 htpi
  rw [hpair]
  have hterm : ∀ k : ℕ, 0 < Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) -
      Real.exp (-(2 * π * ((k : ℝ) + 1) - t) ^ 2 / 2) / (2 * π * ((k : ℝ) + 1) - t) := fun k =>
    sub_pos.mpr (exp_div_strictAnti (by positivity) (by linarith))
  exact lt_of_lt_of_le (hterm 0) (hs_pair.le_tsum 0 fun k _ => (hterm k).le)

lemma gReal_pos_at_pi : 0 < gReal π := by
  let F : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 2) / u
  have hc_le : ∀ t ∈ Set.Ioo (π / 2) π, 4 * Real.exp (-2 * π ^ 2) ≤ gReal t := by
    intro t ⟨ht1, ht2⟩
    have ht0 : 0 < t := by linarith [Real.pi_pos]
    rw [gReal_eq_symbol ht0 ht2]
    unfold OMA.S_mo_209086.symbol
    have htan_ge : 2 / (π - t) ≤ 2 * Real.tan (t / 2) := by
      have hsin : 1 / 2 ≤ Real.sin (t / 2) := by
        have h1 : Real.sin (π / 4) ≤ Real.sin (t / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        rw [Real.sin_pi_div_four] at h1
        have hsq : (1 : ℝ) < √2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcos_le : Real.cos (t / 2) ≤ (π - t) / 2 := by
        rw [show Real.cos (t / 2) = Real.sin ((π - t) / 2) by
          rw [show (π - t) / 2 = π / 2 - t / 2 by ring, Real.sin_pi_div_two_sub]]
        exact Real.sin_le (by linarith)
      rw [Real.tan_eq_sin_div_cos]
      have hpit : 0 < π - t := by linarith
      calc 2 / (π - t) = 2 * ((1 / 2) / ((π - t) / 2)) := by field_simp
        _ ≤ 2 * (Real.sin (t / 2) / Real.cos (t / 2)) := by
            gcongr
    obtain ⟨hpair, hs_pair⟩ := symbol_sum_pair ht0 ht2
    have hsum_ge : F t - F (2 * π - t) ≤
        ∑' k : ℤ, Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) := by
      rw [hpair]
      have h0 := hs_pair.le_tsum 0 fun k _ =>
        (sub_pos.mpr (exp_div_strictAnti (by positivity) (by linarith))).le
      simpa [F] using h0
    have hmvt : 2 * (π - t) * Real.exp (-2 * π ^ 2) ≤ F t - F (2 * π - t) := by
      have hderiv : ∀ u ∈ Set.Icc t (2 * π - t),
          HasDerivAt F (-(1 + 1 / u ^ 2) * Real.exp (-u ^ 2 / 2)) u := by
        intro u hu
        have hu0 : u ≠ 0 := by linarith [hu.1, ht0]
        have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
          have ha : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * u)) u :=
            ((hasDerivAt_pow 2 u).fun_neg).congr_deriv (by simp)
          exact (ha.div_const 2).congr_deriv (by ring)
        have hnum : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (-u * Real.exp (-u ^ 2 / 2)) u :=
          h1.exp.congr_deriv (by ring)
        exact (hnum.div (hasDerivAt_id u) hu0).congr_deriv (by simp only [id_eq]; field_simp; ring)
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope F
        (fun u => -(1 + 1 / u ^ 2) * Real.exp (-u ^ 2 / 2)) (by linarith : t < 2 * π - t)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => hderiv u ⟨hu.1.le, hu.2.le⟩)
      have hsub : F t - F (2 * π - t) = (2 * π - 2 * t) * ((1 + 1 / c ^ 2) * Real.exp (-c ^ 2 / 2)) := by
        have hne : 2 * π - t - t ≠ 0 := by linarith
        have h1 : F (2 * π - t) - F t = (-(1 + 1 / c ^ 2) * Real.exp (-c ^ 2 / 2)) * (2 * π - t - t) := by
          rw [hcm, div_mul_cancel₀ _ hne]
        linarith
      rw [hsub]
      have hc2 : c ^ 2 ≤ (2 * π) ^ 2 := by
        have hc0 : 0 < c := by linarith [hc.1, ht0]
        have hc_le : c ≤ 2 * π := by linarith [hc.2, ht0]
        nlinarith
      have hexp : Real.exp (-2 * π ^ 2) ≤ Real.exp (-c ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : 1 ≤ 1 + 1 / c ^ 2 := by linarith [div_nonneg zero_le_one (sq_nonneg c)]
      have h2 : Real.exp (-2 * π ^ 2) ≤ (1 + 1 / c ^ 2) * Real.exp (-c ^ 2 / 2) := by
        calc Real.exp (-2 * π ^ 2) = 1 * Real.exp (-2 * π ^ 2) := (one_mul _).symm
          _ ≤ (1 + 1 / c ^ 2) * Real.exp (-c ^ 2 / 2) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le (by linarith)
      nlinarith
    have hpit_pos : 0 < π - t := by linarith
    have hprod_nonneg : 0 ≤ 2 * (π - t) * Real.exp (-2 * π ^ 2) := by positivity
    have htan_nonneg : 0 ≤ 2 * Real.tan (t / 2) := le_trans (div_pos two_pos hpit_pos).le htan_ge
    calc 4 * Real.exp (-2 * π ^ 2)
        = (2 / (π - t)) * (2 * (π - t) * Real.exp (-2 * π ^ 2)) := by
          have : π - t ≠ 0 := hpit_pos.ne'
          field_simp; ring
      _ ≤ (2 * Real.tan (t / 2)) * (F t - F (2 * π - t)) :=
          mul_le_mul htan_ge hmvt hprod_nonneg htan_nonneg
      _ ≤ (2 * Real.tan (t / 2)) * ∑' k : ℤ, Real.exp (-(t + 2 * π * k) ^ 2 / 2) / (t + 2 * π * k) :=
          mul_le_mul_of_nonneg_left hsum_ge htan_nonneg
  have htend : Tendsto (fun n : ℕ => gReal (π - π / (2 * (n + 2 : ℝ)))) atTop (𝓝 (gReal π)) := by
    refine continuous_gReal.continuousAt.tendsto.comp ?_
    have h0 : Tendsto (fun n : ℕ => π / (2 * (n + 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.sub h0
  have hge : 4 * Real.exp (-2 * π ^ 2) ≤ gReal π := by
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    apply hc_le
    refine ⟨?_, ?_⟩
    · have : π / (2 * ((n : ℝ) + 2)) < π / 2 :=
        div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · have : 0 < π / (2 * ((n : ℝ) + 2)) := by positivity
      linarith
  exact lt_of_lt_of_le (by positivity) hge

lemma gReal_pos (t : ℝ) : 0 < gReal t := by
  have hIcc : ∀ x ∈ Set.Icc (0 : ℝ) π, 0 < gReal x := by
    intro x ⟨hx0, hxpi⟩
    rcases hx0.eq_or_lt with rfl | hx0'
    · rw [gReal_zero]; exact one_pos
    · rcases hxpi.eq_or_lt with rfl | hxpi'
      · exact gReal_pos_at_pi
      · rw [gReal_eq_symbol hx0' hxpi']; exact symbol_pos_on_Ioo hx0' hxpi'
  let k : ℤ := ⌊(t + π) / (2 * π)⌋
  let x : ℝ := t - k * (2 * π)
  have hperiod_int : gReal t = gReal x := by
    have hp : Function.Periodic gReal (2 * π) := gReal_periodic
    have h1 := hp.int_mul k x
    rw [show x + k * (2 * π) = t by dsimp only [x]; ring] at h1
    exact h1
  rw [hperiod_int]
  have hx_lo : -π ≤ x := by
    have hle : (k : ℝ) ≤ (t + π) / (2 * π) := Int.floor_le _
    have h2 : (k : ℝ) * (2 * π) ≤ t + π := (le_div_iff₀ (by positivity)).mp hle
    dsimp only [x]; linarith
  have hx_hi : x ≤ π := by
    have hlt : (t + π) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : t + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ (by positivity)).mp hlt
    dsimp only [x]; linarith
  by_cases hx0 : 0 ≤ x
  · exact hIcc x ⟨hx0, hx_hi⟩
  · rw [← gReal_even x]; exact hIcc (-x) ⟨by linarith, by linarith⟩

lemma exists_strip_re_gEntire_pos :
    ∃ δ > 0, ∀ z : ℂ, |z.im| ≤ δ → 0 < (gEntire z).re := by
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr Real.pi_pos.le)
    continuous_gReal.continuousOn
  have hc : 0 < gReal t₀ := gReal_pos t₀
  let P : ℝ → ℝ := fun y =>
    2 * ∑' k : ℕ, ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * y) - 1)
  have hP_cont : ContinuousAt P 0 := by
    have hP_on : ContinuousOn (fun y : ℝ =>
        ∑' k : ℕ, ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * y) - 1)) (Set.Icc (-1) 1) := by
      refine continuousOn_tsum (u := fun k : ℕ =>
          √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + 1 * (k : ℝ)) * Real.exp 1)
        (fun k => by fun_prop)
        (((summable_exp_neg_half_sq_mul 1).mul_left √(2 / π)).mul_right (Real.exp 1))
        (fun k y hy => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ghat_pos _)]
      have hcosh : |Real.cosh ((k + 1 : ℝ) * y) - 1| ≤ Real.exp ((k + 1 : ℝ) * 1) := by
        have h1 : 1 ≤ Real.cosh ((k + 1 : ℝ) * y) := Real.one_le_cosh _
        rw [abs_of_nonneg (by linarith)]
        have hle : |(k + 1 : ℝ) * y| ≤ (k + 1 : ℝ) * 1 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (by positivity)
        have h2 : Real.cosh ((k + 1 : ℝ) * y) ≤ Real.exp |(k + 1 : ℝ) * y| := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (le_abs_self ((k + 1 : ℝ) * y)),
            Real.exp_le_exp.mpr (neg_le_abs ((k + 1 : ℝ) * y))]
        linarith [Real.exp_le_exp.mpr hle]
      calc ghat (k + 1) * |Real.cosh ((k + 1 : ℝ) * y) - 1|
          ≤ (√(2 / π) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 2)) * Real.exp ((k + 1 : ℝ) * 1) :=
            mul_le_mul (ghat_le_exp (k + 1)) hcosh (abs_nonneg _) (by positivity)
        _ ≤ √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + 1 * (k : ℝ)) * Real.exp 1 := by
            rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            apply mul_le_mul_of_nonneg_left _ sqrt_two_div_pi_pos.le
            apply Real.exp_le_exp.mpr
            push_cast; nlinarith
    exact (hP_on.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).const_mul 2
  have hP0 : P 0 = 0 := by simp [P]
  have hnhds := hP_cont.tendsto.eventually (Iio_mem_nhds (by rw [hP0]; exact hc))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ_pos) one_pos, fun z hz => ?_⟩
  have hzim_lt : |z.im| < δ := by linarith [hz.trans (min_le_left _ _)]
  have hP_lt : P z.im < gReal t₀ := hδ (by simpa [Real.dist_eq] using hzim_lt)
  have hgx_ge : gReal t₀ ≤ gReal z.re := by
    let k : ℤ := ⌊(z.re + π) / (2 * π)⌋
    let x : ℝ := z.re - k * (2 * π)
    have h1 : gReal z.re = gReal x := by
      have hp : Function.Periodic gReal (2 * π) := gReal_periodic
      have h := hp.int_mul k x
      rw [show x + k * (2 * π) = z.re by dsimp only [x]; ring] at h
      exact h
    rw [h1]
    have hx_lo : -π ≤ x := by
      have hle : (k : ℝ) ≤ (z.re + π) / (2 * π) := Int.floor_le _
      have h2 : (k : ℝ) * (2 * π) ≤ z.re + π := (le_div_iff₀ (by positivity)).mp hle
      dsimp only [x]; linarith
    have hx_hi : x ≤ π := by
      have hlt : (z.re + π) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : z.re + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ (by positivity)).mp hlt
      dsimp only [x]; linarith
    by_cases hx0 : 0 ≤ x
    · exact hmin ⟨hx0, hx_hi⟩
    · rw [← gReal_even x]; exact hmin ⟨by linarith, by linarith⟩
  have hcos_re : ∀ k : ℕ, (Complex.cos ((k + 1 : ℂ) * z)).re =
      Real.cos ((k + 1 : ℝ) * z.re) * Real.cosh ((k + 1 : ℝ) * z.im) := by
    intro k
    have hmul : (k + 1 : ℂ) * z =
        (((k + 1 : ℝ) * z.re : ℝ) : ℂ) + (((k + 1 : ℝ) * z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hmul, Complex.cos_add, Complex.sub_re]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_g : (gEntire z).re =
      ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) * (Real.cos ((k + 1 : ℝ) * z.re) * Real.cosh ((k + 1 : ℝ) * z.im)) := by
    unfold gEntire
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.re_tsum (summable_gEntire_term z)]
    congr 2
    exact tsum_congr fun k => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcos_re k]
  have hsum1 : Summable fun k : ℕ =>
      ghat (k + 1) * (Real.cos ((k + 1 : ℝ) * z.re) * Real.cosh ((k + 1 : ℝ) * z.im)) := by
    have := Complex.reCLM.summable (summable_gEntire_term z)
    convert this using 1; ext k
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hcos_re k]
  have hsum2 : Summable fun k : ℕ => ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) := by
    refine Summable.of_norm_bounded (g := fun k => ghat (k + 1))
      ((summable_nat_add_iff 1).mpr summable_ghat) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ghat_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (ghat_pos _).le).trans_eq (mul_one _)
  have hsumP : Summable fun k : ℕ => ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ghat_pos _).le (sub_nonneg.mpr (Real.one_le_cosh _)))
      (fun k => ?_)
      (((summable_exp_neg_half_sq_mul |z.im|).mul_left √(2 / π)).mul_right (Real.exp |z.im|))
    have hcosh : Real.cosh ((k + 1 : ℝ) * z.im) - 1 ≤ Real.exp ((k + 1 : ℝ) * |z.im|) := by
      have h2 : Real.cosh ((k + 1 : ℝ) * z.im) ≤ Real.exp |(k + 1 : ℝ) * z.im| := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (le_abs_self ((k + 1 : ℝ) * z.im)),
          Real.exp_le_exp.mpr (neg_le_abs ((k + 1 : ℝ) * z.im))]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at h2
      linarith
    calc ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1)
        ≤ (√(2 / π) * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 2)) * Real.exp ((k + 1 : ℝ) * |z.im|) :=
          mul_le_mul (ghat_le_exp (k + 1)) hcosh (sub_nonneg.mpr (Real.one_le_cosh _)) (by positivity)
      _ ≤ √(2 / π) * Real.exp (-(k : ℝ) ^ 2 / 2 + |z.im| * (k : ℝ)) * Real.exp |z.im| := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ sqrt_two_div_pi_pos.le
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith
  have hterm_le : ∀ k : ℕ,
      |ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1)| ≤
        ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1) := fun k => by
    rw [abs_mul, abs_mul, abs_of_pos (ghat_pos _),
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    have h1 : ghat (k + 1) * |Real.cos ((k + 1 : ℝ) * z.re)| ≤ ghat (k + 1) :=
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (ghat_pos _).le).trans_eq (mul_one _)
    exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (Real.one_le_cosh _))
  have hsum_abs : Summable fun k : ℕ =>
      ‖ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hterm_le k) hsumP
  have hdiff : |(gEntire z).re - gReal z.re| ≤ P z.im := by
    rw [hre_g, gReal]
    have hsub : (ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) *
          (Real.cos ((k + 1 : ℝ) * z.re) * Real.cosh ((k + 1 : ℝ) * z.im))) -
        (ghat 0 + 2 * ∑' k : ℕ, ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re)) =
        2 * ∑' k : ℕ, ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) *
          (Real.cosh ((k + 1 : ℝ) * z.im) - 1) := by
      rw [show (ghat 0 + 2 * _) - (ghat 0 + 2 * _) = 2 * ((∑' k : ℕ, ghat (k + 1) *
          (Real.cos ((k + 1 : ℝ) * z.re) * Real.cosh ((k + 1 : ℝ) * z.im))) -
          (∑' k : ℕ, ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re))) by ring]
      rw [← hsum1.tsum_sub hsum2]
      congr 1; exact tsum_congr fun k => by ring
    rw [hsub, abs_mul, abs_of_pos two_pos]
    dsimp only [P]
    apply mul_le_mul_of_nonneg_left _ two_pos.le
    calc |∑' k : ℕ, ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1)|
        ≤ ∑' k : ℕ, |ghat (k + 1) * Real.cos ((k + 1 : ℝ) * z.re) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' k : ℕ, ghat (k + 1) * (Real.cosh ((k + 1 : ℝ) * z.im) - 1) :=
          Summable.tsum_le_tsum hterm_le (by simpa [Real.norm_eq_abs] using hsum_abs) hsumP
  linarith [abs_le.mp hdiff]

/-! ### Exponential decay of `OMA.S_mo_209086.ell` and Fourier sum identity -/

lemma ell_eq_gReal (k : ℕ) :
    OMA.S_mo_209086.ell k =
      (∫ t in (0 : ℝ)..π, Real.log (gReal t) * Real.cos (k * t)) / π := by
  unfold OMA.S_mo_209086.ell
  congr 1
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t ∂volume, t ≠ 0 ∧ t ≠ π := by
    have h0 : ({0} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    have hpi : ({π} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [h0, hpi] with t ht0 htpi
    exact ⟨ht0, htpi⟩
  filter_upwards [hne] with t ⟨ht0, htpi⟩ htmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at htmem
  rw [gReal_eq_symbol htmem.1 (lt_of_le_of_ne htmem.2 htpi)]

private lemma integral_log_gReal_exp_mul_I (m : ℤ) :
    ∫ x : ℝ in (0 : ℝ)..(2 * π),
      ((Real.log (gReal x) : ℝ) : ℂ) * Complex.exp ((m : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * π * OMA.S_mo_209086.ell m.natAbs : ℝ) : ℂ) := by
  have hcont_log : Continuous fun x : ℝ => Real.log (gReal x) :=
    continuous_gReal.log (fun x => (gReal_pos x).ne')
  have hfun : (fun x : ℝ => ((Real.log (gReal x) : ℝ) : ℂ) * Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))) =
      fun x : ℝ =>
        ((Real.log (gReal x) * Real.cos ((m : ℝ) * x) : ℝ) : ℂ) +
        ((Real.log (gReal x) * Real.sin ((m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    ext x
    rw [show (m : ℂ) * Complex.I * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast; ring
  have hre_int : IntervalIntegrable (fun x : ℝ => Real.log (gReal x) * Real.cos ((m : ℝ) * x)) volume 0 (2 * π) :=
    (hcont_log.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have him_int : IntervalIntegrable (fun x : ℝ => Real.log (gReal x) * Real.sin ((m : ℝ) * x)) volume 0 (2 * π) :=
    (hcont_log.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hre_intC : IntervalIntegrable (fun x : ℝ => ((Real.log (gReal x) * Real.cos ((m : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp (hcont_log.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have him_intC : IntervalIntegrable (fun x : ℝ => ((Real.log (gReal x) * Real.sin ((m : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp (hcont_log.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add hre_intC (him_intC.mul_const Complex.I),
    intervalIntegral.integral_mul_const]
  have hcomm_re := Complex.ofRealCLM.intervalIntegral_comp_comm hre_int
  have hcomm_im := Complex.ofRealCLM.intervalIntegral_comp_comm him_int
  simp only [Complex.ofRealCLM_apply] at hcomm_re hcomm_im
  rw [hcomm_re, hcomm_im]
  have hg_sym : ∀ x : ℝ, gReal (2 * π - x) = gReal x := fun x => by
    rw [show 2 * π - x = -x + 2 * π by ring, gReal_periodic, gReal_even]
  have hsin_zero : ∫ x : ℝ in (0 : ℝ)..(2 * π), Real.log (gReal x) * Real.sin ((m : ℝ) * x) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => Real.log (gReal x) * Real.sin ((m : ℝ) * x)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_zero, sub_self] at hcomp
    have hneg : (fun x : ℝ => Real.log (gReal (2 * π - x)) * Real.sin ((m : ℝ) * (2 * π - x))) =
        fun x : ℝ => -(Real.log (gReal x) * Real.sin ((m : ℝ) * x)) := by
      ext x
      rw [hg_sym x, show (m : ℝ) * (2 * π - x) = -((m : ℝ) * x) + (m : ℤ) * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  have hcos_eq : ∫ x : ℝ in (0 : ℝ)..(2 * π), Real.log (gReal x) * Real.cos ((m : ℝ) * x) =
      2 * π * OMA.S_mo_209086.ell m.natAbs := by
    have hcos_abs : ∀ x : ℝ, Real.cos ((m : ℝ) * x) = Real.cos ((m.natAbs : ℝ) * x) := fun x => by
      rcases Int.natAbs_eq m with hm | hm
      · conv_lhs => rw [hm]
        rw [Int.cast_natCast]
      · conv_lhs => rw [hm]
        rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    simp_rw [hcos_abs]
    have hint_cos1 : IntervalIntegrable (fun x : ℝ => Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x)) volume 0 π :=
      (by fun_prop : Continuous fun x : ℝ => Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x)).intervalIntegrable _ _
    have hint_cos2 : IntervalIntegrable (fun x : ℝ => Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x)) volume π (2 * π) :=
      (by fun_prop : Continuous fun x : ℝ => Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_cos1 hint_cos2]
    have hsecond : ∫ x : ℝ in π..(2 * π), Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x) =
        ∫ x : ℝ in (0 : ℝ)..π, Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => Real.log (gReal x) * Real.cos ((m.natAbs : ℝ) * x)) (2 * π) (a := (0 : ℝ)) (b := π)
      rw [show 2 * π - 0 = 2 * π by ring, show 2 * π - π = π by ring] at hcomp
      rw [← hcomp]
      congr 1; ext x
      rw [hg_sym x, show (m.natAbs : ℝ) * (2 * π - x) = -((m.natAbs : ℝ) * x) + (m.natAbs : ℕ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hsecond, ell_eq_gReal]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  simp only [Complex.ofRealCLM_apply, hsin_zero, Complex.ofReal_zero, zero_mul, add_zero, hcos_eq]

lemma ell_exponential_decay :
    ∃ M > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M * ρ ^ k := by
  obtain ⟨δ, hδ_pos, hstrip⟩ := exists_strip_re_gEntire_pos
  let h : ℂ → ℂ := fun z => Complex.log (gEntire z)
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | |z.im| ≤ δ} := fun z hz =>
    (Complex.hasDerivAt_log (Or.inl (hstrip z hz))).differentiableAt.comp_differentiableWithinAt z
      (differentiable_gEntire z).differentiableWithinAt
  have hh_per : ∀ z : ℂ, h (z + 2 * π) = h z := fun z => by simp only [h, gEntire_periodic]
  have hh_real : ∀ t : ℝ, h (t : ℂ) = ((Real.log (gReal t) : ℝ) : ℂ) := fun t => by
    simp only [h, gEntire_ofReal, Complex.ofReal_log (gReal_pos t).le]
  have hcomp_rect : IsCompact ((Set.Icc (0 : ℝ) (2 * π)) ×ℂ (Set.Icc (0 : ℝ) δ)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont_h : ContinuousOn h ((Set.Icc (0 : ℝ) (2 * π)) ×ℂ (Set.Icc (0 : ℝ) δ)) :=
    hh_diff.continuousOn.mono fun z hz => abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
  obtain ⟨M₀, hM₀⟩ := hcomp_rect.exists_bound_of_continuousOn hcont_h
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM_pos, Real.exp (-δ), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), fun k => ?_⟩
  let f : ℂ → ℂ := fun z => h z * Complex.exp ((k : ℂ) * Complex.I * z)
  let w : ℂ := ((2 * π : ℝ) : ℂ) + (δ : ℂ) * Complex.I
  have hw_re : w.re = 2 * π := by simp [w]
  have hw_im : w.im = δ := by simp [w]
  have hf_diff : DifferentiableOn ℂ f (Set.uIcc (0 : ℂ).re w.re ×ℂ Set.uIcc (0 : ℂ).im w.im) := by
    refine (hh_diff.mono ?_).mul (Differentiable.differentiableOn (by fun_prop))
    intro z hz
    rw [Complex.zero_re, Complex.zero_im, hw_re, hw_im, Set.uIcc_of_le hδ_pos.le] at hz
    exact abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 w hf_diff
  rw [Complex.zero_re, Complex.zero_im, hw_re, hw_im] at hrect
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, smul_eq_mul] at hrect
  have hvert : (∫ y : ℝ in (0 : ℝ)..δ, f (((2 * π : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..δ, f ((y : ℂ) * Complex.I) := by
    congr 1; ext y
    dsimp only [f]
    rw [show ((2 * π : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((y : ℂ) * Complex.I) + 2 * π by push_cast; ring,
      hh_per]
    congr 1
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp ((k : ℂ) * Complex.I * (2 * π)) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * π) = (k : ℕ) * (2 * π * Complex.I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    rw [h1, mul_one]
  have hhor : (∫ x : ℝ in (0 : ℝ)..(2 * π), f (x : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..(2 * π), f ((x : ℂ) + (δ : ℂ) * Complex.I) := by
    rw [hvert] at hrect
    exact sub_eq_zero.mp (by linear_combination hrect)
  have hlhs_eq : (∫ x : ℝ in (0 : ℝ)..(2 * π), f (x : ℂ)) =
      ((2 * π * OMA.S_mo_209086.ell k : ℝ) : ℂ) := by
    have h1 : (fun x : ℝ => f (x : ℂ)) = fun x =>
        ((Real.log (gReal x) : ℝ) : ℂ) * Complex.exp (((k : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x; dsimp only [f]; rw [hh_real x]; push_cast; rfl
    rw [h1, integral_log_gReal_exp_mul_I (k : ℤ), Int.natAbs_natCast]
  have hnorm_bound : ‖∫ x : ℝ in (0 : ℝ)..(2 * π), f ((x : ℂ) + (δ : ℂ) * Complex.I)‖ ≤
      (M * Real.exp (-((k : ℝ) * δ))) * (2 * π) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := M * Real.exp (-((k : ℝ) * δ)))
      (f := fun x : ℝ => f ((x : ℂ) + (δ : ℂ) * Complex.I))
      fun x hx => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hx
        dsimp only [f]
        rw [norm_mul]
        have hmem : ((x : ℂ) + (δ : ℂ) * Complex.I) ∈ (Set.Icc (0 : ℝ) (2 * π)) ×ℂ (Set.Icc (0 : ℝ) δ) :=
          ⟨by simp [hx.1.le, hx.2], by simp [hδ_pos.le]⟩
        have h1 : ‖h ((x : ℂ) + (δ : ℂ) * Complex.I)‖ ≤ M := (hM₀ _ hmem).trans (le_max_left _ _)
        have h2 : ‖Complex.exp ((k : ℂ) * Complex.I * ((x : ℂ) + (δ : ℂ) * Complex.I))‖ =
            Real.exp (-((k : ℝ) * δ)) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    simpa [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] using hle
  rw [← hhor, hlhs_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hnorm_bound
  rw [show -((k : ℝ) * δ) = (k : ℕ) * (-δ) by ring, Real.exp_nat_mul] at hnorm_bound
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  nlinarith

lemma log_gReal_fourier_series (t : ℝ) :
    Real.log (gReal t) =
      OMA.S_mo_209086.ell 0 + 2 * ∑' k : ℕ, OMA.S_mo_209086.ell (k + 1) * Real.cos ((k + 1 : ℝ) * t) := by
  obtain ⟨M, _, ρ, hρ0, hρ1, hdecay⟩ := ell_exponential_decay
  have hlog_per : Function.Periodic (fun x : ℝ => ((Real.log (gReal (2 * π * x)) : ℝ) : ℂ)) 1 := by
    intro x
    change ((Real.log (gReal (2 * π * (x + 1))) : ℝ) : ℂ) = ((Real.log (gReal (2 * π * x)) : ℝ) : ℂ)
    rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, gReal_periodic]
  have hlog_cont : Continuous (fun x : ℝ => ((Real.log (gReal (2 * π * x)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_gReal.comp (continuous_const.mul continuous_id)).log
      (fun x => (gReal_pos _).ne'))
  let F : C(UnitAddCircle, ℂ) := ⟨hlog_per.lift, continuous_coinduced_dom.mpr hlog_cont⟩
  have hfc : ∀ m : ℤ, fourierCoeff F m = ((OMA.S_mo_209086.ell m.natAbs : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral F m 0, div_one, one_smul, zero_add]
    have hfun : (fun x : ℝ => (@fourier 1 (-m) (x : UnitAddCircle)) • F (x : UnitAddCircle)) =
        fun x : ℝ => ((Real.log (gReal (2 * π * x)) : ℝ) : ℂ) *
          Complex.exp (((-m : ℤ) : ℂ) * Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
      ext x
      rw [smul_eq_mul, fourier_coe_apply]
      change Complex.exp _ * hlog_per.lift (x : UnitAddCircle) = _
      rw [Function.Periodic.lift_coe, mul_comm]
      congr 2; push_cast; ring
    rw [hfun]
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => ((Real.log (gReal u) : ℝ) : ℂ) * Complex.exp (((-m : ℤ) : ℂ) * Complex.I * (u : ℂ)))
      (a := (0 : ℝ)) (b := 1) h2pi_ne
    rw [mul_zero, mul_one] at hsub
    rw [hsub, integral_log_gReal_exp_mul_I (-m), Int.natAbs_neg, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; field_simp
  have hsum_ell : Summable fun k : ℕ => ‖OMA.S_mo_209086.ell k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdecay k)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left M)
  have hsum_fc : Summable (fourierCoeff F) := by
    have heq : fourierCoeff F = fun m : ℤ => ((OMA.S_mo_209086.ell m.natAbs : ℝ) : ℂ) := funext hfc
    rw [heq]
    have hnat : Summable fun k : ℕ => ((OMA.S_mo_209086.ell k : ℝ) : ℂ) :=
      Complex.ofRealCLM.summable hsum_ell.of_norm
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hnat, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
  have hpt := (has_pointwise_sum_fourier_series_of_summable hsum_fc ((t / (2 * π) : ℝ) : UnitAddCircle)).tsum_eq
  have hval_F : F ((t / (2 * π) : ℝ) : UnitAddCircle) = ((Real.log (gReal t) : ℝ) : ℂ) := by
    change hlog_per.lift ((t / (2 * π) : ℝ) : UnitAddCircle) = _
    rw [Function.Periodic.lift_coe, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [hval_F] at hpt
  have hre := congrArg Complex.re hpt.symm
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hsum_c : Summable fun m : ℤ => fourierCoeff F m • fourier m ((t / (2 * π) : ℝ) : UnitAddCircle) := by
    refine Summable.of_norm_bounded (g := fun m : ℤ => ‖fourierCoeff F m‖) hsum_fc.norm fun m => ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]
  rw [Complex.re_tsum hsum_c]
  have hterm_re : ∀ m : ℤ,
      (fourierCoeff F m • fourier m ((t / (2 * π) : ℝ) : UnitAddCircle)).re =
        OMA.S_mo_209086.ell m.natAbs * Real.cos ((m : ℝ) * t) := by
    intro m
    rw [hfc m, smul_eq_mul, fourier_coe_apply]
    have harg : 2 * π * Complex.I * (m : ℂ) * ((t / (2 * π) : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp
    rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm_re]
  have hsum_cos_int : Summable fun m : ℤ => OMA.S_mo_209086.ell m.natAbs * Real.cos ((m : ℝ) * t) := by
    have ha : Summable fun m : ℤ => ‖OMA.S_mo_209086.ell m.natAbs‖ :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hsum_ell, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hsum_ell⟩
    refine Summable.of_norm_bounded ha fun m => ?_
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (mul_one _)
  rw [tsum_int_eq_zero_add_pos_add_neg hsum_cos_int]
  simp only [Int.natAbs_zero, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hpos_eq : (∑' k : ℕ, OMA.S_mo_209086.ell ((k + 1 : ℕ) : ℤ).natAbs *
      Real.cos ((Int.cast ((k + 1 : ℕ) : ℤ) : ℝ) * t)) =
      ∑' k : ℕ, OMA.S_mo_209086.ell (k + 1) * Real.cos ((k + 1 : ℝ) * t) :=
    tsum_congr fun k => by rw [Int.natAbs_natCast, Int.cast_natCast]; push_cast; rfl
  have hneg_eq : (∑' k : ℕ, OMA.S_mo_209086.ell (-((k + 1 : ℕ) : ℤ)).natAbs *
      Real.cos ((Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ) * t)) =
      ∑' k : ℕ, OMA.S_mo_209086.ell (k + 1) * Real.cos ((k + 1 : ℝ) * t) :=
    tsum_congr fun k => by rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]; push_cast; rfl
  rw [hpos_eq, hneg_eq]; ring

lemma ell_sum_zero :
    OMA.S_mo_209086.ell 0 + 2 * ∑' k : ℕ, OMA.S_mo_209086.ell (k + 1) = 0 := by
  have h := log_gReal_fourier_series 0
  simp only [gReal_zero, Real.log_one, mul_zero, Real.cos_zero, mul_one] at h
  exact h.symm

lemma integral_cos_mul_cos (m n : ℕ) :
    ∫ t in (0 : ℝ)..π, Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) =
      if m = n then (if m = 0 then π else π / 2) else 0 := by
  have hprod : ∀ t : ℝ, Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.cos (((m : ℝ) + n) * t) + Real.cos (((m : ℝ) - n) * t)) := by
    intro t
    have ha := Real.cos_add ((m : ℝ) * t) ((n : ℝ) * t)
    have hs := Real.cos_sub ((m : ℝ) * t) ((n : ℝ) * t)
    rw [show ((m : ℝ) + n) * t = (m : ℝ) * t + (n : ℝ) * t by ring,
      show ((m : ℝ) - n) * t = (m : ℝ) * t - (n : ℝ) * t by ring, ha, hs]
    ring
  have hint_cos : ∀ z : ℤ, z ≠ 0 →
      ∫ t in (0 : ℝ)..π, Real.cos ((z : ℝ) * t) = 0 := by
    intro z hz
    have hzr : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.sin ((z : ℝ) * x) / (z : ℝ)) (Real.cos ((z : ℝ) * t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (z : ℝ) * x) (z : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (z : ℝ)
      have h2 := ((Real.hasDerivAt_sin ((z : ℝ) * t)).comp t h1).div_const (z : ℝ)
      exact h2.congr_deriv (mul_div_cancel_right₀ _ hzr)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((by fun_prop : Continuous fun x : ℝ => Real.cos ((z : ℝ) * x)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ => Real.cos (((m : ℝ) + n) * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => Real.cos (((m : ℝ) - n) * x)).intervalIntegrable _ _)]
  split_ifs with hmn hm0
  · subst hmn; subst hm0; simp; ring
  · subst hmn
    have h1 : ∫ t in (0 : ℝ)..π, Real.cos (((m : ℝ) + m) * t) = 0 := by
      have hz : ((2 * m : ℤ) : ℝ) = (m : ℝ) + m := by push_cast; ring
      rw [← hz]
      exact hint_cos (2 * m) (by omega)
    rw [h1]; simp; ring
  · have h1 : ∫ t in (0 : ℝ)..π, Real.cos (((m : ℝ) + n) * t) = 0 := by
      have hz : (((m : ℤ) + n : ℤ) : ℝ) = (m : ℝ) + n := by push_cast; rfl
      rw [← hz]
      exact hint_cos ((m : ℤ) + n) (by omega)
    have h2 : ∫ t in (0 : ℝ)..π, Real.cos (((m : ℝ) - n) * t) = 0 := by
      have hz : (((m : ℤ) - n : ℤ) : ℝ) = (m : ℝ) - n := by push_cast; rfl
      rw [← hz]
      exact hint_cos ((m : ℤ) - n) (by omega)
    rw [h1, h2]; ring

lemma integral_gReal_mul_cos (k : ℕ) :
    (∫ t in (0 : ℝ)..π, gReal t * Real.cos ((k : ℝ) * t)) / π = ghat k := by
  have hterm : (fun t : ℝ => gReal t * Real.cos ((k : ℝ) * t)) =
      fun t : ℝ => ghat 0 * Real.cos ((k : ℝ) * t) +
        2 * ∑' j : ℕ, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)) := by
    ext t; unfold gReal
    rw [add_mul, mul_assoc, ← tsum_mul_right]
    congr 2; exact tsum_congr fun j => by push_cast; ring
  have hbound : ∀ j : ℕ, ∀ t : ℝ,
      ‖ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t))‖ ≤ ghat (j + 1) := by
    intro j t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ghat_pos _)]
    have h1 : |Real.cos (((j + 1 : ℕ) : ℝ) * t)| * |Real.cos ((k : ℝ) * t)| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    exact (mul_le_mul_of_nonneg_left h1 (ghat_pos _).le).trans_eq (mul_one _)
  have hsum_int : HasSum
      (fun j : ℕ => ∫ t in (0 : ℝ)..π, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)))
      (∫ t in (0 : ℝ)..π, ∑' j : ℕ, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun j _ => ghat (j + 1))
      (fun j => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun t _ => hbound j t)
      (Filter.Eventually.of_forall fun _ _ => (summable_nat_add_iff 1).mpr summable_ghat)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ =>
        (Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr summable_ghat) fun j => hbound j t).hasSum)
  have hint_tsum : IntervalIntegrable
      (fun t : ℝ => 2 * ∑' j : ℕ, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)))
      volume 0 π := by
    have hcont : Continuous fun t : ℝ =>
        ∑' j : ℕ, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)) :=
      continuous_tsum (fun j => by fun_prop) ((summable_nat_add_iff 1).mpr summable_ghat) hbound
    exact (continuous_const.mul hcont).intervalIntegrable 0 π
  rw [hterm, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => ghat 0 * Real.cos ((k : ℝ) * t)).intervalIntegrable _ _)
    hint_tsum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hsum_int.tsum_eq]
  have h0 : ∫ t in (0 : ℝ)..π, Real.cos ((k : ℝ) * t) = if k = 0 then π else 0 := by
    have h := integral_cos_mul_cos k 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
    split_ifs at h ⊢ with hk <;> simpa [hk] using h
  rw [h0]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  cases k with
  | zero =>
    have hzero : ∀ j : ℕ,
        ∫ t in (0 : ℝ)..π, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos (((0 : ℕ) : ℝ) * t)) = 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (j + 1) 0]
      simp
    simp only [↓reduceIte, hzero, tsum_zero, mul_zero, add_zero]
    field_simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
    have hsingle : ∀ j : ℕ,
        ∫ t in (0 : ℝ)..π, ghat (j + 1) * (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.cos (((k + 1 : ℕ) : ℝ) * t)) =
          if j = k then ghat (k + 1) * (π / 2) else 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (j + 1) (k + 1)]
      simp only [Nat.succ_inj, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hjk
      · subst hjk; rfl
      · simp
    simp_rw [hsingle]
    rw [tsum_ite_eq]
    field_simp

end MO209086

/-!
# Pfaffians and orthogonal block reduction to Toeplitz-plus-Hankel determinants

Defines the Pfaffian of a `2m × 2m` real matrix, proves `(pfaffian M)^2 = M.det` for skew-symmetric
matrices via elementary congruence, computes `pfaffian (signMat m) = 1`, reduces the `erfS`
skew-symmetric determinants (even and bordered odd) to `(Mplus ghatZ m).det^2` and
`(Mminus ghatZ m).det^2`, and proves positivity of both Toeplitz±Hankel determinants.
-/

namespace MO209086

open MeasureTheory Real Matrix Equiv
open scoped BigOperators Real

/-! ### Pfaffian and `(pfaffian M)^2 = M.det` -/

/-- Explicit permutation-sum definition of the Pfaffian of a `2m × 2m` real matrix. -/
noncomputable def pfaffian {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
    ∑ σ : Perm (Fin (2 * m)),
      ((Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)

lemma pfaffian_zero (M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℝ) : pfaffian M = 1 := by
  simp [pfaffian]

lemma pfaffian_reindex {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (τ : Perm (Fin (2 * m))) :
    pfaffian (Matrix.of fun i j => M (τ i) (τ j)) = ((Perm.sign τ : ℤ) : ℝ) * pfaffian M := by
  unfold pfaffian
  rw [← mul_assoc, mul_comm ((Perm.sign τ : ℤ) : ℝ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  have hsq : ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  have hterm : ∀ σ : Perm (Fin (2 * m)),
      ((Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, M (τ (σ ⟨2 * k.val, by omega⟩)) (τ (σ ⟨2 * k.val + 1, by omega⟩)) =
      ((Perm.sign τ : ℤ) : ℝ) * (((Perm.sign (τ * σ) : ℤ) : ℝ) *
        ∏ k : Fin m, M ((τ * σ) ⟨2 * k.val, by omega⟩) ((τ * σ) ⟨2 * k.val + 1, by omega⟩)) := by
    intro σ
    simp only [Perm.mul_apply, map_mul, Units.val_mul, Int.cast_mul]
    rw [← mul_assoc ((Perm.sign τ : ℤ) : ℝ), ← mul_assoc ((Perm.sign τ : ℤ) : ℝ), hsq, one_mul]
  simp only [Matrix.of_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Perm (Fin (2 * m)) => ((Perm.sign τ : ℤ) : ℝ) * (((Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin m, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)))

lemma pfaffian_eq_zero_of_swap_invariant {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    {a b : Fin (2 * m)} (hab : a ≠ b)
    (hinv : ∀ i j, M (Equiv.swap a b i) (Equiv.swap a b j) = M i j) :
    pfaffian M = 0 := by
  have h1 := pfaffian_reindex M (Equiv.swap a b)
  have hmat : Matrix.of (fun i j => M (Equiv.swap a b i) (Equiv.swap a b j)) = M := by
    ext i j; exact hinv i j
  rw [hmat, Perm.sign_swap hab] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
  linarith

/-- Elementary congruence `E M Eᵀ` adding `c` times row/col `a` to row/col `b`. -/
def elemAddMat {n : ℕ} (a b : Fin n) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if i = b ∧ j = a then c else 0)

lemma elemAdd_skew {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hskew : ∀ i j, M j i = -M i j) (a b : Fin n) (c : ℝ) :
    ∀ i j, (elemAddMat a b c * M * (elemAddMat a b c)ᵀ) j i =
      -(elemAddMat a b c * M * (elemAddMat a b c)ᵀ) i j := by
  have hNt : Mᵀ = -M := by ext p q; exact hskew p q
  have hT : (elemAddMat a b c * M * (elemAddMat a b c)ᵀ)ᵀ =
      -(elemAddMat a b c * M * (elemAddMat a b c)ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hNt,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  intro i j
  have h := congrArg (fun X : Matrix _ _ _ => X i j) hT
  simpa using h

lemma elemAddMat_mul_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hskew : ∀ i j, M j i = -M i j) {a b : Fin n} (hab : a ≠ b) (c : ℝ) :
    elemAddMat a b c * M * (elemAddMat a b c)ᵀ =
      Matrix.of fun i j =>
        if i = b then
          (if j = b then 0 else M b j + c * M a j)
        else
          (if j = b then M i b + c * M i a else M i j) := by
  have hdiag : ∀ x, M x x = 0 := fun x => by linarith [hskew x x]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemAddMat, Matrix.of_apply]
  have hEM : ∀ r k, ∑ p : Fin n,
      ((if r = p then (1 : ℝ) else 0) + (if r = b ∧ p = a then c else 0)) * M p k =
      M r k + if r = b then c * M a k else 0 := by
    intro r k
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ p : Fin n, (if r = p then (1 : ℝ) else 0) * M p k = M r k := by simp
    have h2 : ∑ p : Fin n, (if r = b ∧ p = a then c else 0) * M p k =
        if r = b then c * M a k else 0 := by
      by_cases hrb : r = b <;> simp [hrb]
    rw [h1, h2]
  simp_rw [hEM, mul_add, Finset.sum_add_distrib]
  have hR1 : ∑ k : Fin n, (M i k + if i = b then c * M a k else 0) * (if j = k then 1 else 0) =
      M i j + if i = b then c * M a j else 0 := by simp
  have hR2 : ∑ k : Fin n, (M i k + if i = b then c * M a k else 0) * (if j = b ∧ k = a then c else 0) =
      if j = b then (M i a + if i = b then c * M a a else 0) * c else 0 := by
    by_cases hjb : j = b <;> simp [hjb]
  rw [hR1, hR2]
  by_cases hib : i = b <;> by_cases hjb : j = b
  · rw [hib, hjb]
    simp only [↓reduceIte, hdiag]
    rw [hskew b a]; ring
  · simp [hib, hjb]
  · simp [hib, hjb]; ring
  · simp [hib, hjb]

lemma det_elemAddMat {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℝ) :
    (elemAddMat a b c).det = 1 := by
  have heq : elemAddMat a b c = Matrix.transvection b a c := by
    ext i j
    simp only [elemAddMat, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Matrix.of_apply]
    by_cases h1 : i = b ∧ j = a
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (b = i ∧ a = j) := fun ⟨hbi, haj⟩ => h1 ⟨hbi.symm, haj.symm⟩
      simp [h1, h2]
  rw [heq]
  exact Matrix.det_transvection_of_ne b a hab.symm c

lemma pfaffian_elemAdd {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hskew : ∀ i j, M j i = -M i j) {a b : Fin (2 * m)} (hab : a ≠ b) (c : ℝ) :
    pfaffian (elemAddMat a b c * M * (elemAddMat a b c)ᵀ) = pfaffian M := by
  have hdiag : ∀ x, M x x = 0 := fun x => by linarith [hskew x x]
  rw [elemAddMat_mul_mul_transpose M hskew hab c]
  let M' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j =>
      if i = b then (if j = b then 0 else M b j + c * M a j)
      else (if j = b then M i b + c * M i a else M i j)
  let Mrep : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j =>
      if i = b then (if j = b then 0 else M a j)
      else (if j = b then M i a else M i j)
  have hprod_split : ∀ σ : Perm (Fin (2 * m)),
      ∏ k : Fin m, M' (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        (∏ k : Fin m, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) +
        c * (∏ k : Fin m, Mrep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) := by
    intro σ
    let idx := σ.symm b
    let k₀ : Fin m := ⟨idx.val / 2, by omega⟩
    have hother : ∀ k : Fin m, k ≠ k₀ →
        M' (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) ∧
        Mrep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
      intro k hk
      have hne1 : σ ⟨2 * k.val, by omega⟩ ≠ b := by
        intro h
        have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = idx :=
          σ.injective (by simpa [idx] using h)
        have h2 := congrArg Fin.val h1
        dsimp at h2
        exact hk (Fin.ext (by dsimp [k₀]; omega))
      have hne2 : σ ⟨2 * k.val + 1, by omega⟩ ≠ b := by
        intro h
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = idx :=
          σ.injective (by simpa [idx] using h)
        have h2 := congrArg Fin.val h1
        dsimp at h2
        exact hk (Fin.ext (by dsimp [k₀]; omega))
      simp [M', Mrep, hne1, hne2]
    have hk₀_eq : M' (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) =
        M (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) +
        c * Mrep (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) := by
      have hne_pair : σ ⟨2 * k₀.val, by omega⟩ ≠ σ ⟨2 * k₀.val + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val (σ.injective h); dsimp at h1; omega
      by_cases hev : idx.val % 2 = 0
      · have hb1 : σ ⟨2 * k₀.val, by omega⟩ = b := by
          have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * m)) = idx := Fin.ext (by dsimp [k₀]; omega)
          rw [this]; exact σ.apply_symm_apply b
        have hb2 : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ b := fun h => hne_pair (hb1.trans h.symm)
        simp [M', Mrep, hb1, hb2]
      · have hb2 : σ ⟨2 * k₀.val + 1, by omega⟩ = b := by
          have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * m)) = idx := Fin.ext (by dsimp [k₀]; omega)
          rw [this]; exact σ.apply_symm_apply b
        have hb1 : σ ⟨2 * k₀.val, by omega⟩ ≠ b := fun h => hne_pair (h.trans hb2.symm)
        simp [M', Mrep, hb1, hb2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hP1 : ∏ k ∈ Finset.univ.erase k₀, M' (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        ∏ k ∈ Finset.univ.erase k₀, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k hk => (hother k (Finset.ne_of_mem_erase hk)).1
    have hP2 : ∏ k ∈ Finset.univ.erase k₀, Mrep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        ∏ k ∈ Finset.univ.erase k₀, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k hk => (hother k (Finset.ne_of_mem_erase hk)).2
    rw [hk₀_eq, hP1, hP2]; ring
  have hpf_split : pfaffian M' = pfaffian M + c * pfaffian Mrep := by
    unfold pfaffian
    simp_rw [hprod_split, mul_add, Finset.sum_add_distrib]
    have hpull : ∑ σ : Perm (Fin (2 * m)),
        ((Perm.sign σ : ℤ) : ℝ) * (c * ∏ k : Fin m, Mrep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
        c * ∑ σ : Perm (Fin (2 * m)),
          ((Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin m, Mrep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hpull]; ring
  have hrep_zero : pfaffian Mrep = 0 := by
    refine pfaffian_eq_zero_of_swap_invariant Mrep hab fun i j => ?_
    dsimp only [Mrep, Matrix.of_apply]
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b
    · exact (hab (hia.symm.trans hib)).elim
    · exact (hab (hia.symm.trans hib)).elim
    · exact (hab (hia.symm.trans hib)).elim
    · exact (hab (hia.symm.trans hib)).elim
    · exact (hab (hja.symm.trans hjb)).elim
    · subst hia; subst hja; simp [Equiv.swap_apply_left, hdiag]
    · subst hia; subst hjb; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hab, hdiag]
    · subst hia; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hja hjb, hjb]
    · exact (hab (hja.symm.trans hjb)).elim
    · subst hib; subst hja; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hab, hdiag]
    · subst hib; subst hjb; simp [Equiv.swap_apply_right, hab, hdiag]
    · subst hib; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hja hjb, hab, hjb]
    · exact (hab (hja.symm.trans hjb)).elim
    · subst hja; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hia hib, hib]
    · subst hjb; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hia hib, hab, hib]
    · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb, hib, hjb]
  change pfaffian M' = pfaffian M
  rw [hpf_split, hrep_zero, mul_zero, add_zero]

/-- Embedding `Fin (2 * m)` into `Fin (2 * (m + 1))` by shifting by 2. -/
def shiftTwo {m : ℕ} (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  ⟨i.val + 2, by omega⟩

/-- Lower-right `2m × 2m` submatrix after removing rows/cols `0` and `1`. -/
def subTwo {m : ℕ} (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j => M (shiftTwo i) (shiftTwo j)

/-- Equivalence splitting `Fin (2 * (m + 1))` into `{0, 1}` and `shiftTwo (Fin (2 * m))`. -/
def finTwoSumEquiv (m : ℕ) : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) where
  toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) shiftTwo
  invFun i := if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (shiftTwo i).val < 2 := by simp [shiftTwo]
      simp [h, shiftTwo]
  right_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr, shiftTwo]
      exact Fin.ext (by dsimp; omega)

/-- Extend a permutation of `Fin (2 * m)` to `Fin (2 * (m + 1))` fixing `0` and `1`. -/
def extendPermTwo {m : ℕ} (τ : Perm (Fin (2 * m))) : Perm (Fin (2 * (m + 1))) :=
  (finTwoSumEquiv m).permCongr (Equiv.sumCongr (1 : Perm (Fin 2)) τ)

lemma sign_extendPermTwo {m : ℕ} (τ : Perm (Fin (2 * m))) :
    Perm.sign (extendPermTwo τ) = Perm.sign τ := by
  simp [extendPermTwo, Perm.sign_permCongr, Perm.sign_sumCongr]

lemma extendPermTwo_z0 {m : ℕ} (τ : Perm (Fin (2 * m))) :
    extendPermTwo τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  have h : finTwoSumEquiv m (Sum.inl 0) = ⟨0, by omega⟩ := rfl
  rw [← h, extendPermTwo, Equiv.permCongr_apply]
  simp

lemma extendPermTwo_z1 {m : ℕ} (τ : Perm (Fin (2 * m))) :
    extendPermTwo τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  have h : finTwoSumEquiv m (Sum.inl 1) = ⟨1, by omega⟩ := rfl
  rw [← h, extendPermTwo, Equiv.permCongr_apply]
  simp

lemma fin_ne_of_val {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

lemma extendPermTwo_shiftTwo {m : ℕ} (τ : Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    extendPermTwo τ (shiftTwo i) = shiftTwo (τ i) := by
  have h : finTwoSumEquiv m (Sum.inr i) = shiftTwo i := rfl
  rw [← h, extendPermTwo, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Swap pair `0` (`(0, 1)`) with pair `k` (`(2*k, 2*k+1)`) in `Fin (2 * (m + 1))`; sign is `+1`. -/
def swapPairZero {m : ℕ} (k : Fin (m + 1)) : Perm (Fin (2 * (m + 1))) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2 * k.val, by omega⟩ *
    Equiv.swap ⟨1, by omega⟩ ⟨2 * k.val + 1, by omega⟩

lemma sign_swapPairZero {m : ℕ} (k : Fin (m + 1)) :
    Perm.sign (swapPairZero k) = 1 := by
  unfold swapPairZero
  by_cases hk : k.val = 0
  · have h0 : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) = ⟨0, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (m + 1))) = ⟨1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [h0, h1]
    simp
  · have hne0 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * k.val, by omega⟩ :=
      fin_ne_of_val (by simp only [Fin.val_mk]; omega)
    have hne1 : (⟨1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * k.val + 1, by omega⟩ :=
      fin_ne_of_val (by simp only [Fin.val_mk]; omega)
    rw [map_mul, Perm.sign_swap hne0, Perm.sign_swap hne1]; simp

lemma swapPairZero_inv {m : ℕ} (k : Fin (m + 1)) :
    (swapPairZero k)⁻¹ = swapPairZero k := by
  have hdisj : (Equiv.swap (⟨0, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * k.val, by omega⟩).Disjoint
      (Equiv.swap ⟨1, by omega⟩ ⟨2 * k.val + 1, by omega⟩) := by
    intro x
    by_cases hx0 : x = ⟨0, by omega⟩ ∨ x = ⟨2 * k.val, by omega⟩
    · right
      rcases hx0 with rfl | rfl <;> apply Equiv.swap_apply_of_ne_of_ne <;>
        exact fin_ne_of_val (by simp only [Fin.val_mk]; omega)
    · left
      push Not at hx0
      exact Equiv.swap_apply_of_ne_of_ne hx0.1 hx0.2
  unfold swapPairZero
  rw [_root_.mul_inv_rev, Perm.inv_def, Perm.inv_def, Equiv.symm_swap, Equiv.symm_swap]
  exact hdisj.commute.symm

lemma swapPairZero_z0 {m : ℕ} (k : Fin (m + 1)) :
    swapPairZero k ⟨0, by omega⟩ = ⟨2 * k.val, by omega⟩ := by
  simp only [swapPairZero, Perm.mul_apply]
  have h1 : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * k.val + 1, by omega⟩ ⟨0, by omega⟩ =
      ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [Fin.val_mk]; omega))
      (fin_ne_of_val (by simp only [Fin.val_mk]; omega))
  rw [h1, Equiv.swap_apply_left]

lemma swapPairZero_z1 {m : ℕ} (k : Fin (m + 1)) :
    swapPairZero k ⟨1, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ := by
  simp only [swapPairZero, Perm.mul_apply]
  rw [Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [Fin.val_mk]; omega))
      (fin_ne_of_val (by simp only [Fin.val_mk]; omega))]

lemma swapPairZero_even {m : ℕ} (k : Fin (m + 1)) :
    swapPairZero k ⟨2 * k.val, by omega⟩ = ⟨0, by omega⟩ := by
  calc swapPairZero k ⟨2 * k.val, by omega⟩
      = (swapPairZero k)⁻¹ (swapPairZero k ⟨0, by omega⟩) := by rw [swapPairZero_inv, swapPairZero_z0]
    _ = ⟨0, by omega⟩ := (swapPairZero k).symm_apply_apply _

lemma swapPairZero_odd {m : ℕ} (k : Fin (m + 1)) :
    swapPairZero k ⟨2 * k.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
  calc swapPairZero k ⟨2 * k.val + 1, by omega⟩
      = (swapPairZero k)⁻¹ (swapPairZero k ⟨1, by omega⟩) := by rw [swapPairZero_inv, swapPairZero_z1]
    _ = ⟨1, by omega⟩ := (swapPairZero k).symm_apply_apply _

lemma swapPairZero_other_even {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    swapPairZero k ⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val, by omega⟩ =
      shiftTwo ⟨2 * j.val, by omega⟩ := by
  by_cases hjk : j.succ = k
  · have harg : (⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨0, by omega⟩ := Fin.ext (by simp [hjk])
    rw [harg, swapPairZero_z0]
    exact Fin.ext (by have hv := congrArg Fin.val hjk; simp [shiftTwo] at hv ⊢; omega)
  · have hj' : Equiv.swap (0 : Fin (m + 1)) k j.succ = j.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hjk
    have harg : (⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val, by omega⟩ : Fin (2 * (m + 1))) =
        shiftTwo ⟨2 * j.val, by omega⟩ := Fin.ext (by simp [hj', shiftTwo]; omega)
    rw [harg]
    simp only [swapPairZero, Perm.mul_apply]
    have hjk_val : j.val + 1 ≠ k.val := fun hv => hjk (Fin.ext (by simp [hv]))
    have h1 : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * k.val + 1, by omega⟩
        (shiftTwo ⟨2 * j.val, by omega⟩) = shiftTwo ⟨2 * j.val, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
        (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
      (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))

lemma swapPairZero_other_odd {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    swapPairZero k ⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val + 1, by omega⟩ =
      shiftTwo ⟨2 * j.val + 1, by omega⟩ := by
  by_cases hjk : j.succ = k
  · have harg : (⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val + 1, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨1, by omega⟩ := Fin.ext (by simp [hjk])
    rw [harg, swapPairZero_z1]
    exact Fin.ext (by have hv := congrArg Fin.val hjk; simp [shiftTwo] at hv ⊢; omega)
  · have hj' : Equiv.swap (0 : Fin (m + 1)) k j.succ = j.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hjk
    have harg : (⟨2 * (Equiv.swap (0 : Fin (m + 1)) k j.succ).val + 1, by omega⟩ : Fin (2 * (m + 1))) =
        shiftTwo ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [hj', shiftTwo]; omega)
    rw [harg]
    simp only [swapPairZero, Perm.mul_apply]
    have hjk_val : j.val + 1 ≠ k.val := fun hv => hjk (Fin.ext (by simp [hv]))
    have h1 : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * k.val + 1, by omega⟩
        (shiftTwo ⟨2 * j.val + 1, by omega⟩) = shiftTwo ⟨2 * j.val + 1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
        (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))
      (fin_ne_of_val (by simp only [shiftTwo, Fin.val_mk]; omega))

lemma pfaffian_block_zero {m : ℕ} (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
    (c : ℝ) (h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = c)
    (h10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = -c)
    (h0j : ∀ j : Fin (2 * m), M ⟨0, by omega⟩ (shiftTwo j) = 0)
    (hj0 : ∀ j : Fin (2 * m), M (shiftTwo j) ⟨0, by omega⟩ = 0) :
    pfaffian M = c * pfaffian (subTwo M) := by
  let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let z1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have hv := congrArg Fin.val h; simp [z0, z1] at hv
  let S : Finset (Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter fun σ => (σ.symm z0).val / 2 = (σ.symm z1).val / 2
  have hzero_outside : ∀ σ : Perm (Fin (2 * (m + 1))), σ ∉ S →
      ((Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin (m + 1), M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) = 0 := by
    intro σ hσ
    have hne : (σ.symm z0).val / 2 ≠ (σ.symm z1).val / 2 := by simpa [S] using hσ
    let k₀ : Fin (m + 1) := ⟨(σ.symm z0).val / 2, by omega⟩
    suffices hfac : M (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) = 0 by
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hfac, mul_zero]
    by_cases hev : (σ.symm z0).val % 2 = 0
    · have hL : σ ⟨2 * k₀.val, by omega⟩ = z0 := by
        have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z0 := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply z0
      have hR0 : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ z0 := fun h => by
        have hv := congrArg Fin.val (σ.injective (h.trans hL.symm)); dsimp at hv; omega
      have hR1 : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ z1 := fun h => by
        have hv := congrArg Fin.val (σ.injective (by simpa using h) : (⟨2 * k₀.val + 1, by omega⟩ : Fin _) = σ.symm z1)
        dsimp [k₀] at hv; exact hne (by omega)
      have hge2 : 2 ≤ (σ ⟨2 * k₀.val + 1, by omega⟩).val := by
        have h0' : (σ ⟨2 * k₀.val + 1, by omega⟩).val ≠ 0 := fun hv => hR0 (Fin.ext hv)
        have h1' : (σ ⟨2 * k₀.val + 1, by omega⟩).val ≠ 1 := fun hv => hR1 (Fin.ext hv)
        omega
      rw [hL]
      have hsh : σ ⟨2 * k₀.val + 1, by omega⟩ =
          shiftTwo ⟨(σ ⟨2 * k₀.val + 1, by omega⟩).val - 2, by omega⟩ :=
        Fin.ext (by simp [shiftTwo]; omega)
      rw [hsh]; exact h0j _
    · have hR : σ ⟨2 * k₀.val + 1, by omega⟩ = z0 := by
        have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z0 := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply z0
      have hL0 : σ ⟨2 * k₀.val, by omega⟩ ≠ z0 := fun h => by
        have hv := congrArg Fin.val (σ.injective (h.trans hR.symm)); dsimp at hv; omega
      have hL1 : σ ⟨2 * k₀.val, by omega⟩ ≠ z1 := fun h => by
        have hv := congrArg Fin.val (σ.injective (by simpa using h) : (⟨2 * k₀.val, by omega⟩ : Fin _) = σ.symm z1)
        dsimp [k₀] at hv; exact hne (by omega)
      have hge2 : 2 ≤ (σ ⟨2 * k₀.val, by omega⟩).val := by
        have h0' : (σ ⟨2 * k₀.val, by omega⟩).val ≠ 0 := fun hv => hL0 (Fin.ext hv)
        have h1' : (σ ⟨2 * k₀.val, by omega⟩).val ≠ 1 := fun hv => hL1 (Fin.ext hv)
        omega
      rw [hR]
      have hsh : σ ⟨2 * k₀.val, by omega⟩ =
          shiftTwo ⟨(σ ⟨2 * k₀.val, by omega⟩).val - 2, by omega⟩ :=
        Fin.ext (by simp [shiftTwo]; omega)
      rw [hsh]; exact hj0 _
  let build : Fin (m + 1) × Bool × Perm (Fin (2 * m)) → Perm (Fin (2 * (m + 1))) :=
    fun ⟨k, b, τ⟩ => extendPermTwo τ * (if b then Equiv.swap z0 z1 else 1) * swapPairZero k
  have hbuild_01 : ∀ k b τ,
      build (k, b, τ) ⟨2 * k.val, by omega⟩ = (if b then z1 else z0) ∧
      build (k, b, τ) ⟨2 * k.val + 1, by omega⟩ = (if b then z0 else z1) := by
    intro k b τ
    constructor
    · simp only [build, Perm.mul_apply, swapPairZero_even]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Perm.one_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, z0, z1, extendPermTwo_z0, extendPermTwo_z1]
    · simp only [build, Perm.mul_apply, swapPairZero_odd]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Perm.one_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, z0, z1, extendPermTwo_z0, extendPermTwo_z1]
  have hbuild_mem : ∀ x, build x ∈ S := by
    rintro ⟨k, b, τ⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hA, hB⟩ := hbuild_01 k b τ
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
      have h0 : (build (k, false, τ)).symm z0 = ⟨2 * k.val, by omega⟩ :=
        (build (k, false, τ)).injective (by simp [hA])
      have h1 : (build (k, false, τ)).symm z1 = ⟨2 * k.val + 1, by omega⟩ :=
        (build (k, false, τ)).injective (by simp [hB])
      rw [h0, h1]; dsimp; omega
    · simp only [↓reduceIte] at hA hB
      have h0 : (build (k, true, τ)).symm z0 = ⟨2 * k.val + 1, by omega⟩ :=
        (build (k, true, τ)).injective (by simp [hB])
      have h1 : (build (k, true, τ)).symm z1 = ⟨2 * k.val, by omega⟩ :=
        (build (k, true, τ)).injective (by simp [hA])
      rw [h0, h1]; dsimp; omega
  have hbuild_inj : Function.Injective build := by
    rintro ⟨k₁, b₁, τ₁⟩ ⟨k₂, b₂, τ₂⟩ heq
    have hsym0 : ∀ k b τ, ((build (k, b, τ)).symm z0).val / 2 = k.val := by
      intro k b τ
      obtain ⟨hA, hB⟩ := hbuild_01 k b τ
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hA
        have h0 : (build (k, false, τ)).symm z0 = ⟨2 * k.val, by omega⟩ :=
          (build (k, false, τ)).injective (by simp [hA])
        rw [h0]; dsimp; omega
      · simp only [↓reduceIte] at hB
        have h0 : (build (k, true, τ)).symm z0 = ⟨2 * k.val + 1, by omega⟩ :=
          (build (k, true, τ)).injective (by simp [hB])
        rw [h0]; dsimp; omega
    have hk : k₁ = k₂ := Fin.ext (by rw [← hsym0 k₁ b₁ τ₁, ← hsym0 k₂ b₂ τ₂, heq])
    subst hk
    have hb : b₁ = b₂ := by
      have h1 := (hbuild_01 k₁ b₁ τ₁).1
      have h2 := (hbuild_01 k₁ b₂ τ₂).1
      rw [heq] at h1
      cases b₁ <;> cases b₂
      · rfl
      · exact (hz01 (by simpa using h1.symm.trans h2)).elim
      · exact (hz01 (by simpa using h2.symm.trans h1)).elim
      · rfl
    subst hb
    have hτ : τ₁ = τ₂ := by
      have hext : extendPermTwo τ₁ = extendPermTwo τ₂ := by
        dsimp only [build] at heq; exact mul_right_cancel (mul_right_cancel heq)
      ext i
      have hi := congrArg (fun f : Perm _ => f (shiftTwo i)) hext
      rw [extendPermTwo_shiftTwo, extendPermTwo_shiftTwo] at hi
      have hv := congrArg Fin.val hi
      simp [shiftTwo] at hv; exact hv
    exact Prod.ext rfl (Prod.ext rfl hτ)
  have hbuild_surj : ∀ σ ∈ S, ∃ x, build x = σ := by
    intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let k : Fin (m + 1) := ⟨(σ.symm z0).val / 2, by omega⟩
    let b : Bool := decide ((σ.symm z0).val % 2 = 1)
    let sw : Perm (Fin (2 * (m + 1))) := if b then Equiv.swap z0 z1 else 1
    let ρ : Perm (Fin (2 * (m + 1))) := σ * (swapPairZero k)⁻¹ * sw⁻¹
    have hsw_inv : (Equiv.swap z0 z1)⁻¹ = Equiv.swap z0 z1 := Equiv.symm_swap z0 z1
    have hρ0 : ρ z0 = z0 := by
      by_cases hmod : (σ.symm z0).val % 2 = 1
      · have hb : b = true := by simp [b, hmod]
        simp only [ρ, sw, hb, ↓reduceIte, Perm.mul_apply, hsw_inv,
          Equiv.swap_apply_left, swapPairZero_inv]
        dsimp only [z1]
        rw [swapPairZero_z1]
        have : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z0 := Fin.ext (by dsimp [k]; omega)
        rw [this]; exact σ.apply_symm_apply z0
      · have hb : b = false := by simp [b, hmod]
        simp only [ρ, sw, hb, Bool.false_eq_true, ↓reduceIte, inv_one, Perm.mul_apply,
          Perm.one_apply, swapPairZero_inv]
        dsimp only [z0]
        rw [swapPairZero_z0]
        have : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z0 := Fin.ext (by dsimp [k]; omega)
        rw [this]; exact σ.apply_symm_apply z0
    have hρ1 : ρ z1 = z1 := by
      have hne01 : σ.symm z0 ≠ σ.symm z1 := fun h => hz01 (σ.symm.injective h)
      have hvne : (σ.symm z0).val ≠ (σ.symm z1).val := fun hv => hne01 (Fin.ext hv)
      by_cases hmod : (σ.symm z0).val % 2 = 1
      · have hb : b = true := by simp [b, hmod]
        simp only [ρ, sw, hb, ↓reduceIte, Perm.mul_apply, hsw_inv,
          Equiv.swap_apply_right, swapPairZero_inv]
        dsimp only [z0]
        rw [swapPairZero_z0]
        have : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z1 := Fin.ext (by dsimp [k]; omega)
        rw [this]; exact σ.apply_symm_apply z1
      · have hb : b = false := by simp [b, hmod]
        simp only [ρ, sw, hb, Bool.false_eq_true, ↓reduceIte, inv_one, Perm.mul_apply,
          Perm.one_apply, swapPairZero_inv]
        dsimp only [z1]
        rw [swapPairZero_z1]
        have : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (m + 1))) = σ.symm z1 := Fin.ext (by dsimp [k]; omega)
        rw [this]; exact σ.apply_symm_apply z1
    -- Conjugate `ρ` by `(finTwoSumEquiv m).symm` to extract `τ : Perm (Fin (2 * m))`!
    let ρ' : Perm (Fin 2 ⊕ Fin (2 * m)) := (finTwoSumEquiv m).symm.permCongr ρ
    have hρ'_inl : ∀ a : Fin 2, ρ' (Sum.inl a) = Sum.inl a := by
      intro a
      fin_cases a
      · have h0 : finTwoSumEquiv m (Sum.inl ⟨0, by omega⟩) = z0 := rfl
        simp only [ρ', Equiv.permCongr_apply, Equiv.symm_symm, h0, hρ0]
        exact (finTwoSumEquiv m).symm_apply_apply (Sum.inl ⟨0, by omega⟩)
      · have h1 : finTwoSumEquiv m (Sum.inl ⟨1, by omega⟩) = z1 := rfl
        simp only [ρ', Equiv.permCongr_apply, Equiv.symm_symm, h1, hρ1]
        exact (finTwoSumEquiv m).symm_apply_apply (Sum.inl ⟨1, by omega⟩)
    have hρ'_inr : ∀ i : Fin (2 * m), ∃ j : Fin (2 * m), ρ' (Sum.inr i) = Sum.inr j := by
      intro i
      cases h : ρ' (Sum.inr i) with
      | inl a =>
        have h1 : ρ' (Sum.inr i) = ρ' (Sum.inl a) := h.trans (hρ'_inl a).symm
        exact nomatch (ρ'.injective h1)
      | inr j => exact ⟨j, rfl⟩
    have hρ'i_inr : ∀ i : Fin (2 * m), ∃ j : Fin (2 * m), ρ'.symm (Sum.inr i) = Sum.inr j := by
      intro i
      cases h : ρ'.symm (Sum.inr i) with
      | inl a =>
        have h1 : (Sum.inr i : Fin 2 ⊕ Fin (2 * m)) = Sum.inl a := by
          rw [← ρ'.apply_symm_apply (Sum.inr i), h, hρ'_inl a]
        exact nomatch h1
      | inr j => exact ⟨j, rfl⟩
    let τ : Perm (Fin (2 * m)) :=
      { toFun := fun i => (hρ'_inr i).choose
        invFun := fun i => (hρ'i_inr i).choose
        left_inv := fun i => by
          apply Sum.inr.inj
          rw [← (hρ'i_inr _).choose_spec, ← (hρ'_inr i).choose_spec, ρ'.symm_apply_apply]
        right_inv := fun i => by
          apply Sum.inr.inj
          rw [← (hρ'_inr _).choose_spec, ← (hρ'i_inr i).choose_spec, ρ'.apply_symm_apply] }
    have hρ'_eq : Equiv.sumCongr (1 : Perm (Fin 2)) τ = ρ' := by
      ext x
      cases x with
      | inl a => simp [hρ'_inl a]
      | inr i => exact (hρ'_inr i).choose_spec.symm
    have hext_eq : extendPermTwo τ = ρ := by
      rw [extendPermTwo, hρ'_eq]
      ext i; simp [ρ', Equiv.permCongr_apply]
    refine ⟨(k, b, τ), ?_⟩
    dsimp only [build]
    rw [hext_eq]
    change (σ * (swapPairZero k)⁻¹ * sw⁻¹) * sw * swapPairZero k = σ
    group
  have hterm_build : ∀ (k : Fin (m + 1)) (b : Bool) (τ : Perm (Fin (2 * m))),
      ((Perm.sign (build (k, b, τ)) : ℤ) : ℝ) *
        ∏ j : Fin (m + 1), M (build (k, b, τ) ⟨2 * j.val, by omega⟩) (build (k, b, τ) ⟨2 * j.val + 1, by omega⟩) =
        c * (((Perm.sign τ : ℤ) : ℝ) *
          ∏ j : Fin m, subTwo M (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩)) := by
    intro k b τ
    have hsign : Perm.sign (build (k, b, τ)) = Perm.sign τ * (if b then (-1 : ℤˣ) else 1) := by
      dsimp only [build]
      rw [map_mul, map_mul, sign_extendPermTwo, sign_swapPairZero, mul_one]
      cases b <;> simp [Perm.sign_swap hz01]
    let f : Fin (m + 1) → ℝ := fun j =>
      M (build (k, b, τ) ⟨2 * j.val, by omega⟩) (build (k, b, τ) ⟨2 * j.val + 1, by omega⟩)
    have hprod_eq : ∏ j : Fin (m + 1), f j =
        f k * ∏ j : Fin m, subTwo M (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩) := by
      rw [← Equiv.prod_comp (Equiv.swap (0 : Fin (m + 1)) k) f, Fin.prod_univ_succ]
      simp only [Equiv.swap_apply_left]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsw_fix : ∀ x : Fin (2 * m),
          (if b then Equiv.swap z0 z1 else (1 : Perm (Fin (2 * (m + 1))))) (shiftTwo x) = shiftTwo x := by
        intro x; cases b
        · simp
        · exact Equiv.swap_apply_of_ne_of_ne
            (fun h => by have hv := congrArg Fin.val h; simp [shiftTwo, z0] at hv)
            (fun h => by have hv := congrArg Fin.val h; simp [shiftTwo, z1] at hv)
      dsimp only [f, build, subTwo, Matrix.of_apply]
      simp only [Perm.mul_apply, swapPairZero_other_even, swapPairZero_other_odd, hsw_fix,
        extendPermTwo_shiftTwo]
    have hfk : f k = if b then -c else c := by
      obtain ⟨hA, hB⟩ := hbuild_01 k b τ
      dsimp only [f]
      rw [hA, hB]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, z0, z1, h01, h10]
    rw [hsign, hprod_eq, hfk]
    cases b <;> simp <;> ring
  unfold pfaffian
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => hzero_outside σ hσ)]
  have hsum_S : ∑ σ ∈ S, ((Perm.sign σ : ℤ) : ℝ) *
        ∏ j : Fin (m + 1), M (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) =
      ∑ x : Fin (m + 1) × Bool × Perm (Fin (2 * m)),
        ((Perm.sign (build x) : ℤ) : ℝ) *
          ∏ j : Fin (m + 1), M (build x ⟨2 * j.val, by omega⟩) (build x ⟨2 * j.val + 1, by omega⟩) := by
    symm
    refine Finset.sum_nbij build (fun x _ => hbuild_mem x)
      (fun x _ y _ h => hbuild_inj h)
      (fun σ hσ => by
        obtain ⟨x, hx⟩ := hbuild_surj σ (Finset.mem_coe.mp hσ)
        exact ⟨x, Finset.mem_univ x, hx⟩)
      (fun _ _ => rfl)
  rw [hsum_S]
  have hsum_eval : ∑ x : Fin (m + 1) × Bool × Perm (Fin (2 * m)),
        ((Perm.sign (build x) : ℤ) : ℝ) *
          ∏ j : Fin (m + 1), M (build x ⟨2 * j.val, by omega⟩) (build x ⟨2 * j.val + 1, by omega⟩) =
      (2 * ((m : ℝ) + 1)) * (c * ∑ τ : Perm (Fin (2 * m)),
        ((Perm.sign τ : ℤ) : ℝ) *
          ∏ j : Fin m, subTwo M (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩)) := by
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (k : Fin (m + 1)) (b : Bool),
        ∑ τ : Perm (Fin (2 * m)),
          ((Perm.sign (build (k, b, τ)) : ℤ) : ℝ) *
            ∏ j : Fin (m + 1), M (build (k, b, τ) ⟨2 * j.val, by omega⟩) (build (k, b, τ) ⟨2 * j.val + 1, by omega⟩) =
        c * ∑ τ : Perm (Fin (2 * m)),
          ((Perm.sign τ : ℤ) : ℝ) *
            ∏ j : Fin m, subTwo M (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩) := by
      intro k b
      simp_rw [hterm_build k b, ← Finset.mul_sum]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsum_eval]
  have hne : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Congruence preserving both `pfaffian` and `det` that clears rows/cols `2..2m+1` against `0, 1`. -/
lemma pfaffian_clear_rows {m : ℕ} (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
    (hskew : ∀ i j, M j i = -M i j) (hc : M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) :
    ∃ N : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
      (∀ i j, N j i = -N i j) ∧
      N ⟨0, by omega⟩ ⟨1, by omega⟩ = M ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (∀ j : Fin (2 * m), N ⟨0, by omega⟩ (shiftTwo j) = 0 ∧ N ⟨1, by omega⟩ (shiftTwo j) = 0) ∧
      pfaffian N = pfaffian M ∧ N.det = M.det := by
  let c := M ⟨0, by omega⟩ ⟨1, by omega⟩
  let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let z1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  suffices hstep : ∀ r : ℕ, r ≤ 2 * m →
      ∃ N : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
        (∀ i j, N j i = -N i j) ∧
        N z0 z1 = c ∧
        (∀ j : Fin (2 * m), j.val < r → N z0 (shiftTwo j) = 0 ∧ N z1 (shiftTwo j) = 0) ∧
        pfaffian N = pfaffian M ∧ N.det = M.det by
    obtain ⟨N, hNs, hN01, hNz, hNpf, hNdet⟩ := hstep (2 * m) le_rfl
    exact ⟨N, hNs, hN01, fun j => hNz j j.isLt, hNpf, hNdet⟩
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨M, hskew, rfl, fun j hj => (Nat.not_lt_zero _ hj).elim, rfl, rfl⟩
  | succ r ih =>
    intro hr
    obtain ⟨N, hNs, hN01, hNz, hNpf, hNdet⟩ := ih (by omega)
    let b : Fin (2 * (m + 1)) := shiftTwo ⟨r, by omega⟩
    have h0b : z0 ≠ b := fun h => by have hv := congrArg Fin.val h; simp [z0, b, shiftTwo] at hv
    have h1b : z1 ≠ b := fun h => by have hv := congrArg Fin.val h; simp [z1, b, shiftTwo] at hv
    let N1 := elemAddMat z0 b (-(N b z1 / c)) * N * (elemAddMat z0 b (-(N b z1 / c)))ᵀ
    have hN1_eq : N1 = Matrix.of fun i j =>
        if i = b then (if j = b then 0 else N b j + -(N b z1 / c) * N z0 j)
        else (if j = b then N i b + -(N b z1 / c) * N i z0 else N i j) :=
      elemAddMat_mul_mul_transpose N hNs h0b (-(N b z1 / c))
    have hN1s : ∀ i j, N1 j i = -N1 i j := elemAdd_skew N hNs z0 b _
    have hN1_01 : N1 z0 z1 = c := by rw [hN1_eq]; simp only [Matrix.of_apply, h0b, h1b, ↓reduceIte, hN01]
    have hN1_b1 : N1 b z1 = 0 := by
      rw [hN1_eq]; simp only [Matrix.of_apply, ↓reduceIte, h1b, h1b.symm, hN01, neg_mul]
      rw [div_mul_cancel₀ _ hc]; ring
    have hN1_pf : pfaffian N1 = pfaffian N := pfaffian_elemAdd N hNs h0b _
    have hN1_det : N1.det = N.det := by
      simp [N1, Matrix.det_mul, Matrix.det_transpose, det_elemAddMat h0b]
    have hN1_prev : ∀ j : Fin (2 * m), j.val < r → N1 z0 (shiftTwo j) = 0 ∧ N1 z1 (shiftTwo j) = 0 := by
      intro j hj
      have hjb : shiftTwo j ≠ b := fun h => by
        have hv := congrArg Fin.val h; simp [b, shiftTwo] at hv; omega
      rw [hN1_eq]; simp only [Matrix.of_apply, h0b, h1b, hjb, ↓reduceIte, (hNz j hj).1, (hNz j hj).2, and_self]
    let N2 := elemAddMat z1 b (N1 b z0 / c) * N1 * (elemAddMat z1 b (N1 b z0 / c))ᵀ
    have hN2_eq : N2 = Matrix.of fun i j =>
        if i = b then (if j = b then 0 else N1 b j + (N1 b z0 / c) * N1 z1 j)
        else (if j = b then N1 i b + (N1 b z0 / c) * N1 i z1 else N1 i j) :=
      elemAddMat_mul_mul_transpose N1 hN1s h1b (N1 b z0 / c)
    have hN2s : ∀ i j, N2 j i = -N2 i j := elemAdd_skew N1 hN1s z1 b _
    have hN2_01 : N2 z0 z1 = c := by rw [hN2_eq]; simp only [Matrix.of_apply, h0b, h1b, ↓reduceIte, hN1_01]
    have hN2_b0 : N2 b z0 = 0 := by
      rw [hN2_eq]; simp only [Matrix.of_apply, ↓reduceIte, h0b, h0b.symm]
      have h10 : N1 z1 z0 = -c := by rw [hN1s, hN1_01]
      rw [h10, mul_neg, div_mul_cancel₀ _ hc]; ring
    have hN2_b1 : N2 b z1 = 0 := by
      rw [hN2_eq]; simp only [Matrix.of_apply, ↓reduceIte, h1b, h1b.symm, hN1_b1]
      have h11 : N1 z1 z1 = 0 := by linarith [hN1s z1 z1]
      rw [h11, mul_zero, add_zero]
    have hN2_pf : pfaffian N2 = pfaffian M := by rw [pfaffian_elemAdd N1 hN1s h1b, hN1_pf, hNpf]
    have hN2_det : N2.det = M.det := by
      simp [N2, Matrix.det_mul, Matrix.det_transpose, det_elemAddMat h1b, hN1_det, hNdet]
    refine ⟨N2, hN2s, hN2_01, fun j hj => ?_, hN2_pf, hN2_det⟩
    rcases (by omega : j.val < r ∨ j.val = r) with hlt | heq
    · have hjb : shiftTwo j ≠ b := fun h => by
        have hv := congrArg Fin.val h; simp [b, shiftTwo] at hv; omega
      rw [hN2_eq]; simp only [Matrix.of_apply, h0b, h1b, hjb, ↓reduceIte, (hN1_prev j hlt).1, (hN1_prev j hlt).2, and_self]
    · have hjb : shiftTwo j = b := Fin.ext (by simp [b, shiftTwo, heq])
      rw [hjb]
      exact ⟨by rw [hN2s, hN2_b0, neg_zero], by rw [hN2s, hN2_b1, neg_zero]⟩

lemma det_block_zero {m : ℕ} (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
    (c : ℝ) (h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = c)
    (h10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = -c)
    (h00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (h11 : M ⟨1, by omega⟩ ⟨1, by omega⟩ = 0)
    (h0j : ∀ j : Fin (2 * m), M ⟨0, by omega⟩ (shiftTwo j) = 0)
    (hj0 : ∀ j : Fin (2 * m), M (shiftTwo j) ⟨0, by omega⟩ = 0)
    (h1j : ∀ j : Fin (2 * m), M ⟨1, by omega⟩ (shiftTwo j) = 0)
    (hj1 : ∀ j : Fin (2 * m), M (shiftTwo j) ⟨1, by omega⟩ = 0) :
    M.det = c ^ 2 * (subTwo M).det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, c; -c, 0]
  have hblk : M.submatrix (finTwoSumEquiv m) (finTwoSumEquiv m) = Matrix.fromBlocks A 0 0 (subTwo M) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j
        · exact h00
        · exact h01
        · exact h10
        · exact h11
      | inr j =>
        fin_cases i
        · exact h0j j
        · exact h1j j
    | inr i =>
      cases y with
      | inl j =>
        fin_cases j
        · exact hj0 i
        · exact hj1 i
      | inr j => rfl
  have hdet_eq : M.det = (M.submatrix (finTwoSumEquiv m) (finTwoSumEquiv m)).det :=
    (Matrix.det_reindex_self (finTwoSumEquiv m).symm M).symm
  rw [hdet_eq, hblk, Matrix.det_fromBlocks_zero₁₂]
  have hdetA : A.det = c ^ 2 := by simp [A, Matrix.det_fin_two]; ring
  rw [hdetA]

theorem pfaffian_sq_eq_det : ∀ {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (∀ i j, M j i = -M i j) → (pfaffian M) ^ 2 = M.det := by
  intro m
  induction m with
  | zero =>
    intro M _
    haveI : IsEmpty (Fin (2 * 0)) := ⟨fun x => by have := x.isLt; omega⟩
    rw [pfaffian_zero, one_pow, Matrix.det_isEmpty]
  | succ m ih =>
    intro M hskew
    by_cases hall : ∀ i j, M i j = 0
    · have hM0 : M = 0 := by ext i j; exact hall i j
      subst hM0
      have hpf0 : pfaffian (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ) = 0 := by
        unfold pfaffian
        have h0 : ∀ σ : Perm (Fin (2 * (m + 1))),
            ∏ k : Fin (m + 1), (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
              (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) = 0 := fun σ =>
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) rfl
        simp
      rw [hpf0, zero_pow two_ne_zero, Matrix.det_zero]
    · push Not at hall
      obtain ⟨a, b, hab_nz⟩ := hall
      have hdiag : ∀ x, M x x = 0 := fun x => by linarith [hskew x x]
      have hab : a ≠ b := fun h => hab_nz (by rw [h, hdiag])
      let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
      let z1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
      let τ1 : Perm (Fin (2 * (m + 1))) := Equiv.swap z0 a
      let b' := τ1.symm b
      have hb'0 : b' ≠ z0 := fun h => hab (by
        have := congrArg τ1 h
        simp only [b', Equiv.apply_symm_apply, τ1, Equiv.swap_apply_left] at this
        exact this.symm)
      let τ : Perm (Fin (2 * (m + 1))) := τ1 * Equiv.swap z1 b'
      have hτ0 : τ z0 = a := by
        have h01 : z0 ≠ z1 := fun h => by have hv := congrArg Fin.val h; simp [z0, z1] at hv
        simp only [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hb'0.symm, τ1, Equiv.swap_apply_left]
      have hτ1 : τ z1 = b := by
        simp only [τ, Perm.mul_apply, Equiv.swap_apply_left, b', Equiv.apply_symm_apply]
      let M1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := Matrix.of fun i j => M (τ i) (τ j)
      have hM1_skew : ∀ i j, M1 j i = -M1 i j := fun i j => hskew (τ i) (τ j)
      have hM1_01 : M1 z0 z1 ≠ 0 := by simpa [M1, hτ0, hτ1] using hab_nz
      have hpf1 : (pfaffian M1) ^ 2 = (pfaffian M) ^ 2 := by
        rw [pfaffian_reindex M τ, mul_pow]
        have hsq : ((Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
        rw [hsq, one_mul]
      have hdet1 : M1.det = M.det := Matrix.det_reindex_self τ.symm M
      obtain ⟨N, hNs, hN01, hNz, hNpf, hNdet⟩ := pfaffian_clear_rows M1 hM1_skew hM1_01
      have hNd : ∀ x, N x x = 0 := fun x => by linarith [hNs x x]
      have hpfN := pfaffian_block_zero N (M1 z0 z1) hN01
        (by rw [hNs, hN01]) (fun j => (hNz j).1) (fun j => by rw [hNs, (hNz j).1, neg_zero])
      have hdetN := det_block_zero N (M1 z0 z1) hN01
        (by rw [hNs, hN01]) (hNd z0) (hNd z1)
        (fun j => (hNz j).1) (fun j => by rw [hNs, (hNz j).1, neg_zero])
        (fun j => (hNz j).2) (fun j => by rw [hNs, (hNz j).2, neg_zero])
      have hsub_skew : ∀ i j, subTwo N j i = -subTwo N i j := fun i j => hNs _ _
      rw [← hpf1, ← hdet1, ← hNpf, ← hNdet, hpfN, hdetN, mul_pow, ih (subTwo N) hsub_skew]

/-- The `2m × 2m` upper-triangular sign matrix `K_{i,j} = sgn(j - i)`. -/
def signMat (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j => if i < j then 1 else if j < i then -1 else 0

lemma signMat_skew (m : ℕ) (i j : Fin (2 * m)) : signMat m j i = -signMat m i j := by
  simp only [signMat, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

theorem pfaffian_signMat (m : ℕ) : pfaffian (signMat m) = 1 := by
  induction m with
  | zero => exact pfaffian_zero _
  | succ m ih =>
    let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let z1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    suffices hstep : ∀ r : ℕ, r ≤ 2 * m →
        ∃ N : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
          (∀ i j, N j i = -N i j) ∧
          N z0 z1 = 1 ∧
          (∀ j : Fin (2 * m), N z0 (shiftTwo j) = if j.val < r then 0 else 1) ∧
          (∀ j : Fin (2 * m), N z1 (shiftTwo j) = if j.val < r then 0 else 1) ∧
          subTwo N = signMat m ∧
          pfaffian N = pfaffian (signMat (m + 1)) by
      obtain ⟨N, hNs, hN01, hN0, _, hNsub, hNpf⟩ := hstep (2 * m) le_rfl
      have hblk := pfaffian_block_zero N 1 hN01 (by rw [hNs, hN01])
        (fun j => by have h := hN0 j; simp only [j.isLt, ↓reduceIte] at h; exact h)
        (fun j => by rw [hNs]; have h := hN0 j; simp only [j.isLt, ↓reduceIte] at h; rw [h, neg_zero])
      rw [← hNpf, hblk, hNsub, one_mul, ih]
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨signMat (m + 1), signMat_skew (m + 1), ?_, ?_, ?_, ?_, rfl⟩
      · dsimp only [signMat, Matrix.of_apply, z0, z1]
        have h01 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
        simp only [h01, ↓reduceIte]
      · intro j
        dsimp only [signMat, Matrix.of_apply, z0, shiftTwo]
        have hlt : (⟨0, by omega⟩ : Fin (2 * (m + 1))) < ⟨j.val + 2, by omega⟩ := by simp [Fin.lt_def]
        simp only [hlt, Nat.not_lt_zero, ↓reduceIte]
      · intro j
        dsimp only [signMat, Matrix.of_apply, z1, shiftTwo]
        have hlt : (⟨1, by omega⟩ : Fin (2 * (m + 1))) < ⟨j.val + 2, by omega⟩ := by simp [Fin.lt_def]
        simp only [hlt, Nat.not_lt_zero, ↓reduceIte]
      · ext i j
        dsimp only [subTwo, signMat, Matrix.of_apply, shiftTwo]
        have hiff : (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 1))) < ⟨j.val + 2, by omega⟩ ↔ i < j := by
          change i.val + 2 < j.val + 2 ↔ i.val < j.val; omega
        have hiff2 : (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1))) < ⟨i.val + 2, by omega⟩ ↔ j < i := by
          change j.val + 2 < i.val + 2 ↔ j.val < i.val; omega
        simp only [hiff, hiff2]
    | succ r ihr =>
      intro hr
      obtain ⟨N, hNs, hN01, hN0, hN1, hNsub, hNpf⟩ := ihr (by omega)
      let b : Fin (2 * (m + 1)) := shiftTwo ⟨r, by omega⟩
      have h0b : z0 ≠ b := fun h => by have hv := congrArg Fin.val h; simp [z0, b, shiftTwo] at hv
      have h1b : z1 ≠ b := fun h => by have hv := congrArg Fin.val h; simp [z1, b, shiftTwo] at hv
      let N1 := elemAddMat z0 b 1 * N * (elemAddMat z0 b 1)ᵀ
      have hN1_eq : N1 = Matrix.of fun i j =>
          if i = b then (if j = b then 0 else N b j + 1 * N z0 j)
          else (if j = b then N i b + 1 * N i z0 else N i j) :=
        elemAddMat_mul_mul_transpose N hNs h0b 1
      have hN1s : ∀ i j, N1 j i = -N1 i j := elemAdd_skew N hNs z0 b 1
      let N2 := elemAddMat z1 b (-1) * N1 * (elemAddMat z1 b (-1))ᵀ
      have hN2_eq : N2 = Matrix.of fun i j =>
          if i = b then (if j = b then 0 else N1 b j + (-1) * N1 z1 j)
          else (if j = b then N1 i b + (-1) * N1 i z1 else N1 i j) :=
        elemAddMat_mul_mul_transpose N1 hN1s h1b (-1)
      have hN2s : ∀ i j, N2 j i = -N2 i j := elemAdd_skew N1 hN1s z1 b (-1)
      have hNb0 : N b z0 = -1 := by rw [hNs, hN0 ⟨r, by omega⟩]; simp
      have hNb1 : N b z1 = -1 := by rw [hNs, hN1 ⟨r, by omega⟩]; simp
      have hN1_01 : N1 z0 z1 = 1 := by rw [hN1_eq]; simp only [Matrix.of_apply, h0b, h1b, ↓reduceIte, hN01]
      have hN1_b0 : N1 b z0 = -1 := by
        rw [hN1_eq]; simp only [Matrix.of_apply, ↓reduceIte, h0b, h0b.symm, hNb0,
          show N z0 z0 = 0 by linarith [hNs z0 z0]]
        ring
      have hN1_b1 : N1 b z1 = 0 := by
        rw [hN1_eq]; simp only [Matrix.of_apply, ↓reduceIte, h1b, h1b.symm, hNb1, hN01]; ring
      have hN1_0s : ∀ j : Fin (2 * m), N1 z0 (shiftTwo j) = if j.val ≤ r then (if j.val = r then 1 else 0) else 1 := by
        intro j
        by_cases hjb : shiftTwo j = b
        · rw [hjb, hN1s, hN1_b0]
          have hjr : j.val = r := by have hv := congrArg Fin.val hjb; simp [b, shiftTwo] at hv; exact hv
          simp [hjr]
        · rw [hN1_eq]; simp only [Matrix.of_apply, h0b, hjb, ↓reduceIte, hN0 j]
          have hjr : j.val ≠ r := fun h => hjb (Fin.ext (by simp [b, shiftTwo, h]))
          by_cases hlt : j.val < r
          · simp [hlt, hlt.le, hjr]
          · simp [hlt, show ¬ j.val ≤ r by omega]
      have hN1_1s : ∀ j : Fin (2 * m), N1 z1 (shiftTwo j) = if j.val < r + 1 then 0 else 1 := by
        intro j
        by_cases hjb : shiftTwo j = b
        · rw [hjb, hN1s, hN1_b1]
          have hjr : j.val = r := by have hv := congrArg Fin.val hjb; simp [b, shiftTwo] at hv; exact hv
          simp [hjr]
        · rw [hN1_eq]; simp only [Matrix.of_apply, h1b, hjb, ↓reduceIte, hN1 j]
          have hjr : j.val ≠ r := fun h => hjb (Fin.ext (by simp [b, shiftTwo, h]))
          have hiff : j.val < r + 1 ↔ j.val < r := by omega
          simp [hiff]
      refine ⟨N2, hN2s, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hN2_eq]; simp only [Matrix.of_apply, h0b, h1b, ↓reduceIte, hN1_01]
      · intro j
        by_cases hjb : shiftTwo j = b
        · have hjr : j.val = r := by have hv := congrArg Fin.val hjb; simp [b, shiftTwo] at hv; exact hv
          rw [hjb, hN2s, hN2_eq]; simp only [Matrix.of_apply, ↓reduceIte, h0b, h0b.symm, hN1_b0, hjr,
            lt_add_iff_pos_right, zero_lt_one]
          have h10 : N1 z1 z0 = -1 := by rw [hN1s, hN1_01]
          rw [h10]; ring
        · have hjr : j.val ≠ r := fun h => hjb (Fin.ext (by simp [b, shiftTwo, h]))
          rw [hN2_eq]; simp only [Matrix.of_apply, h0b, hjb, ↓reduceIte, hN1_0s j]
          by_cases hlt : j.val < r
          · simp [hlt, hlt.le, hjr, show j.val < r + 1 by omega]
          · simp [show ¬ j.val ≤ r by omega, show ¬ j.val < r + 1 by omega]
      · intro j
        by_cases hjb : shiftTwo j = b
        · have hjr : j.val = r := by have hv := congrArg Fin.val hjb; simp [b, shiftTwo] at hv; exact hv
          rw [hjb, hN2s, hN2_eq]; simp only [Matrix.of_apply, ↓reduceIte, h1b, h1b.symm, hN1_b1, hjr,
            lt_add_iff_pos_right, zero_lt_one]
          have h11 : N1 z1 z1 = 0 := by linarith [hN1s z1 z1]
          rw [h11]; ring
        · rw [hN2_eq]; simp only [Matrix.of_apply, h1b, hjb, ↓reduceIte, hN1_1s j]
      · ext i j
        have hij_orig : N (shiftTwo i) (shiftTwo j) = signMat m i j := by
          have := congrArg (fun X : Matrix _ _ _ => X i j) hNsub
          simpa [subTwo] using this
        have hN1_ij : N1 (shiftTwo i) (shiftTwo j) =
            N (shiftTwo i) (shiftTwo j) +
            (if shiftTwo i = b then (if shiftTwo j = b then 0 else N z0 (shiftTwo j)) else 0) +
            (if shiftTwo j = b then (if shiftTwo i = b then 0 else N (shiftTwo i) z0) else 0) := by
          rw [hN1_eq]; simp only [Matrix.of_apply, one_mul]
          by_cases hib : shiftTwo i = b <;> by_cases hjb : shiftTwo j = b
          · rw [hib, hjb]; simp [show N b b = 0 by linarith [hNs b b]]
          · simp [hib, hjb]
          · simp [hib, hjb]
          · simp [hib, hjb]
        rw [subTwo, Matrix.of_apply, hN2_eq]; simp only [Matrix.of_apply, neg_one_mul]
        by_cases hib : shiftTwo i = b <;> by_cases hjb : shiftTwo j = b
        · have hij : i = j := Fin.ext (by
            have hv := congrArg Fin.val (hib.trans hjb.symm); simp [shiftTwo] at hv; exact hv)
          subst hij; simp [hib, signMat]
        · simp only [if_pos hib, if_neg hjb]
          rw [← hib, hN1_ij, hN1_1s j]
          simp only [if_pos hib, if_neg hjb, add_zero]
          have hjb_ne : j.val ≠ r := fun h => hjb (Fin.ext (by simp [b, shiftTwo, h]))
          have h10 : N z0 (shiftTwo j) = if j.val < r + 1 then 0 else 1 := by
            rw [hN0 j]; have hiff : j.val < r + 1 ↔ j.val < r := by omega
            simp only [hiff]
          rw [h10, hij_orig]; ring
        · simp only [if_neg hib, if_pos hjb]
          rw [← hjb, hN1_ij, hN1s z1 (shiftTwo i), hN1_1s i]
          simp only [if_neg hib, if_pos hjb, add_zero, zero_add]
          have hib_ne : i.val ≠ r := fun h => hib (Fin.ext (by simp [b, shiftTwo, h]))
          have h10 : N (shiftTwo i) z0 = -(if i.val < r + 1 then 0 else 1) := by
            rw [hNs, hN0 i]; have hiff : i.val < r + 1 ↔ i.val < r := by omega
            simp only [hiff]
          rw [h10, hij_orig]; ring
        · simp only [if_neg hib, if_neg hjb]
          rw [hN1_ij]; simp only [if_neg hib, if_neg hjb, add_zero, hij_orig]
      · rw [pfaffian_elemAdd N1 hN1s h1b, pfaffian_elemAdd N hNs h0b, hNpf]

/-! ### Shared block determinant helper and Toeplitz-plus-Hankel reductions -/

lemma det_fromBlocks_skew {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) B (-Bᵀ) 0).det = (B.det) ^ 2 := by
  let sw : Perm (Fin n ⊕ Fin n) := Equiv.sumComm (Fin n) (Fin n)
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 1 0
  have hP_mul : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) B (-Bᵀ) 0 * P =
      Matrix.fromBlocks B 0 0 (-Bᵀ) := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hdetP : P.det = (-1 : ℝ) ^ n := by
    have hPe : P = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).submatrix sw id := by
      ext x y; cases x <;> cases y <;> simp [P, sw, Matrix.one_apply, eq_comm]
    rw [hPe, Matrix.det_permute, Matrix.det_one, mul_one]
    have hsw_prod : ∀ k : ℕ, k ≤ n →
        ∃ p : Perm (Fin n ⊕ Fin n),
          (∀ j : Fin n, j.val < k → p (Sum.inl j) = Sum.inr j ∧ p (Sum.inr j) = Sum.inl j) ∧
          (∀ j : Fin n, k ≤ j.val → p (Sum.inl j) = Sum.inl j ∧ p (Sum.inr j) = Sum.inr j) ∧
          ((Perm.sign p : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨1, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => ⟨rfl, rfl⟩, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨p, hin, hout, hsg⟩ := ih (by omega)
        let a : Fin n := ⟨k, by omega⟩
        refine ⟨Equiv.swap (Sum.inl a) (Sum.inr a) * p, ?_, ?_, ?_⟩
        · intro j hj
          rw [Perm.mul_apply, Perm.mul_apply]
          by_cases hjk : j.val < k
          · have hja : j ≠ a := fun h => by have := congrArg Fin.val h; simp [a] at this; omega
            rw [(hin j hjk).1, (hin j hjk).2]
            constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;> simp [hja]
          · have hja : j = a := Fin.ext (by simp [a]; omega)
            subst hja
            rw [(hout a (by simp [a])).1, (hout a (by simp [a])).2]; simp
        · intro j hj
          have hja : j ≠ a := fun h => by have := congrArg Fin.val h; simp [a] at this; omega
          rw [Perm.mul_apply, Perm.mul_apply, (hout j (by omega)).1, (hout j (by omega)).2]
          constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;> simp [hja]
        · rw [map_mul, Perm.sign_swap (by simp : (Sum.inl a : Fin n ⊕ Fin n) ≠ Sum.inr a),
            Units.val_mul, Int.cast_mul, hsg, pow_succ]
          simp
    obtain ⟨p, hin, _, hsg⟩ := hsw_prod n le_rfl
    have hsw_eq : sw = p := by
      ext x; cases x with
      | inl j => exact (hin j j.isLt).1.symm
      | inr j => exact (hin j j.isLt).2.symm
    rw [hsw_eq, hsg]
  have hdet_mul := congrArg Matrix.det hP_mul
  rw [Matrix.det_mul, hdetP, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_transpose,
    Fintype.card_fin] at hdet_mul
  have hne : (-1 : ℝ) ^ n ≠ 0 := by simp
  apply mul_right_cancel₀ hne
  rw [hdet_mul]; ring

lemma det_orth_conj {n : ℕ} (U : Matrix (Fin n ⊕ Fin n) (Fin (2 * n)) ℝ)
    (hU : U * Uᵀ = 1) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (U * A * Uᵀ).det = A.det := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun r => ⟨r.val, by omega⟩) (fun r => ⟨n + r.val, by omega⟩)
      invFun := fun i => if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - n, by omega⟩
      left_inv := fun x => by cases x with
        | inl r => simp [r.isLt]
        | inr r => simp [show ¬ n + r.val < n by omega]
      right_inv := fun i => by
        by_cases h : i.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  let U' : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := U.submatrix e.symm id
  have hU'_orth : (U'.det) ^ 2 = 1 := by
    have h1 : U' * U'ᵀ = 1 := by
      ext i j
      have h := congrArg (fun X : Matrix _ _ _ => X (e.symm i) (e.symm j)) hU
      simpa [U', Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h2
    exact h2
  have h1 : (U * A * Uᵀ).submatrix e.symm e.symm = U' * A * U'ᵀ := by
    ext i j; simp [U', Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Matrix.det_reindex_self e (U * A * Uᵀ)]
  change ((U * A * Uᵀ).submatrix e.symm e.symm).det = A.det
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show U'.det * A.det * U'.det = (U'.det) ^ 2 * A.det by ring, hU'_orth, one_mul]

/-- Case I (even `N = 2m`) Toeplitz + Hankel matrix `a(j - k) + a(j + k + 1)`. -/
def Mplus (a : ℤ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => a ((j.val : ℤ) - (k.val : ℤ)) + a ((j.val : ℤ) + (k.val : ℤ) + 1)

/-- Case III (odd `N = 2m + 1`) Toeplitz - Hankel matrix `a(j - k) - a(j + k + 2)`. -/
def Mminus (a : ℤ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => a ((j.val : ℤ) - (k.val : ℤ)) - a ((j.val : ℤ) + (k.val : ℤ) + 2)

/-- Even `2m × 2m` skew-symmetric `erfS` matrix `(A_even m)_{i, j} = erfS (j - i)`. -/
noncomputable def skewEven (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j => erfS ((j.val : ℝ) - (i.val : ℝ))

/-- Odd `(2m + 2) × (2m + 2)` bordered skew-symmetric `erfS` matrix. -/
noncomputable def skewOdd (m : ℕ) : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun i j =>
    if i.val < 2 * m + 1 then
      (if j.val < 2 * m + 1 then erfS ((j.val : ℝ) - (i.val : ℝ)) else 1)
    else
      (if j.val < 2 * m + 1 then -1 else 0)

lemma erfS_int_succ_sub (k : ℤ) :
    erfS (((k + 1 : ℤ) : ℝ)) - erfS ((k : ℝ)) = ghatZ k + ghatZ (k + 1) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have h1 := dCoeff_eq_erfS_sub k
    have h2 := ghat_add_succ k
    simp only [ghatZ, Int.natAbs_natCast]
    have h3 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [h3]; push_cast at h1 ⊢; linarith
  · let p : ℕ := (-1 - k).toNat
    have hkp : k = -((p : ℤ) + 1) := by omega
    have hkp1 : k + 1 = -(p : ℤ) := by omega
    rw [hkp1, hkp]
    simp only [ghatZ, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, erfS_neg]
    have ha1 : (-((p : ℤ) + 1)).natAbs = p + 1 := by omega
    have ha2 : (-(p : ℤ)).natAbs = p := by omega
    rw [ha1, ha2]
    have h1 := dCoeff_eq_erfS_sub p
    have h2 := ghat_add_succ p
    linarith

lemma ghatZ_neg (k : ℤ) : ghatZ (-k) = ghatZ k := by
  simp [ghatZ]

lemma sum_ite_val_mul (n a : ℕ) (ha : a < n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if j.val = a then c else 0) * f j = c * f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j _ hne; have : j.val ≠ a := fun h => hne (Fin.ext h); simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_mul_ite_val (n a : ℕ) (ha : a < n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j * (if j.val = a then c else 0) = f ⟨a, ha⟩ * c := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j _ hne; have : j.val ≠ a := fun h => hne (Fin.ext h); simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma det_skewEven_eq_Mplus_sq (m : ℕ) :
    (skewEven m).det = ((Mplus ghatZ m).det) ^ 2 := by
  let s2 : ℝ := √2
  have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  let U : Matrix (Fin m ⊕ Fin m) (Fin (2 * m)) ℝ := Matrix.of fun row j =>
    match row with
    | Sum.inl r =>
        (if j.val = m + r.val then 1 / s2 else 0) + (if j.val = m - 1 - r.val then 1 / s2 else 0)
    | Sum.inr s =>
        (if j.val = m + s.val then 1 / s2 else 0) - (if j.val = m - 1 - s.val then 1 / s2 else 0)
  have hU_orth : U * Uᵀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    cases x with
    | inl r =>
      simp_rw [add_mul, Finset.sum_add_distrib,
        sum_ite_val_mul (2 * m) (m + r.val) (by omega), sum_ite_val_mul (2 * m) (m - 1 - r.val) (by omega)]
      cases y with
      | inl s =>
        simp only [Sum.inl.injEq, Fin.ext_iff]
        by_cases hrs : r.val = s.val
        · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - 1 - s.val by omega,
            show m - 1 - s.val ≠ m + s.val by omega, add_zero, zero_add]
          field_simp; linarith [hs2_sq]
        · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - 1 - s.val by omega,
            show m - 1 - r.val ≠ m + s.val by omega, show m - 1 - r.val ≠ m - 1 - s.val by omega]
      | inr s =>
        simp only [reduceCtorEq, ↓reduceIte]
        by_cases hrs : r.val = s.val
        · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - 1 - s.val by omega,
            show m - 1 - s.val ≠ m + s.val by omega, sub_zero, zero_sub]; ring
        · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - 1 - s.val by omega,
            show m - 1 - r.val ≠ m + s.val by omega, show m - 1 - r.val ≠ m - 1 - s.val by omega]
    | inr r =>
      simp_rw [sub_mul, Finset.sum_sub_distrib,
        sum_ite_val_mul (2 * m) (m + r.val) (by omega), sum_ite_val_mul (2 * m) (m - 1 - r.val) (by omega)]
      cases y with
      | inl s =>
        simp only [reduceCtorEq, ↓reduceIte]
        by_cases hrs : r.val = s.val
        · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - 1 - s.val by omega,
            show m - 1 - s.val ≠ m + s.val by omega, add_zero, zero_add]; ring
        · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - 1 - s.val by omega,
            show m - 1 - r.val ≠ m + s.val by omega, show m - 1 - r.val ≠ m - 1 - s.val by omega]
      | inr s =>
        simp only [Sum.inr.injEq, Fin.ext_iff]
        by_cases hrs : r.val = s.val
        · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - 1 - s.val by omega,
            show m - 1 - s.val ≠ m + s.val by omega, sub_zero, zero_sub]
          field_simp; linarith [hs2_sq]
        · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - 1 - s.val by omega,
            show m - 1 - r.val ≠ m + s.val by omega, show m - 1 - r.val ≠ m - 1 - s.val by omega]
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s =>
    erfS ((s.val : ℝ) - (r.val : ℝ)) + erfS ((r.val : ℝ) + (s.val : ℝ) + 1)
  have hprod : U * skewEven m * Uᵀ = Matrix.fromBlocks 0 B (-Bᵀ) 0 := by
    have hcast_sub : ∀ r : Fin m, ((m - 1 - r.val : ℕ) : ℝ) = (m : ℝ) - 1 - (r.val : ℝ) := fun r => by
      have hr : r.val < m := r.isLt
      have h1 : 1 ≤ m := by omega
      have h2 : r.val ≤ m - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, skewEven, Matrix.of_apply]
    cases x with
    | inl r =>
      simp_rw [add_mul, Finset.sum_add_distrib,
        sum_ite_val_mul (2 * m) (m + r.val) (by omega), sum_ite_val_mul (2 * m) (m - 1 - r.val) (by omega)]
      cases y with
      | inl s =>
        simp_rw [mul_add, Finset.sum_add_distrib,
          sum_mul_ite_val (2 * m) (m + s.val) (by omega), sum_mul_ite_val (2 * m) (m - 1 - s.val) (by omega)]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Nat.cast_add, hcast_sub]
        rw [show ((m : ℝ) + s.val) - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) + r.val) = -((r.val : ℝ) + s.val + 1) by ring,
          show ((m : ℝ) + s.val) - ((m : ℝ) - 1 - r.val) = (r.val : ℝ) + s.val + 1 by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) - 1 - r.val) = -((s.val : ℝ) - r.val) by ring,
          erfS_neg, erfS_neg]; ring
      | inr s =>
        simp_rw [mul_sub, Finset.sum_sub_distrib,
          sum_mul_ite_val (2 * m) (m + s.val) (by omega), sum_mul_ite_val (2 * m) (m - 1 - s.val) (by omega)]
        simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, Nat.cast_add, hcast_sub]
        rw [show ((m : ℝ) + s.val) - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) + r.val) = -((r.val : ℝ) + s.val + 1) by ring,
          show ((m : ℝ) + s.val) - ((m : ℝ) - 1 - r.val) = (r.val : ℝ) + s.val + 1 by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) - 1 - r.val) = -((s.val : ℝ) - r.val) by ring,
          erfS_neg, erfS_neg]
        field_simp; linear_combination -(erfS (↑↑s - ↑↑r) + erfS (↑↑r + ↑↑s + 1)) * hs2_sq
    | inr r =>
      simp_rw [sub_mul, Finset.sum_sub_distrib,
        sum_ite_val_mul (2 * m) (m + r.val) (by omega), sum_ite_val_mul (2 * m) (m - 1 - r.val) (by omega)]
      cases y with
      | inl s =>
        simp_rw [mul_add, Finset.sum_add_distrib,
          sum_mul_ite_val (2 * m) (m + s.val) (by omega), sum_mul_ite_val (2 * m) (m - 1 - s.val) (by omega)]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply, B,
          Matrix.of_apply, Nat.cast_add, hcast_sub]
        rw [show ((m : ℝ) + s.val) - ((m : ℝ) + r.val) = -((r.val : ℝ) - s.val) by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) + r.val) = -((s.val : ℝ) + r.val + 1) by ring,
          show ((m : ℝ) + s.val) - ((m : ℝ) - 1 - r.val) = (s.val : ℝ) + r.val + 1 by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) - 1 - r.val) = (r.val : ℝ) - s.val by ring,
          erfS_neg, erfS_neg]
        field_simp; linear_combination (erfS (↑↑r - ↑↑s) + erfS (↑↑s + ↑↑r + 1)) * hs2_sq
      | inr s =>
        simp_rw [mul_sub, Finset.sum_sub_distrib,
          sum_mul_ite_val (2 * m) (m + s.val) (by omega), sum_mul_ite_val (2 * m) (m - 1 - s.val) (by omega)]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Nat.cast_add, hcast_sub]
        rw [show ((m : ℝ) + s.val) - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) + r.val) = -((r.val : ℝ) + s.val + 1) by ring,
          show ((m : ℝ) + s.val) - ((m : ℝ) - 1 - r.val) = (r.val : ℝ) + s.val + 1 by ring,
          show ((m : ℝ) - 1 - s.val) - ((m : ℝ) - 1 - r.val) = -((s.val : ℝ) - r.val) by ring,
          erfS_neg, erfS_neg]; ring
  let T : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p s =>
    if p < s then 2 else if p = s then 1 else 0
  have hBT : B = Mplus ghatZ m * T := by
    ext r s
    simp only [B, Mplus, T, Matrix.mul_apply, Matrix.of_apply]
    have hind : ∀ (k : ℕ) (hk : k < m),
        erfS ((k : ℝ) - (r.val : ℝ)) + erfS ((r.val : ℝ) + (k : ℝ) + 1) =
          ∑ p : Fin m, (ghatZ ((r.val : ℤ) - (p.val : ℤ)) + ghatZ ((r.val : ℤ) + (p.val : ℤ) + 1)) *
            (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp only [Nat.cast_zero, zero_sub, add_zero, erfS_neg, lt_self_iff_false, ↓reduceIte,
            mul_one, sub_zero, zero_add]
          have h := erfS_int_succ_sub (r.val : ℤ)
          simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at h
          linarith
        · intro p _ hne; have hp0 : p.val ≠ 0 := fun hv => hne (Fin.ext hv); simp [hp0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        have hstep1 := erfS_int_succ_sub ((k : ℤ) - (r.val : ℤ))
        have hstep2 := erfS_int_succ_sub ((r.val : ℤ) + (k : ℤ) + 1)
        have hdiff_sum :
            (∑ p : Fin m, (ghatZ ((r.val : ℤ) - (p.val : ℤ)) + ghatZ ((r.val : ℤ) + (p.val : ℤ) + 1)) *
              (if p.val < k + 1 then (2 : ℝ) else if p.val = k + 1 then 1 else 0)) -
            (∑ p : Fin m, (ghatZ ((r.val : ℤ) - (p.val : ℤ)) + ghatZ ((r.val : ℤ) + (p.val : ℤ) + 1)) *
              (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0)) =
            (ghatZ ((r.val : ℤ) - (k : ℤ)) + ghatZ ((r.val : ℤ) + (k : ℤ) + 1)) +
            (ghatZ ((r.val : ℤ) - ((k + 1 : ℕ) : ℤ)) + ghatZ ((r.val : ℤ) + ((k + 1 : ℕ) : ℤ) + 1)) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ p : Fin m,
              (ghatZ ((r.val : ℤ) - (p.val : ℤ)) + ghatZ ((r.val : ℤ) + (p.val : ℤ) + 1)) *
                (if p.val < k + 1 then (2 : ℝ) else if p.val = k + 1 then 1 else 0) -
              (ghatZ ((r.val : ℤ) - (p.val : ℤ)) + ghatZ ((r.val : ℤ) + (p.val : ℤ) + 1)) *
                (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0) =
              (if p = ⟨k, by omega⟩ then ghatZ ((r.val : ℤ) - (k : ℤ)) + ghatZ ((r.val : ℤ) + (k : ℤ) + 1) else 0) +
              (if p = ⟨k + 1, hk⟩ then ghatZ ((r.val : ℤ) - ((k + 1 : ℕ) : ℤ)) + ghatZ ((r.val : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) else 0) := by
            intro p
            by_cases hp1 : p.val < k
            · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [hp1, show p.val < k + 1 by omega, hne1, hne2]
            · by_cases hp2 : p.val = k
              · have he1 : p = ⟨k, by omega⟩ := Fin.ext hp2
                have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [he1, hne2]; ring
              · by_cases hp3 : p.val = k + 1
                · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have he2 : p = ⟨k + 1, hk⟩ := Fin.ext hp3
                  simp [he2, hne1, hp1, hp2]
                · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp [hp1, hp2, hp3, show ¬ p.val < k + 1 by omega, hne1, hne2]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hg1 : ghatZ ((k : ℤ) - (r.val : ℤ)) = ghatZ ((r.val : ℤ) - (k : ℤ)) := by
          rw [← ghatZ_neg]; congr 1; ring
        have hg2 : ghatZ ((k : ℤ) - (r.val : ℤ) + 1) = ghatZ ((r.val : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
          rw [← ghatZ_neg]; congr 1; push_cast; ring
        have hg3 : ghatZ ((r.val : ℤ) + (k : ℤ) + 1 + 1) = ghatZ ((r.val : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) := by
          congr 1
        rw [hg1, hg2] at hstep1; rw [hg3] at hstep2
        push_cast at hstep1 hstep2 hdiff_sum ⊢
        rw [show ((k : ℝ) - r.val) + 1 = ((k : ℝ) + 1) - r.val by ring] at hstep1
        rw [show ((r.val : ℝ) + k + 1) + 1 = (r.val : ℝ) + (k + 1) + 1 by ring] at hstep2
        linarith
    rw [hind s.val s.isLt]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : p < s ↔ p.val < s.val := Iff.rfl
    have h2 : p = s ↔ p.val = s.val := Fin.ext_iff
    simp only [h1, h2]
  have hdetT : T.det = 1 := by
    have htri : T.BlockTriangular id := fun i j hij => by
      change j < i at hij
      dsimp only [T, Matrix.of_apply]
      simp [not_lt.mpr hij.le, hij.ne']
    rw [Matrix.det_of_upperTriangular htri]; simp [T]
  rw [← det_orth_conj U hU_orth (skewEven m), hprod, det_fromBlocks_skew B, hBT,
    Matrix.det_mul, hdetT, mul_one]

lemma det_skewOdd_eq_Mminus_sq (m : ℕ) :
    (skewOdd m).det = ((Mminus ghatZ m).det) ^ 2 := by
  let s2 : ℝ := √2
  have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  let U : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (2 * (m + 1))) ℝ := Matrix.of fun row j =>
    match row with
    | Sum.inl r =>
        if r.val = 0 then (if j.val = m then 1 else 0)
        else (if j.val = m + r.val then 1 / s2 else 0) + (if j.val = m - r.val then 1 / s2 else 0)
    | Sum.inr s =>
        if s.val = 0 then (if j.val = 2 * m + 1 then 1 else 0)
        else (if j.val = m + s.val then 1 / s2 else 0) - (if j.val = m - s.val then 1 / s2 else 0)
  have hU_orth : U * Uᵀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    cases x with
    | inl r =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        rw [sum_ite_val_mul (2 * (m + 1)) m (by omega), one_mul]
        cases y with
        | inl s =>
          simp only [Sum.inl.injEq, Fin.ext_iff, hr0]
          by_cases hs0 : s.val = 0
          · simp [hs0]
          · simp [hs0, show (0 : ℕ) ≠ s.val by omega, show m ≠ m + s.val by omega, show m ≠ m - s.val by omega]
        | inr s =>
          simp only [reduceCtorEq, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp [hs0, show m ≠ 2 * m + 1 by omega]
          · simp [hs0, show m ≠ m + s.val by omega, show m ≠ m - s.val by omega]
      · simp only [hr0, ↓reduceIte]
        simp_rw [add_mul, Finset.sum_add_distrib,
          sum_ite_val_mul (2 * (m + 1)) (m + r.val) (by omega), sum_ite_val_mul (2 * (m + 1)) (m - r.val) (by omega)]
        cases y with
        | inl s =>
          simp only [Sum.inl.injEq, Fin.ext_iff]
          by_cases hs0 : s.val = 0
          · simp [hs0, hr0, show m + r.val ≠ m by omega, show m - r.val ≠ m by omega]
          · simp only [hs0, ↓reduceIte]
            by_cases hrs : r.val = s.val
            · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - s.val by omega,
                show m - s.val ≠ m + s.val by omega, add_zero, zero_add]
              field_simp; linarith [hs2_sq]
            · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - s.val by omega,
                show m - r.val ≠ m + s.val by omega, show m - r.val ≠ m - s.val by omega]
        | inr s =>
          simp only [reduceCtorEq, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp [hs0, show m + r.val ≠ 2 * m + 1 by omega, show m - r.val ≠ 2 * m + 1 by omega]
          · simp only [hs0, ↓reduceIte]
            by_cases hrs : r.val = s.val
            · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - s.val by omega,
                show m - s.val ≠ m + s.val by omega, sub_zero, zero_sub]; ring
            · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - s.val by omega,
                show m - r.val ≠ m + s.val by omega, show m - r.val ≠ m - s.val by omega]
    | inr r =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        rw [sum_ite_val_mul (2 * (m + 1)) (2 * m + 1) (by omega), one_mul]
        cases y with
        | inl s =>
          simp only [reduceCtorEq, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp [hs0, show 2 * m + 1 ≠ m by omega]
          · simp [hs0, show 2 * m + 1 ≠ m + s.val by omega, show 2 * m + 1 ≠ m - s.val by omega]
        | inr s =>
          simp only [Sum.inr.injEq, Fin.ext_iff, hr0]
          by_cases hs0 : s.val = 0
          · simp [hs0]
          · simp [hs0, show (0 : ℕ) ≠ s.val by omega, show 2 * m + 1 ≠ m + s.val by omega,
              show 2 * m + 1 ≠ m - s.val by omega]
      · simp only [hr0, ↓reduceIte]
        simp_rw [sub_mul, Finset.sum_sub_distrib,
          sum_ite_val_mul (2 * (m + 1)) (m + r.val) (by omega), sum_ite_val_mul (2 * (m + 1)) (m - r.val) (by omega)]
        cases y with
        | inl s =>
          simp only [reduceCtorEq, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp [hs0, hr0, show m + r.val ≠ m by omega, show m - r.val ≠ m by omega]
          · simp only [hs0, ↓reduceIte]
            by_cases hrs : r.val = s.val
            · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - s.val by omega,
                show m - s.val ≠ m + s.val by omega, add_zero, zero_add]; ring
            · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - s.val by omega,
                show m - r.val ≠ m + s.val by omega, show m - r.val ≠ m - s.val by omega]
        | inr s =>
          simp only [Sum.inr.injEq, Fin.ext_iff]
          by_cases hs0 : s.val = 0
          · simp [hs0, hr0, show m + r.val ≠ 2 * m + 1 by omega, show m - r.val ≠ 2 * m + 1 by omega]
          · simp only [hs0, ↓reduceIte]
            by_cases hrs : r.val = s.val
            · simp only [hrs, ↓reduceIte, show m + s.val ≠ m - s.val by omega,
                show m - s.val ≠ m + s.val by omega, sub_zero, zero_sub]
              field_simp; linarith [hs2_sq]
            · simp [hrs, show m + r.val ≠ m + s.val by omega, show m + r.val ≠ m - s.val by omega,
                show m - r.val ≠ m + s.val by omega, show m - r.val ≠ m - s.val by omega]
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r s =>
    if r.val = 0 then (if s.val = 0 then 1 else s2 * erfS (s.val : ℝ))
    else (if s.val = 0 then s2 else erfS ((s.val : ℝ) - (r.val : ℝ)) + erfS ((s.val : ℝ) + (r.val : ℝ)))
  have hprod : U * skewOdd m * Uᵀ = Matrix.fromBlocks 0 B (-Bᵀ) 0 := by
    have hcast_sub : ∀ r : Fin (m + 1), ((m - r.val : ℕ) : ℝ) = (m : ℝ) - (r.val : ℝ) := fun r =>
      Nat.cast_sub (by omega)
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, skewOdd, Matrix.of_apply]
    cases x with
    | inl r =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        simp_rw [sum_ite_val_mul (2 * (m + 1)) m (by omega), one_mul]
        cases y with
        | inl s =>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) m (by omega), mul_one]
            simp [show m < 2 * m + 1 by omega, erfS_zero]
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_add, Finset.sum_add_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m < 2 * m + 1 by omega, show m + s.val < 2 * m + 1 by omega,
              show m - s.val < 2 * m + 1 by omega, ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - m = s.val by ring,
              show (m : ℝ) - s.val - m = -(s.val : ℝ) by ring, erfS_neg]; ring
        | inr s =>
          simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, hr0, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) (2 * m + 1) (by omega), mul_one]
            simp [show m < 2 * m + 1 by omega]
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_sub, Finset.sum_sub_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m < 2 * m + 1 by omega, show m + s.val < 2 * m + 1 by omega,
              show m - s.val < 2 * m + 1 by omega, ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - m = s.val by ring,
              show (m : ℝ) - s.val - m = -(s.val : ℝ) by ring, erfS_neg]
            field_simp; linear_combination -erfS ↑↑s * hs2_sq
      · simp only [hr0, ↓reduceIte]
        simp_rw [add_mul, Finset.sum_add_distrib,
          sum_ite_val_mul (2 * (m + 1)) (m + r.val) (by omega), sum_ite_val_mul (2 * (m + 1)) (m - r.val) (by omega)]
        cases y with
        | inl s =>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) m (by omega), mul_one]
            simp only [show m < 2 * m + 1 by omega,
              show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) - ((m : ℝ) + r.val) = -(r.val : ℝ) by ring,
              show (m : ℝ) - ((m : ℝ) - r.val) = r.val by ring, erfS_neg]; ring
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_add, Finset.sum_add_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              show m + s.val < 2 * m + 1 by omega, show m - s.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) + r.val) = -((s.val : ℝ) + r.val) by ring,
              show (m : ℝ) + s.val - ((m : ℝ) - r.val) = (s.val : ℝ) + r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) - r.val) = -((s.val : ℝ) - r.val) by ring,
              erfS_neg, erfS_neg]; ring
        | inr s =>
          simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, hr0, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) (2 * m + 1) (by omega), mul_one]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              lt_self_iff_false, ↓reduceIte, mul_one]
            field_simp; linarith [hs2_sq]
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_sub, Finset.sum_sub_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              show m + s.val < 2 * m + 1 by omega, show m - s.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) + r.val) = -((s.val : ℝ) + r.val) by ring,
              show (m : ℝ) + s.val - ((m : ℝ) - r.val) = (s.val : ℝ) + r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) - r.val) = -((s.val : ℝ) - r.val) by ring,
              erfS_neg, erfS_neg]
            field_simp; linear_combination -(erfS (↑↑s - ↑↑r) + erfS (↑↑s + ↑↑r)) * hs2_sq
    | inr r =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        simp_rw [sum_ite_val_mul (2 * (m + 1)) (2 * m + 1) (by omega), one_mul]
        cases y with
        | inl s =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply, B,
            Matrix.of_apply, hr0, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) m (by omega), mul_one]
            simp [show m < 2 * m + 1 by omega]
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_add, Finset.sum_add_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [lt_self_iff_false, show m + s.val < 2 * m + 1 by omega,
              show m - s.val < 2 * m + 1 by omega, ↓reduceIte]
            field_simp; linarith [hs2_sq]
        | inr s =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) (2 * m + 1) (by omega), mul_one]
            simp
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_sub, Finset.sum_sub_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [lt_self_iff_false, show m + s.val < 2 * m + 1 by omega,
              show m - s.val < 2 * m + 1 by omega, ↓reduceIte]; ring
      · simp only [hr0, ↓reduceIte]
        simp_rw [sub_mul, Finset.sum_sub_distrib,
          sum_ite_val_mul (2 * (m + 1)) (m + r.val) (by omega), sum_ite_val_mul (2 * (m + 1)) (m - r.val) (by omega)]
        cases y with
        | inl s =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply, B,
            Matrix.of_apply, hr0, ↓reduceIte]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) m (by omega), mul_one]
            simp only [show m < 2 * m + 1 by omega,
              show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) - ((m : ℝ) + r.val) = -(r.val : ℝ) by ring,
              show (m : ℝ) - ((m : ℝ) - r.val) = r.val by ring, erfS_neg]
            field_simp; linear_combination erfS ↑↑r * hs2_sq
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_add, Finset.sum_add_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              show m + s.val < 2 * m + 1 by omega, show m - s.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - ((m : ℝ) + r.val) = -((r.val : ℝ) - s.val) by ring,
              show (m : ℝ) - s.val - ((m : ℝ) + r.val) = -((r.val : ℝ) + s.val) by ring,
              show (m : ℝ) + s.val - ((m : ℝ) - r.val) = (r.val : ℝ) + s.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) - r.val) = (r.val : ℝ) - s.val by ring,
              erfS_neg, erfS_neg]
            field_simp; linear_combination (erfS (↑↑r - ↑↑s) + erfS (↑↑r + ↑↑s)) * hs2_sq
        | inr s =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte]
            rw [sum_mul_ite_val (2 * (m + 1)) (2 * m + 1) (by omega), mul_one]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              lt_self_iff_false, ↓reduceIte]; ring
          · simp only [hs0, ↓reduceIte]
            simp_rw [mul_sub, Finset.sum_sub_distrib,
              sum_mul_ite_val (2 * (m + 1)) (m + s.val) (by omega), sum_mul_ite_val (2 * (m + 1)) (m - s.val) (by omega)]
            simp only [show m + r.val < 2 * m + 1 by omega, show m - r.val < 2 * m + 1 by omega,
              show m + s.val < 2 * m + 1 by omega, show m - s.val < 2 * m + 1 by omega,
              ↓reduceIte, Nat.cast_add, hcast_sub]
            rw [show (m : ℝ) + s.val - ((m : ℝ) + r.val) = (s.val : ℝ) - r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) + r.val) = -((s.val : ℝ) + r.val) by ring,
              show (m : ℝ) + s.val - ((m : ℝ) - r.val) = (s.val : ℝ) + r.val by ring,
              show (m : ℝ) - s.val - ((m : ℝ) - r.val) = -((s.val : ℝ) - r.val) by ring,
              erfS_neg, erfS_neg]; ring
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    if i = j then 1 else if i.val ≠ 0 ∧ j.val = 0 then -s2 else 0
  have hdetE : E.det = 1 := by
    have htri : E.BlockTriangular OrderDual.toDual := fun i j hij => by
      change i < j at hij
      dsimp only [E, Matrix.of_apply]
      have hne : i ≠ j := hij.ne
      have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
      simp [hne, hj0]
    rw [Matrix.det_of_lowerTriangular E htri]; simp [E]
  let B' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s =>
    erfS (((s.val : ℝ) + 1) - ((r.val : ℝ) + 1)) + erfS (((s.val : ℝ) + 1) + ((r.val : ℝ) + 1)) -
      2 * erfS ((s.val : ℝ) + 1)
  have hEB_det : (E * B).det = B'.det := by
    let e1 : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := fun i => if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
        left_inv := fun x => by cases x with
          | inl i => fin_cases i; simp
          | inr i => simp
        right_inv := fun i => by
          by_cases h : i.val = 0
          · simp [h]; exact Fin.ext h.symm
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by simp; omega) }
    have hEB_blk : (E * B).submatrix e1 e1 =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Matrix.of fun _ s => s2 * erfS ((s.val : ℝ) + 1)) 0 B' := by
      have hrow : ∀ (i s : Fin (m + 1)),
          (E * B) i s = if i.val = 0 then B 0 s else B i s - s2 * B 0 s := by
        intro i s
        simp only [Matrix.mul_apply, E, Matrix.of_apply]
        by_cases hi0 : i.val = 0
        · have hi' : i = 0 := Fin.ext hi0
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [hi0, hi']
          · intro j _ hj; simp [hi0, hi', hj.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hne0 : i ≠ 0 := fun h => hi0 (by simp [h])
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
            ← Finset.add_sum_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ i⟩)]
          have hrest' : ∑ j ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase i,
              (if i = j then (1 : ℝ) else if i.val ≠ 0 ∧ j.val = 0 then -s2 else 0) * B j s = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj1 : j ≠ i := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hj0v : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            simp [hj1.symm, hj0v]
          rw [hrest', add_zero]
          simp only [hi0, ↓reduceIte, hne0, Fin.val_zero, ne_eq, not_false_eq_true, and_self]; ring
      ext x y
      cases x with
      | inl i =>
        fin_cases i
        cases y with
        | inl j =>
          fin_cases j
          simp only [Matrix.submatrix_apply, e1, Equiv.coe_fn_mk, Sum.elim_inl, hrow,
            Fin.val_zero, ↓reduceIte, B, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.one_apply_eq]
        | inr s =>
          simp only [Matrix.submatrix_apply, e1, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
            hrow, Fin.val_zero, ↓reduceIte, B, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
            Matrix.fromBlocks_apply₁₂, Nat.cast_add, Nat.cast_one]
      | inr r =>
        cases y with
        | inl j =>
          fin_cases j
          simp only [Matrix.submatrix_apply, e1, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
            hrow, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, B, Matrix.of_apply, Fin.val_zero,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; ring
        | inr s =>
          simp only [Matrix.submatrix_apply, e1, Equiv.coe_fn_mk, Sum.elim_inr,
            hrow, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, B, B', Matrix.of_apply, Fin.val_zero,
            Matrix.fromBlocks_apply₂₂]
          push_cast; linear_combination -erfS ((s.val : ℝ) + 1) * hs2_sq
    rw [← Matrix.det_reindex_self e1.symm (E * B)]
    change ((E * B).submatrix e1 e1).det = B'.det
    rw [hEB_blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r p =>
    if p < r then 2 else if p = r then 1 else 0
  have hB'L : B' = -(L * Mminus ghatZ m) := by
    ext r s
    simp only [B', L, Mminus, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    have hind : ∀ (k : ℕ) (hk : k < m),
        erfS (((s.val : ℝ) + 1) - ((k : ℝ) + 1)) + erfS (((s.val : ℝ) + 1) + ((k : ℝ) + 1)) -
          2 * erfS ((s.val : ℝ) + 1) =
        -∑ p : Fin m, (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0) *
          (ghatZ ((p.val : ℤ) - (s.val : ℤ)) - ghatZ ((p.val : ℤ) + (s.val : ℤ) + 2)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp only [Nat.cast_zero, zero_add, lt_self_iff_false, ↓reduceIte, one_mul, zero_sub]
          have h1 := erfS_int_succ_sub (s.val : ℤ)
          have h2 := erfS_int_succ_sub ((s.val : ℤ) + 1)
          have hg1 : ghatZ (-(s.val : ℤ)) = ghatZ (s.val : ℤ) := ghatZ_neg _
          have hg2 : ghatZ ((s.val : ℤ) + 1 + 1) = ghatZ ((s.val : ℤ) + 2) := by congr 1
          rw [hg1]; rw [hg2] at h2
          push_cast at h1 h2 ⊢
          rw [show ((s.val : ℝ) + 1) - 1 = (s.val : ℝ) by ring,
            show ((s.val : ℝ) + 1) + 1 = (s.val : ℝ) + 1 + 1 by ring]
          linarith
        · intro p _ hne; have hp0 : p.val ≠ 0 := fun hv => hne (Fin.ext hv); simp [hp0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        have hstep1 := erfS_int_succ_sub ((s.val : ℤ) - (k : ℤ) - 1)
        have hstep2 := erfS_int_succ_sub ((s.val : ℤ) + (k : ℤ) + 2)
        have hdiff_sum :
            (∑ p : Fin m, (if p.val < k + 1 then (2 : ℝ) else if p.val = k + 1 then 1 else 0) *
              (ghatZ ((p.val : ℤ) - (s.val : ℤ)) - ghatZ ((p.val : ℤ) + (s.val : ℤ) + 2))) -
            (∑ p : Fin m, (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0) *
              (ghatZ ((p.val : ℤ) - (s.val : ℤ)) - ghatZ ((p.val : ℤ) + (s.val : ℤ) + 2))) =
            (ghatZ ((k : ℤ) - (s.val : ℤ)) - ghatZ ((k : ℤ) + (s.val : ℤ) + 2)) +
            (ghatZ (((k + 1 : ℕ) : ℤ) - (s.val : ℤ)) - ghatZ (((k + 1 : ℕ) : ℤ) + (s.val : ℤ) + 2)) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ p : Fin m,
              (if p.val < k + 1 then (2 : ℝ) else if p.val = k + 1 then 1 else 0) *
                (ghatZ ((p.val : ℤ) - (s.val : ℤ)) - ghatZ ((p.val : ℤ) + (s.val : ℤ) + 2)) -
              (if p.val < k then (2 : ℝ) else if p.val = k then 1 else 0) *
                (ghatZ ((p.val : ℤ) - (s.val : ℤ)) - ghatZ ((p.val : ℤ) + (s.val : ℤ) + 2)) =
              (if p = ⟨k, by omega⟩ then ghatZ ((k : ℤ) - (s.val : ℤ)) - ghatZ ((k : ℤ) + (s.val : ℤ) + 2) else 0) +
              (if p = ⟨k + 1, hk⟩ then ghatZ (((k + 1 : ℕ) : ℤ) - (s.val : ℤ)) - ghatZ (((k + 1 : ℕ) : ℤ) + (s.val : ℤ) + 2) else 0) := by
            intro p
            by_cases hp1 : p.val < k
            · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [hp1, show p.val < k + 1 by omega, hne1, hne2]
            · by_cases hp2 : p.val = k
              · have he1 : p = ⟨k, by omega⟩ := Fin.ext hp2
                have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [he1, hne2]; ring
              · by_cases hp3 : p.val = k + 1
                · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have he2 : p = ⟨k + 1, hk⟩ := Fin.ext hp3
                  simp [he2, hne1, hp1, hp2]
                · have hne1 : p ≠ ⟨k, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have hne2 : p ≠ ⟨k + 1, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp [hp1, hp2, hp3, show ¬ p.val < k + 1 by omega, hne1, hne2]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hg1 : ghatZ ((s.val : ℤ) - (k : ℤ) - 1) = ghatZ (((k + 1 : ℕ) : ℤ) - (s.val : ℤ)) := by
          rw [← ghatZ_neg]; congr 1; push_cast; ring
        have hg2 : ghatZ ((s.val : ℤ) - (k : ℤ) - 1 + 1) = ghatZ ((k : ℤ) - (s.val : ℤ)) := by
          rw [← ghatZ_neg]; congr 1; ring
        have hg3 : ghatZ ((s.val : ℤ) + (k : ℤ) + 2) = ghatZ ((k : ℤ) + (s.val : ℤ) + 2) := by
          congr 1; ring
        have hg4 : ghatZ ((s.val : ℤ) + (k : ℤ) + 2 + 1) = ghatZ (((k + 1 : ℕ) : ℤ) + (s.val : ℤ) + 2) := by
          congr 1; push_cast; ring
        rw [hg1, hg2] at hstep1; rw [hg3, hg4] at hstep2
        push_cast at hstep1 hstep2 hdiff_sum ⊢
        have hstep1' : erfS (((s.val : ℝ) + 1) - ((k : ℝ) + 1)) -
            erfS (((s.val : ℝ) + 1) - (((k : ℝ) + 1) + 1)) =
            ghatZ ((k : ℤ) + 1 - (s.val : ℤ)) + ghatZ ((k : ℤ) - (s.val : ℤ)) := by
          convert hstep1 using 2 <;> ring
        have hstep2' : erfS (((s.val : ℝ) + 1) + (((k : ℝ) + 1) + 1)) -
            erfS (((s.val : ℝ) + 1) + ((k : ℝ) + 1)) =
            ghatZ ((k : ℤ) + (s.val : ℤ) + 2) + ghatZ ((k : ℤ) + 1 + (s.val : ℤ) + 2) := by
          convert hstep2 using 2 <;> ring
        linarith
    rw [hind r.val r.isLt]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : p < r ↔ p.val < r.val := Iff.rfl
    have h2 : p = r ↔ p.val = r.val := Fin.ext_iff
    simp only [h1, h2]
  have hdetL : L.det = 1 := by
    have htri : L.BlockTriangular OrderDual.toDual := fun i j hij => by
      change i < j at hij
      dsimp only [L, Matrix.of_apply]
      simp [not_lt.mpr hij.le, hij.ne']
    rw [Matrix.det_of_lowerTriangular L htri]; simp [L]
  have hdetB_eq : (B.det) ^ 2 = ((Mminus ghatZ m).det) ^ 2 := by
    have h1 : B.det = (E * B).det := by rw [Matrix.det_mul, hdetE, one_mul]
    rw [h1, hEB_det, hB'L, Matrix.det_neg, Matrix.det_mul, hdetL, one_mul, mul_pow]
    have hneg : ((-1 : ℝ) ^ Fintype.card (Fin m)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hneg, one_mul]
  rw [← det_orth_conj U hU_orth (skewOdd m), hprod, det_fromBlocks_skew B, hdetB_eq]

/-! ### Positivity of `(Mplus ghatZ m).det` and `(Mminus ghatZ m).det` via Gram representations -/

lemma Mplus_ghatZ_entry (m : ℕ) (j k : Fin m) :
    Mplus ghatZ m j k =
      (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
        (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)) := by
  have htrig : ∀ t : ℝ,
      2 * (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)) =
      Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) +
      Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t) := by
    intro t
    have ha := Real.cos_add (((j.val : ℝ) + 1 / 2) * t) (((k.val : ℝ) + 1 / 2) * t)
    have hs := Real.cos_sub (((j.val : ℝ) + 1 / 2) * t) (((k.val : ℝ) + 1 / 2) * t)
    have h1 : ((j.val : ℝ) + 1 / 2) * t + ((k.val : ℝ) + 1 / 2) * t = ((j.val + k.val + 1 : ℕ) : ℝ) * t := by
      push_cast; ring
    have h2 : Real.cos (((j.val : ℝ) + 1 / 2) * t - ((k.val : ℝ) + 1 / 2) * t) =
        Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) := by
      rw [show ((j.val : ℝ) + 1 / 2) * t - ((k.val : ℝ) + 1 / 2) * t =
        (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * t by push_cast; ring]
      rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
      · conv_lhs => rw [hm]; rw [Int.cast_natCast]
      · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    rw [h1] at ha; linarith
  have heq : (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
        (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)) =
      (∫ t in (0 : ℝ)..π, gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)) / π +
      (∫ t in (0 : ℝ)..π, gReal t * Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t)) / π := by
    have hfun : (fun t : ℝ => gReal t * (2 * (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)))) =
        fun t => gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) +
          gReal t * Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t) := by
      ext t; rw [htrig t, mul_add]
    have hmul : (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
          (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)) =
        (∫ t in (0 : ℝ)..π, gReal t * (2 * (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)))) / π := by
      have : (fun t : ℝ => gReal t * (2 * (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t)))) =
          fun t => 2 * (gReal t * (Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t))) := by
        ext t; ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have hI1 : IntervalIntegrable
        (fun t : ℝ => gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)) volume 0 π :=
      (continuous_gReal.mul (by fun_prop)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable
        (fun t : ℝ => gReal t * Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t)) volume 0 π :=
      (continuous_gReal.mul (by fun_prop)).intervalIntegrable _ _
    rw [hmul, hfun, intervalIntegral.integral_add hI1 hI2, add_div]
  rw [heq, integral_gReal_mul_cos, integral_gReal_mul_cos]
  simp only [Mplus, Matrix.of_apply, ghatZ]
  congr 2

lemma Mminus_ghatZ_entry (m : ℕ) (j k : Fin m) :
    Mminus ghatZ m j k =
      (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
        (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)) := by
  have htrig : ∀ t : ℝ,
      2 * (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)) =
      Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) -
      Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t) := by
    intro t
    have ha := Real.cos_add (((j.val : ℝ) + 1) * t) (((k.val : ℝ) + 1) * t)
    have hs := Real.cos_sub (((j.val : ℝ) + 1) * t) (((k.val : ℝ) + 1) * t)
    have h1 : ((j.val : ℝ) + 1) * t + ((k.val : ℝ) + 1) * t = ((j.val + k.val + 2 : ℕ) : ℝ) * t := by
      push_cast; ring
    have h2 : Real.cos (((j.val : ℝ) + 1) * t - ((k.val : ℝ) + 1) * t) =
        Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) := by
      rw [show ((j.val : ℝ) + 1) * t - ((k.val : ℝ) + 1) * t =
        (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * t by push_cast; ring]
      rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
      · conv_lhs => rw [hm]; rw [Int.cast_natCast]
      · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    rw [h1] at ha; linarith
  have heq : (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
        (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)) =
      (∫ t in (0 : ℝ)..π, gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)) / π -
      (∫ t in (0 : ℝ)..π, gReal t * Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t)) / π := by
    have hfun : (fun t : ℝ => gReal t * (2 * (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)))) =
        fun t => gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) -
          gReal t * Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t) := by
      ext t; rw [htrig t, mul_sub]
    have hmul : (2 / π) * ∫ t in (0 : ℝ)..π, gReal t *
          (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)) =
        (∫ t in (0 : ℝ)..π, gReal t * (2 * (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)))) / π := by
      have : (fun t : ℝ => gReal t * (2 * (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t)))) =
          fun t => 2 * (gReal t * (Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t))) := by
        ext t; ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have hI1 : IntervalIntegrable
        (fun t : ℝ => gReal t * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)) volume 0 π :=
      (continuous_gReal.mul (by fun_prop)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable
        (fun t : ℝ => gReal t * Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t)) volume 0 π :=
      (continuous_gReal.mul (by fun_prop)).intervalIntegrable _ _
    rw [hmul, hfun, intervalIntegral.integral_sub hI1 hI2, sub_div]
  rw [heq, integral_gReal_mul_cos, integral_gReal_mul_cos]
  simp only [Mminus, Matrix.of_apply, ghatZ]
  congr 2

lemma gram_det_pos {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (φ : Fin m → ℝ → ℝ)
    (hcont : ∀ j, Continuous (φ j))
    (hentry : ∀ j k, M j k = (2 / π) * ∫ t in (0 : ℝ)..π, gReal t * (φ j t * φ k t))
    (horth : ∀ j k, (2 / π) * ∫ t in (0 : ℝ)..π, φ j t * φ k t = if k = j then 1 else 0) :
    0 < M.det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : M.IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, hentry]
    congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
  refine ⟨hsym, fun v hv => ?_⟩
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr Real.pi_pos.le)
    continuous_gReal.continuousOn
  have hc : 0 < gReal t₀ := gReal_pos t₀
  let f : ℝ → ℝ := fun t => ∑ j : Fin m, v j * φ j t
  have hf_cont : Continuous f := continuous_finsetSum _ fun j _ => continuous_const.mul (hcont j)
  have hquad : star v ⬝ᵥ M.mulVec v = (2 / π) * ∫ t in (0 : ℝ)..π, gReal t * (f t) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    simp_rw [hentry, ← mul_assoc, mul_comm (v _) (2 / π), mul_assoc, ← Finset.mul_sum]
    congr 1
    have hf2 : ∀ t : ℝ, gReal t * (f t) ^ 2 =
        ∑ j : Fin m, ∑ k : Fin m, (v j * v k) * (gReal t * (φ j t * φ k t)) := by
      intro t; dsimp only [f]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hf2]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]; ring
      · intro k _
        exact (Continuous.mul continuous_const
          (Continuous.mul continuous_gReal ((hcont j).mul (hcont k)))).intervalIntegrable _ _
    · intro j _
      exact (continuous_finsetSum _ fun k _ =>
        Continuous.mul continuous_const
          (Continuous.mul continuous_gReal ((hcont j).mul (hcont k)))).intervalIntegrable _ _
  have hlow : gReal t₀ * ((2 / π) * ∫ t in (0 : ℝ)..π, (f t) ^ 2) ≤ (2 / π) * ∫ t in (0 : ℝ)..π, gReal t * (f t) ^ 2 := by
    rw [show gReal t₀ * ((2 / π) * ∫ t in (0 : ℝ)..π, (f t) ^ 2) =
      (2 / π) * ∫ t in (0 : ℝ)..π, gReal t₀ * (f t) ^ 2 by rw [intervalIntegral.integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
      ((Continuous.mul continuous_const (hf_cont.pow 2)).intervalIntegrable _ _)
      ((Continuous.mul continuous_gReal (hf_cont.pow 2)).intervalIntegrable _ _)
    intro t ht; exact mul_le_mul_of_nonneg_right (hmin ht) (sq_nonneg _)
  have horth_f : (2 / π) * ∫ t in (0 : ℝ)..π, (f t) ^ 2 = ∑ j : Fin m, (v j) ^ 2 := by
    have hf2 : ∀ t : ℝ, (f t) ^ 2 = ∑ j : Fin m, ∑ k : Fin m, (v j * v k) * (φ j t * φ k t) := by
      intro t; dsimp only [f]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hf2]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [Finset.mul_sum, intervalIntegral.integral_const_mul]
        have hpair : ∀ k : Fin m,
            (2 / π) * (v j * v k * ∫ t in (0 : ℝ)..π, φ j t * φ k t) = if k = j then (v j) ^ 2 else 0 := by
          intro k
          rw [show (2 / π) * (v j * v k * ∫ t in (0 : ℝ)..π, φ j t * φ k t) =
            (v j * v k) * ((2 / π) * ∫ t in (0 : ℝ)..π, φ j t * φ k t) by ring, horth j k]
          split_ifs with hkj
          · subst hkj; ring
          · ring
        simp only [hpair, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · intro k _; exact (Continuous.mul continuous_const ((hcont j).mul (hcont k))).intervalIntegrable _ _
    · intro j _; exact (continuous_finsetSum _ fun k _ =>
        Continuous.mul continuous_const ((hcont j).mul (hcont k))).intervalIntegrable _ _
  have hsum_pos : 0 < ∑ j : Fin m, (v j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j₀))
  rw [hquad]
  exact lt_of_lt_of_le (mul_pos hc hsum_pos) (by rwa [← horth_f])

lemma Mplus_ghatZ_det_pos (m : ℕ) : 0 < (Mplus ghatZ m).det := by
  refine gram_det_pos (Mplus ghatZ m) (fun j t => Real.cos (((j.val : ℝ) + 1 / 2) * t))
    (fun j => by fun_prop) (Mplus_ghatZ_entry m) fun j k => ?_
  have hprod : ∀ t : ℝ, Real.cos (((j.val : ℝ) + 1 / 2) * t) * Real.cos (((k.val : ℝ) + 1 / 2) * t) =
      (1 / 2 : ℝ) * (Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t) +
        Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)) := by
    intro t
    have ha := Real.cos_add (((j.val : ℝ) + 1 / 2) * t) (((k.val : ℝ) + 1 / 2) * t)
    have hs := Real.cos_sub (((j.val : ℝ) + 1 / 2) * t) (((k.val : ℝ) + 1 / 2) * t)
    have h1 : ((j.val : ℝ) + 1 / 2) * t + ((k.val : ℝ) + 1 / 2) * t = ((j.val + k.val + 1 : ℕ) : ℝ) * t := by
      push_cast; ring
    have h2 : Real.cos (((j.val : ℝ) + 1 / 2) * t - ((k.val : ℝ) + 1 / 2) * t) =
        Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) := by
      rw [show ((j.val : ℝ) + 1 / 2) * t - ((k.val : ℝ) + 1 / 2) * t =
        (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * t by push_cast; ring]
      rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
      · conv_lhs => rw [hm]; rw [Int.cast_natCast]
      · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    rw [h1] at ha; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)).intervalIntegrable _ _)]
  have h1 := integral_cos_mul_cos (j.val + k.val + 1) 0
  have h2 := integral_cos_mul_cos ((j.val : ℤ) - (k.val : ℤ)).natAbs 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2
  rw [h1, h2, zero_add]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  by_cases hkj : k = j
  · subst hkj; simp; field_simp
  · have hne : ((j.val : ℤ) - (k.val : ℤ)).natAbs ≠ 0 := fun h => hkj (Fin.ext (by omega))
    simp [hkj, hne]

lemma Mminus_ghatZ_det_pos (m : ℕ) : 0 < (Mminus ghatZ m).det := by
  refine gram_det_pos (Mminus ghatZ m) (fun j t => Real.sin (((j.val : ℝ) + 1) * t))
    (fun j => by fun_prop) (Mminus_ghatZ_entry m) fun j k => ?_
  have hprod : ∀ t : ℝ, Real.sin (((j.val : ℝ) + 1) * t) * Real.sin (((k.val : ℝ) + 1) * t) =
      (1 / 2 : ℝ) * (Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) -
        Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t)) := by
    intro t
    have ha := Real.cos_add (((j.val : ℝ) + 1) * t) (((k.val : ℝ) + 1) * t)
    have hs := Real.cos_sub (((j.val : ℝ) + 1) * t) (((k.val : ℝ) + 1) * t)
    have h1 : ((j.val : ℝ) + 1) * t + ((k.val : ℝ) + 1) * t = ((j.val + k.val + 2 : ℕ) : ℝ) * t := by
      push_cast; ring
    have h2 : Real.cos (((j.val : ℝ) + 1) * t - ((k.val : ℝ) + 1) * t) =
        Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t) := by
      rw [show ((j.val : ℝ) + 1) * t - ((k.val : ℝ) + 1) * t =
        (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * t by push_cast; ring]
      rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
      · conv_lhs => rw [hm]; rw [Int.cast_natCast]
      · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    rw [h1] at ha; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * t)).intervalIntegrable _ _)]
  have h1 := integral_cos_mul_cos (j.val + k.val + 2) 0
  have h2 := integral_cos_mul_cos ((j.val : ℤ) - (k.val : ℤ)).natAbs 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2
  rw [h1, h2, sub_zero]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  by_cases hkj : k = j
  · subst hkj; simp; field_simp
  · have hne : ((j.val : ℤ) - (k.val : ℤ)).natAbs ≠ 0 := fun h => hkj (Fin.ext (by omega))
    simp [hkj, hne]

end MO209086

/-!
# De Bruijn integration formula and exact Toeplitz±Hankel identities for `integralValue`

Proves:
- `integral_sgn_gaussPdf`: 2D sign-Gaussian convolution equals `erfS (ν - μ)`.
- `deBruijn_even` and `deBruijn_odd`: ordered determinant integrals equal Pfaffians.
- `integralValue_even` and `integralValue_odd`: exact reduction of `OMA.S_mo_209086.integralValue`
  to `(Mplus ghatZ m).det` and `(Mminus ghatZ m).det`.
-/

namespace MO209086

open MeasureTheory Real Matrix Equiv
open scoped BigOperators Real

/-! ### Gaussian PDF and 2D sign convolution = `erfS` -/

/-- Normalized Gaussian density `(1 / √π) * exp(-(x - μ)^2)`. -/
noncomputable def gaussPdf (μ x : ℝ) : ℝ :=
  (1 / √π) * Real.exp (-((x - μ) ^ 2))

lemma gaussPdf_pos (μ x : ℝ) : 0 < gaussPdf μ x := by
  unfold gaussPdf; positivity

lemma continuous_gaussPdf (μ : ℝ) : Continuous (gaussPdf μ) := by
  unfold gaussPdf; fun_prop

lemma integrable_gaussPdf (μ : ℝ) : Integrable (gaussPdf μ) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq one_pos
  have h2 : Integrable (fun x : ℝ => Real.exp (-((x - μ) ^ 2))) := by
    simpa [one_mul, neg_mul] using h1.comp_sub_right μ
  exact h2.const_mul (1 / √π)

lemma integral_gaussPdf (μ : ℝ) : ∫ x : ℝ, gaussPdf μ x = 1 := by
  unfold gaussPdf
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(x ^ 2))) μ]
  have h := integral_gaussian (1 : ℝ)
  simp only [one_mul, div_one, neg_mul] at h
  rw [h]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Sign function `sgnR u ∈ {-1, 0, 1}`. -/
noncomputable def sgnR (u : ℝ) : ℝ :=
  if 0 < u then 1 else if u < 0 then -1 else 0

lemma sgnR_neg (u : ℝ) : sgnR (-u) = -sgnR u := by
  unfold sgnR
  rcases lt_trichotomy 0 u with h | rfl | h
  · have h1 : ¬ (0 : ℝ) < -u := by linarith
    have h2 : -u < 0 := by linarith
    simp [h, h1, h2]
  · simp
  · have h1 : (0 : ℝ) < -u := by linarith
    have h2 : ¬ (0 : ℝ) < u := by linarith
    simp [h, h1, h2]

lemma abs_sgnR_le_one (u : ℝ) : |sgnR u| ≤ 1 := by
  unfold sgnR; split_ifs <;> norm_num

lemma measurable_sgnR : Measurable sgnR := by
  unfold sgnR
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma integral_Ioi_sub_integral_Ioi {f : ℝ → ℝ} (hf : Integrable f) (a b : ℝ) :
    (∫ w in Set.Ioi a, f w) - (∫ w in Set.Ioi b, f w) = ∫ w in a..b, f w := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
    ring
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]
    have hunion : Set.Ioc b a ∪ Set.Ioi a = Set.Ioi b := Set.Ioc_union_Ioi_eq_Ioi hba
    have hdisj : Disjoint (Set.Ioc b a) (Set.Ioi a) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
    ring

lemma integral_sgn_gaussPdf (μ ν : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, sgnR (y - x) * (gaussPdf μ x * gaussPdf ν y) = erfS (ν - μ) := by
  -- Step 1: translate `y = x + u` for each fixed `x`
  have hshift : ∀ x : ℝ,
      ∫ y : ℝ, sgnR (y - x) * (gaussPdf μ x * gaussPdf ν y) =
      ∫ u : ℝ, sgnR u * (gaussPdf μ x * gaussPdf ν (x + u)) := by
    intro x
    rw [← integral_add_left_eq_self (fun y => sgnR (y - x) * (gaussPdf μ x * gaussPdf ν y)) x]
    congr 1; ext u; ring_nf
  simp_rw [hshift]
  -- Step 2: joint integrability on `ℝ × ℝ` via `integrable_prod_iff`
  have hjoint : Integrable (Function.uncurry fun x u : ℝ =>
      sgnR u * (gaussPdf μ x * gaussPdf ν (x + u))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x u : ℝ =>
        sgnR u * (gaussPdf μ x * gaussPdf ν (x + u))) (volume.prod volume) := by
      refine ((measurable_sgnR.comp measurable_snd).mul ?_).aestronglyMeasurable
      exact ((continuous_gaussPdf μ).comp continuous_fst |>.mul
        ((continuous_gaussPdf ν).comp (continuous_fst.add continuous_snd))).measurable
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · refine (((integrable_gaussPdf ν).comp_add_left x).const_mul (gaussPdf μ x)).mono' ?_
        (Filter.Eventually.of_forall fun u => ?_)
      · dsimp only [Function.uncurry]
        exact (measurable_sgnR.mul (measurable_const.mul ((continuous_gaussPdf ν).comp
          (continuous_const.add continuous_id)).measurable)).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u)))]
        exact mul_le_of_le_one_left (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u))).le
          (abs_sgnR_le_one u)
    · refine (integrable_gaussPdf μ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact hmeas.norm.integral_prod_right'
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ u : ℝ, ‖sgnR u * (gaussPdf μ x * gaussPdf ν (x + u))‖
            ≤ ∫ u : ℝ, gaussPdf μ x * gaussPdf ν (x + u) := by
              refine integral_mono ?_ (((integrable_gaussPdf ν).comp_add_left x).const_mul _) fun u => ?_
              · refine (((integrable_gaussPdf ν).comp_add_left x).const_mul (gaussPdf μ x)).mono'
                  ((measurable_sgnR.mul (measurable_const.mul ((continuous_gaussPdf ν).comp
                    (continuous_const.add continuous_id)).measurable)).aestronglyMeasurable.norm)
                  (Filter.Eventually.of_forall fun u => ?_)
                rw [norm_norm, Real.norm_eq_abs, abs_mul,
                  abs_of_pos (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u)))]
                exact mul_le_of_le_one_left (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u))).le
                  (abs_sgnR_le_one u)
              · rw [Real.norm_eq_abs, abs_mul,
                  abs_of_pos (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u)))]
                exact mul_le_of_le_one_left (mul_pos (gaussPdf_pos μ x) (gaussPdf_pos ν (x + u))).le
                  (abs_sgnR_le_one u)
          _ = gaussPdf μ x * ∫ u : ℝ, gaussPdf ν (x + u) := integral_const_mul _ _
          _ = gaussPdf μ x := by
              rw [integral_add_left_eq_self (gaussPdf ν) x, integral_gaussPdf, mul_one]
  -- Step 3: swap order of integration and complete the square in `x`
  rw [integral_integral_swap hjoint]
  have hinner : ∀ u : ℝ,
      ∫ x : ℝ, sgnR u * (gaussPdf μ x * gaussPdf ν (x + u)) =
      (1 / √(2 * π)) * (sgnR u * Real.exp (-((u - (ν - μ)) ^ 2) / 2)) := by
    intro u
    have hfac : ∀ x : ℝ, sgnR u * (gaussPdf μ x * gaussPdf ν (x + u)) =
        (sgnR u * (1 / π) * Real.exp (-((u - (ν - μ)) ^ 2) / 2)) *
          Real.exp (-2 * (x - (μ + ν - u) / 2) ^ 2) := by
      intro x
      unfold gaussPdf
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      have hexp : Real.exp (-((x - μ) ^ 2)) * Real.exp (-((x + u - ν) ^ 2)) =
          Real.exp (-((u - (ν - μ)) ^ 2) / 2) * Real.exp (-2 * (x - (μ + ν - u) / 2) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc sgnR u * (1 / √π * Real.exp (-((x - μ) ^ 2)) * (1 / √π * Real.exp (-((x + u - ν) ^ 2))))
          = sgnR u * (1 / (√π * √π)) * (Real.exp (-((x - μ) ^ 2)) * Real.exp (-((x + u - ν) ^ 2))) := by ring
        _ = (sgnR u * (1 / π) * Real.exp (-((u - (ν - μ)) ^ 2) / 2)) *
              Real.exp (-2 * (x - (μ + ν - u) / 2) ^ 2) := by rw [hsq, hexp]; ring
    simp_rw [hfac]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun x : ℝ => Real.exp (-2 * x ^ 2)) ((μ + ν - u) / 2),
      integral_gaussian 2]
    have hcoeff : (1 / π) * √(π / 2) = 1 / √(2 * π) := by
      have hpi : 0 < π := Real.pi_pos
      rw [Real.sqrt_div hpi.le, Real.sqrt_mul two_pos.le]
      have hs : √π * √π = π := Real.mul_self_sqrt hpi.le
      have hne1 : √π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hne2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp; linarith [hs]
    calc sgnR u * (1 / π) * Real.exp (-((u - (ν - μ)) ^ 2) / 2) * √(π / 2)
        = ((1 / π) * √(π / 2)) * (sgnR u * Real.exp (-((u - (ν - μ)) ^ 2) / 2)) := by ring
      _ = (1 / √(2 * π)) * (sgnR u * Real.exp (-((u - (ν - μ)) ^ 2) / 2)) := by rw [hcoeff]
  simp_rw [hinner]
  rw [integral_const_mul]
  -- Step 4: evaluate `∫ u, sgnR u * exp(-(u - α)^2 / 2)`
  let α : ℝ := ν - μ
  let f : ℝ → ℝ := fun w => Real.exp (-(w ^ 2) / 2)
  have hf_int : Integrable f := by
    simpa [f, div_eq_mul_inv, mul_comm, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hsf_int : Integrable (fun u : ℝ => sgnR u * f (u - α)) := by
    refine (hf_int.comp_sub_right α).mono'
      ((measurable_sgnR.mul ((by fun_prop : Continuous fun u : ℝ => f (u - α)).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_sgnR_le_one u)
  have hsplit : ∫ u : ℝ, sgnR u * f (u - α) =
      (∫ u in Set.Ioi (0 : ℝ), f (u - α)) - (∫ u in Set.Iio (0 : ℝ), f (u - α)) := by
    rw [← integral_add_compl measurableSet_Ioi hsf_int]
    have hpos : ∫ u in Set.Ioi (0 : ℝ), sgnR u * f (u - α) = ∫ u in Set.Ioi (0 : ℝ), f (u - α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp [sgnR, Set.mem_Ioi.mp hu]
    have hneg : ∫ u in (Set.Ioi (0 : ℝ))ᶜ, sgnR u * f (u - α) = -∫ u in Set.Iio (0 : ℝ), f (u - α) := by
      rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
      have hlt : u < 0 := Set.mem_Iio.mp hu
      simp [sgnR, hlt, not_lt_of_gt hlt]
    rw [hpos, hneg]; ring
  have hpos_shift : ∫ u in Set.Ioi (0 : ℝ), f (u - α) = ∫ w in Set.Ioi (-α), f w := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self ((Set.Ioi (-α)).indicator f) α]
    congr 1; ext u
    by_cases hu : 0 < u
    · have h1 : u - α ∈ Set.Ioi (-α) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem h1]
    · have h1 : u - α ∉ Set.Ioi (-α) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu), Set.indicator_of_notMem h1]
  have hneg_shift : ∫ u in Set.Iio (0 : ℝ), f (u - α) = ∫ w in Set.Ioi α, f w := by
    have h1 : ∫ u in Set.Iio (0 : ℝ), f (u - α) = ∫ w in Set.Iio (-α), f w := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_sub_right_eq_self ((Set.Iio (-α)).indicator f) α]
      congr 1; ext u
      by_cases hu : u < 0
      · have h2 : u - α ∈ Set.Iio (-α) := by simp [Set.mem_Iio]; linarith
        simp [Set.indicator_of_mem (Set.mem_Iio.mpr hu), Set.indicator_of_mem h2]
      · have h2 : u - α ∉ Set.Iio (-α) := by simp [Set.mem_Iio]; linarith
        simp [Set.indicator_of_notMem (show u ∉ Set.Iio (0 : ℝ) from hu), Set.indicator_of_notMem h2]
    rw [h1, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Set.Ioi α).indicator f)]
    congr 1; ext w
    by_cases hw : w < -α
    · have h2 : -w ∈ Set.Ioi α := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_mem (Set.mem_Iio.mpr hw), Set.indicator_of_mem h2, f]
    · have h2 : -w ∉ Set.Ioi α := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem (show w ∉ Set.Iio (-α) from hw), Set.indicator_of_notMem h2]
  have heven_int : ∫ w in (-α)..α, f w = 2 * ∫ w in (0 : ℝ)..α, f w := by
    have hcont : Continuous f := by unfold f; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-α) 0) (hcont.intervalIntegrable 0 α)]
    have hflip : ∫ w in (-α)..(0 : ℝ), f w = ∫ w in (0 : ℝ)..α, f w := by
      have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := α)
      simp only [neg_zero] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun w _ => by simp [f]
    rw [hflip]; ring
  have hval : ∫ u : ℝ, sgnR u * Real.exp (-((u - (ν - μ)) ^ 2) / 2) =
      2 * ∫ w in (0 : ℝ)..α, Real.exp (-(w ^ 2) / 2) := by
    change ∫ u : ℝ, sgnR u * f (u - α) = 2 * ∫ w in (0 : ℝ)..α, f w
    rw [hsplit, hpos_shift, hneg_shift, integral_Ioi_sub_integral_Ioi hf_int, heven_int]
  rw [hval]
  unfold erfS
  have hc : (1 / √(2 * π)) * 2 = √(2 / π) := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
    have hne1 : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hne2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; linarith [h2]
  rw [← mul_assoc, hc]

/-! ### Chamber partition of `Fin N → ℝ` -/

/-- Set of points in `ℝ^N` with at least two equal coordinates. -/
def diagSet (N : ℕ) : Set (Fin N → ℝ) :=
  ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x : Fin N → ℝ | x i = x j}

lemma volume_diagSet_zero (N : ℕ) : volume (diagSet N) = 0 := by
  unfold diagSet
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x : Fin N → ℝ | x i = x j}
      add_mem' := fun {x y} hx hy => by dsimp at hx hy ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun c {x} hx => by dsimp at hx ⊢; rw [hx] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (fun k : Fin N => if k = i then (1 : ℝ) else 0) ∈ S := by rw [htop]; trivial
    have : (1 : ℝ) = 0 := by simpa [S, hij.symm] using hmem
    norm_num at this
  exact Measure.addHaar_submodule volume S hne

/-- The open chamber `{x : Fin N → ℝ | StrictMono (x ∘ τ)}`. -/
def chamber (N : ℕ) (τ : Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | StrictMono (x ∘ τ)}

lemma chamber_isOpen (N : ℕ) (τ : Perm (Fin N)) : IsOpen (chamber N τ) := by
  have heq : chamber N τ =
      ⋂ (p : {p : Fin N × Fin N // p.1 < p.2}), {x : Fin N → ℝ | x (τ p.1.1) < x (τ p.1.2)} := by
    ext x; simp only [chamber, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall, Prod.forall, StrictMono]
    rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_lt (continuous_apply (τ p.1.1)) (continuous_apply (τ p.1.2))

lemma chamber_measurable (N : ℕ) (τ : Perm (Fin N)) : MeasurableSet (chamber N τ) :=
  (chamber_isOpen N τ).measurableSet

lemma chamber_pairwiseDisjoint (N : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Perm (Fin N))) (chamber N) := by
  intro τ₁ _ τ₂ _ hne
  change Disjoint (chamber N τ₁) (chamber N τ₂)
  rw [Set.disjoint_left]
  intro x h1 h2
  apply hne
  have hstrict : ∀ k : ℕ, ∀ i : Fin N, i.val < k → τ₁ i = τ₂ i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.val < k
      · exact ih i hik
      · have hik_eq : i.val = k := by omega
        by_contra hneq
        let a := τ₂.symm (τ₁ i)
        let b := τ₁.symm (τ₂ i)
        have ha_ge : k ≤ a.val := by
          by_contra hlt; push Not at hlt
          have := ih a hlt
          have h1' : τ₁ a = τ₁ i := by rw [this]; exact τ₂.apply_symm_apply _
          have := τ₁.injective h1'
          have hv := congrArg Fin.val this; omega
        have ha_gt : i < a := by
          have : a ≠ i := fun h => hneq (by
            calc τ₁ i = τ₂ a := (τ₂.apply_symm_apply _).symm
              _ = τ₂ i := by rw [h])
          have hne_v : a.val ≠ i.val := fun hv => this (Fin.ext hv)
          change i.val < a.val; omega
        have hb_ge : k ≤ b.val := by
          by_contra hlt; push Not at hlt
          have := ih b hlt
          have h2' : τ₂ b = τ₂ i := by rw [← this]; exact τ₁.apply_symm_apply _
          have := τ₂.injective h2'
          have hv := congrArg Fin.val this; omega
        have hb_gt : i < b := by
          have : b ≠ i := fun h => hneq (by
            calc τ₁ i = τ₁ b := by rw [h]
              _ = τ₂ i := τ₁.apply_symm_apply _)
          have hne_v : b.val ≠ i.val := fun hv => this (Fin.ext hv)
          change i.val < b.val; omega
        have hlt1 : x (τ₁ i) < x (τ₁ b) := h1 hb_gt
        have hlt2 : x (τ₂ i) < x (τ₂ a) := h2 ha_gt
        simp only [a, b, Equiv.apply_symm_apply] at hlt1 hlt2
        linarith
  exact Equiv.ext fun i => hstrict N i i.isLt

lemma iUnion_chamber_ae (N : ℕ) : (⋃ τ : Perm (Fin N), chamber N τ) =ᵐ[volume] Set.univ := by
  have hsub : (diagSet N)ᶜ ⊆ ⋃ τ : Perm (Fin N), chamber N τ := by
    intro x hx
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hij⟩⟩⟩)
    refine Set.mem_iUnion.mpr ⟨Tuple.sort x, ?_⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  rw [ae_eq_univ]
  exact measure_mono_null (fun x hx => by by_contra hnd; exact hx (hsub hnd)) (volume_diagSet_zero N)

lemma integral_eq_sum_chamber {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : Integrable f) :
    ∫ x : Fin N → ℝ, f x = ∑ τ : Perm (Fin N), ∫ y in chamber N 1, f (y ∘ τ.symm) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set (iUnion_chamber_ae N)]
  have hunion : (⋃ τ : Perm (Fin N), chamber N τ) = ⋃ τ ∈ (Finset.univ : Finset (Perm (Fin N))), chamber N τ := by
    simp
  rw [hunion, integral_biUnion_finset Finset.univ
    (fun τ _ => chamber_measurable N τ)
    (fun τ₁ _ τ₂ _ h => chamber_pairwiseDisjoint N (Set.mem_univ τ₁) (Set.mem_univ τ₂) h)
    (fun τ _ => hf.integrableOn)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) τ
  have hmp : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) τ
  have hpre : e ⁻¹' chamber N τ = chamber N 1 := by
    ext y
    simp only [Set.mem_preimage, chamber, Set.mem_setOf_eq, e, MeasurableEquiv.coe_piCongrLeft]
    have hcomp : (Equiv.piCongrLeft (fun _ : Fin N => ℝ) τ y) ∘ τ = y ∘ (1 : Perm (Fin N)) := by
      ext i; simp [Equiv.piCongrLeft_apply_apply]
    rw [hcomp]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f (chamber N τ), hpre]
  refine setIntegral_congr_fun (chamber_measurable N 1) fun y _ => ?_
  have he : e y = y ∘ τ.symm := by
    ext i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [he]

/-! ### De Bruijn's integration formula (even and odd) -/

/-- Bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` sending `inl k ↦ 2k` and `inr k ↦ 2k + 1`. -/
def finPairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun k => ⟨2 * k.val, by omega⟩) (fun k => ⟨2 * k.val + 1, by omega⟩)
  invFun i := if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl k => simp [Nat.mul_mod_right]
    | inr k =>
      have h : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, h, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega)

lemma integral_pair_prod_even {m : ℕ} (φ : Fin (2 * m) → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i))
    (σ : Perm (Fin (2 * m))) :
    ∏ k : Fin m, (∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ (σ ⟨2 * k.val, by omega⟩) u * φ (σ ⟨2 * k.val + 1, by omega⟩) v)) =
      ∫ x : Fin (2 * m) → ℝ,
        (∏ k : Fin m, sgnR (x (σ ⟨2 * k.val + 1, by omega⟩) - x (σ ⟨2 * k.val, by omega⟩))) *
          (∏ i : Fin (2 * m), φ i (x i)) := by
  -- Express each 2D iterated integral as a product-measure integral on `ℝ × ℝ`
  have h2d : ∀ k : Fin m,
      (∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ (σ ⟨2 * k.val, by omega⟩) u * φ (σ ⟨2 * k.val + 1, by omega⟩) v)) =
      ∫ p : ℝ × ℝ, sgnR (p.2 - p.1) * (φ (σ ⟨2 * k.val, by omega⟩) p.1 * φ (σ ⟨2 * k.val + 1, by omega⟩) p.2) := by
    intro k
    have hint : Integrable (fun p : ℝ × ℝ =>
        sgnR (p.2 - p.1) * (φ (σ ⟨2 * k.val, by omega⟩) p.1 * φ (σ ⟨2 * k.val + 1, by omega⟩) p.2)) := by
      refine ((hφ (σ ⟨2 * k.val, by omega⟩)).norm.mul_prod (hφ (σ ⟨2 * k.val + 1, by omega⟩)).norm).mono' ?_
        (Filter.Eventually.of_forall fun p => ?_)
      · exact (measurable_sgnR.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
          (((hφ _).aestronglyMeasurable.comp_fst).mul ((hφ _).aestronglyMeasurable.comp_snd))
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_sgnR_le_one (p.2 - p.1))
    exact (integral_prod _ hint).symm
  simp_rw [h2d]
  rw [← integral_fintype_prod_volume_eq_prod]
  -- Measure-preserving equivalence `(Fin m → ℝ × ℝ) ≃ᵐ (Fin (2 * m) → ℝ)` indexed by `σ ∘ finPairEquiv m`
  let eIdx : Fin m ⊕ Fin m ≃ Fin (2 * m) := (finPairEquiv m).trans σ
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  let e2 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)).symm
  let e3 := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * m) => ℝ) eIdx
  let e : (Fin m → ℝ × ℝ) ≃ᵐ (Fin (2 * m) → ℝ) := (e1.trans e2).trans e3
  have hmp : MeasurePreserving e volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m) => ℝ) eIdx).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => ℝ))).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m))
  rw [← hmp.integral_comp']
  congr 1; ext y
  have he_even : ∀ k : Fin m, e y (σ ⟨2 * k.val, by omega⟩) = (y k).1 := fun k => by
    have hidx : eIdx (Sum.inl k) = σ ⟨2 * k.val, by omega⟩ := rfl
    rw [← hidx]
    simp [e, e1, e2, e3, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, MeasurableEquiv.arrowProdEquivProdArrow]
  have he_odd : ∀ k : Fin m, e y (σ ⟨2 * k.val + 1, by omega⟩) = (y k).2 := fun k => by
    have hidx : eIdx (Sum.inr k) = σ ⟨2 * k.val + 1, by omega⟩ := rfl
    rw [← hidx]
    simp [e, e1, e2, e3, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, MeasurableEquiv.arrowProdEquivProdArrow]
  have hprod_φ : ∏ i : Fin (2 * m), φ i (e y i) =
      ∏ k : Fin m, φ (σ ⟨2 * k.val, by omega⟩) (y k).1 * φ (σ ⟨2 * k.val + 1, by omega⟩) (y k).2 := by
    rw [← Equiv.prod_comp eIdx (fun i => φ i (e y i)), Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    change φ (σ ⟨2 * k.val, by omega⟩) (e y (σ ⟨2 * k.val, by omega⟩)) *
      φ (σ ⟨2 * k.val + 1, by omega⟩) (e y (σ ⟨2 * k.val + 1, by omega⟩)) = _
    rw [he_even k, he_odd k]
  simp_rw [he_even, he_odd, hprod_φ, Finset.prod_mul_distrib]

lemma integrable_prod_phi {N : ℕ} (φ : Fin N → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, φ i (x i)) := by
  induction N with
  | zero => simp [integrable_const]
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have heq : (fun x : Fin (N + 1) → ℝ => ∏ i : Fin (N + 1), φ i (x i)) =
        (fun p : ℝ × (Fin N → ℝ) => φ 0 p.1 * ∏ i : Fin N, φ i.succ (p.2 i)) ∘ e := by
      ext x
      rw [Function.comp_apply, Fin.prod_univ_succ]
      rfl
    rw [heq]
    have h1 : Integrable (fun p : ℝ × (Fin N → ℝ) => φ 0 p.1 * ∏ i : Fin N, φ i.succ (p.2 i)) :=
      (hφ 0).mul_prod (ih (fun i => φ i.succ) (fun i => hφ i.succ))
    exact hmp.integrable_comp_of_integrable h1

/-- Even De Bruijn integration identity. -/
theorem deBruijn_even {m : ℕ} (φ : Fin (2 * m) → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i)) :
    pfaffian (Matrix.of fun i j => ∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ i u * φ j v)) =
      ∫ y in chamber (2 * m) 1, (Matrix.of fun i j => φ i (y j)).det := by
  let K : (Fin (2 * m) → ℝ) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    fun x => Matrix.of fun i j => sgnR (x j - x i)
  have hterm_int : ∀ σ : Perm (Fin (2 * m)),
      Integrable (fun x : Fin (2 * m) → ℝ =>
        ((Perm.sign σ : ℤ) : ℝ) *
          (∏ k : Fin m, K x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
          (∏ i : Fin (2 * m), φ i (x i))) := by
    intro σ
    refine (integrable_prod_phi (fun i x => ‖φ i x‖) (fun i => (hφ i).norm)).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · refine ((aestronglyMeasurable_const.mul ?_).mul ?_)
      · exact (Finset.aestronglyMeasurable_fun_prod _ fun k _ =>
          (measurable_sgnR.comp ((measurable_pi_apply (σ ⟨2 * k.val + 1, by omega⟩)).sub
            (measurable_pi_apply (σ ⟨2 * k.val, by omega⟩)))).aestronglyMeasurable)
      · exact (integrable_prod_phi φ hφ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hs : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      have hk : ∏ k : Fin m, |K x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)| ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => abs_sgnR_le_one _)
      rw [hs, one_mul]
      simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) hk
  have hpf_int : pfaffian (Matrix.of fun i j => ∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ i u * φ j v)) =
      ∫ x : Fin (2 * m) → ℝ, pfaffian (K x) * ∏ i : Fin (2 * m), φ i (x i) := by
    unfold pfaffian
    simp only [Matrix.of_apply]
    simp_rw [integral_pair_prod_even φ hφ, ← integral_const_mul]
    rw [← integral_finset_sum _ (fun σ _ => by
      simpa [K, mul_assoc] using hterm_int σ), ← integral_const_mul]
    congr 1; ext x
    simp only [K, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hpf_integrable : Integrable (fun x : Fin (2 * m) → ℝ =>
      pfaffian (K x) * ∏ i : Fin (2 * m), φ i (x i)) := by
    have heq : (fun x : Fin (2 * m) → ℝ => pfaffian (K x) * ∏ i : Fin (2 * m), φ i (x i)) =
        fun x => (1 / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
          ∑ σ : Perm (Fin (2 * m)), ((Perm.sign σ : ℤ) : ℝ) *
            (∏ k : Fin m, K x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
            (∏ i : Fin (2 * m), φ i (x i)) := by
      ext x; unfold pfaffian; rw [mul_assoc, Finset.sum_mul]
    rw [heq]
    exact (integrable_finset_sum _ fun σ _ => hterm_int σ).const_mul _
  rw [hpf_int, integral_eq_sum_chamber hpf_integrable]
  have hchamber : ∀ τ : Perm (Fin (2 * m)),
      ∫ y in chamber (2 * m) 1, pfaffian (K (y ∘ τ.symm)) * ∏ i : Fin (2 * m), φ i (y (τ.symm i)) =
      ∫ y in chamber (2 * m) 1, ((Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin (2 * m), φ i (y (τ.symm i)) := by
    intro τ
    refine setIntegral_congr_fun (chamber_measurable (2 * m) 1) fun y hy => ?_
    have hKeq : K (y ∘ τ.symm) = Matrix.of fun i j => signMat m (τ.symm i) (τ.symm j) := by
      ext i j
      simp only [K, signMat, Matrix.of_apply, Function.comp_apply, sgnR]
      rcases lt_trichotomy (τ.symm i) (τ.symm j) with h | h | h
      · have hy' : y (τ.symm i) < y (τ.symm j) := hy h
        simp [h, show 0 < y (τ.symm j) - y (τ.symm i) by linarith]
      · simp [h]
      · have hy' : y (τ.symm j) < y (τ.symm i) := hy h
        simp [h, not_lt_of_gt h, show ¬ 0 < y (τ.symm j) - y (τ.symm i) by linarith,
          show y (τ.symm j) - y (τ.symm i) < 0 by linarith]
    rw [hKeq, pfaffian_reindex (signMat m) τ.symm, pfaffian_signMat, mul_one,
      show Perm.sign τ.symm = Perm.sign τ by
        rw [show τ.symm = τ⁻¹ from rfl, map_inv]
        rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]]
  simp only [Function.comp_apply]
  simp_rw [hchamber]
  have hterm_ch : ∀ τ : Perm (Fin (2 * m)),
      IntegrableOn (fun y : Fin (2 * m) → ℝ => ((Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin (2 * m), φ i (y (τ.symm i)))
        (chamber (2 * m) 1) := by
    intro τ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m) => ℝ) τ
    have h1 : Integrable (fun y : Fin (2 * m) → ℝ => ∏ i : Fin (2 * m), φ i (y (τ.symm i))) := by
      simpa [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using
        hmp.integrable_comp_of_integrable (integrable_prod_phi φ hφ)
    exact (h1.const_mul _).integrableOn
  rw [← integral_finset_sum _ fun τ _ => hterm_ch τ]
  refine setIntegral_congr_fun (chamber_measurable (2 * m) 1) fun y _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  congr 1
  exact (Equiv.prod_comp τ (fun x => φ x (y (τ.symm x)))).symm.trans
    (Finset.prod_congr rfl fun j _ => by simp)

/-- Bordered `(2m + 2) × (2m + 2)` odd-`N` kernel matrix `K_odd x` for `x : Fin (2m + 1) → ℝ`. -/
noncomputable def Kodd {m : ℕ} (x : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 * m + 1 then
      (if hj : j.val < 2 * m + 1 then sgnR (x ⟨j.val, hj⟩ - x ⟨i.val, hi⟩) else 1)
    else
      (if j.val < 2 * m + 1 then -1 else 0)

/-- Bordered `(2m + 2) × (2m + 2)` odd-`N` De Bruijn integral matrix for `φ : Fin (2m + 1) → ℝ → ℝ`. -/
noncomputable def Aodd {m : ℕ} (φ : Fin (2 * m + 1) → ℝ → ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 * m + 1 then
      (if hj : j.val < 2 * m + 1 then
        ∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ ⟨i.val, hi⟩ u * φ ⟨j.val, hj⟩ v)
      else ∫ u : ℝ, φ ⟨i.val, hi⟩ u)
    else
      (if hj : j.val < 2 * m + 1 then -(∫ v : ℝ, φ ⟨j.val, hj⟩ v) else 0)

lemma integral_pair_prod_odd {m : ℕ} (φ : Fin (2 * m + 1) → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i))
    (σ : Perm (Fin (2 * (m + 1)))) :
    ∏ k : Fin (m + 1), Aodd φ (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
      ∫ x : Fin (2 * m + 1) → ℝ,
        (∏ k : Fin (m + 1), Kodd x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
          (∏ i : Fin (2 * m + 1), φ i (x i)) := by
  let last : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
  let p := σ.symm last
  let k₀ : Fin (m + 1) := ⟨p.val / 2, by omega⟩
  -- Partner of `last` in pair `k₀`, and the `m` remaining pairs `k₀.succAbove r`
  have hnot_last : ∀ (r : Fin m),
      (σ ⟨2 * (k₀.succAbove r).val, by omega⟩).val < 2 * m + 1 ∧
      (σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩).val < 2 * m + 1 := by
    intro r
    have hne : k₀.succAbove r ≠ k₀ := Fin.succAbove_ne k₀ r
    have h1 : σ ⟨2 * (k₀.succAbove r).val, by omega⟩ ≠ last := by
      intro h
      have hp : (⟨2 * (k₀.succAbove r).val, by omega⟩ : Fin (2 * (m + 1))) = p :=
        σ.injective (by simpa [p] using h)
      have hv := congrArg Fin.val hp; dsimp at hv
      exact hne (Fin.ext (by change (k₀.succAbove r).val = p.val / 2; omega))
    have h2 : σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩ ≠ last := by
      intro h
      have hp : (⟨2 * (k₀.succAbove r).val + 1, by omega⟩ : Fin (2 * (m + 1))) = p :=
        σ.injective (by simpa [p] using h)
      have hv := congrArg Fin.val hp; dsimp at hv
      exact hne (Fin.ext (by change (k₀.succAbove r).val = p.val / 2; omega))
    have h1v : (σ ⟨2 * (k₀.succAbove r).val, by omega⟩).val ≠ 2 * m + 1 := fun hv => h1 (Fin.ext hv)
    have h2v : (σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩).val ≠ 2 * m + 1 := fun hv => h2 (Fin.ext hv)
    exact ⟨by omega, by omega⟩
  -- Index `i₀ : Fin (2 * m + 1)` paired with `last` and sign `s₀ ∈ {1, -1}`
  let partnerFin : Fin (2 * (m + 1)) :=
    if p.val % 2 = 0 then σ ⟨2 * k₀.val + 1, by omega⟩ else σ ⟨2 * k₀.val, by omega⟩
  have hpartner_lt : partnerFin.val < 2 * m + 1 := by
    have hne : partnerFin ≠ last := by
      dsimp only [partnerFin]
      by_cases hev : p.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        intro h
        have hp : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = p :=
          σ.injective (by simpa [p] using h)
        have hv := congrArg Fin.val hp; dsimp [k₀] at hv; omega
      · simp only [hev, ↓reduceIte]
        intro h
        have hp : (⟨2 * k₀.val, by omega⟩ : Fin (2 * (m + 1))) = p :=
          σ.injective (by simpa [p] using h)
        have hv := congrArg Fin.val hp; dsimp [k₀] at hv; omega
    have hv : partnerFin.val ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
    omega
  let i₀ : Fin (2 * m + 1) := ⟨partnerFin.val, hpartner_lt⟩
  let s₀ : ℝ := if p.val % 2 = 0 then -1 else 1
  have hk₀_A : Aodd φ (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) =
      s₀ * ∫ u : ℝ, φ i₀ u := by
    by_cases hev : p.val % 2 = 0
    · have hL : σ ⟨2 * k₀.val, by omega⟩ = last := by
        have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * (m + 1))) = p := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply last
      have hR : σ ⟨2 * k₀.val + 1, by omega⟩ = partnerFin := by simp [partnerFin, hev]
      rw [hL, hR]
      simp only [Aodd, Matrix.of_apply, last, lt_self_iff_false, ↓reduceDIte, hpartner_lt, s₀, hev,
        ↓reduceIte, neg_one_mul, i₀]
    · have hR : σ ⟨2 * k₀.val + 1, by omega⟩ = last := by
        have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = p := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply last
      have hL : σ ⟨2 * k₀.val, by omega⟩ = partnerFin := by simp [partnerFin, hev]
      rw [hL, hR]
      simp only [Aodd, Matrix.of_apply, last, lt_self_iff_false, ↓reduceDIte, hpartner_lt, s₀, hev,
        ↓reduceIte, one_mul, i₀]
  have hk₀_K : ∀ x : Fin (2 * m + 1) → ℝ,
      Kodd x (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) = s₀ := by
    intro x
    by_cases hev : p.val % 2 = 0
    · have hL : σ ⟨2 * k₀.val, by omega⟩ = last := by
        have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * (m + 1))) = p := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply last
      have hR : σ ⟨2 * k₀.val + 1, by omega⟩ = partnerFin := by simp [partnerFin, hev]
      rw [hL, hR]
      simp only [Kodd, Matrix.of_apply, last, lt_self_iff_false, ↓reduceDIte, hpartner_lt, ↓reduceIte, s₀, hev]
    · have hR : σ ⟨2 * k₀.val + 1, by omega⟩ = last := by
        have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = p := Fin.ext (by dsimp [k₀]; omega)
        rw [this]; exact σ.apply_symm_apply last
      have hL : σ ⟨2 * k₀.val, by omega⟩ = partnerFin := by simp [partnerFin, hev]
      rw [hL, hR]
      simp only [Kodd, Matrix.of_apply, last, lt_self_iff_false, ↓reduceDIte, hpartner_lt, ↓reduceIte, s₀, hev]
  -- Bijection `(Fin m ⊕ Fin m) ⊕ Unit ≃ Fin (2 * m + 1)` listing the `2m` paired indices and `i₀`
  let fIdx : (Fin m ⊕ Fin m) ⊕ Unit → Fin (2 * m + 1) :=
    Sum.elim
      (Sum.elim
        (fun r => ⟨(σ ⟨2 * (k₀.succAbove r).val, by omega⟩).val, (hnot_last r).1⟩)
        (fun r => ⟨(σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩).val, (hnot_last r).2⟩))
      (fun _ => i₀)
  have hfIdx_inj : Function.Injective fIdx := by
    intro a b hab
    have hval := congrArg Fin.val hab
    have hσ_eq : ∀ u v : Fin (2 * (m + 1)), (σ u).val = (σ v).val → u.val = v.val := fun u v h =>
      congrArg Fin.val (σ.injective (Fin.ext h))
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        cases a with
        | inl r₁ =>
          cases b with
          | inl r₂ =>
            have h := hσ_eq _ _ hval; dsimp at h
            exact congrArg (Sum.inl ∘ Sum.inl) (Fin.succAbove_right_injective (p := k₀) (Fin.ext (by omega)))
          | inr r₂ => have h := hσ_eq _ _ hval; dsimp at h; omega
        | inr r₁ =>
          cases b with
          | inl r₂ => have h := hσ_eq _ _ hval; dsimp at h; omega
          | inr r₂ =>
            have h := hσ_eq _ _ hval; dsimp at h
            exact congrArg (Sum.inl ∘ Sum.inr) (Fin.succAbove_right_injective (p := k₀) (Fin.ext (by omega)))
      | inr _ =>
        exfalso
        cases a with
        | inl r₁ =>
          dsimp only [fIdx, Sum.elim_inl, Sum.elim_inr, i₀, partnerFin] at hval
          split_ifs at hval
          · have h := hσ_eq _ _ hval; dsimp at h; omega
          · have h := hσ_eq _ _ hval; dsimp at h
            exact Fin.succAbove_ne k₀ r₁ (Fin.ext (by omega))
        | inr r₁ =>
          dsimp only [fIdx, Sum.elim_inl, Sum.elim_inr, i₀, partnerFin] at hval
          split_ifs at hval
          · have h := hσ_eq _ _ hval; dsimp at h
            exact Fin.succAbove_ne k₀ r₁ (Fin.ext (by omega))
          · have h := hσ_eq _ _ hval; dsimp at h; omega
    | inr _ =>
      cases b with
      | inl b =>
        exfalso
        cases b with
        | inl r₂ =>
          dsimp only [fIdx, Sum.elim_inl, Sum.elim_inr, i₀, partnerFin] at hval
          split_ifs at hval
          · have h := hσ_eq _ _ hval; dsimp at h; omega
          · have h := hσ_eq _ _ hval; dsimp at h
            exact Fin.succAbove_ne k₀ r₂ (Fin.ext (by omega))
        | inr r₂ =>
          dsimp only [fIdx, Sum.elim_inl, Sum.elim_inr, i₀, partnerFin] at hval
          split_ifs at hval
          · have h := hσ_eq _ _ hval; dsimp at h
            exact Fin.succAbove_ne k₀ r₂ (Fin.ext (by omega))
          · have h := hσ_eq _ _ hval; dsimp at h; omega
      | inr _ => rfl
  let eIdx : (Fin m ⊕ Fin m) ⊕ Unit ≃ Fin (2 * m + 1) :=
    Equiv.ofBijective fIdx ((Fintype.bijective_iff_injective_and_card fIdx).mpr
      ⟨hfIdx_inj, by simp; omega⟩)
  -- Split `∏ k : Fin (m + 1)` at `k₀` via `Fin.prod_univ_succAbove`
  rw [Fin.prod_univ_succAbove _ k₀, hk₀_A]
  have h2d : ∀ r : Fin m,
      Aodd φ (σ ⟨2 * (k₀.succAbove r).val, by omega⟩) (σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩) =
      ∫ q : ℝ × ℝ, sgnR (q.2 - q.1) *
        (φ (eIdx (Sum.inl (Sum.inl r))) q.1 * φ (eIdx (Sum.inl (Sum.inr r))) q.2) := by
    intro r
    have h1 := (hnot_last r).1
    have h2 := (hnot_last r).2
    simp only [Aodd, Matrix.of_apply, h1, h2, ↓reduceDIte]
    have hint : Integrable (fun q : ℝ × ℝ =>
        sgnR (q.2 - q.1) * (φ (eIdx (Sum.inl (Sum.inl r))) q.1 * φ (eIdx (Sum.inl (Sum.inr r))) q.2)) := by
      refine ((hφ (eIdx (Sum.inl (Sum.inl r)))).norm.mul_prod (hφ (eIdx (Sum.inl (Sum.inr r)))).norm).mono' ?_
        (Filter.Eventually.of_forall fun q => ?_)
      · exact (measurable_sgnR.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
          (((hφ _).aestronglyMeasurable.comp_fst).mul ((hφ _).aestronglyMeasurable.comp_snd))
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_sgnR_le_one (q.2 - q.1))
    exact (integral_prod _ hint).symm
  simp_rw [h2d]
  rw [← integral_fintype_prod_volume_eq_prod]
  -- Combine `(Fin m → ℝ × ℝ)` and `(Unit → ℝ)` into `Fin (2 * m + 1) → ℝ`
  let g1 : (Fin m → ℝ × ℝ) → ℝ := fun y =>
    ∏ r : Fin m, sgnR ((y r).2 - (y r).1) *
      (φ (eIdx (Sum.inl (Sum.inl r))) (y r).1 * φ (eIdx (Sum.inl (Sum.inr r))) (y r).2)
  let g2 : (Unit → ℝ) → ℝ := fun z => s₀ * φ i₀ (z ())
  have hg2 : s₀ * ∫ u : ℝ, φ i₀ u = ∫ z : Unit → ℝ, g2 z := by
    let eu := MeasurableEquiv.funUnique Unit ℝ
    have hmp_u : MeasurePreserving eu volume volume := volume_preserving_funUnique Unit ℝ
    rw [← integral_const_mul]
    exact (hmp_u.integral_comp' (fun u => s₀ * φ i₀ u)).symm
  rw [hg2, mul_comm, ← integral_prod_mul g1 g2]
  -- Build measure-preserving `(Fin m → ℝ × ℝ) × (Unit → ℝ) ≃ᵐ (Fin (2 * m + 1) → ℝ)`
  let eA := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)).symm
  let eB := (MeasurableEquiv.prodCongr eA (MeasurableEquiv.refl (Unit → ℝ))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Fin m) ⊕ Unit => ℝ)).symm
  let e : (Fin m → ℝ × ℝ) × (Unit → ℝ) ≃ᵐ (Fin (2 * m + 1) → ℝ) :=
    eB.trans (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * m + 1) => ℝ) eIdx)
  have hmpA : MeasurePreserving eA volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => ℝ)).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m))
  have hmpB : MeasurePreserving eB volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin m ⊕ Fin m) ⊕ Unit => ℝ)).comp
      (hmpA.prod (MeasurePreserving.id volume))
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m + 1) => ℝ) eIdx).comp hmpB
  rw [← hmp.integral_comp']
  congr 1; ext ⟨y, z⟩
  have he_l : ∀ r : Fin m, e (y, z) (eIdx (Sum.inl (Sum.inl r))) = (y r).1 := fun r => by
    simp only [e, eB, eA, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]; rfl
  have he_r : ∀ r : Fin m, e (y, z) (eIdx (Sum.inl (Sum.inr r))) = (y r).2 := fun r => by
    simp only [e, eB, eA, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]; rfl
  have he_u : e (y, z) i₀ = z () := by
    have hidx : eIdx (Sum.inr ()) = i₀ := rfl
    rw [← hidx]
    simp only [e, eB, eA, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]; rfl
  rw [Fin.prod_univ_succAbove _ k₀, hk₀_K (e (y, z))]
  have hK_rest : ∀ r : Fin m,
      Kodd (e (y, z)) (σ ⟨2 * (k₀.succAbove r).val, by omega⟩) (σ ⟨2 * (k₀.succAbove r).val + 1, by omega⟩) =
      sgnR ((y r).2 - (y r).1) := fun r => by
    have h1 := (hnot_last r).1
    have h2 := (hnot_last r).2
    simp only [Kodd, Matrix.of_apply, h1, h2, ↓reduceDIte]
    change sgnR (e (y, z) (eIdx (Sum.inl (Sum.inr r))) - e (y, z) (eIdx (Sum.inl (Sum.inl r)))) = _
    rw [he_l r, he_r r]
  have hprod_φ : ∏ i : Fin (2 * m + 1), φ i (e (y, z) i) =
      (∏ r : Fin m, φ (eIdx (Sum.inl (Sum.inl r))) (y r).1 * φ (eIdx (Sum.inl (Sum.inr r))) (y r).2) *
      φ i₀ (z ()) := by
    rw [← Equiv.prod_comp eIdx (fun i => φ i (e (y, z) i)), Fintype.prod_sum_type,
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => by rw [he_l r, he_r r]
    · rw [Fintype.prod_unique]
      change φ i₀ (e (y, z) i₀) = _; rw [he_u]
  simp_rw [hK_rest]
  rw [hprod_φ]
  dsimp only [g1, g2]
  rw [Finset.prod_mul_distrib]; ring

/-- Odd De Bruijn integration identity. -/
theorem deBruijn_odd {m : ℕ} (φ : Fin (2 * m + 1) → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i)) :
    pfaffian (Aodd φ) =
      ∫ y in chamber (2 * m + 1) 1, (Matrix.of fun i j => φ i (y j)).det := by
  have hKodd_abs : ∀ (x : Fin (2 * m + 1) → ℝ) (i j : Fin (2 * (m + 1))), |Kodd x i j| ≤ 1 := by
    intro x i j
    unfold Kodd; simp only [Matrix.of_apply]
    split_ifs
    · exact abs_sgnR_le_one _
    · norm_num
    · norm_num
    · norm_num
  have hKodd_meas : ∀ (i j : Fin (2 * (m + 1))), Measurable fun x : Fin (2 * m + 1) → ℝ => Kodd x i j := by
    intro i j
    unfold Kodd; simp only [Matrix.of_apply]
    split_ifs
    · exact measurable_sgnR.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  have hterm_int : ∀ σ : Perm (Fin (2 * (m + 1))),
      Integrable (fun x : Fin (2 * m + 1) → ℝ =>
        ((Perm.sign σ : ℤ) : ℝ) *
          (∏ k : Fin (m + 1), Kodd x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
          (∏ i : Fin (2 * m + 1), φ i (x i))) := by
    intro σ
    refine (integrable_prod_phi (fun i x => ‖φ i x‖) (fun i => (hφ i).norm)).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · refine ((aestronglyMeasurable_const.mul ?_).mul ?_)
      · exact Finset.aestronglyMeasurable_fun_prod _ fun k _ => (hKodd_meas _ _).aestronglyMeasurable
      · exact (integrable_prod_phi φ hφ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hs : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      have hk : ∏ k : Fin (m + 1), |Kodd x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)| ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => hKodd_abs x _ _)
      rw [hs, one_mul]
      simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) hk
  have hpf_int : pfaffian (Aodd φ) =
      ∫ x : Fin (2 * m + 1) → ℝ, pfaffian (Kodd x) * ∏ i : Fin (2 * m + 1), φ i (x i) := by
    unfold pfaffian
    simp_rw [integral_pair_prod_odd φ hφ, ← integral_const_mul]
    rw [← integral_finset_sum _ (fun σ _ => by simpa [mul_assoc] using hterm_int σ),
      ← integral_const_mul]
    congr 1; ext x
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hpf_integrable : Integrable (fun x : Fin (2 * m + 1) → ℝ =>
      pfaffian (Kodd x) * ∏ i : Fin (2 * m + 1), φ i (x i)) := by
    have heq : (fun x : Fin (2 * m + 1) → ℝ => pfaffian (Kodd x) * ∏ i : Fin (2 * m + 1), φ i (x i)) =
        fun x => (1 / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) *
          ∑ σ : Perm (Fin (2 * (m + 1))), ((Perm.sign σ : ℤ) : ℝ) *
            (∏ k : Fin (m + 1), Kodd x (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
            (∏ i : Fin (2 * m + 1), φ i (x i)) := by
      ext x; unfold pfaffian; rw [mul_assoc, Finset.sum_mul]
    rw [heq]
    exact (integrable_finset_sum _ fun σ _ => hterm_int σ).const_mul _
  rw [hpf_int, integral_eq_sum_chamber hpf_integrable]
  have hchamber : ∀ τ : Perm (Fin (2 * m + 1)),
      ∫ y in chamber (2 * m + 1) 1, pfaffian (Kodd (y ∘ τ.symm)) * ∏ i : Fin (2 * m + 1), φ i (y (τ.symm i)) =
      ∫ y in chamber (2 * m + 1) 1, ((Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin (2 * m + 1), φ i (y (τ.symm i)) := by
    intro τ
    -- Extend `τ.symm` to `Perm (Fin (2 * (m + 1)))` fixing `last = 2m + 1`
    let eLast : Fin (2 * m + 1) ⊕ Unit ≃ Fin (2 * (m + 1)) :=
      { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun _ => ⟨2 * m + 1, by omega⟩)
        invFun := fun i => if h : i.val < 2 * m + 1 then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
        left_inv := fun x => by cases x with
          | inl i => simp [i.isLt]
          | inr _ => simp
        right_inv := fun i => by
          by_cases h : i.val < 2 * m + 1
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
    let τext : Perm (Fin (2 * (m + 1))) := eLast.permCongr (Equiv.sumCongr τ.symm 1)
    have hsign_ext : Perm.sign τext = Perm.sign τ := by
      simp only [τext, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, mul_one]
      rw [show τ.symm = τ⁻¹ from rfl, map_inv]
      rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
    have hτext_lt : ∀ (i : Fin (2 * (m + 1))) (hi : i.val < 2 * m + 1),
        τext i = ⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ := fun i hi => by
      have h : eLast (Sum.inl ⟨i.val, hi⟩) = i := Fin.ext rfl
      conv_lhs => rw [← h]
      dsimp only [τext]
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
    have hτext_last : ∀ (i : Fin (2 * (m + 1))), ¬ i.val < 2 * m + 1 → τext i = ⟨2 * m + 1, by omega⟩ := by
      intro i hi
      have h : eLast (Sum.inr ()) = i := Fin.ext (by dsimp [eLast]; omega)
      conv_lhs => rw [← h]
      dsimp only [τext]
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
    refine setIntegral_congr_fun (chamber_measurable (2 * m + 1) 1) fun y hy => ?_
    have hKeq : Kodd (y ∘ τ.symm) = Matrix.of fun i j => signMat (m + 1) (τext i) (τext j) := by
      ext i j
      simp only [Kodd, signMat, Matrix.of_apply, Function.comp_apply]
      by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
      · simp only [hi, hj, ↓reduceDIte, hτext_lt i hi, hτext_lt j hj, sgnR]
        rcases lt_trichotomy (τ.symm ⟨i.val, hi⟩) (τ.symm ⟨j.val, hj⟩) with h | h | h
        · have hy' : y (τ.symm ⟨i.val, hi⟩) < y (τ.symm ⟨j.val, hj⟩) := hy h
          have hlt : (⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ : Fin (2 * (m + 1))) <
              ⟨(τ.symm ⟨j.val, hj⟩).val, by omega⟩ := h
          simp [hlt, show 0 < y (τ.symm ⟨j.val, hj⟩) - y (τ.symm ⟨i.val, hi⟩) by linarith]
        · have heq : (⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ : Fin (2 * (m + 1))) =
              ⟨(τ.symm ⟨j.val, hj⟩).val, by omega⟩ := Fin.ext (congrArg (Fin.val (n := 2 * m + 1)) h)
          simp [h, heq]
        · have hy' : y (τ.symm ⟨j.val, hj⟩) < y (τ.symm ⟨i.val, hi⟩) := hy h
          have hgt : (⟨(τ.symm ⟨j.val, hj⟩).val, by omega⟩ : Fin (2 * (m + 1))) <
              ⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ := h
          simp [hgt, not_lt_of_gt hgt,
            show ¬ 0 < y (τ.symm ⟨j.val, hj⟩) - y (τ.symm ⟨i.val, hi⟩) by linarith,
            show y (τ.symm ⟨j.val, hj⟩) - y (τ.symm ⟨i.val, hi⟩) < 0 by linarith]
      · simp only [hi, hj, ↓reduceDIte, hτext_lt i hi, hτext_last j hj]
        have hlt : (⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ : Fin (2 * (m + 1))) < ⟨2 * m + 1, by omega⟩ := by
          change (τ.symm ⟨i.val, hi⟩).val < 2 * m + 1; exact (τ.symm _).isLt
        simp [hlt]
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hτext_last i hi, hτext_lt j hj]
        have hgt : (⟨(τ.symm ⟨j.val, hj⟩).val, by omega⟩ : Fin (2 * (m + 1))) < ⟨2 * m + 1, by omega⟩ := by
          change (τ.symm ⟨j.val, hj⟩).val < 2 * m + 1; exact (τ.symm _).isLt
        simp [hgt, not_lt_of_gt hgt]
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hτext_last i hi, hτext_last j hj, lt_self_iff_false]
    rw [hKeq, pfaffian_reindex (signMat (m + 1)) τext, pfaffian_signMat, mul_one, hsign_ext]
  simp only [Function.comp_apply]
  simp_rw [hchamber]
  have hterm_ch : ∀ τ : Perm (Fin (2 * m + 1)),
      IntegrableOn (fun y : Fin (2 * m + 1) → ℝ => ((Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin (2 * m + 1), φ i (y (τ.symm i)))
        (chamber (2 * m + 1) 1) := by
    intro τ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m + 1) => ℝ) τ
    have h1 : Integrable (fun y : Fin (2 * m + 1) → ℝ => ∏ i : Fin (2 * m + 1), φ i (y (τ.symm i))) := by
      simpa [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using
        hmp.integrable_comp_of_integrable (integrable_prod_phi φ hφ)
    exact (h1.const_mul _).integrableOn
  rw [← integral_finset_sum _ fun τ _ => hterm_ch τ]
  refine setIntegral_congr_fun (chamber_measurable (2 * m + 1) 1) fun y _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  congr 1
  exact (Equiv.prod_comp τ (fun x => φ x (y (τ.symm x)))).symm.trans
    (Finset.prod_congr rfl fun j _ => by simp)

/-! ### Hyperbolic Vandermonde and exact Toeplitz±Hankel reduction of `integralValue` -/

lemma sum_centered_sq (N : ℕ) :
    ∑ i : Fin N, ((i.val : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 = ((N : ℝ) ^ 3 - (N : ℝ)) / 12 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum1 : ∑ i : Fin N, (i.val : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      clear ih
      induction N with
      | zero => simp
      | succ k ihk =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihk]; push_cast; ring
    have hexpand : ∑ i : Fin N, ((i.val : ℝ) - (((N + 1 : ℕ) : ℝ) - 1) / 2) ^ 2 =
        (∑ i : Fin N, ((i.val : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) -
        (∑ i : Fin N, ((i.val : ℝ) - ((N : ℝ) - 1) / 2)) + (N : ℝ) / 4 := by
      have hterm : ∀ i : Fin N,
          ((i.val : ℝ) - (((N + 1 : ℕ) : ℝ) - 1) / 2) ^ 2 =
          ((i.val : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 - ((i.val : ℝ) - ((N : ℝ) - 1) / 2) + 1 / 4 := by
        intro i; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum_zero : ∑ i : Fin N, ((i.val : ℝ) - ((N : ℝ) - 1) / 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hexpand, ih, hsum_zero]
    push_cast; ring

lemma sum_Ioi_card (N : ℕ) : ∑ i : Fin N, (Finset.Ioi i).card = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last N)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; simp [Finset.mem_Ioi, Fin.lt_def] at hj; omega
    have hcast : ∀ i : Fin N, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i
      have heq : Finset.Ioi i.castSucc = insert (Fin.last N) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hj
          by_cases hlast' : j = Fin.last N
          · left; exact hlast'
          · right
            refine ⟨⟨j.val, by have := j.isLt; have : j.val ≠ N := fun hv => hlast' (Fin.ext hv); omega⟩, ?_, Fin.ext rfl⟩
            exact hj
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · change i.val < N; exact i.isLt
          · exact hk
      rw [heq, Finset.card_insert_of_notMem, Finset.card_map]
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro k _ hk; have := congrArg Fin.val hk; dsimp at this; omega
    simp_rw [hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hlast, add_zero, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma sum_Ioi_add (N : ℕ) (y : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (y i + y j) = ((N : ℝ) - 1) * ∑ i : Fin N, y i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ Finset.Ioi (Fin.last N), (y (Fin.last N) + y j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [Finset.mem_Ioi, Fin.lt_def] at hj; omega
    have hcast : ∀ i : Fin N,
        ∑ j ∈ Finset.Ioi i.castSucc, (y i.castSucc + y j) =
        (∑ j ∈ Finset.Ioi i, (y i.castSucc + y j.castSucc)) + (y i.castSucc + y (Fin.last N)) := by
      intro i
      have heq : Finset.Ioi i.castSucc = insert (Fin.last N) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hj
          by_cases hlast' : j = Fin.last N
          · left; exact hlast'
          · right
            refine ⟨⟨j.val, by have := j.isLt; have : j.val ≠ N := fun hv => hlast' (Fin.ext hv); omega⟩, ?_, Fin.ext rfl⟩
            exact hj
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · change i.val < N; exact i.isLt
          · exact hk
      rw [heq, Finset.sum_insert, Finset.sum_map]
      · simp [add_comm]
      · simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _ hk; have := congrArg Fin.val hk; dsimp at this; omega
    simp_rw [hcast]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hlast, add_zero]
    rw [ih (fun i => y i.castSucc)]
    push_cast; ring

lemma sinh_prod_eq_det (N : ℕ) (y : Fin N → ℝ) :
    Real.exp (-(∑ i : Fin N, (y i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh (y j - y i) =
      (1 / (2 : ℝ) ^ (N.choose 2)) * (√π) ^ N * Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) *
        (Matrix.of fun i j : Fin N => gaussPdf ((i.val : ℝ) - ((N : ℝ) - 1) / 2) (y j)).det := by
  have h2sinh : ∀ a b : ℝ,
      Real.sinh (b - a) = (1 / 2 : ℝ) * Real.exp (-(a + b)) * (Real.exp (2 * b) - Real.exp (2 * a)) := by
    intro a b
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(a + b)) * Real.exp (2 * b) = Real.exp (b - a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(a + b)) * Real.exp (2 * a) = Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, mul_assoc, h1, mul_assoc, h2]; ring
  simp_rw [h2sinh, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum,
    Finset.prod_pow_eq_pow_sum, sum_Ioi_card, Finset.sum_neg_distrib, sum_Ioi_add]
  have hvand : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Real.exp (2 * y j) - Real.exp (2 * y i)) =
      (Matrix.of fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)).det := by
    rw [← Matrix.det_vandermonde (fun j : Fin N => Real.exp (2 * y j)), ← Matrix.det_transpose]
    congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hvand]
  -- Pull row factor `c_i = √π * exp(μ_i^2)` and col factor `d_j = exp(-(y j)^2 - (N - 1) * y j)`
  let μ : Fin N → ℝ := fun i => (i.val : ℝ) - ((N : ℝ) - 1) / 2
  have hmat : Matrix.of (fun i j : Fin N => gaussPdf (μ i) (y j)) =
      Matrix.diagonal (fun i : Fin N => (1 / √π) * Real.exp (-((μ i) ^ 2))) *
        Matrix.of (fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)) *
        Matrix.diagonal (fun j : Fin N => Real.exp (-((y j) ^ 2) - ((N : ℝ) - 1) * y j)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    unfold gaussPdf
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; dsimp only [μ]; ring
  have hdet_mat := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib, sum_centered_sq] at hdet_mat
  have hsum_col : ∑ j : Fin N, (-((y j) ^ 2) - ((N : ℝ) - 1) * y j) =
      -(∑ j : Fin N, (y j) ^ 2) + -(((N : ℝ) - 1) * ∑ j : Fin N, y j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hsum_col, Real.exp_add] at hdet_mat
  have hsqrt_ne : (√π) ^ N ≠ 0 := by positivity
  have hexp_ne : Real.exp (-(((N : ℝ) ^ 3 - (N : ℝ)) / 12)) ≠ 0 := (Real.exp_pos _).ne'
  have h2_eq : (1 / 2 : ℝ) ^ (N.choose 2) = 1 / (2 : ℝ) ^ (N.choose 2) := by rw [one_div, inv_pow, one_div]
  rw [h2_eq]
  have hprod_id : (√π) ^ N * (1 / √π) ^ N = 1 := by
    rw [← mul_pow, mul_one_div_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne', one_pow]
  have hexp_id : Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) *
      Real.exp (-(((N : ℝ) ^ 3 - (N : ℝ)) / 12)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hdet_mat]
  calc Real.exp (-(∑ i : Fin N, y i ^ 2)) *
        (1 / 2 ^ N.choose 2 * Real.exp (-(((N : ℝ) - 1) * ∑ i : Fin N, y i)) *
          (Matrix.of fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)).det)
      = 1 / 2 ^ N.choose 2 * 1 * 1 *
          ((Matrix.of fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)).det *
            (Real.exp (-(∑ j : Fin N, y j ^ 2)) * Real.exp (-(((N : ℝ) - 1) * ∑ j : Fin N, y j)))) := by ring
    _ = 1 / 2 ^ N.choose 2 * ((√π) ^ N * (1 / √π) ^ N) *
          (Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) * Real.exp (-(((N : ℝ) ^ 3 - (N : ℝ)) / 12))) *
          ((Matrix.of fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)).det *
            (Real.exp (-(∑ j : Fin N, y j ^ 2)) * Real.exp (-(((N : ℝ) - 1) * ∑ j : Fin N, y j)))) := by
        rw [hprod_id, hexp_id]
    _ = 1 / 2 ^ N.choose 2 * (√π) ^ N * Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) *
          ((1 / √π) ^ N * Real.exp (-(((N : ℝ) ^ 3 - (N : ℝ)) / 12)) *
            (Matrix.of fun i j : Fin N => Real.exp (2 * (i.val : ℝ) * y j)).det *
            (Real.exp (-(∑ j : Fin N, y j ^ 2)) * Real.exp (-(((N : ℝ) - 1) * ∑ j : Fin N, y j)))) := by ring

lemma sinh_abs_prod_perm (N : ℕ) (x : Fin N → ℝ) (τ : Perm (Fin N)) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x (τ i) - x (τ j)| =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| := by
  have hsym : ∀ z : Fin N → ℝ,
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |z i - z j|) ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, Real.sinh |z i - z j| := by
    intro z
    have hsplit : ∀ i : Fin N,
        ∏ j ∈ Finset.univ.erase i, Real.sinh |z i - z j| =
        (∏ j ∈ Finset.Ioi i, Real.sinh |z i - z j|) *
        (∏ j ∈ Finset.Iio i, Real.sinh |z i - z j|) := by
      intro i
      rw [← Finset.prod_union]
      · congr 1; ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      · exact Finset.disjoint_left.mpr fun j hj1 hj2 =>
          lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    simp_rw [hsplit, Finset.prod_mul_distrib, sq]
    congr 1
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_nbij (fun p : Σ i : Fin N, Fin N => ⟨p.2, p.1⟩)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h => by
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
      (fun p hp => ⟨⟨p.2, p.1⟩, by
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢
        exact hp, rfl⟩)
      (fun p _ => by simp [abs_sub_comm])
  have hsq_eq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x (τ i) - x (τ j)|) ^ 2 =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|) ^ 2 := by
    rw [show (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x (τ i) - x (τ j)|) ^ 2 =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, Real.sinh |x (τ i) - x (τ j)| from hsym (x ∘ τ),
      hsym x]
    rw [← Equiv.prod_comp τ (fun i => ∏ j ∈ Finset.univ.erase i, Real.sinh |x i - x j|)]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_nbij τ (fun j hj => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hj).1 (τ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => τ.injective h)
      (fun j hj => ⟨τ.symm j, Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp hj)).1 (by rw [← h, τ.apply_symm_apply]),
          Finset.mem_univ _⟩), τ.apply_symm_apply j⟩)
      (fun _ _ => rfl)
  have ha : 0 ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x (τ i) - x (τ j)| :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _)
  have hb : 0 ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _)
  nlinarith

lemma continuous_integrand (N : ℕ) :
    Continuous (fun x : Fin N → ℝ =>
      Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|) := by
  refine (Real.continuous_exp.comp (continuous_finset_sum _ fun i _ =>
    (continuous_apply i).pow 2).neg).mul ?_
  exact continuous_finset_prod _ fun i _ => continuous_finset_prod _ fun j _ =>
    Real.continuous_sinh.comp ((continuous_apply i).sub (continuous_apply j)).abs

lemma integralValue_integrable (N : ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|) := by
  let c : ℝ := (N : ℝ) - 1
  let g1d : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) + c * t) + Real.exp (-(t ^ 2) - c * t)
  have hg1d_int : Integrable g1d := by
    have hpos : Integrable fun t : ℝ => Real.exp (-(t ^ 2) + c * t) := by
      have heq : (fun t : ℝ => Real.exp (-(t ^ 2) + c * t)) =
          fun t => (√π * Real.exp (c ^ 2 / 4)) * gaussPdf (c / 2) t := by
        ext t; unfold gaussPdf
        have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [show √π * Real.exp (c ^ 2 / 4) * (1 / √π * Real.exp (-((t - c / 2) ^ 2))) =
          Real.exp (c ^ 2 / 4) * Real.exp (-((t - c / 2) ^ 2)) by field_simp, ← Real.exp_add]
        congr 1; ring
      rw [heq]; exact (integrable_gaussPdf _).const_mul _
    have hneg : Integrable fun t : ℝ => Real.exp (-(t ^ 2) - c * t) := by
      have heq : (fun t : ℝ => Real.exp (-(t ^ 2) - c * t)) =
          fun t => (√π * Real.exp (c ^ 2 / 4)) * gaussPdf (-(c / 2)) t := by
        ext t; unfold gaussPdf
        have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [show √π * Real.exp (c ^ 2 / 4) * (1 / √π * Real.exp (-((t - -(c / 2)) ^ 2))) =
          Real.exp (c ^ 2 / 4) * Real.exp (-((t - -(c / 2)) ^ 2)) by field_simp, ← Real.exp_add]
        congr 1; ring
      rw [heq]; exact (integrable_gaussPdf _).const_mul _
    exact hpos.add hneg
  refine (integrable_prod_phi (fun _ : Fin N => g1d) (fun _ => hg1d_int)).mono'
    (continuous_integrand N).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hF_nonneg : 0 ≤ Real.exp (-(∑ i : Fin N, (x i) ^ 2)) *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hF_nonneg]
  have hsinh_le : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
      Real.sinh |x i - x j| ≤ Real.exp (|x i| + |x j|) := by
    intro i j _
    have h1 : Real.sinh |x i - x j| ≤ Real.exp |x i - x j| := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos |x i - x j|, Real.exp_pos (-|x i - x j|)]
    exact h1.trans (Real.exp_le_exp.mpr (abs_sub (x i) (x j)))
  have hprod_le : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| ≤
      Real.exp (c * ∑ i : Fin N, |x i|) := by
    calc ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|
        ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.exp (|x i| + |x j|) :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _))
            (fun i _ => Finset.prod_le_prod (fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _)) (hsinh_le i))
      _ = Real.exp (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| + |x j|)) := by
          simp_rw [← Real.exp_sum]
      _ = Real.exp (c * ∑ i : Fin N, |x i|) := by rw [sum_Ioi_add N (fun i => |x i|)]
  calc Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|
      ≤ Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * Real.exp (c * ∑ i : Fin N, |x i|) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = ∏ i : Fin N, Real.exp (-((x i) ^ 2) + c * |x i|) := by
        rw [← Real.exp_add, ← Real.exp_sum]; congr 1
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ ≤ ∏ i : Fin N, g1d (x i) := by
        refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
        dsimp only [g1d]
        rcases le_or_gt 0 (x i) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(x i ^ 2) - c * x i)]
        · rw [abs_of_neg h, show -(x i ^ 2) + c * (-x i) = -(x i ^ 2) - c * x i by ring]
          linarith [Real.exp_pos (-(x i ^ 2) + c * x i)]

lemma integralValue_eq_ordered_det (N : ℕ) :
    OMA.S_mo_209086.integralValue N =
      (N.factorial : ℝ) / (2 : ℝ) ^ (N.choose 2) * (√π) ^ N *
        Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) *
        ∫ y in chamber N 1,
          (Matrix.of fun i j : Fin N => gaussPdf ((i.val : ℝ) - ((N : ℝ) - 1) / 2) (y j)).det := by
  let F : (Fin N → ℝ) → ℝ := fun x =>
    Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|
  change ∫ x : Fin N → ℝ, F x = _
  rw [integral_eq_sum_chamber (integralValue_integrable N)]
  have hF_inv : ∀ (τ : Perm (Fin N)) (y : Fin N → ℝ), F (y ∘ τ.symm) = F y := by
    intro τ y
    unfold F
    simp only [Function.comp_apply]
    congr 1
    · congr 2; exact Equiv.sum_comp τ.symm (fun i => (y i) ^ 2)
    · exact sinh_abs_prod_perm N y τ.symm
  have hsum_eq : ∑ τ : Perm (Fin N), ∫ y in chamber N 1, F (y ∘ τ.symm) =
      ∑ _τ : Perm (Fin N), ∫ y in chamber N 1, F y :=
    Finset.sum_congr rfl fun τ _ => setIntegral_congr_fun (chamber_measurable N 1) fun y _ => hF_inv τ y
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hon : ∫ y in chamber N 1, F y =
      (1 / (2 : ℝ) ^ (N.choose 2)) * (√π) ^ N * Real.exp (((N : ℝ) ^ 3 - (N : ℝ)) / 12) *
      ∫ y in chamber N 1,
        (Matrix.of fun i j : Fin N => gaussPdf ((i.val : ℝ) - ((N : ℝ) - 1) / 2) (y j)).det := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (chamber_measurable N 1) fun y hy => ?_
    have hprod : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |y i - y j| =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh (y j - y i) := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
      have hlt : y i < y j := hy (Finset.mem_Ioi.mp hj)
      rw [abs_sub_comm, abs_of_pos (by linarith)]
    dsimp only [F]; rw [hprod]; exact sinh_prod_eq_det N y
  rw [hon]; ring

lemma integralValue_pos (N : ℕ) : 0 < OMA.S_mo_209086.integralValue N := by
  let F : (Fin N → ℝ) → ℝ := fun x =>
    Real.exp (-(∑ i : Fin N, (x i) ^ 2)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|
  change 0 < ∫ x : Fin N → ℝ, F x
  let x₀ : Fin N → ℝ := fun i => (i.val : ℝ)
  have hpos : 0 < F x₀ := by
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
    rw [Real.sinh_pos_iff, abs_pos, sub_ne_zero]
    have hlt : i < j := Finset.mem_Ioi.mp hj
    exact ne_of_lt (Nat.cast_lt.mpr hlt)
  exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) (continuous_integrand N)
    (integralValue_integrable N)
    (fun x => mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _)))
    hpos.ne'

/-- Exact reduction of `integralValue (2 * m)` to the Case I Toeplitz+Hankel determinant `Mplus`. -/
theorem integralValue_even (m : ℕ) :
    OMA.S_mo_209086.integralValue (2 * m) =
      ((2 * m).factorial : ℝ) / (2 : ℝ) ^ ((2 * m).choose 2) * (√π) ^ (2 * m) *
        Real.exp ((((2 * m : ℕ) : ℝ) ^ 3 - ((2 * m : ℕ) : ℝ)) / 12) *
        (Mplus ghatZ m).det := by
  rw [integralValue_eq_ordered_det (2 * m)]
  let φ : Fin (2 * m) → ℝ → ℝ := fun i x => gaussPdf ((i.val : ℝ) - (((2 * m : ℕ) : ℝ) - 1) / 2) x
  have hdb := deBruijn_even φ (fun i => integrable_gaussPdf _)
  have hA_eq : Matrix.of (fun i j : Fin (2 * m) => ∫ u : ℝ, ∫ v : ℝ, sgnR (v - u) * (φ i u * φ j v)) =
      skewEven m := by
    ext i j
    simp only [Matrix.of_apply, skewEven, φ, integral_sgn_gaussPdf]
    congr 1; ring
  rw [hA_eq] at hdb
  have hpf_pos : 0 < pfaffian (skewEven m) := by
    have hval := integralValue_pos (2 * m)
    rw [integralValue_eq_ordered_det (2 * m)] at hval
    have hdb' : ∫ y in chamber (2 * m) 1, (Matrix.of fun i j => φ i (y j)).det = pfaffian (skewEven m) := hdb.symm
    change 0 < _ * ∫ y in chamber (2 * m) 1, (Matrix.of fun i j => φ i (y j)).det at hval
    rw [hdb'] at hval
    have hpre_pos : 0 < ((2 * m).factorial : ℝ) / (2 : ℝ) ^ ((2 * m).choose 2) * (√π) ^ (2 * m) *
        Real.exp ((((2 * m : ℕ) : ℝ) ^ 3 - ((2 * m : ℕ) : ℝ)) / 12) := by positivity
    exact pos_of_mul_pos_right hval hpre_pos.le
  have hskew : ∀ i j : Fin (2 * m), skewEven m j i = -skewEven m i j := fun i j => by
    simp only [skewEven, Matrix.of_apply]
    rw [show (i.val : ℝ) - (j.val : ℝ) = -((j.val : ℝ) - (i.val : ℝ)) by ring, erfS_neg]
  have hsq : (pfaffian (skewEven m)) ^ 2 = ((Mplus ghatZ m).det) ^ 2 := by
    rw [pfaffian_sq_eq_det (skewEven m) hskew, det_skewEven_eq_Mplus_sq]
  have hdet_pos : 0 < (Mplus ghatZ m).det := Mplus_ghatZ_det_pos m
  have hpf_eq : pfaffian (skewEven m) = (Mplus ghatZ m).det := by nlinarith
  change _ * ∫ y in chamber (2 * m) 1, (Matrix.of fun i j => φ i (y j)).det = _
  rw [← hdb, hpf_eq]

/-- Exact reduction of `integralValue (2 * m + 1)` to the Case III Toeplitz-Hankel determinant `Mminus`. -/
theorem integralValue_odd (m : ℕ) :
    OMA.S_mo_209086.integralValue (2 * m + 1) =
      ((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ ((2 * m + 1).choose 2) * (√π) ^ (2 * m + 1) *
        Real.exp ((((2 * m + 1 : ℕ) : ℝ) ^ 3 - ((2 * m + 1 : ℕ) : ℝ)) / 12) *
        (Mminus ghatZ m).det := by
  rw [integralValue_eq_ordered_det (2 * m + 1)]
  let φ : Fin (2 * m + 1) → ℝ → ℝ := fun i x => gaussPdf ((i.val : ℝ) - (((2 * m + 1 : ℕ) : ℝ) - 1) / 2) x
  have hdb := deBruijn_odd φ (fun i => integrable_gaussPdf _)
  have hA_eq : Aodd φ = skewOdd m := by
    ext i j
    simp only [Aodd, skewOdd, Matrix.of_apply, φ]
    by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, integral_sgn_gaussPdf]
      congr 1; ring
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, integral_gaussPdf]
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, integral_gaussPdf]
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
  rw [hA_eq] at hdb
  have hpf_pos : 0 < pfaffian (skewOdd m) := by
    have hval := integralValue_pos (2 * m + 1)
    rw [integralValue_eq_ordered_det (2 * m + 1)] at hval
    have hdb' : ∫ y in chamber (2 * m + 1) 1, (Matrix.of fun i j => φ i (y j)).det = pfaffian (skewOdd m) := hdb.symm
    change 0 < _ * ∫ y in chamber (2 * m + 1) 1, (Matrix.of fun i j => φ i (y j)).det at hval
    rw [hdb'] at hval
    have hpre_pos : 0 < ((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ ((2 * m + 1).choose 2) * (√π) ^ (2 * m + 1) *
        Real.exp ((((2 * m + 1 : ℕ) : ℝ) ^ 3 - ((2 * m + 1 : ℕ) : ℝ)) / 12) := by positivity
    exact pos_of_mul_pos_right hval hpre_pos.le
  have hskew : ∀ i j : Fin (2 * (m + 1)), skewOdd m j i = -skewOdd m i j := fun i j => by
    simp only [skewOdd, Matrix.of_apply]
    by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
    · simp only [hi, hj, ↓reduceIte]
      rw [show (i.val : ℝ) - (j.val : ℝ) = -((j.val : ℝ) - (i.val : ℝ)) by ring, erfS_neg]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hsq : (pfaffian (skewOdd m)) ^ 2 = ((Mminus ghatZ m).det) ^ 2 := by
    rw [pfaffian_sq_eq_det (skewOdd m) hskew, det_skewOdd_eq_Mminus_sq]
  have hdet_pos : 0 < (Mminus ghatZ m).det := Mminus_ghatZ_det_pos m
  have hpf_eq : pfaffian (skewOdd m) = (Mminus ghatZ m).det := by nlinarith
  change _ * ∫ y in chamber (2 * m + 1) 1, (Matrix.of fun i j => φ i (y j)).det = _
  rw [← hdb, hpf_eq]

end MO209086

/-!
# Wiener-Hopf factorization for the deformed symbol `g_t(θ) = exp(t * log(gReal θ))`

Defines the recursive Wiener-Hopf coefficients `bCoeff t n`, proves uniform exponential decay for
`t ∈ [-1, 1]`, pure algebraic convolution identities `bCoeff_conv_neg` and `bCoeff_deriv_conv_neg`,
Fourier series identification `ghatT_eq_integral`, boundary values at `t = 0, 1`, differentiation
`hasDerivAt_ghatT`, and the convolution collapse `ghatT_conv_cCoeff`.
-/

namespace MO209086

open MeasureTheory Real Complex Filter Topology
open scoped BigOperators Real

/-! ### Recursive Wiener-Hopf coefficients `bCoeff` and algebraic identities -/

/-- Even integer-indexed Fourier coefficients of `log (gReal θ)`. -/
noncomputable def ellZ (k : ℤ) : ℝ := OMA.S_mo_209086.ell k.natAbs

lemma ellZ_neg (k : ℤ) : ellZ (-k) = ellZ k := by
  simp [ellZ]

/-- Taylor coefficients of `exp(t * (ell 0 / 2 + ∑_{k ≥ 1} ell k * z^k))`. -/
noncomputable def bCoeff (t : ℝ) : ℕ → ℝ
  | 0 => Real.exp (t * OMA.S_mo_209086.ell 0 / 2)
  | n + 1 => (t / ((n + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (n + 1),
        (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (n - j)
termination_by n => n
decreasing_by omega

lemma bCoeff_zero (t : ℝ) : bCoeff t 0 = Real.exp (t * OMA.S_mo_209086.ell 0 / 2) := by
  rw [bCoeff]

lemma bCoeff_succ (t : ℝ) (n : ℕ) :
    bCoeff t (n + 1) = (t / ((n + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (n + 1),
        (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (n - j) := by
  rw [bCoeff]

lemma bCoeff_at_zero (n : ℕ) : bCoeff 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [bCoeff_zero]
  | succ n => simp [bCoeff_succ]

lemma mul_bCoeff_succ (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * bCoeff t (n + 1) =
      t * ∑ j ∈ Finset.range (n + 1),
        (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (n - j) := by
  rw [bCoeff_succ]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

/-- Convolution `P t m = ∑_{r=0}^m bCoeff t r * bCoeff (-t) (m - r)`. -/
private noncomputable def convP (t : ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), bCoeff t r * bCoeff (-t) (m - r)

/-- Weighted convolution `Q t m = ∑_{r=0}^m r * bCoeff t r * bCoeff (-t) (m - r)`. -/
private noncomputable def convQ (t : ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (r : ℝ) * bCoeff t r * bCoeff (-t) (m - r)

private lemma convP_neg (t : ℝ) (m : ℕ) : convP (-t) m = convP t m := by
  unfold convP
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : m + 1 - 1 - r = m - r := by omega
  have h2 : m - (m - r) = r := by omega
  rw [h1, h2, neg_neg, mul_comm]

private lemma convQ_add_neg (t : ℝ) (m : ℕ) : convQ t m + convQ (-t) m = (m : ℝ) * convP t m := by
  have hrev : convQ (-t) m =
      ∑ r ∈ Finset.range (m + 1), ((m - r : ℕ) : ℝ) * bCoeff t r * bCoeff (-t) (m - r) := by
    unfold convQ
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : m + 1 - 1 - r = m - r := by omega
    have h2 : m - (m - r) = r := by omega
    rw [h1, h2, neg_neg]; ring
  rw [hrev, convQ, convP, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.cast_sub hrm]; ring

private lemma convQ_eq_sum_convP (t : ℝ) (m : ℕ) :
    convQ t m = t * ∑ j ∈ Finset.range m,
      (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * convP t (m - 1 - j) := by
  unfold convQ
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hstep : ∀ k ∈ Finset.range m,
      ((k + 1 : ℕ) : ℝ) * bCoeff t (k + 1) * bCoeff (-t) (m - (k + 1)) =
      ∑ j ∈ Finset.range (k + 1),
        t * (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) *
          (bCoeff t (k - j) * bCoeff (-t) (m - 1 - k)) := by
    intro k _
    rw [mul_bCoeff_succ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : m - (k + 1) = m - 1 - k := by omega
    rw [hsub]; ring
  rw [Finset.sum_congr rfl hstep]
  -- Swap `∑ k < m, ∑ j ≤ k` to `∑ j < m, ∑ u ≤ m - 1 - j` with `u = k - j`
  rw [Finset.sum_sigma', Finset.mul_sum]
  have hrhs : ∑ j ∈ Finset.range m,
      t * ((((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * convP t (m - 1 - j)) =
      ∑ p ∈ (Finset.range m).sigma (fun j => Finset.range (m - 1 - j + 1)),
        t * (((p.1 + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (p.1 + 1)) *
          (bCoeff t p.2 * bCoeff (-t) (m - 1 - p.1 - p.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold convP
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hrhs]
  refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega)
    (fun p₁ hp₁ p₂ hp₂ h => by
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h1 : b₁ = b₂ := congrArg Sigma.fst h
      have h2 : a₁ - b₁ = a₂ - b₂ := eq_of_heq (by simpa [h1] using congrArg Sigma.snd h)
      subst h1
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun q hq => by
      rcases q with ⟨j, u⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨j + u, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : m - 1 - p.2 - (p.1 - p.2) = m - 1 - p.1 := by omega
      rw [h1])

/-- Pure algebraic Wiener-Hopf inverse identity `b(t) * b(-t) = 1`. -/
lemma bCoeff_conv_neg (t : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), bCoeff t r * bCoeff (-t) (n - r) = if n = 0 then 1 else 0 := by
  change convP t n = if n = 0 then 1 else 0
  cases n with
  | zero =>
    simp only [convP, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      bCoeff_zero, ← Real.exp_add, ↓reduceIte]
    rw [show t * OMA.S_mo_209086.ell 0 / 2 + -t * OMA.S_mo_209086.ell 0 / 2 = 0 by ring,
      Real.exp_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hq_neg : convQ (-t) (k + 1) = -convQ t (k + 1) := by
      rw [convQ_eq_sum_convP (-t), convQ_eq_sum_convP t]
      simp_rw [convP_neg]
      ring
    have hsum := convQ_add_neg t (k + 1)
    rw [hq_neg, add_neg_cancel] at hsum
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact (mul_eq_zero.mp hsum.symm).resolve_left hne

/-- Pure algebraic logarithmic derivative identity `∑_{r=0}^k r * b_r(t) * b_{k-r}(-t) = t * k * ell k`. -/
lemma bCoeff_deriv_conv_neg (t : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (r : ℝ) * bCoeff t r * bCoeff (-t) (k - r) =
      t * (k : ℝ) * OMA.S_mo_209086.ell k := by
  change convQ t k = _
  rw [convQ_eq_sum_convP t k]
  cases k with
  | zero => simp
  | succ m =>
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * convP t (m + 1 - 1 - j) =
        if j = m then ((m + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (m + 1) else 0 := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp : convP t (m + 1 - 1 - j) = if m + 1 - 1 - j = 0 then 1 else 0 := bCoeff_conv_neg t _
      rw [hp]
      by_cases heq : j = m
      · subst heq; simp
      · have hne : m + 1 - 1 - j ≠ 0 := by omega
        simp only [heq, hne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
    ring

/-! ### Uniform exponential decay of `bCoeff t n` for `t ∈ [-1, 1]` -/

lemma summable_nat_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (n : ℝ) * r ^ n := by
  by_cases h0 : r = 0
  · subst h0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hne : n ≠ 0 := by simpa using hn
    simp [zero_pow hne]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    let s : ℝ := (r + 1) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hrs : 1 < s / r := (one_lt_div hr_pos).mpr (by dsimp [s]; linarith)
    have hlog : 0 < Real.log (s / r) := Real.log_pos hrs
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one hs0.le hs1).mul_left (1 / Real.log (s / r)))
    have hexp : (n : ℝ) * Real.log (s / r) ≤ (s / r) ^ n := by
      have h1 : (n : ℝ) * Real.log (s / r) ≤ Real.exp ((n : ℝ) * Real.log (s / r)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * Real.log (s / r))]
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : (0 : ℝ) < s / r)] at h1
      exact h1
    have h2 : (n : ℝ) ≤ (1 / Real.log (s / r)) * (s / r) ^ n := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog]; exact hexp
    calc (n : ℝ) * r ^ n ≤ ((1 / Real.log (s / r)) * (s / r) ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0 n)
      _ = (1 / Real.log (s / r)) * s ^ n := by
          rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr_pos.ne']

lemma bCoeff_bounded_each (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Set.Icc (-1 : ℝ) 1, |bCoeff t n| ≤ K := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨Real.exp (|OMA.S_mo_209086.ell 0| / 2), (Real.exp_pos _).le, fun t ht => ?_⟩
      rw [bCoeff_zero, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have h1 : t * OMA.S_mo_209086.ell 0 ≤ |t * OMA.S_mo_209086.ell 0| := le_abs_self _
      rw [abs_mul] at h1
      nlinarith [abs_nonneg (OMA.S_mo_209086.ell 0)]
    | succ m =>
      choose K hK0 hK using fun j : Fin (m + 1) => ih (m - j.val) (by omega)
      let B : ℝ := ∑ j : Fin (m + 1), (((j.val + 1 : ℕ) : ℝ) * |OMA.S_mo_209086.ell (j.val + 1)|) * K j
      refine ⟨B, Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hK0 j), fun t ht => ?_⟩
      rw [bCoeff_succ, abs_mul, abs_div]
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have hm1 : (1 : ℝ) ≤ |((m + 1 : ℕ) : ℝ)| := by
        rw [abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m))]; exact_mod_cast Nat.succ_pos m
      have hdiv : |t| / |((m + 1 : ℕ) : ℝ)| ≤ 1 := (div_le_one (by linarith)).mpr (ht1.trans hm1)
      calc |t| / |((m + 1 : ℕ) : ℝ)| * |∑ j ∈ Finset.range (m + 1),
              (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (m - j)|
          ≤ 1 * ∑ j ∈ Finset.range (m + 1),
              |(((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (m - j)| :=
            mul_le_mul hdiv (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ = ∑ j : Fin (m + 1),
              |(((j.val + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j.val + 1)) * bCoeff t (m - j.val)| := by
            rw [one_mul, ← Fin.sum_univ_eq_sum_range]
        _ ≤ B := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos j.val))]
            exact mul_le_mul_of_nonneg_left (hK j t ht) (by positivity)

lemma exists_bCoeff_decay :
    ∃ (q : ℝ) (M_ell : ℝ) (A_b : ℝ),
      0 < q ∧ q < 1 ∧ 0 < M_ell ∧ 0 < A_b ∧
      (∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M_ell * q ^ k) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n) := by
  obtain ⟨M, hM_pos, ρ, hρ0, hρ1, hdecay⟩ := ell_exponential_decay
  let q : ℝ := (ρ + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hρq : ρ < q := by dsimp [q]; linarith
  have hrat_pos : 0 < ρ / q := div_pos hρ0 hq0
  have hrat_lt : ρ / q < 1 := (div_lt_one hq0).mpr hρq
  -- Bound `∑_{j=0}^∞ (j + 1) * (ρ / q)^(j + 1) = (ρ/q) / (1 - ρ/q)^2`
  have hsum_ar : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (ρ / q) ^ (j + 1) := by
    have h1 := summable_nat_mul_geom (r := ρ / q) hrat_pos.le hrat_lt
    have h2 : Summable fun j : ℕ => (ρ / q) ^ (j + 1) :=
      (summable_geometric_of_lt_one hrat_pos.le hrat_lt).mul_right (ρ / q) |> fun h => by
        simpa [pow_succ] using h
    have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (ρ / q) ^ (j + 1)) =
        fun j : ℕ => ((j : ℝ) * (ρ / q) ^ j) * (ρ / q) + (ρ / q) ^ (j + 1) := by
      ext j; push_cast; rw [pow_succ]; ring
    rw [heq]; exact (h1.mul_right (ρ / q)).add h2
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (ρ / q) ^ (j + 1)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun j => by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M * S)
  choose K hK0 hK using bCoeff_bounded_each
  let A_b : ℝ := max 1 (∑ n ∈ Finset.range (N₀ + 1), K n / q ^ n)
  have hA_pos : 0 < A_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA_small : ∀ n ≤ N₀, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |bCoeff t n| ≤ A_b * q ^ n := by
    intro n hn t ht
    have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle : K n / q ^ n ≤ A_b :=
      (Finset.single_le_sum (fun m _ => div_nonneg (hK0 m) (pow_nonneg hq0.le m)) hmem).trans
        (le_max_right _ _)
    have h1 : K n ≤ A_b * q ^ n := (div_le_iff₀ (pow_pos hq0 n)).mp hle
    exact (hK n t ht).trans h1
  refine ⟨q, M, A_b, hq0, hq1, hM_pos, hA_pos, fun k => ?_, fun t ht n => ?_⟩
  · exact (hdecay k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρq.le k) hM_pos.le)
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n ≤ N₀
      · exact hA_small n hn t ht
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [bCoeff_succ, abs_mul, abs_div, abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m))]
        have ht1 : |t| ≤ 1 := abs_le.mpr ht
        have hsum_le : |∑ j ∈ Finset.range (m + 1),
            (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (m - j)| ≤
            A_b * q ^ (m + 1) * (M * S) := by
          calc |∑ j ∈ Finset.range (m + 1),
                (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (m - j)|
              ≤ ∑ j ∈ Finset.range (m + 1),
                (((j + 1 : ℕ) : ℝ) * |OMA.S_mo_209086.ell (j + 1)|) * |bCoeff t (m - j)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                rw [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j))]
            _ ≤ ∑ j ∈ Finset.range (m + 1),
                (((j + 1 : ℕ) : ℝ) * (M * ρ ^ (j + 1))) * (A_b * q ^ (m - j)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := hdecay (j + 1)
                have h2 := ih (m - j) (by omega)
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
            _ = A_b * q ^ (m + 1) * (M * ∑ j ∈ Finset.range (m + 1),
                ((j + 1 : ℕ) : ℝ) * (ρ / q) ^ (j + 1)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hqpow : q ^ (m + 1) / q ^ (j + 1) = q ^ (m - j) := by
                  rw [div_eq_iff (pow_pos hq0 _).ne', ← pow_add]
                  congr 1; omega
                have hdp : (ρ / q) ^ (j + 1) = ρ ^ (j + 1) / q ^ (j + 1) := div_pow ρ q (j + 1)
                rw [hdp, ← hqpow]; ring
            _ ≤ A_b * q ^ (m + 1) * (M * S) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM_pos.le) (by positivity)
                exact hsum_ar.sum_le_tsum (Finset.range (m + 1)) (fun j _ => by positivity)
        have hcoeff : (M * S) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
          have hgt : (N₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show N₀ ≤ m + 1 by omega)
          linarith
        calc |t| / ((m + 1 : ℕ) : ℝ) * |∑ j ∈ Finset.range (m + 1),
              (((j + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (j + 1)) * bCoeff t (m - j)|
            ≤ 1 / ((m + 1 : ℕ) : ℝ) * (A_b * q ^ (m + 1) * (M * S)) :=
              mul_le_mul (div_le_div_of_nonneg_right ht1 (Nat.cast_nonneg _)) hsum_le (abs_nonneg _) (by positivity)
          _ = A_b * q ^ (m + 1) * ((M * S) / ((m + 1 : ℕ) : ℝ)) := by ring
          _ ≤ A_b * q ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
          _ = A_b * q ^ (m + 1) := mul_one _

/-! ### Power series identification `∑' n, bCoeff t n * e^{inθ} = exp(t * L_+(e^{iθ}))` -/

/-- Analytic half-logarithm `L_+(z) = ell 0 / 2 + ∑_{k ≥ 1} ell k * z^k`. -/
noncomputable def Lplus (z : ℂ) : ℂ :=
  ((OMA.S_mo_209086.ell 0 / 2 : ℝ) : ℂ) +
    ∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * z ^ (k + 1)

lemma tsum_bCoeff_exp_I {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    ∑' n : ℕ, (bCoeff t n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Lplus (Complex.exp ((θ : ℂ) * Complex.I))) := by
  obtain ⟨q, M_ell, A_b, hq0, hq1, hM_pos, hA_pos, hdecay_ell, hdecay_b⟩ := exists_bCoeff_decay
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_pow : ∀ n : ℕ, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = z ^ n := fun n => by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hz_pow]
  -- Radius `R > 1` with `q * R < 1`, namely `R = (1 + 1 / q) / 2`
  let R : ℝ := (1 + 1 / q) / 2
  have hR_gt1 : 1 < R := by
    have : 1 < 1 / q := (one_lt_div hq0).mpr hq1
    dsimp [R]; linarith
  have hqR_pos : 0 < q * R := by positivity
  have hqR_lt1 : q * R < 1 := by
    dsimp [R]
    have hqne : q ≠ 0 := hq0.ne'
    have heq : q * ((1 + 1 / q) / 2) = (q + 1) / 2 := by field_simp
    rw [heq]; linarith
  let B : ℝ → ℂ := fun s => ∑' n : ℕ, (bCoeff t n : ℂ) * (s : ℂ) ^ n * z ^ n
  let L : ℝ → ℂ := fun s =>
    ((OMA.S_mo_209086.ell 0 / 2 : ℝ) : ℂ) +
      ∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (s : ℂ) ^ (k + 1) * z ^ (k + 1)
  have hsum_geom : Summable fun n : ℕ => ((n : ℝ) * (q * R) ^ n) :=
    summable_nat_mul_geom hqR_pos.le hqR_lt1
  have hsum_geom0 : Summable fun n : ℕ => (q * R) ^ n :=
    summable_geometric_of_lt_one hqR_pos.le hqR_lt1
  have hderiv_B : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt B (∑' n : ℕ, (bCoeff t n : ℂ) * ((n : ℂ) * (s : ℂ) ^ (n - 1)) * z ^ n) s := by
    intro s hs
    have hu : Summable fun n : ℕ => (A_b / R) * ((n : ℝ) * (q * R) ^ n) :=
      hsum_geom.mul_left (A_b / R)
    dsimp only [B]
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := (0 : ℝ))
      (g := fun n (x : ℝ) => (bCoeff t n : ℂ) * (x : ℂ) ^ n * z ^ n)
      (g' := fun n (x : ℝ) => (bCoeff t n : ℂ) * ((n : ℂ) * (x : ℂ) ^ (n - 1)) * z ^ n)
      hu isOpen_Ioo isPreconnected_Ioo (fun n y _ => ?_) (fun n y hy => ?_)
      ⟨by linarith, by linarith⟩ ?_ hs
    · have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ n)) ((n : ℂ) * (y : ℂ) ^ (n - 1)) y :=
        (hasDerivAt_pow n (y : ℂ)).comp_ofReal
      exact (h1.const_mul (bCoeff t n : ℂ)).mul_const (z ^ n)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one,
        norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      cases n with
      | zero => simp
      | succ k =>
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hRne : R ≠ 0 := by linarith
        calc |bCoeff t (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (A_b * q ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * R ^ k) :=
              mul_le_mul (hdecay_b t ht (k + 1))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_abs k) (Nat.cast_nonneg _))
                (by positivity) (by positivity)
          _ = (A_b / R) * (((k + 1 : ℕ) : ℝ) * (q * R) ^ (k + 1)) := by
              rw [mul_pow, pow_succ R k]; field_simp
    · refine Summable.of_norm_bounded (g := fun n => if n = 0 then |bCoeff t 0| else 0)
        (summable_of_ne_finset_zero (s := {0}) fun n hn => if_neg (Finset.notMem_singleton.mp hn)) fun n => ?_
      cases n with
      | zero => simp
      | succ k => simp
  have hderiv_L : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt L (∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) *
        (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k) * z ^ (k + 1)) s := by
    intro s hs
    have hts : HasDerivAt (fun x : ℝ => ∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) *
        (x : ℂ) ^ (k + 1) * z ^ (k + 1))
        (∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k) * z ^ (k + 1)) s := by
      have hu : Summable fun k : ℕ => (M_ell / R) * (((k + 1 : ℕ) : ℝ) * (q * R) ^ (k + 1)) :=
        ((summable_nat_add_iff 1).mpr hsum_geom).mul_left (M_ell / R)
      refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := (0 : ℝ))
        (g := fun k (x : ℝ) => ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (x : ℂ) ^ (k + 1) * z ^ (k + 1))
        (g' := fun k (x : ℝ) => ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) * z ^ (k + 1))
        hu isOpen_Ioo isPreconnected_Ioo (fun k y _ => ?_) (fun k y hy => ?_)
        ⟨by linarith, by linarith⟩ ?_ hs
      · have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ (k + 1))) (((k + 1 : ℕ) : ℂ) * (y : ℂ) ^ k) y := by
          simpa using (hasDerivAt_pow (k + 1) (y : ℂ)).comp_ofReal
        exact (h1.const_mul ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ)).mul_const (z ^ (k + 1))
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one,
          norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hRne : R ≠ 0 := by linarith
        calc |OMA.S_mo_209086.ell (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (M_ell * q ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * R ^ k) :=
              mul_le_mul (hdecay_ell (k + 1))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_abs k) (Nat.cast_nonneg _))
                (by positivity) (by positivity)
          _ = (M_ell / R) * (((k + 1 : ℕ) : ℝ) * (q * R) ^ (k + 1)) := by
              rw [mul_pow, pow_succ R k]; field_simp
      · simp [summable_zero]
    simpa [L] using hts.const_add ((OMA.S_mo_209086.ell 0 / 2 : ℝ) : ℂ)
  -- Show `B'(s) = t * L'(s) * B(s)` via Cauchy product for `s ∈ (-R, R)`
  have hode : ∀ s ∈ Set.Ioo (-R) R,
      (∑' n : ℕ, (bCoeff t n : ℂ) * ((n : ℂ) * (s : ℂ) ^ (n - 1)) * z ^ n) =
      (t : ℂ) * (∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) *
        (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k) * z ^ (k + 1)) * B s := by
    intro s hs
    have hs_abs : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    have hRne : R ≠ 0 := by linarith
    have hsum_L' : Summable fun k : ℕ =>
        ‖((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k) * z ^ (k + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (((summable_nat_add_iff 1).mpr hsum_geom).mul_left (M_ell / R))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one,
        norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |OMA.S_mo_209086.ell (k + 1)| * (((k + 1 : ℕ) : ℝ) * |s| ^ k)
          ≤ (M_ell * q ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * R ^ k) :=
            mul_le_mul (hdecay_ell (k + 1))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs_abs k) (Nat.cast_nonneg _))
              (by positivity) (by positivity)
        _ = (M_ell / R) * (((k + 1 : ℕ) : ℝ) * (q * R) ^ (k + 1)) := by
            rw [mul_pow, pow_succ R k]; field_simp
    have hsum_B : Summable fun n : ℕ => ‖(bCoeff t n : ℂ) * (s : ℂ) ^ n * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum_geom0.mul_left A_b)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one]
      calc |bCoeff t n| * |s| ^ n ≤ (A_b * q ^ n) * R ^ n :=
            mul_le_mul (hdecay_b t ht n) (pow_le_pow_left₀ (abs_nonneg _) hs_abs n) (by positivity) (by positivity)
        _ = A_b * (q * R) ^ n := by rw [mul_pow]; ring
    have hsum_B' : Summable fun n : ℕ => (bCoeff t n : ℂ) * ((n : ℂ) * (s : ℂ) ^ (n - 1)) * z ^ n := by
      refine Summable.of_norm_bounded (g := fun n => (A_b / R) * ((n : ℝ) * (q * R) ^ n))
        (hsum_geom.mul_left (A_b / R)) fun n => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm, one_pow, mul_one,
        norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      cases n with
      | zero => simp
      | succ k =>
        calc |bCoeff t (k + 1)| * (((k + 1 : ℕ) : ℝ) * |s| ^ k)
            ≤ (A_b * q ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * R ^ k) :=
              mul_le_mul (hdecay_b t ht (k + 1))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs_abs k) (Nat.cast_nonneg _))
                (by positivity) (by positivity)
          _ = (A_b / R) * (((k + 1 : ℕ) : ℝ) * (q * R) ^ (k + 1)) := by
              rw [mul_pow, pow_succ R k]; field_simp
    rw [hsum_B'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    rw [mul_assoc, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_L' hsum_B, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j r =>
      (((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ) * (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j) * z ^ (j + 1)) *
        ((bCoeff t r : ℂ) * (s : ℂ) ^ r * z ^ r))]
    have hmul : ((bCoeff t (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) =
        (t : ℂ) * ∑ j ∈ Finset.range (n + 1),
          (((j + 1 : ℕ) : ℂ) * ((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ)) * (bCoeff t (n - j) : ℂ) := by
      have hr := mul_bCoeff_succ t n
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
      push_cast at hc ⊢
      rw [mul_comm]; exact hc
    calc (bCoeff t (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) * z ^ (n + 1)
        = ((bCoeff t (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ)) * ((s : ℂ) ^ n * z ^ (n + 1)) := by ring
      _ = (t : ℂ) * ∑ j ∈ Finset.range (n + 1),
            ((((j + 1 : ℕ) : ℂ) * ((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ)) * (bCoeff t (n - j) : ℂ)) *
              ((s : ℂ) ^ n * z ^ (n + 1)) := by rw [hmul, mul_assoc, Finset.sum_mul]
      _ = (t : ℂ) * ∑ j ∈ Finset.range (n + 1),
            (((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ) * (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j) * z ^ (j + 1)) *
              ((bCoeff t (n - j) : ℂ) * (s : ℂ) ^ (n - j) * z ^ (n - j)) := by
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsp : (s : ℂ) ^ j * (s : ℂ) ^ (n - j) = (s : ℂ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
          have hzp : z ^ (j + 1) * z ^ (n - j) = z ^ (n + 1) := by rw [← pow_add]; congr 1; omega
          calc (((j + 1 : ℕ) : ℂ) * ((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ)) * (bCoeff t (n - j) : ℂ) *
                ((s : ℂ) ^ n * z ^ (n + 1))
              = (((j + 1 : ℕ) : ℂ) * ((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ)) * (bCoeff t (n - j) : ℂ) *
                (((s : ℂ) ^ j * (s : ℂ) ^ (n - j)) * (z ^ (j + 1) * z ^ (n - j))) := by rw [hsp, hzp]
            _ = (((OMA.S_mo_209086.ell (j + 1) : ℝ) : ℂ) * (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j) * z ^ (j + 1)) *
                ((bCoeff t (n - j) : ℂ) * (s : ℂ) ^ (n - j) * z ^ (n - j)) := by ring
  -- `G(s) = exp(-t * L(s)) * B(s)` has derivative 0 on `[0, 1]`, hence `G(1) = G(0) = 1`
  let G : ℝ → ℂ := fun s => Complex.exp (-(t : ℂ) * L s) * B s
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G 0 s := by
    intro s hs
    have hs' : s ∈ Set.Ioo (-R) R := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := ((hderiv_L s hs').const_mul (-(t : ℂ))).cexp
    have h2 := h1.mul (hderiv_B s hs')
    refine h2.congr_deriv ?_
    rw [hode s hs']
    ring
  have hG_const : G 1 = G 0 := by
    have hre : (G 1).re = (G 0).re := by
      have h := is_const_of_deriv_eq_zero (f := fun s => (G s).re)
      -- Use `Convex.is_const_of_fderivWithin_eq_zero` directly on `G` on `Set.Icc 0 1`
      have h0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (f := G) (fun s hs => (hG_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hG_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc zero_lt_one s hs)]
          ext; simp)
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      exact congrArg Complex.re h0.symm
    have him : (G 1).im = (G 0).im := by
      have h0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (f := G) (fun s hs => (hG_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hG_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc zero_lt_one s hs)]
          ext; simp)
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      exact congrArg Complex.im h0.symm
    exact Complex.ext hre him
  have hG0 : G 0 = 1 := by
    dsimp only [G, L, B]
    have hL0 : (∑' k : ℕ, ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (0 : ℂ) ^ (k + 1) * z ^ (k + 1)) = 0 := by
      simp
    have hB0 : (∑' n : ℕ, (bCoeff t n : ℂ) * (0 : ℂ) ^ n * z ^ n) = (bCoeff t 0 : ℂ) := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    rw [Complex.ofReal_zero, hL0, add_zero, hB0, bCoeff_zero, Complex.ofReal_exp, ← Complex.exp_add]
    rw [show -(t : ℂ) * ((OMA.S_mo_209086.ell 0 / 2 : ℝ) : ℂ) +
      ((t * OMA.S_mo_209086.ell 0 / 2 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
  have hG1 : G 1 = 1 := hG_const.trans hG0
  have hB1 : B 1 = ∑' n : ℕ, (bCoeff t n : ℂ) * z ^ n := by
    dsimp only [B]; simp
  have hL1 : L 1 = Lplus z := by
    dsimp only [L, Lplus]; simp
  dsimp only [G] at hG1
  rw [hB1, hL1] at hG1
  calc ∑' n : ℕ, (bCoeff t n : ℂ) * z ^ n
      = Complex.exp ((t : ℂ) * Lplus z) * (Complex.exp (-(t : ℂ) * Lplus z) * ∑' n : ℕ, (bCoeff t n : ℂ) * z ^ n) := by
        rw [← mul_assoc, ← Complex.exp_add, show (t : ℂ) * Lplus z + -(t : ℂ) * Lplus z = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp ((t : ℂ) * Lplus z) := by rw [hG1, mul_one]

/-! ### Deformed symbol `gRealT`, Fourier coefficients `ghatT`, and their properties -/

/-- Deformed positive even symbol `g_t(θ) = exp(t * log(gReal θ))`. -/
noncomputable def gRealT (t θ : ℝ) : ℝ :=
  Real.exp (t * Real.log (gReal θ))

/-- Wiener-Hopf Fourier coefficients `ghatT t k = ∑' r, bCoeff t r * bCoeff t (r + |k|)`. -/
noncomputable def ghatT (t : ℝ) (k : ℤ) : ℝ :=
  ∑' r : ℕ, bCoeff t r * bCoeff t (r + k.natAbs)

lemma ghatT_neg (t : ℝ) (k : ℤ) : ghatT t (-k) = ghatT t k := by
  simp [ghatT]

lemma ghatT_zero (k : ℤ) : ghatT 0 k = if k = 0 then 1 else 0 := by
  unfold ghatT
  by_cases hk : k = 0
  · subst hk
    simp only [Int.natAbs_zero, add_zero, ↓reduceIte]
    rw [tsum_eq_single 0]
    · simp [bCoeff_at_zero]
    · intro r hr; simp [bCoeff_at_zero, hr]
  · simp only [hk, ↓reduceIte]
    have hz : ∀ r : ℕ, bCoeff 0 r * bCoeff 0 (r + k.natAbs) = 0 := fun r => by
      have hne : r + k.natAbs ≠ 0 := by
        have : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
        omega
      rw [bCoeff_at_zero (r + k.natAbs), if_neg hne, mul_zero]
    simp [hz]

lemma exists_ghatT_decay :
    ∃ (q : ℝ) (M_ell : ℝ) (A_b : ℝ) (A_g : ℝ),
      0 < q ∧ q < 1 ∧ 0 < M_ell ∧ 0 < A_b ∧ 0 < A_g ∧
      (∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M_ell * q ^ k) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℤ, |ghatT t k| ≤ A_g * q ^ k.natAbs) := by
  obtain ⟨q, M_ell, A_b, hq0, hq1, hM_pos, hA_pos, hdecay_ell, hdecay_b⟩ := exists_bCoeff_decay
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  let A_g : ℝ := A_b ^ 2 / (1 - q ^ 2)
  have hAg_pos : 0 < A_g := div_pos (sq_pos_of_pos hA_pos) (by linarith)
  refine ⟨q, M_ell, A_b, A_g, hq0, hq1, hM_pos, hA_pos, hAg_pos, hdecay_ell, hdecay_b, fun t ht k => ?_⟩
  have hbound : ∀ r : ℕ, ‖bCoeff t r * bCoeff t (r + k.natAbs)‖ ≤ (A_b ^ 2 * q ^ k.natAbs) * (q ^ 2) ^ r := by
    intro r
    rw [Real.norm_eq_abs, abs_mul]
    calc |bCoeff t r| * |bCoeff t (r + k.natAbs)|
        ≤ (A_b * q ^ r) * (A_b * q ^ (r + k.natAbs)) :=
          mul_le_mul (hdecay_b t ht r) (hdecay_b t ht _) (abs_nonneg _) (by positivity)
      _ = (A_b ^ 2 * q ^ k.natAbs) * (q ^ 2) ^ r := by
          rw [pow_add, ← pow_mul]; ring
  have hsum_dom : Summable fun r : ℕ => (A_b ^ 2 * q ^ k.natAbs) * (q ^ 2) ^ r :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2_lt).mul_left _
  have htsum_norm : ‖ghatT t k‖ ≤ ∑' r : ℕ, (A_b ^ 2 * q ^ k.natAbs) * (q ^ 2) ^ r :=
    (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_dom hbound).norm).trans
      (Summable.tsum_le_tsum hbound (Summable.of_norm_bounded hsum_dom hbound).norm hsum_dom)
  rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt] at htsum_norm
  exact htsum_norm.trans_eq (by dsimp [A_g]; ring)

/-- Bijection `ℤ × ℕ ≃ ℕ × ℕ` pairing `(d, r)` with `(r + d, r)` for `d ≥ 0` and `(r, r + |d|)` for `d < 0`. -/
def pairDiffEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun := fun ⟨d, r⟩ =>
    if 0 ≤ d then (r + d.natAbs, r) else (r, r + d.natAbs)
  invFun := fun ⟨a, b⟩ => ((a : ℤ) - (b : ℤ), min a b)
  left_inv := fun ⟨d, r⟩ => by
    dsimp only
    by_cases hd : 0 ≤ d
    · simp only [hd, ↓reduceIte]
      have h1 : ((r + d.natAbs : ℕ) : ℤ) - (r : ℤ) = d := by omega
      have h2 : min (r + d.natAbs) r = r := min_eq_right (Nat.le_add_right r _)
      exact Prod.ext h1 h2
    · simp only [hd, ↓reduceIte]
      have h1 : (r : ℤ) - ((r + d.natAbs : ℕ) : ℤ) = d := by omega
      have h2 : min r (r + d.natAbs) = r := min_eq_left (Nat.le_add_right r _)
      exact Prod.ext h1 h2
  right_inv := fun ⟨a, b⟩ => by
    dsimp only
    by_cases h : b ≤ a
    · have h0 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
      simp only [h0, ↓reduceIte, min_eq_right h]
      exact Prod.ext (by omega) rfl
    · have h0 : ¬ (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
      simp only [h0, ↓reduceIte, min_eq_left (le_of_not_ge h)]
      exact Prod.ext rfl (by omega)

private lemma gRealT_eq_tsum_pair {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    gRealT t θ = ∑' p : ℕ × ℕ, bCoeff t p.1 * bCoeff t p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ) := by
  obtain ⟨q, M_ell, A_b, _, hq0, hq1, _, _, _, hdecay_ell, hdecay_b, _⟩ := exists_ghatT_decay
  let B : ℂ := ∑' n : ℕ, (bCoeff t n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  have hB_eq : B = Complex.exp ((t : ℂ) * Lplus (Complex.exp ((θ : ℂ) * Complex.I))) :=
    tsum_bCoeff_exp_I ht θ
  have hre_L : (Lplus (Complex.exp ((θ : ℂ) * Complex.I))).re = Real.log (gReal θ) / 2 := by
    unfold Lplus
    have hsum_c : Summable fun k : ℕ =>
        ((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 1) := by
      refine Summable.of_norm_bounded (g := fun k => M_ell * q ^ (k + 1))
        (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)).mul_left M_ell) fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
      exact hdecay_ell (k + 1)
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_tsum hsum_c]
    have hterm : ∀ k : ℕ,
        (((OMA.S_mo_209086.ell (k + 1) : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 1)).re =
        OMA.S_mo_209086.ell (k + 1) * Real.cos ((k + 1 : ℝ) * θ) := by
      intro k
      rw [← Complex.exp_nat_mul, show ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((k + 1 : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    simp_rw [hterm]
    linarith [log_gReal_fourier_series θ]
  have hnorm_sq : ‖B‖ ^ 2 = gRealT t θ := by
    rw [hB_eq, Complex.norm_exp, ← Real.exp_nat_mul]
    unfold gRealT
    congr 1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_L]
    push_cast; ring
  have hsum_B : Summable fun n : ℕ => ‖(bCoeff t n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left A_b)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hdecay_b t ht n
  have hconj : starRingEnd ℂ B = ∑' m : ℕ, (bCoeff t m : ℂ) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) := by
    change starRingEnd ℂ (∑' m : ℕ, (bCoeff t m : ℂ) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) = _
    rw [Complex.conj_tsum]
    refine tsum_congr fun m => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp [mul_comm]
  have hsum_B' : Summable fun m : ℕ => ‖(bCoeff t m : ℂ) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left A_b)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((m : ℂ) * (θ : ℂ) * Complex.I) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hdecay_b t ht m
  have hmul : B * starRingEnd ℂ B = ∑' p : ℕ × ℕ,
      ((bCoeff t p.1 * bCoeff t p.2 : ℝ) : ℂ) *
        Complex.exp (((((p.1 : ℝ) - (p.2 : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hconj, tsum_mul_tsum_of_summable_norm hsum_B hsum_B']
    refine tsum_congr fun p => ?_
    rw [show ((bCoeff t p.1 : ℂ) * Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I)) *
        ((bCoeff t p.2 : ℂ) * Complex.exp (-((p.2 : ℂ) * (θ : ℂ) * Complex.I))) =
      ((bCoeff t p.1 * bCoeff t p.2 : ℝ) : ℂ) *
        (Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp (-((p.2 : ℂ) * (θ : ℂ) * Complex.I)))
      by push_cast; ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum_pair : Summable fun p : ℕ × ℕ =>
      ((bCoeff t p.1 * bCoeff t p.2 : ℝ) : ℂ) *
        Complex.exp (((((p.1 : ℝ) - (p.2 : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (A_b * q ^ p.1) * (A_b * q ^ p.2))
      (((summable_geometric_of_lt_one hq0.le hq1).mul_left A_b).mul_of_nonneg
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left A_b) (fun _ => by positivity) (fun _ => by positivity))
      fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul (hdecay_b t ht p.1) (hdecay_b t ht p.2) (abs_nonneg _) (by positivity)
  have hnsq : (B * starRingEnd ℂ B).re = ‖B‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hnorm_sq, ← hnsq, hmul, Complex.re_tsum hsum_pair]
  refine tsum_congr fun p => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

lemma pairDiffEquiv_nonneg {d : ℤ} (hd : 0 ≤ d) (r : ℕ) :
    pairDiffEquiv (d, r) = (r + d.natAbs, r) := by
  simp [pairDiffEquiv, hd]

lemma pairDiffEquiv_neg {d : ℤ} (hd : ¬ 0 ≤ d) (r : ℕ) :
    pairDiffEquiv (d, r) = (r, r + d.natAbs) := by
  simp [pairDiffEquiv, hd]

private lemma tsum_pair_cos_eq_tsum_int {a : ℕ → ℝ} {A q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 ≤ A) (ha : ∀ n : ℕ, |a n| ≤ A * q ^ n) (θ : ℝ) :
    (∑' p : ℕ × ℕ, a p.1 * a p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ)) =
      ∑' d : ℤ, (∑' r : ℕ, a r * a (r + d.natAbs)) * Real.cos ((d : ℝ) * θ) := by
  let F : ℕ × ℕ → ℝ := fun p => a p.1 * a p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ)
  have hsum_real_pair : Summable F := by
    have hq_sum : Summable fun n : ℕ => A * q ^ n := (summable_geometric_of_lt_one hq0.le hq1).mul_left A
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (A * q ^ p.1) * (A * q ^ p.2))
      (hq_sum.mul_of_nonneg hq_sum (fun _ => by positivity) (fun _ => by positivity)) fun p => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a p.1| * |a p.2| * |Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ)|
        ≤ |a p.1| * |a p.2| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |a p.1| * |a p.2| := mul_one _
      _ ≤ (A * q ^ p.1) * (A * q ^ p.2) :=
          mul_le_mul (ha p.1) (ha p.2) (abs_nonneg _) (by positivity)
  have hsum_Z : Summable (fun x : ℤ × ℕ => F (pairDiffEquiv x)) :=
    (Equiv.summable_iff pairDiffEquiv (f := F)).mpr hsum_real_pair
  have hstep1 : (∑' p : ℕ × ℕ, F p) = ∑' d : ℤ, ∑' r : ℕ, F (pairDiffEquiv (d, r)) := by
    rw [← Equiv.tsum_eq pairDiffEquiv F, Summable.tsum_prod' hsum_Z (fun d => hsum_Z.prod_factor d)]
  have hfiber : ∀ d : ℤ, (∑' r : ℕ, F (pairDiffEquiv (d, r))) =
      (∑' r : ℕ, a r * a (r + d.natAbs)) * Real.cos ((d : ℝ) * θ) := by
    intro d
    by_cases hd : 0 ≤ d
    · have hterm : ∀ r : ℕ, F (pairDiffEquiv (d, r)) = (a r * a (r + d.natAbs)) * Real.cos ((d : ℝ) * θ) := by
        intro r
        dsimp only [F]
        rw [pairDiffEquiv_nonneg hd r]
        have hcast : ((r + d.natAbs : ℕ) : ℝ) - (r : ℝ) = (d : ℝ) := by
          have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
          have hr : (d.natAbs : ℝ) = (d : ℝ) := by rw [← Int.cast_natCast, this]
          rw [Nat.cast_add, hr]; ring
        rw [hcast]; ring
      rw [tsum_congr hterm, tsum_mul_right]
    · have hterm : ∀ r : ℕ, F (pairDiffEquiv (d, r)) = (a r * a (r + d.natAbs)) * Real.cos ((d : ℝ) * θ) := by
        intro r
        dsimp only [F]
        rw [pairDiffEquiv_neg hd r]
        have hcast : (r : ℝ) - ((r + d.natAbs : ℕ) : ℝ) = (d : ℝ) := by
          have : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hd)
          have hr : (d.natAbs : ℝ) = -(d : ℝ) := by rw [← Int.cast_natCast, this, Int.cast_neg]
          rw [Nat.cast_add, hr]; ring
        rw [hcast]
      rw [tsum_congr hterm, tsum_mul_right]
  exact hstep1.trans (tsum_congr hfiber)

lemma gRealT_eq_fourier {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    gRealT t θ = ghatT t 0 + 2 * ∑' k : ℕ, ghatT t ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  obtain ⟨q, _, A_b, A_g, hq0, hq1, _, hA_pos, _, _, hdecay_b, hdecay_g⟩ := exists_ghatT_decay
  rw [gRealT_eq_tsum_pair ht θ, tsum_pair_cos_eq_tsum_int hq0 hq1 hA_pos.le (hdecay_b t ht) θ]
  have hsum_d : Summable fun d : ℤ => ghatT t d * Real.cos ((d : ℝ) * θ) := by
    have hnat : Summable fun k : ℕ => A_g * q ^ k := (summable_geometric_of_lt_one hq0.le hq1).mul_left A_g
    have hint : Summable fun d : ℤ => A_g * q ^ d.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hnat, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
    refine Summable.of_norm_bounded hint fun d => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa using hdecay_g t ht d)
  change ∑' d : ℤ, ghatT t d * Real.cos ((d : ℝ) * θ) = _
  rw [tsum_int_eq_zero_add_pos_add_neg hsum_d]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hneg : (∑' k : ℕ, ghatT t (-((k + 1 : ℕ) : ℤ)) * Real.cos ((Int.cast (-((k + 1 : ℕ) : ℤ)) : ℝ) * θ)) =
      ∑' k : ℕ, ghatT t ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) :=
    tsum_congr fun k => by rw [ghatT_neg, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
  have hpos : (∑' k : ℕ, ghatT t ((k + 1 : ℕ) : ℤ) * Real.cos ((Int.cast ((k + 1 : ℕ) : ℤ) : ℝ) * θ)) =
      ∑' k : ℕ, ghatT t ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) :=
    tsum_congr fun k => by rw [Int.cast_natCast]
  rw [hpos, hneg]; ring

lemma ghatT_eq_integral {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    (∫ θ in (0 : ℝ)..π, gRealT t θ * Real.cos ((k : ℝ) * θ)) / π = ghatT t (k : ℤ) := by
  obtain ⟨q, _, _, A_g, hq0, hq1, _, _, hAg_pos, _, _, hdecay_g⟩ := exists_ghatT_decay
  have hsum_g : Summable fun j : ℕ => A_g * q ^ (j + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)).mul_left A_g
  have hbound : ∀ j : ℕ, ∀ θ : ℝ,
      ‖ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ))‖ ≤
        A_g * q ^ (j + 1) := by
    intro j θ
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |Real.cos (((j + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((k : ℝ) * θ)| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    have h2 : |ghatT t ((j + 1 : ℕ) : ℤ)| ≤ A_g * q ^ (j + 1) := by
      have h := hdecay_g t ht ((j + 1 : ℕ) : ℤ)
      rw [Int.natAbs_natCast] at h
      exact h
    exact ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _)).trans h2
  have hterm : (fun θ : ℝ => gRealT t θ * Real.cos ((k : ℝ) * θ)) =
      fun θ => ghatT t 0 * Real.cos ((k : ℝ) * θ) +
        2 * ∑' j : ℕ, ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) := by
    ext θ
    rw [gRealT_eq_fourier ht θ, add_mul, mul_assoc, ← tsum_mul_right]
    congr 2; refine tsum_congr fun j => by ring
  have hsum_int : HasSum
      (fun j : ℕ => ∫ θ in (0 : ℝ)..π,
        ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ)))
      (∫ θ in (0 : ℝ)..π, ∑' j : ℕ,
        ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ))) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun j _ => A_g * q ^ (j + 1))
      (fun j => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun θ _ => hbound j θ)
      (Filter.Eventually.of_forall fun _ _ => hsum_g)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ =>
        (Summable.of_norm_bounded hsum_g fun j => hbound j θ).hasSum)
  have hint_tsum : IntervalIntegrable
      (fun θ : ℝ => 2 * ∑' j : ℕ,
        ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ)))
      volume 0 π := by
    have hcont : Continuous fun θ : ℝ => ∑' j : ℕ,
        ghatT t ((j + 1 : ℕ) : ℤ) * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) :=
      continuous_tsum (fun j => by fun_prop) hsum_g hbound
    exact (continuous_const.mul hcont).intervalIntegrable 0 π
  rw [hterm, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ : ℝ => ghatT t 0 * Real.cos ((k : ℝ) * θ)).intervalIntegrable _ _)
    hint_tsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hsum_int.tsum_eq]
  have h0 : ∫ θ in (0 : ℝ)..π, Real.cos ((k : ℝ) * θ) = if k = 0 then π else 0 := by
    have h := integral_cos_mul_cos k 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
    split_ifs at h ⊢ with hk <;> simpa [hk] using h
  rw [h0]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  cases k with
  | zero =>
    have hzero : ∀ j : ℕ,
        ∫ θ in (0 : ℝ)..π, ghatT t ((j + 1 : ℕ) : ℤ) *
          (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((0 : ℕ) : ℝ) * θ)) = 0 := by
      intro j; rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (j + 1) 0]; simp
    simp only [↓reduceIte, Nat.cast_zero] at hzero ⊢
    simp_rw [hzero]
    simp [tsum_zero, mul_div_cancel_right₀ _ hpi]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
    have hsingle : ∀ j : ℕ,
        ∫ θ in (0 : ℝ)..π, ghatT t ((j + 1 : ℕ) : ℤ) *
          (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
          if j = k then ghatT t ((k + 1 : ℕ) : ℤ) * (π / 2) else 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (j + 1) (k + 1)]
      simp only [Nat.succ_inj, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hjk
      · subst hjk; rfl
      · simp
    simp_rw [hsingle, tsum_ite_eq]
    field_simp

lemma ghatT_one (k : ℤ) : ghatT 1 k = ghatZ k := by
  have h1 : ghatT 1 (k.natAbs : ℤ) = ghat k.natAbs := by
    rw [← ghatT_eq_integral ⟨by norm_num, le_rfl⟩ k.natAbs, ← integral_gReal_mul_cos k.natAbs]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold gRealT; rw [one_mul, Real.exp_log (gReal_pos θ)]
  unfold ghatZ
  rw [← h1]; unfold ghatT; simp only [Int.natAbs_natCast]

/-! ### Integral Fourier coefficient `ghatInt` and its exact `t`-derivative -/

/-- Smooth Fourier cosine coefficient `(1 / π) * ∫_0^π gRealT t θ * cos(|k| θ) dθ` defined for all `t : ℝ`. -/
noncomputable def ghatInt (t : ℝ) (k : ℤ) : ℝ :=
  (∫ θ in (0 : ℝ)..π, gRealT t θ * Real.cos ((k.natAbs : ℝ) * θ)) / π

lemma ghatInt_eq_ghatT {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (k : ℤ) :
    ghatInt t k = ghatT t k := by
  unfold ghatInt
  rw [ghatT_eq_integral ht k.natAbs]
  unfold ghatT; simp only [Int.natAbs_natCast]

lemma ghatInt_zero (k : ℤ) : ghatInt 0 k = if k = 0 then 1 else 0 := by
  rw [ghatInt_eq_ghatT ⟨by norm_num, by norm_num⟩, ghatT_zero]

lemma ghatInt_one (k : ℤ) : ghatInt 1 k = ghatZ k := by
  rw [ghatInt_eq_ghatT ⟨by norm_num, le_rfl⟩, ghatT_one]

lemma hasDerivAt_ghatInt_integral (t : ℝ) (k : ℤ) :
    HasDerivAt (fun s : ℝ => ghatInt s k)
      ((∫ θ in (0 : ℝ)..π, Real.log (gReal θ) * gRealT t θ * Real.cos ((k.natAbs : ℝ) * θ)) / π) t := by
  have hlog_cont : Continuous fun θ : ℝ => Real.log (gReal θ) :=
    continuous_gReal.log (fun θ => (gReal_pos θ).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hlog_cont.continuousOn (s := Set.Icc (0 : ℝ) π))
  let B0 : ℝ := max B 0
  let C : ℝ := B0 * Real.exp ((|t| + 1) * B0)
  have hmem : Set.Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hderiv_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := π) (x₀ := t) (s := Set.Ioo (t - 1) (t + 1))
    (F := fun s θ => gRealT s θ * Real.cos ((k.natAbs : ℝ) * θ))
    (F' := fun s θ => Real.log (gReal θ) * gRealT s θ * Real.cos ((k.natAbs : ℝ) * θ))
    (bound := fun _ => C) hmem
    (Filter.Eventually.of_forall fun s =>
      ((Real.continuous_exp.comp (continuous_const.mul hlog_cont)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (((Real.continuous_exp.comp (continuous_const.mul hlog_cont)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    ((hlog_cont.mul (Real.continuous_exp.comp (continuous_const.mul hlog_cont))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ s hs => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_icc : θ ∈ Set.Icc (0 : ℝ) π := ⟨hθ.1.le, hθ.2⟩
      have hlog_le : |Real.log (gReal θ)| ≤ B0 := by
        have h1 := hB θ hθ_icc; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
      have hs_le : |s| ≤ |t| + 1 := abs_le.mpr
        ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2, le_abs_self t]⟩
      have hexp_le : gRealT s θ ≤ Real.exp ((|t| + 1) * B0) := by
        unfold gRealT
        apply Real.exp_le_exp.mpr
        calc s * Real.log (gReal θ) ≤ |s * Real.log (gReal θ)| := le_abs_self _
          _ = |s| * |Real.log (gReal θ)| := abs_mul _ _
          _ ≤ (|t| + 1) * B0 := mul_le_mul hs_le hlog_le (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, show |gRealT s θ| = gRealT s θ from abs_of_pos (Real.exp_pos _)]
      calc |Real.log (gReal θ)| * gRealT s θ * |Real.cos ((k.natAbs : ℝ) * θ)|
          ≤ |Real.log (gReal θ)| * gRealT s θ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ = |Real.log (gReal θ)| * gRealT s θ := mul_one _
        _ ≤ B0 * Real.exp ((|t| + 1) * B0) :=
            mul_le_mul hlog_le hexp_le (Real.exp_pos _).le (le_max_right _ _))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun θ _ s _ => by
      have h1 : HasDerivAt (fun x : ℝ => x * Real.log (gReal θ)) (Real.log (gReal θ)) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.log (gReal θ))
      have h2 := (h1.exp).mul_const (Real.cos ((k.natAbs : ℝ) * θ))
      exact h2.congr_deriv (by unfold gRealT; ring))
  exact hderiv_int.2.div_const π

lemma hasDerivAt_ghatInt {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => ghatInt s k) (∑' j : ℤ, ellZ j * ghatT t (k - j)) t := by
  refine (hasDerivAt_ghatInt_integral t k).congr_deriv ?_
  obtain ⟨q, M_ell, _, A_g, hq0, hq1, hM_pos, _, hAg_pos, hdecay_ell, _, hdecay_g⟩ := exists_ghatT_decay
  have hg_cont : Continuous fun θ : ℝ => gRealT t θ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_gReal.log (fun θ => (gReal_pos θ).ne')))
  obtain ⟨G_max, hG_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Set.Icc (0 : ℝ) π))
  let G0 : ℝ := max G_max 1
  have hG0_pos : 0 < G0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsum_ell : Summable fun j : ℕ => (M_ell * G0) * q ^ (j + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)).mul_left (M_ell * G0)
  have hbound : ∀ j : ℕ, ∀ θ ∈ Set.Icc (0 : ℝ) π,
      ‖OMA.S_mo_209086.ell (j + 1) * (gRealT t θ * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) *
        Real.cos ((k.natAbs : ℝ) * θ)))‖ ≤ (M_ell * G0) * q ^ (j + 1) := by
    intro j θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hg_le : |gRealT t θ| ≤ G0 := by
      have h1 := hG_max θ hθ; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
    have hcos_le : |Real.cos (((j + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((k.natAbs : ℝ) * θ)| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    calc |OMA.S_mo_209086.ell (j + 1)| * (|gRealT t θ| *
            (|Real.cos (((j + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((k.natAbs : ℝ) * θ)|))
        ≤ |OMA.S_mo_209086.ell (j + 1)| * (|gRealT t θ| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_le (abs_nonneg _)) (abs_nonneg _)
      _ = |OMA.S_mo_209086.ell (j + 1)| * |gRealT t θ| := by ring
      _ ≤ (M_ell * q ^ (j + 1)) * G0 := mul_le_mul (hdecay_ell (j + 1)) hg_le (abs_nonneg _) (by positivity)
      _ = (M_ell * G0) * q ^ (j + 1) := by ring
  have hterm : (fun θ : ℝ => Real.log (gReal θ) * gRealT t θ * Real.cos ((k.natAbs : ℝ) * θ)) =
      fun θ => OMA.S_mo_209086.ell 0 * (gRealT t θ * Real.cos ((k.natAbs : ℝ) * θ)) +
        2 * ∑' j : ℕ, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
          (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ))) := by
    ext θ
    rw [log_gReal_fourier_series θ, add_mul, add_mul, mul_assoc (OMA.S_mo_209086.ell 0),
      mul_assoc (2 : ℝ), mul_assoc (2 : ℝ), ← tsum_mul_right, ← tsum_mul_right]
    congr 2; refine tsum_congr fun j => by push_cast; ring
  have hsum_int : HasSum
      (fun j : ℕ => ∫ θ in (0 : ℝ)..π, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ))))
      (∫ θ in (0 : ℝ)..π, ∑' j : ℕ, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ)))) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun j _ => (M_ell * G0) * q ^ (j + 1))
      (fun j => (continuous_const.mul (hg_cont.mul (by fun_prop))).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun θ hθ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact hbound j θ ⟨hθ.1.le, hθ.2⟩)
      (Filter.Eventually.of_forall fun _ _ => hsum_ell)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ hθ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact (Summable.of_norm_bounded hsum_ell fun j => hbound j θ ⟨hθ.1.le, hθ.2⟩).hasSum)
  have hint_tsum : IntervalIntegrable
      (fun θ : ℝ => 2 * ∑' j : ℕ, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ)))) volume 0 π := by
    have hcont_on : ContinuousOn (fun θ : ℝ => ∑' j : ℕ, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ)))) (Set.Icc 0 π) :=
      continuousOn_tsum (fun j => (continuous_const.mul (hg_cont.mul (by fun_prop))).continuousOn)
        hsum_ell hbound
    exact (continuousOn_const.mul hcont_on).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_first : IntervalIntegrable
      (fun θ : ℝ => OMA.S_mo_209086.ell 0 * (gRealT t θ * Real.cos ((k.natAbs : ℝ) * θ))) volume 0 π :=
    (continuous_const.mul (hg_cont.mul (by fun_prop))).intervalIntegrable _ _
  rw [hterm, intervalIntegral.integral_add hint_first hint_tsum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hsum_int.tsum_eq,
    add_div, mul_div_assoc, ghatT_eq_integral ht k.natAbs, mul_div_assoc, ← tsum_div_const]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hterm_j : ∀ j : ℕ,
      (∫ θ in (0 : ℝ)..π, OMA.S_mo_209086.ell (j + 1) * (gRealT t θ *
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ)))) / π =
      (1 / 2 : ℝ) * (OMA.S_mo_209086.ell (j + 1) *
        (ghatT t (k - ((j + 1 : ℕ) : ℤ)) + ghatT t (k + ((j + 1 : ℕ) : ℤ)))) := by
    intro j
    rw [intervalIntegral.integral_const_mul]
    have hprod : ∀ θ : ℝ,
        gRealT t θ * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos ((k.natAbs : ℝ) * θ)) =
        (1 / 2 : ℝ) * (gRealT t θ * Real.cos (((k - ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ) +
          gRealT t θ * Real.cos (((k + ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ)) := by
      intro θ
      have hcos_abs : ∀ z : ℤ, Real.cos ((z.natAbs : ℝ) * θ) = Real.cos ((z : ℝ) * θ) := fun z => by
        rcases Int.natAbs_eq z with hm | hm
        · conv_rhs => rw [hm]; rw [Int.cast_natCast]
        · conv_rhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      rw [hcos_abs (k - ((j + 1 : ℕ) : ℤ)), hcos_abs (k + ((j + 1 : ℕ) : ℤ)), hcos_abs k]
      have ha := Real.cos_add ((k : ℝ) * θ) (((j + 1 : ℕ) : ℝ) * θ)
      have hs := Real.cos_sub ((k : ℝ) * θ) (((j + 1 : ℕ) : ℝ) * θ)
      rw [show ((k - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ = (k : ℝ) * θ - ((j + 1 : ℕ) : ℝ) * θ by push_cast; ring,
        show ((k + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ = (k : ℝ) * θ + ((j + 1 : ℕ) : ℝ) * θ by push_cast; ring,
        ha, hs]
      ring
    simp_rw [hprod]
    have hint_c1 : IntervalIntegrable
        (fun θ : ℝ => gRealT t θ * Real.cos (((k - ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ)) volume 0 π :=
      (hg_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint_c2 : IntervalIntegrable
        (fun θ : ℝ => gRealT t θ * Real.cos (((k + ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ)) volume 0 π :=
      (hg_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_c1 hint_c2]
    have h1 := ghatT_eq_integral ht (k - ((j + 1 : ℕ) : ℤ)).natAbs
    have h2 := ghatT_eq_integral ht (k + ((j + 1 : ℕ) : ℤ)).natAbs
    have hg1 : ghatT t ((k - ((j + 1 : ℕ) : ℤ)).natAbs : ℤ) = ghatT t (k - ((j + 1 : ℕ) : ℤ)) := by
      unfold ghatT; simp only [Int.natAbs_natCast]
    have hg2 : ghatT t ((k + ((j + 1 : ℕ) : ℤ)).natAbs : ℤ) = ghatT t (k + ((j + 1 : ℕ) : ℤ)) := by
      unfold ghatT; simp only [Int.natAbs_natCast]
    rw [hg1] at h1; rw [hg2] at h2
    have hi1 : ∫ θ in (0 : ℝ)..π, gRealT t θ * Real.cos (((k - ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ) =
        π * ghatT t (k - ((j + 1 : ℕ) : ℤ)) := by rw [← h1]; field_simp
    have hi2 : ∫ θ in (0 : ℝ)..π, gRealT t θ * Real.cos (((k + ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * θ) =
        π * ghatT t (k + ((j + 1 : ℕ) : ℤ)) := by rw [← h2]; field_simp
    rw [hi1, hi2]; field_simp
  simp_rw [hterm_j]
  rw [tsum_mul_left, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by ring, one_mul]
  have hsum_conv : Summable fun j : ℤ => ellZ j * ghatT t (k - j) := by
    have hnat : Summable fun j : ℕ => M_ell * A_g * q ^ j :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left (M_ell * A_g)
    have hint : Summable fun j : ℤ => M_ell * A_g * q ^ j.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hnat, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
    refine Summable.of_norm_bounded hint fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hq_le : q ^ (k - j).natAbs ≤ 1 := pow_le_one₀ hq0.le hq1.le
    calc |ellZ j| * |ghatT t (k - j)|
        ≤ (M_ell * q ^ j.natAbs) * (A_g * q ^ (k - j).natAbs) :=
          mul_le_mul (hdecay_ell j.natAbs) (hdecay_g t ht _) (abs_nonneg _) (by positivity)
      _ ≤ (M_ell * q ^ j.natAbs) * (A_g * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le hAg_pos.le) (by positivity)
      _ = M_ell * A_g * q ^ j.natAbs := by ring
  rw [tsum_int_eq_zero_add_pos_add_neg hsum_conv]
  have hg_nat : ghatT t (k.natAbs : ℤ) = ghatT t k := by unfold ghatT; simp only [Int.natAbs_natCast]
  rw [hg_nat]
  have hsum_pos : Summable fun j : ℕ => ellZ ((j + 1 : ℕ) : ℤ) * ghatT t (k - ((j + 1 : ℕ) : ℤ)) :=
    hsum_conv.comp_injective (fun a b h => by omega)
  have hsum_neg : Summable fun j : ℕ => ellZ (-((j + 1 : ℕ) : ℤ)) * ghatT t (k - (-((j + 1 : ℕ) : ℤ))) :=
    hsum_conv.comp_injective (fun a b h => by omega)
  rw [add_assoc, ← hsum_pos.tsum_add hsum_neg]
  simp only [ellZ, Int.natAbs_zero, sub_zero, Int.natAbs_natCast, Int.natAbs_neg, sub_neg_eq_add]
  congr 1; refine tsum_congr fun j => by ring

/-! ### Wiener-Hopf convolution collapse `∑' s, ghatT t (u + s) * bCoeff (-t) s = bCoeff t u` -/

lemma ghatT_conv_cCoeff {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : ℕ) :
    ∑' s : ℕ, ghatT t ((u + s : ℕ) : ℤ) * bCoeff (-t) s = bCoeff t u := by
  obtain ⟨q, _, A_b, hq0, hq1, _, hA_pos, _, hdecay_b⟩ := exists_bCoeff_decay
  have hneg : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hterm : ∀ s : ℕ,
      ghatT t ((u + s : ℕ) : ℤ) * bCoeff (-t) s =
        ∑' r : ℕ, bCoeff t (r + u + s) * (bCoeff t r * bCoeff (-t) s) := by
    intro s
    unfold ghatT
    rw [← tsum_mul_right]
    refine tsum_congr fun r => ?_
    simp only [Int.natAbs_natCast]
    have h1 : r + (u + s) = r + u + s := by omega
    rw [h1]; ring
  simp_rw [hterm]
  have hsum_pair : Summable fun p : ℕ × ℕ => bCoeff t (p.2 + u + p.1) * (bCoeff t p.2 * bCoeff (-t) p.1) := by
    refine Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ => A_b ^ 3 * q ^ u * (q ^ 2) ^ p.1 * (q ^ 2) ^ p.2)
      (((summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_left (A_b ^ 3 * q ^ u)).mul_of_nonneg
        (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith))
        (fun _ => by positivity) (fun _ => by positivity))
      fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |bCoeff t (p.2 + u + p.1)| * (|bCoeff t p.2| * |bCoeff (-t) p.1|)
        ≤ (A_b * q ^ (p.2 + u + p.1)) * ((A_b * q ^ p.2) * (A_b * q ^ p.1)) :=
          mul_le_mul (hdecay_b t ht _)
            (mul_le_mul (hdecay_b t ht _) (hdecay_b (-t) hneg _) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = A_b ^ 3 * q ^ u * (q ^ 2) ^ p.1 * (q ^ 2) ^ p.2 := by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring
  rw [← Summable.tsum_prod' hsum_pair (fun s => hsum_pair.prod_factor s)]
  -- Group by `n = r + s` using `e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ` sending `⟨n, r⟩ ↦ (n - r, r)`
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, r⟩ => (n - r.val, r.val)
      invFun := fun ⟨s, r⟩ => ⟨s + r, ⟨r, by omega⟩⟩
      left_inv := fun ⟨n, r⟩ => by
        dsimp only
        refine Sigma.ext (Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)) ?_
        exact (Fin.heq_ext_iff (by have := r.isLt; dsimp only; omega)).mpr rfl
      right_inv := fun ⟨s, r⟩ => by dsimp only; exact Prod.ext (by omega) rfl }
  have hsum_sig : Summable fun x : Σ n : ℕ, Fin (n + 1) =>
      bCoeff t ((e x).2 + u + (e x).1) * (bCoeff t (e x).2 * bCoeff (-t) (e x).1) :=
    (Equiv.summable_iff e).mpr hsum_pair
  rw [← Equiv.tsum_eq e, hsum_sig.tsum_sigma' (fun _ => Summable.of_finite)]
  have hfiber : ∀ n : ℕ,
      (∑' r : Fin (n + 1), bCoeff t ((e ⟨n, r⟩).2 + u + (e ⟨n, r⟩).1) *
        (bCoeff t (e ⟨n, r⟩).2 * bCoeff (-t) (e ⟨n, r⟩).1)) =
      if n = 0 then bCoeff t u else 0 := by
    intro n
    rw [tsum_fintype]
    have heq : ∀ r : Fin (n + 1),
        bCoeff t ((e ⟨n, r⟩).2 + u + (e ⟨n, r⟩).1) * (bCoeff t (e ⟨n, r⟩).2 * bCoeff (-t) (e ⟨n, r⟩).1) =
        bCoeff t (n + u) * (bCoeff t r.val * bCoeff (-t) (n - r.val)) := fun r => by
      dsimp only [e, Equiv.coe_fn_mk]
      have h1 : r.val + u + (n - r.val) = n + u := by have := r.isLt; omega
      rw [h1]
    simp_rw [heq]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => bCoeff t r * bCoeff (-t) (n - r)),
      bCoeff_conv_neg]
    split_ifs with hn
    · subst hn; simp
    · simp
  rw [tsum_congr hfiber, tsum_ite_eq]

end MO209086

/-!
# Strong asymptotics of Toeplitz±Hankel determinants and final proof of `OMA.S_mo_209086.main`

Unifies Case I (`Mplus`, `sgn = 1, sh = 1`) and Case III (`Mminus`, `sgn = -1, sh = 2`), proves:
1. Ring-homomorphism multiplication `MthInf_mul` on even exponentially decaying sequences.
2. Uniform Gram lower bound `c_min > 0` and uniform `ℓ²` inverse norm bound `1 / c_min` on `Mth`.
3. Jacobi's derivative formula `hasDerivAt_log_det`.
4. Exact boundary trace decomposition `d/dt (log det Mth(ghatInt t, m) - m * t * ell 0) = Term1 + Term2`,
   resolvent approximation `Atilde⁻¹ ≈ L_m(c) * U_m(c)`, and uniform error `O((m^2 + 1) * q^m)` for `t ∈ [0, 1]`.
5. Mean Value Theorem on `[0, 1]` yielding exponential-rate asymptotics for `Mplus` and `Mminus`,
   and final assembly of `OMA.S_mo_209086.main`.
-/

namespace MO209086

open MeasureTheory Real Matrix Equiv Filter Topology
open scoped BigOperators Real

/-! ### Unified Toeplitz ± Hankel operators and ring-homomorphism identity -/

/-- Valid Toeplitz±Hankel cases: Case I `(1, 1)` (`Mplus`) and Case III `(-1, 2)` (`Mminus`). -/
def isCase (sgn : ℝ) (sh : ℕ) : Prop :=
  (sgn = 1 ∧ sh = 1) ∨ (sgn = -1 ∧ sh = 2)

/-- Infinite Toeplitz±Hankel kernel `a(i - j) + sgn * a(i + j + sh)`. -/
def MthInf (sgn : ℝ) (sh : ℕ) (a : ℤ → ℝ) (i j : ℕ) : ℝ :=
  a ((i : ℤ) - (j : ℤ)) + sgn * a ((i : ℤ) + (j : ℤ) + (sh : ℤ))

/-- Finite `m × m` Toeplitz±Hankel matrix `Mth sgn sh a m`. -/
def Mth (sgn : ℝ) (sh : ℕ) (a : ℤ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => MthInf sgn sh a i.val j.val

lemma Mth_case1 (a : ℤ → ℝ) (m : ℕ) : Mth 1 1 a m = Mplus a m := by
  ext i j; simp [Mth, MthInf, Mplus]

lemma Mth_case3 (a : ℤ → ℝ) (m : ℕ) : Mth (-1) 2 a m = Mminus a m := by
  ext i j; simp [Mth, MthInf, Mminus, sub_eq_add_neg]

lemma Mth_isSymm {a : ℤ → ℝ} (ha : ∀ k : ℤ, a (-k) = a k) (sgn : ℝ) (sh m : ℕ) :
    (Mth sgn sh a m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Mth, MthInf, Matrix.of_apply]
  have h1 : a ((j.val : ℤ) - (i.val : ℤ)) = a ((i.val : ℤ) - (j.val : ℤ)) := by
    rw [← ha ((j.val : ℤ) - (i.val : ℤ))]; congr 1; ring
  have h2 : (j.val : ℤ) + (i.val : ℤ) + (sh : ℤ) = (i.val : ℤ) + (j.val : ℤ) + (sh : ℤ) := by ring
  rw [h1, h2]

lemma Mth_ghatInt_zero {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh) (m : ℕ) :
    Mth sgn sh (ghatInt 0) m = 1 := by
  have hsh : 1 ≤ sh := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  ext i j
  simp only [Mth, MthInf, Matrix.of_apply, ghatInt_zero, Matrix.one_apply]
  have hne : (i.val : ℤ) + (j.val : ℤ) + (sh : ℤ) ≠ 0 := by omega
  simp only [hne, ↓reduceIte, mul_zero, add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have hne' : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
    simp [hij, hne']

lemma Mth_ghatInt_one (sgn : ℝ) (sh m : ℕ) :
    Mth sgn sh (ghatInt 1) m = Mth sgn sh ghatZ m := by
  ext i j; simp [Mth, MthInf, ghatInt_one]

/-- Integer shift summability helper for exponentially decaying even sequences. -/
private lemma summable_int_mul_shift {a a' : ℤ → ℝ} {Ca Ca' q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hCa : 0 ≤ Ca) (hCa' : 0 ≤ Ca')
    (ha : ∀ k : ℤ, |a k| ≤ Ca * q ^ k.natAbs) (ha' : ∀ k : ℤ, |a' k| ≤ Ca' * q ^ k.natAbs)
    (c1 c2 : ℤ) (s1 s2 : ℤ) (hs1 : s1 = 1 ∨ s1 = -1) :
    Summable fun z : ℤ => a (c1 + s1 * z) * a' (c2 + s2 * z) := by
  have hnat : Summable fun n : ℕ => Ca * Ca' * q ^ n :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left (Ca * Ca')
  have hint0 : Summable fun u : ℤ => Ca * Ca' * q ^ u.natAbs :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hnat, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
  let e : ℤ ≃ ℤ :=
    { toFun := fun z => c1 + s1 * z
      invFun := fun u => s1 * (u - c1)
      left_inv := fun z => by rcases hs1 with rfl | rfl <;> ring
      right_inv := fun u => by rcases hs1 with rfl | rfl <;> ring }
  have hint : Summable fun z : ℤ => Ca * Ca' * q ^ (c1 + s1 * z).natAbs :=
    (Equiv.summable_iff e (f := fun u : ℤ => Ca * Ca' * q ^ u.natAbs)).mpr hint0
  refine Summable.of_norm_bounded hint fun z => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hq_le : q ^ (c2 + s2 * z).natAbs ≤ 1 := pow_le_one₀ hq0.le hq1.le
  calc |a (c1 + s1 * z)| * |a' (c2 + s2 * z)|
      ≤ (Ca * q ^ (c1 + s1 * z).natAbs) * (Ca' * q ^ (c2 + s2 * z).natAbs) :=
        mul_le_mul (ha _) (ha' _) (abs_nonneg _) (by positivity)
    _ ≤ (Ca * q ^ (c1 + s1 * z).natAbs) * (Ca' * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le hCa') (by positivity)
    _ = Ca * Ca' * q ^ (c1 + s1 * z).natAbs := by ring

/-- Ring-homomorphism identity `MthInf(a) * MthInf(a') = MthInf(a * a')` for Cases I and III. -/
lemma MthInf_mul {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {a a' : ℤ → ℝ} {Ca Ca' q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCa : 0 ≤ Ca) (hCa' : 0 ≤ Ca')
    (_ha_even : ∀ k : ℤ, a (-k) = a k) (ha'_even : ∀ k : ℤ, a' (-k) = a' k)
    (ha : ∀ k : ℤ, |a k| ≤ Ca * q ^ k.natAbs) (ha' : ∀ k : ℤ, |a' k| ≤ Ca' * q ^ k.natAbs)
    (i j : ℕ) :
    ∑' r : ℕ, MthInf sgn sh a i r * MthInf sgn sh a' r j =
      MthInf sgn sh (fun k => ∑' d : ℤ, a d * a' (k - d)) i j := by
  have hconv : ∀ (I J : ℤ),
      (∑' z : ℤ, a (I - z) * a' (z + J)) = ∑' d : ℤ, a d * a' ((I + J) - d) := by
    intro I J
    let e : ℤ ≃ ℤ :=
      { toFun := fun d => I - d
        invFun := fun z => I - z
        left_inv := fun d => by ring
        right_inv := fun z => by ring }
    rw [← Equiv.tsum_eq e (fun z : ℤ => a (I - z) * a' (z + J))]
    refine tsum_congr fun d => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [show I - (I - d) = d by ring, show I - d + J = I + J - d by ring]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case I: `sgn = 1, sh = 1`
    have hS1 : Summable fun z : ℤ => a ((i : ℤ) - z) * a' (z + (-(j : ℤ))) :=
      (summable_int_mul_shift hq0 hq1 hCa hCa' ha ha' (i : ℤ) (-(j : ℤ)) (-1) 1 (Or.inr rfl)).congr
        fun z => by congr 1 <;> (congr 1; ring)
    have hS2 : Summable fun z : ℤ => a ((i : ℤ) - z) * a' (z + ((j : ℤ) + 1)) :=
      (summable_int_mul_shift hq0 hq1 hCa hCa' ha ha' (i : ℤ) ((j : ℤ) + 1) (-1) 1 (Or.inr rfl)).congr
        fun z => by congr 1 <;> (congr 1; ring)
    have hpos1 : Summable fun r : ℕ => a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ)) :=
      (hS1.comp_injective Int.ofNat_injective).congr fun r => by
        dsimp; rw [show (r : ℤ) + -(j : ℤ) = (r : ℤ) - (j : ℤ) by ring]
    have hneg1 : Summable fun r : ℕ => a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) + (j : ℤ) + 1) := by
      have h := hS1.comp_injective (show Function.Injective fun r : ℕ => -((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply]
      rw [show (i : ℤ) - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 1 by push_cast; ring,
        ← ha'_even (-((r + 1 : ℕ) : ℤ) + -(j : ℤ)),
        show -(-((r + 1 : ℕ) : ℤ) + -(j : ℤ)) = (r : ℤ) + (j : ℤ) + 1 by push_cast; ring]
    have hpos2 : Summable fun r : ℕ => a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 1) :=
      (hS2.comp_injective Int.ofNat_injective).congr fun r => by
        dsimp; rw [show (r : ℤ) + ((j : ℤ) + 1) = (r : ℤ) + (j : ℤ) + 1 by ring]
    have hneg2 : Summable fun r : ℕ => a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) - (j : ℤ)) := by
      have h := hS2.comp_injective (show Function.Injective fun r : ℕ => -((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply]
      rw [show (i : ℤ) - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 1 by push_cast; ring,
        ← ha'_even (-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)),
        show -(-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) = (r : ℤ) - (j : ℤ) by push_cast; ring]
    have hexpand : ∀ r : ℕ, MthInf 1 1 a i r * MthInf 1 1 a' r j =
        (a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ)) +
          a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) + (j : ℤ) + 1)) +
        (a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 1) +
          a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) - (j : ℤ))) := fun r => by
      simp only [MthInf, Nat.cast_one, one_mul]; ring
    rw [tsum_congr hexpand, (hpos1.add hneg1).tsum_add (hpos2.add hneg2),
      hpos1.tsum_add hneg1, hpos2.tsum_add hneg2]
    have hZ1 := tsum_int_eq_nat_add_negSucc (f := fun z : ℤ => a ((i : ℤ) - z) * a' (z + -(j : ℤ)))
      (hS1.comp_injective Int.ofNat_injective)
      (hS1.comp_injective (fun _ _ h => by dsimp at h; omega))
    have hZ2 := tsum_int_eq_nat_add_negSucc (f := fun z : ℤ => a ((i : ℤ) - z) * a' (z + ((j : ℤ) + 1)))
      (hS2.comp_injective Int.ofNat_injective)
      (hS2.comp_injective (fun _ _ h => by dsimp at h; omega))
    have h1eq : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ))) +
        (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) + (j : ℤ) + 1)) =
        ∑' d : ℤ, a d * a' (((i : ℤ) - (j : ℤ)) - d) := by
      have ha1 : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ))) =
          ∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + -(j : ℤ)) :=
        tsum_congr fun r => by rw [show (r : ℤ) - (j : ℤ) = (r : ℤ) + -(j : ℤ) by ring]
      have hb1 : (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) + (j : ℤ) + 1)) =
          ∑' r : ℕ, a ((i : ℤ) - -((r + 1 : ℕ) : ℤ)) * a' (-((r + 1 : ℕ) : ℤ) + -(j : ℤ)) :=
        tsum_congr fun r => by
          rw [show (i : ℤ) - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 1 by push_cast; ring,
            ← ha'_even (-((r + 1 : ℕ) : ℤ) + -(j : ℤ)),
            show -(-((r + 1 : ℕ) : ℤ) + -(j : ℤ)) = (r : ℤ) + (j : ℤ) + 1 by push_cast; ring]
      rw [ha1, hb1, ← hZ1, hconv (i : ℤ) (-(j : ℤ)), ← sub_eq_add_neg]
    have h2eq : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 1)) +
        (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) - (j : ℤ))) =
        ∑' d : ℤ, a d * a' (((i : ℤ) + (j : ℤ) + 1) - d) := by
      have ha2 : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 1)) =
          ∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + ((j : ℤ) + 1)) :=
        tsum_congr fun r => by rw [add_assoc]
      have hb2 : (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 1) * a' ((r : ℤ) - (j : ℤ))) =
          ∑' r : ℕ, a ((i : ℤ) - -((r + 1 : ℕ) : ℤ)) * a' (-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) :=
        tsum_congr fun r => by
          rw [show (i : ℤ) - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 1 by push_cast; ring,
            ← ha'_even (-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)),
            show -(-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) = (r : ℤ) - (j : ℤ) by push_cast; ring]
      rw [ha2, hb2, ← hZ2, hconv (i : ℤ) ((j : ℤ) + 1), add_assoc]
    simp only [MthInf, Nat.cast_one, one_mul, h1eq, h2eq]
  · -- Case III: `sgn = -1, sh = 2`
    let I : ℤ := (i : ℤ) + 1
    let J : ℤ := (j : ℤ) + 1
    have hS1 : Summable fun z : ℤ => a (I - z) * a' (z + (-J)) :=
      (summable_int_mul_shift hq0 hq1 hCa hCa' ha ha' I (-J) (-1) 1 (Or.inr rfl)).congr
        fun z => by congr 1 <;> (congr 1; ring)
    have hS2 : Summable fun z : ℤ => a (I - z) * a' (z + J) :=
      (summable_int_mul_shift hq0 hq1 hCa hCa' ha ha' I J (-1) 1 (Or.inr rfl)).congr
        fun z => by congr 1 <;> (congr 1; ring)
    have hpos1 : Summable fun r : ℕ => a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ)) := by
      have h := hS1.comp_injective (show Function.Injective fun r : ℕ => ((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply, I, J]
      rw [show (i : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (i : ℤ) - (r : ℤ) by push_cast; ring,
        show ((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1) = (r : ℤ) - (j : ℤ) by push_cast; ring]
    have hneg1 : Summable fun r : ℕ => a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) + (j : ℤ) + 2) := by
      have h := hS1.comp_injective (show Function.Injective fun r : ℕ => -((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply, I, J]
      rw [show (i : ℤ) + 1 - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 2 by push_cast; ring,
        ← ha'_even (-((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1)),
        show -(-((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1)) = (r : ℤ) + (j : ℤ) + 2 by push_cast; ring]
    have hpos2 : Summable fun r : ℕ => a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 2) := by
      have h := hS2.comp_injective (show Function.Injective fun r : ℕ => ((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply, I, J]
      rw [show (i : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (i : ℤ) - (r : ℤ) by push_cast; ring,
        show ((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1) = (r : ℤ) + (j : ℤ) + 2 by push_cast; ring]
    have hneg2 : Summable fun r : ℕ => a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) - (j : ℤ)) := by
      have h := hS2.comp_injective (show Function.Injective fun r : ℕ => -((r + 1 : ℕ) : ℤ) from fun _ _ h => by dsimp at h; omega)
      refine h.congr fun r => ?_
      dsimp only [Function.comp_apply, I, J]
      rw [show (i : ℤ) + 1 - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 2 by push_cast; ring,
        ← ha'_even (-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)),
        show -(-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) = (r : ℤ) - (j : ℤ) by push_cast; ring]
    have hexpand : ∀ r : ℕ, MthInf (-1) 2 a i r * MthInf (-1) 2 a' r j =
        (a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ)) +
          a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) + (j : ℤ) + 2)) -
        (a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 2) +
          a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) - (j : ℤ))) := fun r => by
      simp only [MthInf, Nat.cast_ofNat]; ring
    rw [tsum_congr hexpand, (hpos1.add hneg1).tsum_sub (hpos2.add hneg2),
      hpos1.tsum_add hneg1, hpos2.tsum_add hneg2]
    have hZ1 := tsum_int_eq_zero_add_pos_add_neg hS1
    have hZ2 := tsum_int_eq_zero_add_pos_add_neg hS2
    have hzero_eq : a (I - 0) * a' (0 + -J) = a (I - 0) * a' (0 + J) := by
      rw [zero_add, zero_add, ha'_even]
    have h1eq : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ))) +
        (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) + (j : ℤ) + 2)) =
        (∑' d : ℤ, a d * a' (((i : ℤ) - (j : ℤ)) - d)) - a (I - 0) * a' (0 + -J) := by
      have ha1 : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) - (j : ℤ))) =
          ∑' r : ℕ, a (I - ((r + 1 : ℕ) : ℤ)) * a' (((r + 1 : ℕ) : ℤ) + -J) :=
        tsum_congr fun r => by
          dsimp only [I, J]
          rw [show (i : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (i : ℤ) - (r : ℤ) by push_cast; ring,
            show ((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1) = (r : ℤ) - (j : ℤ) by push_cast; ring]
      have hb1 : (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) + (j : ℤ) + 2)) =
          ∑' r : ℕ, a (I - -((r + 1 : ℕ) : ℤ)) * a' (-((r + 1 : ℕ) : ℤ) + -J) :=
        tsum_congr fun r => by
          dsimp only [I, J]
          rw [show (i : ℤ) + 1 - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 2 by push_cast; ring,
            ← ha'_even (-((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1)),
            show -(-((r + 1 : ℕ) : ℤ) + -((j : ℤ) + 1)) = (r : ℤ) + (j : ℤ) + 2 by push_cast; ring]
      have hc1 := hconv I (-J)
      rw [show I + -J = (i : ℤ) - (j : ℤ) by dsimp [I, J]; ring] at hc1
      rw [ha1, hb1]; linarith [hZ1, hc1]
    have h2eq : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 2)) +
        (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) - (j : ℤ))) =
        (∑' d : ℤ, a d * a' (((i : ℤ) + (j : ℤ) + 2) - d)) - a (I - 0) * a' (0 + J) := by
      have ha2 : (∑' r : ℕ, a ((i : ℤ) - (r : ℤ)) * a' ((r : ℤ) + (j : ℤ) + 2)) =
          ∑' r : ℕ, a (I - ((r + 1 : ℕ) : ℤ)) * a' (((r + 1 : ℕ) : ℤ) + J) :=
        tsum_congr fun r => by
          dsimp only [I, J]
          rw [show (i : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (i : ℤ) - (r : ℤ) by push_cast; ring,
            show ((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1) = (r : ℤ) + (j : ℤ) + 2 by push_cast; ring]
      have hb2 : (∑' r : ℕ, a ((i : ℤ) + (r : ℤ) + 2) * a' ((r : ℤ) - (j : ℤ))) =
          ∑' r : ℕ, a (I - -((r + 1 : ℕ) : ℤ)) * a' (-((r + 1 : ℕ) : ℤ) + J) :=
        tsum_congr fun r => by
          dsimp only [I, J]
          rw [show (i : ℤ) + 1 - -((r + 1 : ℕ) : ℤ) = (i : ℤ) + (r : ℤ) + 2 by push_cast; ring,
            ← ha'_even (-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)),
            show -(-((r + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) = (r : ℤ) - (j : ℤ) by push_cast; ring]
      have hc2 := hconv I J
      rw [show I + J = (i : ℤ) + (j : ℤ) + 2 by dsimp [I, J]; ring] at hc2
      rw [ha2, hb2]; linarith [hZ2, hc2]
    rw [h1eq, h2eq, hzero_eq]
    simp only [MthInf, Nat.cast_ofNat]; ring

/-! ### Uniform Gram positivity and `ℓ²` inverse bound for `Mth sgn sh (ghatT t) m` -/

lemma exists_gRealT_lower_bound :
    ∃ c_min > (0 : ℝ), ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) π, c_min ≤ gRealT t θ := by
  have hlog_cont : Continuous fun θ : ℝ => Real.log (gReal θ) :=
    continuous_gReal.log (fun θ => (gReal_pos θ).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hlog_cont.continuousOn (s := Set.Icc (0 : ℝ) π))
  let B0 : ℝ := max B 0
  refine ⟨Real.exp (-B0), Real.exp_pos _, fun t ht θ hθ => ?_⟩
  unfold gRealT
  apply Real.exp_le_exp.mpr
  have hlog : |Real.log (gReal θ)| ≤ B0 := by
    have h := hB θ hθ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  have h1 : |t * Real.log (gReal θ)| ≤ B0 := by
    rw [abs_mul]
    calc |t| * |Real.log (gReal θ)| ≤ 1 * B0 := mul_le_mul ht1 hlog (abs_nonneg _) zero_le_one
      _ = B0 := one_mul _
  exact (abs_le.mp h1).1

private lemma gram_lower_bound_general {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (w : ℝ → ℝ) (hw_cont : Continuous w) {c : ℝ} (hc_le : ∀ θ ∈ Set.Icc (0 : ℝ) π, c ≤ w θ)
    (φ : Fin m → ℝ → ℝ) (hφ_cont : ∀ j, Continuous (φ j))
    (hentry : ∀ j k : Fin m, M j k = (2 / π) * ∫ θ in (0 : ℝ)..π, w θ * (φ j θ * φ k θ))
    (horth : ∀ j k : Fin m, (2 / π) * ∫ θ in (0 : ℝ)..π, φ j θ * φ k θ = if k = j then 1 else 0)
    (v : Fin m → ℝ) :
    c * ∑ j : Fin m, (v j) ^ 2 ≤ ∑ j : Fin m, v j * (M *ᵥ v) j := by
  let f : ℝ → ℝ := fun θ => ∑ j : Fin m, v j * φ j θ
  have hf_cont : Continuous f := continuous_finsetSum _ fun j _ => continuous_const.mul (hφ_cont j)
  have hquad : ∑ j : Fin m, v j * (M *ᵥ v) j = (2 / π) * ∫ θ in (0 : ℝ)..π, w θ * (f θ) ^ 2 := by
    have hf2 : ∀ θ : ℝ, w θ * (f θ) ^ 2 =
        ∑ j : Fin m, ∑ k : Fin m, (v j * v k) * (w θ * (φ j θ * φ k θ)) := fun θ => by
      dsimp only [f]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hf2]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, hentry j k]; ring
      · intro k _; exact (continuous_const.mul (hw_cont.mul ((hφ_cont j).mul (hφ_cont k)))).intervalIntegrable _ _
    · intro j _; exact (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (hw_cont.mul ((hφ_cont j).mul (hφ_cont k)))).intervalIntegrable _ _
  have horth_f : (2 / π) * ∫ θ in (0 : ℝ)..π, (f θ) ^ 2 = ∑ j : Fin m, (v j) ^ 2 := by
    have hf2 : ∀ θ : ℝ, (f θ) ^ 2 = ∑ j : Fin m, ∑ k : Fin m, (v j * v k) * (φ j θ * φ k θ) := fun θ => by
      dsimp only [f]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hf2]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · have hpair : ∀ k : Fin m,
            (2 / π) * ∫ θ in (0 : ℝ)..π, (v j * v k) * (φ j θ * φ k θ) =
            if k = j then (v j) ^ 2 else 0 := fun k => by
          rw [intervalIntegral.integral_const_mul,
            show (2 / π) * ((v j * v k) * ∫ θ in (0 : ℝ)..π, φ j θ * φ k θ) =
              (v j * v k) * ((2 / π) * ∫ θ in (0 : ℝ)..π, φ j θ * φ k θ) by ring,
            horth j k]
          split_ifs with hkj
          · subst hkj; ring
          · ring
        simp only [hpair, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · intro k _; exact (continuous_const.mul ((hφ_cont j).mul (hφ_cont k))).intervalIntegrable _ _
    · intro j _; exact (continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((hφ_cont j).mul (hφ_cont k))).intervalIntegrable _ _
  rw [hquad, ← horth_f, show c * ((2 / π) * ∫ θ in (0 : ℝ)..π, (f θ) ^ 2) =
    (2 / π) * ∫ θ in (0 : ℝ)..π, c * (f θ) ^ 2 by rw [intervalIntegral.integral_const_mul]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_const.mul (hf_cont.pow 2)).intervalIntegrable _ _)
    ((hw_cont.mul (hf_cont.pow 2)).intervalIntegrable _ _) fun θ hθ => ?_
  exact mul_le_mul_of_nonneg_right (hc_le θ hθ) (sq_nonneg _)

lemma Mth_gram_lower_bound {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t c : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ θ ∈ Set.Icc (0 : ℝ) π, c ≤ gRealT t θ)
    (m : ℕ) (v : Fin m → ℝ) :
    c * ∑ j : Fin m, (v j) ^ 2 ≤ ∑ j : Fin m, v j * (Mth sgn sh (ghatT t) m *ᵥ v) j := by
  have hw_cont : Continuous (gRealT t) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_gReal.log (fun θ => (gReal_pos θ).ne')))
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case I: `φ j θ = cos ((j + 1/2) * θ)`
    have hprod : ∀ (j k : Fin m) (θ : ℝ),
        Real.cos (((j.val : ℝ) + 1 / 2) * θ) * Real.cos (((k.val : ℝ) + 1 / 2) * θ) =
        (1 / 2 : ℝ) * (Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) +
          Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * θ)) := fun j k θ => by
      have ha := Real.cos_add (((j.val : ℝ) + 1 / 2) * θ) (((k.val : ℝ) + 1 / 2) * θ)
      have hs := Real.cos_sub (((j.val : ℝ) + 1 / 2) * θ) (((k.val : ℝ) + 1 / 2) * θ)
      have h1 : ((j.val : ℝ) + 1 / 2) * θ + ((k.val : ℝ) + 1 / 2) * θ = ((j.val + k.val + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have h2 : Real.cos (((j.val : ℝ) + 1 / 2) * θ - ((k.val : ℝ) + 1 / 2) * θ) =
          Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) := by
        rw [show ((j.val : ℝ) + 1 / 2) * θ - ((k.val : ℝ) + 1 / 2) * θ =
          (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ by push_cast; ring]
        rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
        · conv_lhs => rw [hm]; rw [Int.cast_natCast]
        · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      rw [h1] at ha; linarith
    refine gram_lower_bound_general (Mth 1 1 (ghatT t) m) (gRealT t) hw_cont hc
      (fun j θ => Real.cos (((j.val : ℝ) + 1 / 2) * θ)) (fun j => by fun_prop) (fun j k => ?_) (fun j k => ?_) v
    · simp_rw [hprod j k]
      have hrew : ∀ θ : ℝ, gRealT t θ * ((1 / 2 : ℝ) * (Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) +
          Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * θ))) =
          (1 / 2 : ℝ) * (gRealT t θ * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) +
            gRealT t θ * Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * θ)) := fun θ => by ring
      simp_rw [hrew]
      have hint1 : IntervalIntegrable (fun θ : ℝ => gRealT t θ * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ)) volume 0 π :=
        (hw_cont.mul (by fun_prop)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ : ℝ => gRealT t θ * Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * θ)) volume 0 π :=
        (hw_cont.mul (by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2]
      have hg1 := ghatT_eq_integral ht ((j.val : ℤ) - (k.val : ℤ)).natAbs
      have hg2 := ghatT_eq_integral ht (j.val + k.val + 1)
      have ha1 : ghatT t (((j.val : ℤ) - (k.val : ℤ)).natAbs : ℤ) = ghatT t ((j.val : ℤ) - (k.val : ℤ)) := by
        unfold ghatT; simp only [Int.natAbs_natCast]
      have ha2 : ghatT t ((j.val + k.val + 1 : ℕ) : ℤ) = ghatT t ((j.val : ℤ) + (k.val : ℤ) + 1) := by
        congr 1
      rw [ha1] at hg1; rw [ha2] at hg2
      simp only [Mth, MthInf, Matrix.of_apply, Nat.cast_one, one_mul, ← hg1, ← hg2]; field_simp
    · simp_rw [hprod j k]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((j.val + k.val + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)]
      have h1 := integral_cos_mul_cos ((j.val : ℤ) - (k.val : ℤ)).natAbs 0
      have h2 := integral_cos_mul_cos (j.val + k.val + 1) 0
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2
      rw [h1, h2, add_zero]
      by_cases hkj : k = j
      · subst hkj; simp; field_simp
      · have hne : ((j.val : ℤ) - (k.val : ℤ)).natAbs ≠ 0 := fun h => hkj (Fin.ext (by omega))
        simp [hkj, hne]
  · -- Case III: `φ j θ = sin ((j + 1) * θ)`
    have hprod : ∀ (j k : Fin m) (θ : ℝ),
        Real.sin (((j.val : ℝ) + 1) * θ) * Real.sin (((k.val : ℝ) + 1) * θ) =
        (1 / 2 : ℝ) * (Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) -
          Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * θ)) := fun j k θ => by
      have ha := Real.cos_add (((j.val : ℝ) + 1) * θ) (((k.val : ℝ) + 1) * θ)
      have hs := Real.cos_sub (((j.val : ℝ) + 1) * θ) (((k.val : ℝ) + 1) * θ)
      have h1 : ((j.val : ℝ) + 1) * θ + ((k.val : ℝ) + 1) * θ = ((j.val + k.val + 2 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have h2 : Real.cos (((j.val : ℝ) + 1) * θ - ((k.val : ℝ) + 1) * θ) =
          Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) := by
        rw [show ((j.val : ℝ) + 1) * θ - ((k.val : ℝ) + 1) * θ =
          (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ by push_cast; ring]
        rcases Int.natAbs_eq ((j.val : ℤ) - (k.val : ℤ)) with hm | hm
        · conv_lhs => rw [hm]; rw [Int.cast_natCast]
        · conv_lhs => rw [hm]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      rw [h1] at ha; linarith
    refine gram_lower_bound_general (Mth (-1) 2 (ghatT t) m) (gRealT t) hw_cont hc
      (fun j θ => Real.sin (((j.val : ℝ) + 1) * θ)) (fun j => by fun_prop) (fun j k => ?_) (fun j k => ?_) v
    · simp_rw [hprod j k]
      have hrew : ∀ θ : ℝ, gRealT t θ * ((1 / 2 : ℝ) * (Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) -
          Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * θ))) =
          (1 / 2 : ℝ) * (gRealT t θ * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ) -
            gRealT t θ * Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * θ)) := fun θ => by ring
      simp_rw [hrew]
      have hint1 : IntervalIntegrable (fun θ : ℝ => gRealT t θ * Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ)) volume 0 π :=
        (hw_cont.mul (by fun_prop)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ : ℝ => gRealT t θ * Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * θ)) volume 0 π :=
        (hw_cont.mul (by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
      have hg1 := ghatT_eq_integral ht ((j.val : ℤ) - (k.val : ℤ)).natAbs
      have hg2 := ghatT_eq_integral ht (j.val + k.val + 2)
      have ha1 : ghatT t (((j.val : ℤ) - (k.val : ℤ)).natAbs : ℤ) = ghatT t ((j.val : ℤ) - (k.val : ℤ)) := by
        unfold ghatT; simp only [Int.natAbs_natCast]
      have ha2 : ghatT t ((j.val + k.val + 2 : ℕ) : ℤ) = ghatT t ((j.val : ℤ) + (k.val : ℤ) + 2) := by
        congr 1
      rw [ha1] at hg1; rw [ha2] at hg2
      simp only [Mth, MthInf, Matrix.of_apply, Nat.cast_ofNat, ← hg1, ← hg2]; field_simp; ring
    · simp_rw [hprod j k]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos ((((j.val : ℤ) - (k.val : ℤ)).natAbs : ℝ) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((j.val + k.val + 2 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)]
      have h1 := integral_cos_mul_cos ((j.val : ℤ) - (k.val : ℤ)).natAbs 0
      have h2 := integral_cos_mul_cos (j.val + k.val + 2) 0
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2
      rw [h1, h2, sub_zero]
      by_cases hkj : k = j
      · subst hkj; simp; field_simp
      · have hne : ((j.val : ℤ) - (k.val : ℤ)).natAbs ≠ 0 := fun h => hkj (Fin.ext (by omega))
        simp [hkj, hne]

lemma Mth_posDef {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    (Mth sgn sh (ghatT t) m).PosDef := by
  obtain ⟨c_min, hc_pos, hc_le⟩ := exists_gRealT_lower_bound
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Mth_isSymm (ghatT_neg t) sgn sh m) fun v hv => ?_
  have hsum_pos : 0 < ∑ j : Fin m, (v j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, v j₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j₀))
  have hlow := Mth_gram_lower_bound hcase ht (hc_le t ht) m v
  change 0 < ∑ j : Fin m, v j * (Mth sgn sh (ghatT t) m *ᵥ v) j
  exact lt_of_lt_of_le (mul_pos hc_pos hsum_pos) hlow

lemma Mth_det_pos {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    0 < (Mth sgn sh (ghatT t) m).det :=
  (Mth_posDef hcase ht m).det_pos

/-- General `ℓ²` inverse bound from a coercive quadratic lower bound `c * ‖v‖₂² ≤ ⟨v, A v⟩`. -/
lemma inv_l2_bound_of_coercive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {c : ℝ} (hc : 0 < c)
    (hdet : A.det ≠ 0) (hcoer : ∀ v : Fin m → ℝ, c * ∑ i, (v i) ^ 2 ≤ ∑ i, v i * (A *ᵥ v) i)
    (w : Fin m → ℝ) :
    ∑ i : Fin m, (A⁻¹ *ᵥ w) i ^ 2 ≤ (1 / c ^ 2) * ∑ i : Fin m, (w i) ^ 2 := by
  let v : Fin m → ℝ := A⁻¹ *ᵥ w
  have hAv : A *ᵥ v = w := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have h1 := hcoer v
  rw [hAv] at h1
  have hcs : (∑ i : Fin m, v i * w i) ^ 2 ≤ (∑ i : Fin m, (v i) ^ 2) * (∑ i : Fin m, (w i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hsq : (c * ∑ i : Fin m, (v i) ^ 2) ^ 2 ≤ (∑ i : Fin m, (v i) ^ 2) * (∑ i : Fin m, (w i) ^ 2) := by
    have hnn : 0 ≤ c * ∑ i : Fin m, (v i) ^ 2 := mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (sq_le_sq' (by linarith) h1).trans hcs
  by_cases hv0 : ∑ i : Fin m, (v i) ^ 2 = 0
  · rw [hv0]; positivity
  · have hv_pos : 0 < ∑ i : Fin m, (v i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
    have hc2 : c ^ 2 * ∑ i : Fin m, (v i) ^ 2 ≤ ∑ i : Fin m, (w i) ^ 2 := by
      have hmul : (c ^ 2 * ∑ i : Fin m, (v i) ^ 2) * ∑ i : Fin m, (v i) ^ 2 ≤
          (∑ i : Fin m, (w i) ^ 2) * ∑ i : Fin m, (v i) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right hmul hv_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc)]
    linarith

lemma inv_bilin_bound_of_coercive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {c : ℝ} (hc : 0 < c)
    (hdet : A.det ≠ 0) (hcoer : ∀ v : Fin m → ℝ, c * ∑ i, (v i) ^ 2 ≤ ∑ i, v i * (A *ᵥ v) i)
    (y x : Fin m → ℝ) :
    |∑ i : Fin m, y i * (A⁻¹ *ᵥ x) i| ≤
      (1 / c) * √(∑ i : Fin m, (y i) ^ 2) * √(∑ i : Fin m, (x i) ^ 2) := by
  have hcs : |∑ i : Fin m, y i * (A⁻¹ *ᵥ x) i| ≤
      √(∑ i : Fin m, (y i) ^ 2) * √(∑ i : Fin m, (A⁻¹ *ᵥ x) i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (A⁻¹ *ᵥ x)
    have hsqrt := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
    exact hsqrt
  have hinv := Real.sqrt_le_sqrt (inv_l2_bound_of_coercive hc hdet hcoer x)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc.le] at hinv
  calc |∑ i : Fin m, y i * (A⁻¹ *ᵥ x) i|
      ≤ √(∑ i : Fin m, (y i) ^ 2) * √(∑ i : Fin m, (A⁻¹ *ᵥ x) i ^ 2) := hcs
    _ ≤ √(∑ i : Fin m, (y i) ^ 2) * ((1 / c) * √(∑ i : Fin m, (x i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
    _ = (1 / c) * √(∑ i : Fin m, (y i) ^ 2) * √(∑ i : Fin m, (x i) ^ 2) := by ring

/-! ### Jacobi's derivative formula for `log (A t).det` -/

lemma hasDerivAt_det {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (A' : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (hdiff : ∀ i j : Fin m, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt (fun s => (A s).det)
      (∑ j : Fin m, ∑ k : Fin m, (A t).adjugate j k * A' k j) t := by
  have hfun : (fun s => (A s).det) =
      fun s => ∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, A s (σ j) j := by
    ext s; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hd : HasDerivAt (fun s => ∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, A s (σ j) j)
      (∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℝ) *
        ∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) t := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hp : HasDerivAt (fun s => ∏ j : Fin m, A s (σ j) j)
        (∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, A t (σ i) i) * A' (σ j) j) t := by
      have h := HasDerivAt.finsetProd (u := Finset.univ) (f := fun j s => A s (σ j) j)
        (f' := fun j => A' (σ j) j) (fun j _ => hdiff (σ j) j)
      have hfun' : (∏ j : Fin m, fun s => A s (σ j) j) = fun s => ∏ j : Fin m, A s (σ j) j := by
        ext s; simp [Finset.prod_apply]
      rw [hfun'] at h
      simpa [smul_eq_mul] using h
    exact hp.const_mul _
  refine hd.congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcramer : ((A t).updateCol j (fun k => A' k j)).det = ∑ k : Fin m, (A t).adjugate j k * A' k j := by
    have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (A t) (fun k => A' k j)) j
    simpa [Matrix.cramer_apply, Matrix.mulVec, dotProduct] using h
  rw [← hcramer, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (A t).updateCol j (fun k => A' k j) (σ i) i) (Finset.mem_univ j),
    Matrix.updateCol_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]

lemma hasDerivAt_log_det {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (A' : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (hdiff : ∀ i j : Fin m, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hdet : 0 < (A t).det) :
    HasDerivAt (fun s => Real.log (A s).det)
      (∑ j : Fin m, ∑ k : Fin m, (A t)⁻¹ j k * A' k j) t := by
  have hd := (hasDerivAt_det A A' t hdiff).log hdet.ne'
  refine hd.congr_deriv ?_
  have hinv : ∀ j k : Fin m, (A t).adjugate j k = (A t).det * (A t)⁻¹ j k := fun j k => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', ← mul_assoc,
      mul_inv_cancel₀ hdet.ne', one_mul]
  have hsum : ∑ j : Fin m, ∑ k : Fin m, (A t).adjugate j k * A' k j =
      (A t).det * ∑ j : Fin m, ∑ k : Fin m, (A t)⁻¹ j k * A' k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [hinv j k, mul_assoc]
  rw [hsum, mul_div_cancel_left₀ _ hdet.ne']

/-! ### Triangular Toeplitz matrices, reversal, and resolvent identity -/

/-- Lower-triangular Toeplitz matrix `(Lmat a m)_{i, j} = a(i - j)` if `j ≤ i`, else `0`. -/
def Lmat (a : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j.val ≤ i.val then a (i.val - j.val) else 0

/-- Upper-triangular Toeplitz matrix `Umat a m = (Lmat a m)ᵀ`. -/
def Umat (a : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (Lmat a m)ᵀ

lemma Lmat_mul_neg (t : ℝ) (m : ℕ) : Lmat (bCoeff t) m * Lmat (bCoeff (-t)) m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Lmat, Matrix.of_apply, Matrix.one_apply]
  by_cases hji : j.val ≤ i.val
  · have hsum : ∑ k : Fin m,
        (if k.val ≤ i.val then bCoeff t (i.val - k.val) else 0) *
        (if j.val ≤ k.val then bCoeff (-t) (k.val - j.val) else 0) =
        ∑ r ∈ Finset.range (i.val - j.val + 1), bCoeff t r * bCoeff (-t) (i.val - j.val - r) := by
      have hfilt : ∑ k : Fin m,
          (if k.val ≤ i.val then bCoeff t (i.val - k.val) else 0) *
          (if j.val ≤ k.val then bCoeff (-t) (k.val - j.val) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val ≤ k.val ∧ k.val ≤ i.val),
            bCoeff t (i.val - k.val) * bCoeff (-t) (k.val - j.val) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.val ≤ i.val <;> by_cases h2 : j.val ≤ k.val <;> simp [h1, h2]
      rw [hfilt]
      refine Finset.sum_nbij (fun k : Fin m => i.val - k.val)
        (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ h => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          dsimp only at h
          exact Fin.ext (by omega))
        (fun r hr => by
          rw [Finset.mem_coe, Finset.mem_range] at hr
          refine ⟨⟨i.val - r, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          congr 2; omega)
    rw [hsum, bCoeff_conv_neg]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val - j.val ≠ 0 := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
      simp [hij, hne]
  · have hij : i ≠ j := fun h => hji (by subst h; exact le_rfl)
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k.val ≤ i.val
    · have h2 : ¬ j.val ≤ k.val := by omega
      simp [h1, h2]
    · simp [h1]

lemma Umat_mul_neg (t : ℝ) (m : ℕ) : Umat (bCoeff t) m * Umat (bCoeff (-t)) m = 1 := by
  unfold Umat
  rw [← Matrix.transpose_mul]
  have h := Lmat_mul_neg (-t) m
  rw [neg_neg] at h
  rw [h, Matrix.transpose_one]

lemma Umat_Lmat_mul_inv (t : ℝ) (m : ℕ) :
    (Umat (bCoeff t) m * Lmat (bCoeff t) m) * (Lmat (bCoeff (-t)) m * Umat (bCoeff (-t)) m) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Lmat (bCoeff t) m), Lmat_mul_neg t m,
    Matrix.one_mul, Umat_mul_neg t m]

/-- Reversal permutation `revFin m i = m - 1 - i` on `Fin m`. -/
def revFin (m : ℕ) : Perm (Fin m) where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

lemma revFin_val {m : ℕ} (i : Fin m) : (revFin m i).val = m - 1 - i.val := rfl

lemma revFin_symm (m : ℕ) : (revFin m).symm = revFin m := rfl

/-- Reversed Toeplitz±Hankel matrix `Atilde sgn sh t m_{u, w} = Mth sgn sh (ghatT t) m (rev u) (rev w)`. -/
noncomputable def Atilde (sgn : ℝ) (sh : ℕ) (t : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun u w => Mth sgn sh (ghatT t) m (revFin m u) (revFin m w)

lemma Atilde_inv_apply {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (w u : Fin m) :
    (Atilde sgn sh t m)⁻¹ w u = (Mth sgn sh (ghatT t) m)⁻¹ (revFin m w) (revFin m u) := by
  let A := Mth sgn sh (ghatT t) m
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun w u => A⁻¹ (revFin m w) (revFin m u)
  have hdetA : A.det ≠ 0 := (Mth_det_pos hcase ht m).ne'
  have hmul : Atilde sgn sh t m * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Atilde, B, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp (revFin m) (fun k => A (revFin m i) k * A⁻¹ k (revFin m j))]
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA)) (revFin m i)) (revFin m j)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : revFin m i ≠ revFin m j := fun h => hij ((revFin m).injective h)
      simp [hij, hne]
  have hinv : (Atilde sgn sh t m)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  rw [hinv]; rfl

lemma Atilde_coercive {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t c : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ θ ∈ Set.Icc (0 : ℝ) π, c ≤ gRealT t θ)
    (m : ℕ) (v : Fin m → ℝ) :
    c * ∑ u : Fin m, (v u) ^ 2 ≤ ∑ u : Fin m, v u * (Atilde sgn sh t m *ᵥ v) u := by
  let v' : Fin m → ℝ := fun i => v (revFin m i)
  have hlow := Mth_gram_lower_bound hcase ht hc m v'
  have hsum1 : ∑ i : Fin m, (v' i) ^ 2 = ∑ u : Fin m, (v u) ^ 2 :=
    Equiv.sum_comp (revFin m) (fun u => (v u) ^ 2)
  have hsum2 : ∑ i : Fin m, v' i * (Mth sgn sh (ghatT t) m *ᵥ v') i =
      ∑ u : Fin m, v u * (Atilde sgn sh t m *ᵥ v) u := by
    rw [← Equiv.sum_comp (revFin m) (fun u => v u * (Atilde sgn sh t m *ᵥ v) u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Atilde, Matrix.of_apply]
    rw [← Equiv.sum_comp (revFin m) (fun w => Mth sgn sh (ghatT t) m (revFin m (revFin m i)) (revFin m w) * v w)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinv : ∀ x : Fin m, revFin m (revFin m x) = x := fun x => (revFin m).left_inv x
    rw [hinv i, hinv j]
  rw [← hsum1, ← hsum2]; exact hlow

lemma Atilde_det_ne_zero {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    (Atilde sgn sh t m).det ≠ 0 := by
  let A := Mth sgn sh (ghatT t) m
  have hre : Atilde sgn sh t m = Matrix.reindex (revFin m).symm (revFin m).symm A := by
    ext i j; simp [Atilde, A, Matrix.reindex_apply, revFin_symm]
  rw [hre, Matrix.det_reindex_self]
  exact (Mth_det_pos hcase ht m).ne'

/-- Entry bound on `Delta = Atilde - Umat(b) * Lmat(b)` for `m ≥ 1`. -/
lemma Delta_entry_bound {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {q A_b A_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hAb : 0 < A_b) (hAg : 0 < A_g)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℤ, |ghatT t k| ≤ A_g * q ^ k.natAbs)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) {m : ℕ} (_hm : 1 ≤ m) (p r : Fin m) :
    |(Atilde sgn sh t m - Umat (bCoeff t) m * Lmat (bCoeff t) m) p r| ≤
      (A_b ^ 2 / (1 - q ^ 2) + A_g) * q ^ (2 * m - 1 - p.val - r.val) := by
  have hsh : 1 ≤ sh := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hsgn : |sgn| = 1 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hq2 : q ^ 2 < 1 := by nlinarith
  -- Compute `(Umat b * Lmat b) p r = ∑ s ∈ Ico (max p r) m, b(s - p) * b(s - r)`
  have hUL : (Umat (bCoeff t) m * Lmat (bCoeff t) m) p r =
      ∑ s ∈ Finset.range (m - max p.val r.val),
        bCoeff t (s + (max p.val r.val - p.val)) * bCoeff t (s + (max p.val r.val - r.val)) := by
    simp only [Matrix.mul_apply, Umat, Matrix.transpose_apply, Lmat, Matrix.of_apply]
    have hfilt : ∑ k : Fin m,
        (if p.val ≤ k.val then bCoeff t (k.val - p.val) else 0) *
        (if r.val ≤ k.val then bCoeff t (k.val - r.val) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => max p.val r.val ≤ k.val),
          bCoeff t (k.val - p.val) * bCoeff t (k.val - r.val) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : p.val ≤ k.val <;> by_cases hr : r.val ≤ k.val <;> simp [hp, hr]
    rw [hfilt]
    refine Finset.sum_nbij (fun k : Fin m => k.val - max p.val r.val)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_range]; have := k.isLt; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        dsimp only at h
        exact Fin.ext (by omega))
      (fun s hs => by
        rw [Finset.mem_coe, Finset.mem_range] at hs
        refine ⟨⟨s + max p.val r.val, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have h1 : k.val - max p.val r.val + (max p.val r.val - p.val) = k.val - p.val := by omega
        have h2 : k.val - max p.val r.val + (max p.val r.val - r.val) = k.val - r.val := by omega
        rw [h1, h2])
  -- Compute `ghatT t (p - r) - (Umat b * Lmat b) p r = ∑' k, b(m + k - p) * b(m + k - r)`
  have hsum_tail : Summable fun s : ℕ =>
      bCoeff t (s + (max p.val r.val - p.val)) * bCoeff t (s + (max p.val r.val - r.val)) := by
    refine Summable.of_norm_bounded (g := fun s : ℕ => A_b ^ 2 * (q ^ 2) ^ s)
      ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (A_b ^ 2)) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hq1' : q ^ (max p.val r.val - p.val) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hq2' : q ^ (max p.val r.val - r.val) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    calc |bCoeff t (s + (max p.val r.val - p.val))| * |bCoeff t (s + (max p.val r.val - r.val))|
        ≤ (A_b * q ^ (s + (max p.val r.val - p.val))) * (A_b * q ^ (s + (max p.val r.val - r.val))) :=
          mul_le_mul (hb t ht _) (hb t ht _) (abs_nonneg _) (by positivity)
      _ = A_b ^ 2 * (q ^ 2) ^ s * (q ^ (max p.val r.val - p.val) * q ^ (max p.val r.val - r.val)) := by
          rw [pow_add, pow_add, ← pow_mul]; ring
      _ ≤ A_b ^ 2 * (q ^ 2) ^ s * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hq1' hq2' (pow_nonneg hq0.le _) zero_le_one) (by positivity)
      _ = A_b ^ 2 * (q ^ 2) ^ s := by ring
  have hghat_eq : ghatT t ((p.val : ℤ) - (r.val : ℤ)) =
      ∑' s : ℕ, bCoeff t (s + (max p.val r.val - p.val)) * bCoeff t (s + (max p.val r.val - r.val)) := by
    unfold ghatT
    refine tsum_congr fun s => ?_
    by_cases hpr : p.val ≤ r.val
    · have h1 : max p.val r.val = r.val := max_eq_right hpr
      have h2 : ((p.val : ℤ) - (r.val : ℤ)).natAbs = r.val - p.val := by omega
      rw [h1, h2, Nat.sub_self, add_zero, mul_comm]
    · have h1 : max p.val r.val = p.val := max_eq_left (le_of_not_ge hpr)
      have h2 : ((p.val : ℤ) - (r.val : ℤ)).natAbs = p.val - r.val := by omega
      rw [h1, h2, Nat.sub_self, add_zero]
  have hdiff_toep : ghatT t ((p.val : ℤ) - (r.val : ℤ)) - (Umat (bCoeff t) m * Lmat (bCoeff t) m) p r =
      ∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val) := by
    rw [hghat_eq, hUL]
    have hsplit := hsum_tail.sum_add_tsum_nat_add (m - max p.val r.val)
    have hshift : (∑' k : ℕ, bCoeff t (k + (m - max p.val r.val) + (max p.val r.val - p.val)) *
        bCoeff t (k + (m - max p.val r.val) + (max p.val r.val - r.val))) =
        ∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val) :=
      tsum_congr fun k => by
        have hp := p.isLt; have hr := r.isLt
        have h1 : k + (m - max p.val r.val) + (max p.val r.val - p.val) = m + k - p.val := by omega
        have h2 : k + (m - max p.val r.val) + (max p.val r.val - r.val) = m + k - r.val := by omega
        rw [h1, h2]
    linarith [hsplit, hshift]
  have hentry : (Atilde sgn sh t m - Umat (bCoeff t) m * Lmat (bCoeff t) m) p r =
      (∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val)) +
      sgn * ghatT t (((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ)) := by
    simp only [Matrix.sub_apply, Atilde, Mth, MthInf, Matrix.of_apply, revFin_val]
    have hp := p.isLt; have hr := r.isLt
    have h1 : ghatT t (((m - 1 - p.val : ℕ) : ℤ) - ((m - 1 - r.val : ℕ) : ℤ)) =
        ghatT t ((p.val : ℤ) - (r.val : ℤ)) := by
      rw [← ghatT_neg]; congr 1; omega
    have h2 : (((m - 1 - p.val : ℕ) : ℤ) + ((m - 1 - r.val : ℕ) : ℤ) + (sh : ℤ)) =
        ((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ) := by omega
    rw [h1, h2, ← hdiff_toep]; ring
  rw [hentry]
  -- Bound both terms
  have htail_le : |∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val)| ≤
      (A_b ^ 2 / (1 - q ^ 2)) * q ^ (2 * m - 1 - p.val - r.val) := by
    have hdom : Summable fun k : ℕ => (A_b ^ 2 * q ^ (2 * m - 1 - p.val - r.val)) * (q ^ 2) ^ k :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
    have hle : ∀ k : ℕ, ‖bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val)‖ ≤
        (A_b ^ 2 * q ^ (2 * m - 1 - p.val - r.val)) * (q ^ 2) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      have hp := p.isLt; have hr := r.isLt
      have hexp : 2 * m - 1 - p.val - r.val + 2 * k ≤ (m + k - p.val) + (m + k - r.val) := by omega
      calc |bCoeff t (m + k - p.val)| * |bCoeff t (m + k - r.val)|
          ≤ (A_b * q ^ (m + k - p.val)) * (A_b * q ^ (m + k - r.val)) :=
            mul_le_mul (hb t ht _) (hb t ht _) (abs_nonneg _) (by positivity)
        _ = A_b ^ 2 * q ^ ((m + k - p.val) + (m + k - r.val)) := by rw [pow_add]; ring
        _ ≤ A_b ^ 2 * q ^ (2 * m - 1 - p.val - r.val + 2 * k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) (sq_nonneg _)
        _ = (A_b ^ 2 * q ^ (2 * m - 1 - p.val - r.val)) * (q ^ 2) ^ k := by
            rw [pow_add, pow_mul]; ring
    have hnorm := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hle).norm).trans
      (Summable.tsum_le_tsum hle (Summable.of_norm_bounded hdom hle).norm hdom)
    rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2] at hnorm
    exact hnorm.trans_eq (by ring)
  have hhank_le : |sgn * ghatT t (((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ))| ≤
      A_g * q ^ (2 * m - 1 - p.val - r.val) := by
    rw [abs_mul, hsgn, one_mul]
    have h1 := hg t ht ((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ)
    rw [Int.natAbs_natCast] at h1
    have hp := p.isLt; have hr := r.isLt
    have hexp : 2 * m - 1 - p.val - r.val ≤ 2 * m - 2 - p.val - r.val + sh := by omega
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) hAg.le)
  calc |(∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val)) +
          sgn * ghatT t (((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ))|
      ≤ |∑' k : ℕ, bCoeff t (m + k - p.val) * bCoeff t (m + k - r.val)| +
        |sgn * ghatT t (((2 * m - 2 - p.val - r.val + sh : ℕ) : ℤ))| := abs_add_le _ _
    _ ≤ (A_b ^ 2 / (1 - q ^ 2)) * q ^ (2 * m - 1 - p.val - r.val) +
        A_g * q ^ (2 * m - 1 - p.val - r.val) := add_le_add htail_le hhank_le
    _ = (A_b ^ 2 / (1 - q ^ 2) + A_g) * q ^ (2 * m - 1 - p.val - r.val) := by ring

/-! ### Exact triple sum evaluation `= t * ∑' k, k * (ell k)^2` -/

private lemma triple_sigma_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {n₁ : Fin (k₁ + 1)} {n₂ : Fin (k₂ + 1)} (hn : n₁.val = n₂.val)
    {v₁ : Fin (n₁.val + 1)} {v₂ : Fin (n₂.val + 1)} (hv : v₁.val = v₂.val) :
    HEq (⟨n₁, v₁⟩ : Σ n : Fin (k₁ + 1), Fin (n.val + 1)) (⟨n₂, v₂⟩ : Σ n : Fin (k₂ + 1), Fin (n.val + 1)) := by
  subst hk
  have hn' : n₁ = n₂ := Fin.ext hn
  subst hn'
  have hv' : v₁ = v₂ := Fin.ext hv
  subst hv'
  rfl

/-- Bijection between `(Σ k : ℕ, Σ n : Fin (k + 1), Fin (n.val + 1))` and `ℕ × (Σ u : ℕ, Fin (u + 1))`
mapping `(k, n, v)` (`k+1 ≥ n+1 ≥ v+1`) to `(v, u = k - v, p = n - v)`. -/
def tripleIndexEquiv :
    (Σ k : ℕ, Σ n : Fin (k + 1), Fin (n.val + 1)) ≃ ℕ × (Σ u : ℕ, Fin (u + 1)) where
  toFun := fun ⟨k, n, v⟩ => (v.val, ⟨k - v.val, ⟨n.val - v.val, by have := n.isLt; have := v.isLt; omega⟩⟩)
  invFun := fun ⟨v, ⟨u, p⟩⟩ => ⟨u + v, ⟨v + p.val, by have := p.isLt; omega⟩, ⟨v, by dsimp; omega⟩⟩
  left_inv := fun ⟨k, n, v⟩ => by
    dsimp only
    have hn := n.isLt; have hv := v.isLt
    exact Sigma.ext (by dsimp only; omega) (triple_sigma_heq (by omega) (by dsimp only; omega) (by dsimp only))
  right_inv := fun ⟨v, ⟨u, p⟩⟩ => by
    dsimp only
    have hp := p.isLt
    refine Prod.ext rfl ?_
    refine Sigma.ext (by dsimp only; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr (by dsimp only; omega)

lemma triple_sum_eq_beta {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' v : ℕ, ∑' u : ℕ, OMA.S_mo_209086.ell (u + v + 1) *
      ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)) =
      t * ∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2 := by
  obtain ⟨q, M_ell, A_b, _, hq0, hq1, hM, hAb, _, hdecay_ell, hdecay_b, _⟩ := exists_ghatT_decay
  have hneg : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  let F : ℕ × (Σ u : ℕ, Fin (u + 1)) → ℝ :=
    fun ⟨v, ⟨u, p⟩⟩ => OMA.S_mo_209086.ell (u + v + 1) * (bCoeff t (v + p.val + 1) * bCoeff (-t) (u - p.val))
  have hsum_F : Summable F := by
    have hbound : ∀ x : ℕ × (Σ u : ℕ, Fin (u + 1)),
        ‖F x‖ ≤ (M_ell * A_b ^ 2) * (q ^ 2) ^ x.1 * (q ^ 2) ^ x.2.1 := by
      rintro ⟨v, ⟨u, p⟩⟩
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hp := p.isLt
      have hexp : (u + v + 1) + (v + p.val + 1) + (u - p.val) = 2 * v + 2 * u + 2 := by omega
      calc |OMA.S_mo_209086.ell (u + v + 1)| * (|bCoeff t (v + p.val + 1)| * |bCoeff (-t) (u - p.val)|)
          ≤ (M_ell * q ^ (u + v + 1)) * ((A_b * q ^ (v + p.val + 1)) * (A_b * q ^ (u - p.val))) :=
            mul_le_mul (hdecay_ell _)
              (mul_le_mul (hdecay_b t ht _) (hdecay_b (-t) hneg _) (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (M_ell * A_b ^ 2) * q ^ ((u + v + 1) + (v + p.val + 1) + (u - p.val)) := by
            rw [pow_add, pow_add]; ring
        _ = (M_ell * A_b ^ 2) * (q ^ 2) ^ v * (q ^ 2) ^ u * q ^ 2 := by
            rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring
        _ ≤ (M_ell * A_b ^ 2) * (q ^ 2) ^ v * (q ^ 2) ^ u * 1 :=
            mul_le_mul_of_nonneg_left hq2.le (by positivity)
        _ = (M_ell * A_b ^ 2) * (q ^ 2) ^ v * (q ^ 2) ^ u := mul_one _
    have hsum_u : Summable fun s : Σ u : ℕ, Fin (u + 1) => (q ^ 2) ^ s.1 := by
      rw [summable_sigma_of_nonneg (fun _ => by positivity)]
      refine ⟨fun _ => Summable.of_finite, ?_⟩
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 := summable_nat_mul_geom (sq_nonneg q) hq2
      have h2 := summable_geometric_of_lt_one (sq_nonneg q) hq2
      have heq : (fun u : ℕ => ((u + 1 : ℕ) : ℝ) * (q ^ 2) ^ u) =
          fun u : ℕ => (u : ℝ) * (q ^ 2) ^ u + (q ^ 2) ^ u := by ext u; push_cast; ring
      rw [heq]; exact h1.add h2
    have hsum_v : Summable fun v : ℕ => (M_ell * A_b ^ 2) * (q ^ 2) ^ v :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
    exact Summable.of_norm_bounded (hsum_v.mul_of_nonneg hsum_u (fun _ => by positivity) (fun _ => by positivity))
      hbound
  -- Rewrite LHS as `∑' x, F x`
  have hlhs : (∑' v : ℕ, ∑' u : ℕ, OMA.S_mo_209086.ell (u + v + 1) *
      ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)) = ∑' x, F x := by
    rw [hsum_F.tsum_prod' (fun v => hsum_F.prod_factor v)]
    refine tsum_congr fun v => ?_
    rw [(hsum_F.prod_factor v).tsum_sigma' (fun _ => Summable.of_finite)]
    refine tsum_congr fun u => ?_
    rw [tsum_fintype, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  -- Reindex via `tripleIndexEquiv`
  have hsum_L : Summable (F ∘ tripleIndexEquiv) :=
    (Equiv.summable_iff tripleIndexEquiv (f := F)).mpr hsum_F
  rw [hlhs, ← Equiv.tsum_eq tripleIndexEquiv F]
  change ∑' c, (F ∘ tripleIndexEquiv) c = _
  rw [hsum_L.tsum_sigma' (fun k => hsum_L.sigma_factor k)]
  have hinner : ∀ k : ℕ,
      (∑' x : Σ n : Fin (k + 1), Fin (n.val + 1), (F ∘ tripleIndexEquiv) ⟨k, x⟩) =
      t * ((k + 1 : ℕ) : ℝ) * (OMA.S_mo_209086.ell (k + 1)) ^ 2 := by
    intro k
    rw [(hsum_L.sigma_factor k).tsum_sigma' (fun _ => Summable.of_finite), tsum_fintype]
    have hstep : ∀ n : Fin (k + 1),
        (∑' v : Fin (n.val + 1), (F ∘ tripleIndexEquiv) ⟨k, ⟨n, v⟩⟩) =
        OMA.S_mo_209086.ell (k + 1) *
          (((n.val + 1 : ℕ) : ℝ) * bCoeff t (n.val + 1) * bCoeff (-t) (k - n.val)) := fun n => by
      rw [tsum_fintype]
      have hconst : ∀ v : Fin (n.val + 1),
          (F ∘ tripleIndexEquiv) ⟨k, ⟨n, v⟩⟩ =
          OMA.S_mo_209086.ell (k + 1) * (bCoeff t (n.val + 1) * bCoeff (-t) (k - n.val)) := fun v => by
        dsimp only [Function.comp_apply, tripleIndexEquiv, Equiv.coe_fn_mk, F]
        have hn := n.isLt; have hv := v.isLt
        have h1 : k - v.val + v.val + 1 = k + 1 := by omega
        have h2 : v.val + (n.val - v.val) + 1 = n.val + 1 := by omega
        have h3 : k - v.val - (n.val - v.val) = k - n.val := by omega
        rw [h1, h2, h3]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hsum_n : ∑ n : Fin (k + 1),
        ((n.val + 1 : ℕ) : ℝ) * bCoeff t (n.val + 1) * bCoeff (-t) (k - n.val) =
        t * ((k + 1 : ℕ) : ℝ) * OMA.S_mo_209086.ell (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => ((n + 1 : ℕ) : ℝ) * bCoeff t (n + 1) * bCoeff (-t) (k - n))]
      have h := bCoeff_deriv_conv_neg t (k + 1)
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub] at h
      exact h
    rw [hsum_n]; ring
  rw [tsum_congr hinner]
  have hsum_beta : Summable fun k : ℕ => (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_nat_mul_geom (sq_nonneg q) hq2).mul_left (M_ell ^ 2))
    have h1 := hdecay_ell k
    have hsq : (OMA.S_mo_209086.ell k) ^ 2 ≤ (M_ell * q ^ k) ^ 2 := by
      rw [← sq_abs (OMA.S_mo_209086.ell k)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2
        ≤ (k : ℝ) * (M_ell * q ^ k) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = M_ell ^ 2 * ((k : ℝ) * (q ^ 2) ^ k) := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
  rw [hsum_beta.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
  refine tsum_congr fun k => by ring

/-! ### Uniform error bound on Term 2 and Mean Value Theorem -/

private lemma Uc_x0_bound {q M_ell A_b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 < M_ell) (hAb : 0 < A_b)
    (hdecay_ell : ∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M_ell * q ^ k)
    (hdecay_b : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n)
    {t : ℝ} (ht01 : t ∈ Set.Icc (0 : ℝ) 1) (m v : ℕ) (s : Fin m) :
    |(Umat (bCoeff (-t)) m *ᵥ fun u : Fin m => OMA.S_mo_209086.ell (u.val + v + 1)) s| ≤
      (A_b * M_ell / (1 - q ^ 2)) * q ^ (s.val + v) := by
  have hneg : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.2], by linarith [ht01.1]⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  simp only [Matrix.mulVec, dotProduct, Umat, Matrix.transpose_apply, Lmat, Matrix.of_apply]
  have hfilt : ∑ u : Fin m, (if s.val ≤ u.val then bCoeff (-t) (u.val - s.val) else 0) * OMA.S_mo_209086.ell (u.val + v + 1) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val),
        bCoeff (-t) (u.val - s.val) * OMA.S_mo_209086.ell (u.val + v + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by by_cases h : s.val ≤ u.val <;> simp [h]
  rw [hfilt]
  have hbound : ∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val),
        |bCoeff (-t) (u.val - s.val) * OMA.S_mo_209086.ell (u.val + v + 1)| ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val),
        (A_b * M_ell * q ^ (s.val + v)) * (q ^ 2) ^ (u.val - s.val) := by
    refine Finset.sum_le_sum fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [abs_mul]
    have hexp : (u.val - s.val) + (u.val + v + 1) = (s.val + v) + 2 * (u.val - s.val) + 1 := by omega
    calc |bCoeff (-t) (u.val - s.val)| * |OMA.S_mo_209086.ell (u.val + v + 1)|
        ≤ (A_b * q ^ (u.val - s.val)) * (M_ell * q ^ (u.val + v + 1)) :=
          mul_le_mul (hdecay_b (-t) hneg _) (hdecay_ell _) (abs_nonneg _) (by positivity)
      _ = A_b * M_ell * q ^ ((u.val - s.val) + (u.val + v + 1)) := by rw [pow_add]; ring
      _ = (A_b * M_ell * q ^ (s.val + v)) * (q ^ 2) ^ (u.val - s.val) * q := by
          rw [hexp, pow_add, pow_add, pow_one, pow_mul]; ring
      _ ≤ (A_b * M_ell * q ^ (s.val + v)) * (q ^ 2) ^ (u.val - s.val) * 1 :=
          mul_le_mul_of_nonneg_left hq1.le (by positivity)
      _ = (A_b * M_ell * q ^ (s.val + v)) * (q ^ 2) ^ (u.val - s.val) := mul_one _
  have hreindex : ∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val), (q ^ 2) ^ (u.val - s.val) =
      ∑ k ∈ Finset.range (m - s.val), (q ^ 2) ^ k :=
    Finset.sum_nbij (fun u : Fin m => u.val - s.val)
      (fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Finset.mem_range]; have := u.isLt; omega)
      (fun u₁ hu₁ u₂ hu₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        dsimp only at h
        exact Fin.ext (by omega))
      (fun k hk => by
        rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨⟨k + s.val, by omega⟩,
          by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp; omega⟩)
      (fun _ _ => rfl)
  calc |∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val),
          bCoeff (-t) (u.val - s.val) * OMA.S_mo_209086.ell (u.val + v + 1)|
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m => s.val ≤ u.val),
          |bCoeff (-t) (u.val - s.val) * OMA.S_mo_209086.ell (u.val + v + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (A_b * M_ell * q ^ (s.val + v)) * ∑ k ∈ Finset.range (m - s.val), (q ^ 2) ^ k := by
        rw [← hreindex, Finset.mul_sum]; exact hbound
    _ ≤ (A_b * M_ell * q ^ (s.val + v)) * (1 / (1 - q ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [one_div, ← tsum_geometric_of_lt_one (sq_nonneg q) hq2]
        exact (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _ (fun _ _ => by positivity)
    _ = (A_b * M_ell / (1 - q ^ 2)) * q ^ (s.val + v) := by ring

private lemma Delta_Lc_Uc_l2_bound {q M_ell A_b A_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 < M_ell) (hAb : 0 < A_b) (hAg : 0 < A_g)
    (hdecay_ell : ∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M_ell * q ^ k)
    (hdecay_b : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n)
    (hdecay_g : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℤ, |ghatT t k| ≤ A_g * q ^ k.natAbs)
    {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht01 : t ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) (v : ℕ) :
    √(∑ p : Fin m,
        ((Atilde sgn sh t m - Umat (bCoeff t) m * Lmat (bCoeff t) m) *ᵥ
          (Lmat (bCoeff (-t)) m *ᵥ (Umat (bCoeff (-t)) m *ᵥ
            fun u : Fin m => OMA.S_mo_209086.ell (u.val + v + 1)))) p ^ 2) ≤
      ((A_b ^ 2 / (1 - q ^ 2) + A_g) * (A_b ^ 2 * M_ell / (1 - q ^ 2)) / √(1 - q ^ 2)) *
        (m : ℝ) ^ 2 * q ^ m * q ^ v := by
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.1], ht01.2⟩
  have hneg : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.2], by linarith [ht01.1]⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h1mq2 : 0 < 1 - q ^ 2 := by linarith
  let x0 : Fin m → ℝ := fun u => OMA.S_mo_209086.ell (u.val + v + 1)
  let Lc := Lmat (bCoeff (-t)) m
  let Uc := Umat (bCoeff (-t)) m
  let Delta := Atilde sgn sh t m - Umat (bCoeff t) m * Lmat (bCoeff t) m
  let C_Delta : ℝ := A_b ^ 2 / (1 - q ^ 2) + A_g
  have hUc := Uc_x0_bound hq0 hq1 hM hAb hdecay_ell hdecay_b ht01 m v
  have hLcUc : ∀ r : Fin m, |(Lc *ᵥ (Uc *ᵥ x0)) r| ≤
      (m : ℝ) * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ (r.val + v) := fun r => by
    simp only [Matrix.mulVec, dotProduct, Lc, Lmat, Matrix.of_apply]
    calc |∑ s : Fin m, (if s.val ≤ r.val then bCoeff (-t) (r.val - s.val) else 0) * (Uc *ᵥ x0) s|
        ≤ ∑ s : Fin m, |(if s.val ≤ r.val then bCoeff (-t) (r.val - s.val) else 0) * (Uc *ᵥ x0) s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin m, (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ (r.val + v) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hsr : s.val ≤ r.val
          · simp only [hsr, ↓reduceIte, abs_mul]
            have hexp : (r.val - s.val) + (s.val + v) = r.val + v := by omega
            calc |bCoeff (-t) (r.val - s.val)| * |(Uc *ᵥ x0) s|
                ≤ (A_b * q ^ (r.val - s.val)) * ((A_b * M_ell / (1 - q ^ 2)) * q ^ (s.val + v)) :=
                  mul_le_mul (hdecay_b (-t) hneg _) (hUc s) (abs_nonneg _) (by positivity)
              _ = (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ ((r.val - s.val) + (s.val + v)) := by rw [pow_add]; ring
              _ = (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ (r.val + v) := by rw [hexp]
          · simp only [hsr, ↓reduceIte, zero_mul, abs_zero]; positivity
      _ = (m : ℝ) * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ (r.val + v) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpt : ∀ p : Fin m, |(Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p| ≤
      C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) ^ 2 * q ^ (2 * m - 1 - p.val + v) := fun p => by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ r : Fin m, Delta p r * (Lc *ᵥ (Uc *ᵥ x0)) r|
        ≤ ∑ r : Fin m, |Delta p r * (Lc *ᵥ (Uc *ᵥ x0)) r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin m, C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) * q ^ (2 * m - 1 - p.val + v) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          have hp := p.isLt; have hr := r.isLt
          have hexp : (2 * m - 1 - p.val - r.val) + (r.val + v) = 2 * m - 1 - p.val + v := by omega
          calc |Delta p r| * |(Lc *ᵥ (Uc *ᵥ x0)) r|
              ≤ (C_Delta * q ^ (2 * m - 1 - p.val - r.val)) *
                ((m : ℝ) * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * q ^ (r.val + v)) :=
                mul_le_mul (Delta_entry_bound hcase hq0 hq1 hAb hAg hdecay_b hdecay_g ht hm p r)
                  (hLcUc r) (abs_nonneg _) (by positivity)
            _ = C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) *
                q ^ ((2 * m - 1 - p.val - r.val) + (r.val + v)) := by rw [pow_add]; ring
            _ = C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) * q ^ (2 * m - 1 - p.val + v) := by
                rw [hexp]
      _ = C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) ^ 2 * q ^ (2 * m - 1 - p.val + v) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let K0 : ℝ := C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) * (m : ℝ) ^ 2
  have hK0 : 0 ≤ K0 := by positivity
  have hsq : ∑ p : Fin m, (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2 ≤
      (K0 ^ 2 / (1 - q ^ 2)) * (q ^ m * q ^ v) ^ 2 := by
    have h1 : ∑ p : Fin m, (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2 ≤
        ∑ p : Fin m, (K0 ^ 2 * (q ^ m * q ^ v) ^ 2) * (q ^ 2) ^ (revFin m p).val := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hp := p.isLt
      have h2 : (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2 ≤ (K0 * q ^ (2 * m - 1 - p.val + v)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt p) 2
      have hexp : 2 * m - 1 - p.val + v = m + v + (revFin m p).val := by simp only [revFin_val]; omega
      calc (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2
          ≤ (K0 * q ^ (2 * m - 1 - p.val + v)) ^ 2 := h2
        _ = (K0 ^ 2 * (q ^ m * q ^ v) ^ 2) * (q ^ 2) ^ (revFin m p).val := by
            rw [hexp, pow_add, pow_add]
            simp only [mul_pow]
            rw [show (q ^ (revFin m p).val) ^ 2 = (q ^ 2) ^ (revFin m p).val by
              rw [← pow_mul, mul_comm (revFin m p).val 2, pow_mul]]
            ring
    calc ∑ p : Fin m, (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2
        ≤ (K0 ^ 2 * (q ^ m * q ^ v) ^ 2) * ∑ p : Fin m, (q ^ 2) ^ (revFin m p).val := by
          rw [Finset.mul_sum]; exact h1
      _ = (K0 ^ 2 * (q ^ m * q ^ v) ^ 2) * ∑ j ∈ Finset.range m, (q ^ 2) ^ j := by
          rw [Equiv.sum_comp (revFin m) (fun j : Fin m => (q ^ 2) ^ j.val),
            Fin.sum_univ_eq_sum_range (fun j => (q ^ 2) ^ j)]
      _ ≤ (K0 ^ 2 * (q ^ m * q ^ v) ^ 2) * (1 / (1 - q ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [one_div, ← tsum_geometric_of_lt_one (sq_nonneg q) hq2]
          exact (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _ (fun _ _ => by positivity)
      _ = (K0 ^ 2 / (1 - q ^ 2)) * (q ^ m * q ^ v) ^ 2 := by ring
  calc √(∑ p : Fin m, (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0))) p ^ 2)
      ≤ √((K0 ^ 2 / (1 - q ^ 2)) * (q ^ m * q ^ v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (K0 / √(1 - q ^ 2)) * (q ^ m * q ^ v) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hK0,
          Real.sqrt_sq (by positivity)]
    _ = (C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) / √(1 - q ^ 2)) * (m : ℝ) ^ 2 * q ^ m * q ^ v := by
        dsimp only [K0]; ring

private lemma LcUc_vs_triple_bound {q M_ell A_b A_g : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 < M_ell) (hAb : 0 < A_b) (hAg : 0 < A_g)
    (hdecay_ell : ∀ k : ℕ, |OMA.S_mo_209086.ell k| ≤ M_ell * q ^ k)
    (hdecay_b : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ n : ℕ, |bCoeff t n| ≤ A_b * q ^ n)
    (hdecay_g : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℤ, |ghatT t k| ≤ A_g * q ^ k.natAbs)
    {t : ℝ} (ht01 : t ∈ Set.Icc (0 : ℝ) 1) (m v : ℕ) :
    |(∑ w : Fin m, ghatT t ((v + w.val + 1 : ℕ) : ℤ) *
        ((Lmat (bCoeff (-t)) m * Umat (bCoeff (-t)) m) *ᵥ
          fun u : Fin m => OMA.S_mo_209086.ell (u.val + v + 1)) w) -
      (∑' u : ℕ, OMA.S_mo_209086.ell (u + v + 1) *
        ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p))| ≤
      (((A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) / (1 - q ^ 2) +
        (M_ell * A_b ^ 2 / (1 - q ^ 2)) *
          ((∑' j : ℕ, ((j : ℝ) + 1) * (q ^ 2) ^ j) + 1 / (1 - q ^ 2))) *
        (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m)) * (q ^ 2) ^ v := by
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.1], ht01.2⟩
  have hneg : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.2], by linarith [ht01.1]⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h1mq2 : 0 < 1 - q ^ 2 := by linarith
  let B_geom : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) * (q ^ 2) ^ j
  have hB_geom_nn : 0 ≤ B_geom := tsum_nonneg fun _ => by positivity
  let K_w : ℝ := (A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) / (1 - q ^ 2)
  let K_u : ℝ := (M_ell * A_b ^ 2 / (1 - q ^ 2)) * (B_geom + 1 / (1 - q ^ 2))
  let x0 : Fin m → ℝ := fun u => OMA.S_mo_209086.ell (u.val + v + 1)
  let y0 : Fin m → ℝ := fun w => ghatT t ((v + w.val + 1 : ℕ) : ℤ)
  let Lc := Lmat (bCoeff (-t)) m
  let Uc := Umat (bCoeff (-t)) m
  let Sm : ℝ := ∑ u ∈ Finset.range m, OMA.S_mo_209086.ell (u + v + 1) *
      ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)
  let b_v : ℝ := ∑' u : ℕ, OMA.S_mo_209086.ell (u + v + 1) *
      ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)
  let tail_w : Fin m → ℝ := fun s =>
    ∑' k : ℕ, ghatT t ((v + m + 1 + k : ℕ) : ℤ) * bCoeff (-t) (m - s.val + k)
  have hUc := Uc_x0_bound hq0 hq1 hM hAb hdecay_ell hdecay_b ht01 m v
  have hLcUc_eq : (∑ w : Fin m, y0 w * ((Lc * Uc) *ᵥ x0) w) = Sm - ∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s := by
    have hswap : (∑ w : Fin m, y0 w * ((Lc * Uc) *ᵥ x0) w) =
        ∑ s : Fin m, (∑ w : Fin m, y0 w * Lc w s) * (Uc *ᵥ x0) s := by
      have h1 : ∀ w : Fin m, y0 w * ((Lc * Uc) *ᵥ x0) w = ∑ s : Fin m, (y0 w * Lc w s) * (Uc *ᵥ x0) s := fun w => by
        rw [← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
    have hyL : ∀ s : Fin m, ∑ w : Fin m, y0 w * Lc w s = bCoeff t (v + s.val + 1) - tail_w s := fun s => by
      have hfilt : ∑ w : Fin m, y0 w * Lc w s =
          ∑ w ∈ Finset.univ.filter (fun w : Fin m => s.val ≤ w.val),
            ghatT t ((v + w.val + 1 : ℕ) : ℤ) * bCoeff (-t) (w.val - s.val) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [y0, Lc, Lmat, Matrix.of_apply]
        by_cases hsw : s.val ≤ w.val <;> simp [hsw]
      have hfin : ∑ w ∈ Finset.univ.filter (fun w : Fin m => s.val ≤ w.val),
            ghatT t ((v + w.val + 1 : ℕ) : ℤ) * bCoeff (-t) (w.val - s.val) =
          ∑ r ∈ Finset.range (m - s.val),
            ghatT t (((v + s.val + 1) + r : ℕ) : ℤ) * bCoeff (-t) r :=
        Finset.sum_nbij (fun w : Fin m => w.val - s.val)
          (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rw [Finset.mem_range]; have := w.isLt; omega)
          (fun w₁ hw₁ w₂ hw₂ h => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
            dsimp only at h
            exact Fin.ext (by omega))
          (fun r hr => by
            rw [Finset.mem_coe, Finset.mem_range] at hr
            exact ⟨⟨r + s.val, by omega⟩,
              by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp; omega⟩)
          (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            congr 2; omega)
      have hsum_gc : Summable fun r : ℕ => ghatT t (((v + s.val + 1) + r : ℕ) : ℤ) * bCoeff (-t) r := by
        refine Summable.of_norm_bounded (g := fun r : ℕ => A_g * A_b * (q ^ 2) ^ r)
          ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _) fun r => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hg1 := hdecay_g t ht (((v + s.val + 1) + r : ℕ) : ℤ)
        rw [Int.natAbs_natCast] at hg1
        have hexp : 2 * r ≤ (v + s.val + 1 + r) + r := by omega
        calc |ghatT t (((v + s.val + 1) + r : ℕ) : ℤ)| * |bCoeff (-t) r|
            ≤ (A_g * q ^ (v + s.val + 1 + r)) * (A_b * q ^ r) :=
              mul_le_mul hg1 (hdecay_b (-t) hneg r) (abs_nonneg _) (by positivity)
          _ = A_g * A_b * q ^ ((v + s.val + 1 + r) + r) := by rw [pow_add]; ring
          _ ≤ A_g * A_b * q ^ (2 * r) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) (by positivity)
          _ = A_g * A_b * (q ^ 2) ^ r := by rw [pow_mul]
      have hsplit := hsum_gc.sum_add_tsum_nat_add (m - s.val)
      rw [ghatT_conv_cCoeff ht (v + s.val + 1)] at hsplit
      have hshift : (∑' k : ℕ, ghatT t (((v + s.val + 1) + (k + (m - s.val)) : ℕ) : ℤ) * bCoeff (-t) (k + (m - s.val))) =
          tail_w s := tsum_congr fun k => by
        have hs := s.isLt
        have h1 : (v + s.val + 1) + (k + (m - s.val)) = v + m + 1 + k := by omega
        have h2 : k + (m - s.val) = m - s.val + k := by omega
        rw [h1, h2]
      rw [hfilt, hfin]; linarith [hsplit, hshift]
    have hmain : ∑ s : Fin m, bCoeff t (v + s.val + 1) * (Uc *ᵥ x0) s = Sm := by
      have h1 : ∀ s : Fin m, bCoeff t (v + s.val + 1) * (Uc *ᵥ x0) s =
          ∑ u : Fin m, x0 u * (if s.val ≤ u.val then bCoeff t (v + s.val + 1) * bCoeff (-t) (u.val - s.val) else 0) := fun s => by
        simp only [Matrix.mulVec, dotProduct, Uc, Umat, Matrix.transpose_apply, Lmat, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by by_cases h : s.val ≤ u.val <;> simp [h]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      have hinner : ∀ u : Fin m,
          ∑ s : Fin m, x0 u * (if s.val ≤ u.val then bCoeff t (v + s.val + 1) * bCoeff (-t) (u.val - s.val) else 0) =
          OMA.S_mo_209086.ell (u.val + v + 1) *
            ∑ p ∈ Finset.range (u.val + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u.val - p) := fun u => by
        rw [← Finset.mul_sum]; dsimp only [x0]; congr 1
        rw [← Finset.sum_filter]
        exact Finset.sum_nbij (fun s : Fin m => s.val)
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; rw [Finset.mem_range]; omega)
          (fun s₁ _ s₂ _ h => Fin.ext h)
          (fun p hp => by
            rw [Finset.mem_coe, Finset.mem_range] at hp
            exact ⟨⟨p, by have := u.isLt; omega⟩,
              by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩)
          (fun _ _ => rfl)
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun u => OMA.S_mo_209086.ell (u + v + 1) *
        ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)) m
    rw [hswap]
    simp_rw [hyL, sub_mul, Finset.sum_sub_distrib, hmain]
  have htail_w_le : ∀ s : Fin m, |tail_w s| ≤ (A_g * A_b / (1 - q ^ 2)) * q ^ (2 * m - s.val + v) := fun s => by
    have hdom : Summable fun k : ℕ => (A_g * A_b * q ^ (2 * m - s.val + v)) * (q ^ 2) ^ k :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
    have hle : ∀ k : ℕ, ‖ghatT t ((v + m + 1 + k : ℕ) : ℤ) * bCoeff (-t) (m - s.val + k)‖ ≤
        (A_g * A_b * q ^ (2 * m - s.val + v)) * (q ^ 2) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      have hg1 := hdecay_g t ht ((v + m + 1 + k : ℕ) : ℤ)
      rw [Int.natAbs_natCast] at hg1
      have hs := s.isLt
      have hexp : 2 * m - s.val + v + 2 * k ≤ (v + m + 1 + k) + (m - s.val + k) := by omega
      calc |ghatT t ((v + m + 1 + k : ℕ) : ℤ)| * |bCoeff (-t) (m - s.val + k)|
          ≤ (A_g * q ^ (v + m + 1 + k)) * (A_b * q ^ (m - s.val + k)) :=
            mul_le_mul hg1 (hdecay_b (-t) hneg _) (abs_nonneg _) (by positivity)
        _ = A_g * A_b * q ^ ((v + m + 1 + k) + (m - s.val + k)) := by rw [pow_add]; ring
        _ ≤ A_g * A_b * q ^ (2 * m - s.val + v + 2 * k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) (by positivity)
        _ = (A_g * A_b * q ^ (2 * m - s.val + v)) * (q ^ 2) ^ k := by rw [pow_add, pow_mul]; ring
    have hnorm := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hle).norm).trans
      (Summable.tsum_le_tsum hle (Summable.of_norm_bounded hdom hle).norm hdom)
    rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2] at hnorm
    exact hnorm.trans_eq (by ring)
  have hqm2 : q ^ (2 * m) ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith
  have hP4 : |∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s| ≤
      K_w * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
    calc |∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s|
        ≤ ∑ s : Fin m, |tail_w s * (Uc *ᵥ x0) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin m, (A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) * q ^ m * (q ^ 2) ^ v := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          have hs := s.isLt
          have hexp : (2 * m - s.val + v) + (s.val + v) = 2 * m + 2 * v := by omega
          calc |tail_w s| * |(Uc *ᵥ x0) s|
              ≤ ((A_g * A_b / (1 - q ^ 2)) * q ^ (2 * m - s.val + v)) *
                ((A_b * M_ell / (1 - q ^ 2)) * q ^ (s.val + v)) :=
                mul_le_mul (htail_w_le s) (hUc s) (abs_nonneg _) (by positivity)
            _ = (A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) * q ^ (2 * m) * (q ^ 2) ^ v := by
                rw [mul_assoc, ← mul_assoc (q ^ _), mul_comm (q ^ _) (A_b * M_ell / _),
                  mul_assoc (A_b * M_ell / _), ← pow_add, hexp, pow_add, pow_mul]; ring
            _ ≤ (A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) * q ^ m * (q ^ 2) ^ v :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqm2 (by positivity)) (by positivity)
      _ = (K_w * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [K_w]; field_simp [h1mq2.ne']
      _ ≤ (K_w * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * ((m : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = K_w * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by ring
  have hgeom1 : Summable fun u : ℕ => ((u : ℝ) + 1) * (q ^ 2) ^ u :=
    ((summable_nat_mul_geom (sq_nonneg q) hq2).add (summable_geometric_of_lt_one (sq_nonneg q) hq2)).congr
      fun u => by ring
  have hsum_bu : Summable fun u : ℕ =>
      OMA.S_mo_209086.ell (u + v + 1) *
        ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p) := by
    refine Summable.of_norm_bounded (hgeom1.mul_left (M_ell * A_b ^ 2 * (q ^ 2) ^ v)) fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hp_sum : |∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)| ≤
        ((u : ℝ) + 1) * A_b ^ 2 * q ^ (u + v + 1) := by
      calc |∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)|
          ≤ ∑ p ∈ Finset.range (u + 1), |bCoeff t (v + p + 1) * bCoeff (-t) (u - p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.range (u + 1), A_b ^ 2 * q ^ (u + v + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_range] at hp; rw [abs_mul]
            have hexp : (v + p + 1) + (u - p) = u + v + 1 := by omega
            calc |bCoeff t (v + p + 1)| * |bCoeff (-t) (u - p)|
                ≤ (A_b * q ^ (v + p + 1)) * (A_b * q ^ (u - p)) :=
                  mul_le_mul (hdecay_b t ht _) (hdecay_b (-t) hneg _) (abs_nonneg _) (by positivity)
              _ = A_b ^ 2 * q ^ ((v + p + 1) + (u - p)) := by rw [pow_add]; ring
              _ = A_b ^ 2 * q ^ (u + v + 1) := by rw [hexp]
        _ = ((u : ℝ) + 1) * A_b ^ 2 * q ^ (u + v + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc |OMA.S_mo_209086.ell (u + v + 1)| * |∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)|
        ≤ (M_ell * q ^ (u + v + 1)) * (((u : ℝ) + 1) * A_b ^ 2 * q ^ (u + v + 1)) :=
          mul_le_mul (hdecay_ell _) hp_sum (abs_nonneg _) (by positivity)
      _ = M_ell * A_b ^ 2 * (q ^ 2) ^ v * (((u : ℝ) + 1) * (q ^ 2) ^ u) * q ^ 2 := by
          rw [pow_add, pow_add, pow_one,
            show (q ^ 2) ^ v = (q ^ v) ^ 2 by rw [← pow_mul, mul_comm 2 v, pow_mul],
            show (q ^ 2) ^ u = (q ^ u) ^ 2 by rw [← pow_mul, mul_comm 2 u, pow_mul]]; ring
      _ ≤ M_ell * A_b ^ 2 * (q ^ 2) ^ v * (((u : ℝ) + 1) * (q ^ 2) ^ u) * 1 :=
          mul_le_mul_of_nonneg_left hq2.le (by positivity)
      _ = M_ell * A_b ^ 2 * (q ^ 2) ^ v * (((u : ℝ) + 1) * (q ^ 2) ^ u) := mul_one _
  have hP5 : |b_v - Sm| ≤ K_u * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
    have hsplit := hsum_bu.sum_add_tsum_nat_add m
    have hdiff : b_v - Sm = ∑' j : ℕ, OMA.S_mo_209086.ell (j + m + v + 1) *
        ∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p) := by
      dsimp only [b_v, Sm]; linarith
    rw [hdiff]
    have hgeom0 : Summable fun j : ℕ => (m : ℝ) * (q ^ 2) ^ j :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
    have hdom : Summable fun j : ℕ =>
        (M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v) * (((j : ℝ) + 1) * (q ^ 2) ^ j + (m : ℝ) * (q ^ 2) ^ j) :=
      (hgeom1.add hgeom0).mul_left _
    have hle : ∀ j : ℕ, ‖OMA.S_mo_209086.ell (j + m + v + 1) *
          ∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)‖ ≤
        (M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v) * (((j : ℝ) + 1) * (q ^ 2) ^ j + (m : ℝ) * (q ^ 2) ^ j) := fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      have hp_sum : |∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)| ≤
          ((j : ℝ) + 1 + (m : ℝ)) * A_b ^ 2 * q ^ (j + m + v + 1) := by
        calc |∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)|
            ≤ ∑ p ∈ Finset.range (j + m + 1), |bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.range (j + m + 1), A_b ^ 2 * q ^ (j + m + v + 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_range] at hp; rw [abs_mul]
              have hexp : (v + p + 1) + (j + m - p) = j + m + v + 1 := by omega
              calc |bCoeff t (v + p + 1)| * |bCoeff (-t) (j + m - p)|
                  ≤ (A_b * q ^ (v + p + 1)) * (A_b * q ^ (j + m - p)) :=
                    mul_le_mul (hdecay_b t ht _) (hdecay_b (-t) hneg _) (abs_nonneg _) (by positivity)
                _ = A_b ^ 2 * q ^ ((v + p + 1) + (j + m - p)) := by rw [pow_add]; ring
                _ = A_b ^ 2 * q ^ (j + m + v + 1) := by rw [hexp]
          _ = ((j : ℝ) + 1 + (m : ℝ)) * A_b ^ 2 * q ^ (j + m + v + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc |OMA.S_mo_209086.ell (j + m + v + 1)| *
            |∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)|
          ≤ (M_ell * q ^ (j + m + v + 1)) * (((j : ℝ) + 1 + (m : ℝ)) * A_b ^ 2 * q ^ (j + m + v + 1)) :=
            mul_le_mul (hdecay_ell _) hp_sum (abs_nonneg _) (by positivity)
        _ = (M_ell * A_b ^ 2 * (q ^ 2) ^ v * (((j : ℝ) + 1) * (q ^ 2) ^ j + (m : ℝ) * (q ^ 2) ^ j)) *
            (q ^ (2 * m) * q ^ 2) := by
            rw [pow_add, pow_add, pow_add, pow_one,
              show q ^ (2 * m) = (q ^ m) ^ 2 by rw [mul_comm 2 m, pow_mul],
              show (q ^ 2) ^ v = (q ^ v) ^ 2 by rw [← pow_mul, mul_comm 2 v, pow_mul],
              show (q ^ 2) ^ j = (q ^ j) ^ 2 by rw [← pow_mul, mul_comm 2 j, pow_mul]]; ring
        _ ≤ (M_ell * A_b ^ 2 * (q ^ 2) ^ v * (((j : ℝ) + 1) * (q ^ 2) ^ j + (m : ℝ) * (q ^ 2) ^ j)) *
            (q ^ m * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hqm2 hq2.le (by positivity) (pow_nonneg hq0.le m)) (by positivity)
        _ = (M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v) * (((j : ℝ) + 1) * (q ^ 2) ^ j + (m : ℝ) * (q ^ 2) ^ j) := by ring
    have hnorm := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hle).norm).trans
      (Summable.tsum_le_tsum hle (Summable.of_norm_bounded hdom hle).norm hdom)
    rw [Real.norm_eq_abs, tsum_mul_left, hgeom1.tsum_add hgeom0, tsum_mul_left,
      tsum_geometric_of_lt_one (sq_nonneg q) hq2, ← one_div] at hnorm
    change |∑' j : ℕ, _| ≤ M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v * (B_geom + (m : ℝ) * (1 / (1 - q ^ 2))) at hnorm
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith
    have hB : B_geom + (m : ℝ) * (1 / (1 - q ^ 2)) ≤ (B_geom + 1 / (1 - q ^ 2)) * ((m : ℝ) ^ 2 + 1) := by
      nlinarith [div_pos zero_lt_one h1mq2]
    calc |∑' j : ℕ, OMA.S_mo_209086.ell (j + m + v + 1) *
            ∑ p ∈ Finset.range (j + m + 1), bCoeff t (v + p + 1) * bCoeff (-t) (j + m - p)|
        ≤ M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v * (B_geom + (m : ℝ) * (1 / (1 - q ^ 2))) := hnorm
      _ ≤ M_ell * A_b ^ 2 * q ^ m * (q ^ 2) ^ v * ((B_geom + 1 / (1 - q ^ 2)) * ((m : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = K_u * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
          dsimp only [K_u]; field_simp [h1mq2.ne']
  change |(∑ w : Fin m, y0 w * ((Lc * Uc) *ᵥ x0) w) - b_v| ≤ _
  rw [hLcUc_eq]
  have htri : |Sm - (∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s) - b_v| ≤
      |∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s| + |b_v - Sm| := by
    rw [show Sm - (∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s) - b_v =
      (-(∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s)) + (-(b_v - Sm)) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_neg])
  calc |Sm - (∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s) - b_v|
      ≤ |∑ s : Fin m, tail_w s * (Uc *ᵥ x0) s| + |b_v - Sm| := htri
    _ ≤ (K_w + K_u) * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by linarith [hP4, hP5]

/-- Uniform bound on `|T2(m, t) - t * ∑' k, k * (ell k)^2|` for `m ≥ 1` and `t ∈ [0, 1]`. -/
lemma term2_uniform_bound :
    ∃ (q : ℝ) (C2 : ℝ), 0 < q ∧ q < 1 ∧ 0 < C2 ∧
      ∀ (sgn : ℝ) (sh : ℕ), isCase sgn sh →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m →
        |(∑ j : Fin m, ∑ k : Fin m,
            (Mth sgn sh (ghatT t) m)⁻¹ j k *
              ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) -
          t * ∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2| ≤ C2 * (((m : ℝ) ^ 2 + 1) * q ^ m) := by
  obtain ⟨q, M_ell, A_b, A_g, hq0, hq1, hM, hAb, hAg, hdecay_ell, hdecay_b, hdecay_g⟩ := exists_ghatT_decay
  obtain ⟨c_min, hc_pos, hc_le⟩ := exists_gRealT_lower_bound
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h1mq2 : 0 < 1 - q ^ 2 := by linarith
  let B_geom : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) * (q ^ 2) ^ j
  let C_Delta : ℝ := A_b ^ 2 / (1 - q ^ 2) + A_g
  let K_e1 : ℝ := (1 / c_min) * (A_g / √(1 - q ^ 2)) * M_ell / (1 - q ^ 2)
  let K_e2 : ℝ := (1 / c_min) * A_g * (M_ell / √(1 - q ^ 2) + M_ell) / (1 - q ^ 2)
  let K_res : ℝ := (1 / c_min) * (A_g / √(1 - q ^ 2)) * (C_Delta * (A_b ^ 2 * M_ell / (1 - q ^ 2)) / √(1 - q ^ 2)) / (1 - q ^ 2)
  let K_w : ℝ := (A_g * A_b / (1 - q ^ 2)) * (A_b * M_ell / (1 - q ^ 2)) / (1 - q ^ 2)
  let K_u : ℝ := (M_ell * A_b ^ 2 / (1 - q ^ 2)) * (B_geom + 1 / (1 - q ^ 2))
  let C2 : ℝ := max 1 (K_e1 + K_e2 + K_res + K_w + K_u)
  refine ⟨q, C2, hq0, hq1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun sgn sh hcase t ht01 m hm => ?_⟩
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.1], ht01.2⟩
  have hsh : 1 ≤ sh := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hsgn : |sgn| = 1 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hcoer := Atilde_coercive hcase ht (hc_le t ht) m
  have hdetA : (Atilde sgn sh t m).det ≠ 0 := Atilde_det_ne_zero hcase ht m
  let x0 : ℕ → Fin m → ℝ := fun v u => OMA.S_mo_209086.ell (u.val + v + 1)
  let e1 : ℕ → Fin m → ℝ := fun v u => sgn * OMA.S_mo_209086.ell (2 * m - 1 - u.val + v + sh)
  let y0 : ℕ → Fin m → ℝ := fun v w => ghatT t ((v + w.val + 1 : ℕ) : ℤ)
  let e2 : ℕ → Fin m → ℝ := fun v w => sgn * ghatT t ((2 * m - 1 + v - w.val + sh : ℕ) : ℤ)
  have hx_eq : ∀ v (u : Fin m), MthInf sgn sh ellZ (revFin m u).val (m + v) = x0 v u + e1 v u := fun v u => by
    simp only [MthInf, ellZ, revFin_val, x0, e1]
    have hu := u.isLt
    have h1 : (((m - 1 - u.val : ℕ) : ℤ) - ((m + v : ℕ) : ℤ)).natAbs = u.val + v + 1 := by omega
    have h2 : (((m - 1 - u.val : ℕ) : ℤ) + ((m + v : ℕ) : ℤ) + (sh : ℤ)).natAbs =
        2 * m - 1 - u.val + v + sh := by omega
    rw [h1, h2]
  have hy_eq : ∀ v (w : Fin m), MthInf sgn sh (ghatT t) (m + v) (revFin m w).val = y0 v w + e2 v w := fun v w => by
    simp only [MthInf, revFin_val, y0, e2]
    have hw := w.isLt
    have h1 : ((m + v : ℕ) : ℤ) - ((m - 1 - w.val : ℕ) : ℤ) = ((v + w.val + 1 : ℕ) : ℤ) := by omega
    have h2 : ((m + v : ℕ) : ℤ) + ((m - 1 - w.val : ℕ) : ℤ) + (sh : ℤ) =
        ((2 * m - 1 + v - w.val + sh : ℕ) : ℤ) := by omega
    rw [h1, h2]
  have hsum_M : ∀ k j : Fin m, Summable fun v : ℕ =>
      MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val := by
    intro k j
    refine Summable.of_norm_bounded (g := fun v : ℕ => (4 * M_ell * A_g) * (q ^ 2) ^ v)
      ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _) fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hk := k.isLt; have hj := j.isLt
    have h1 : |MthInf sgn sh ellZ k.val (m + v)| ≤ 2 * M_ell * q ^ v := by
      simp only [MthInf, ellZ]
      have ha : v ≤ ((k.val : ℤ) - ((m + v : ℕ) : ℤ)).natAbs := by omega
      have hb : v ≤ ((k.val : ℤ) + ((m + v : ℕ) : ℤ) + (sh : ℤ)).natAbs := by omega
      calc |OMA.S_mo_209086.ell ((k.val : ℤ) - ((m + v : ℕ) : ℤ)).natAbs +
            sgn * OMA.S_mo_209086.ell ((k.val : ℤ) + ((m + v : ℕ) : ℤ) + (sh : ℤ)).natAbs|
          ≤ |OMA.S_mo_209086.ell _| + |sgn| * |OMA.S_mo_209086.ell _| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M_ell * q ^ v + M_ell * q ^ v := by
            rw [hsgn, one_mul]; exact add_le_add
              ((hdecay_ell _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le ha) hM.le))
              ((hdecay_ell _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hb) hM.le))
        _ = 2 * M_ell * q ^ v := by ring
    have h2 : |MthInf sgn sh (ghatT t) (m + v) j.val| ≤ 2 * A_g * q ^ v := by
      simp only [MthInf]
      have ha : v ≤ (((m + v : ℕ) : ℤ) - (j.val : ℤ)).natAbs := by omega
      have hb : v ≤ (((m + v : ℕ) : ℤ) + (j.val : ℤ) + (sh : ℤ)).natAbs := by omega
      calc |ghatT t _ + sgn * ghatT t _|
          ≤ |ghatT t _| + |sgn| * |ghatT t _| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A_g * q ^ v + A_g * q ^ v := by
            rw [hsgn, one_mul]; exact add_le_add
              ((hdecay_g t ht _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le ha) hAg.le))
              ((hdecay_g t ht _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hb) hAg.le))
        _ = 2 * A_g * q ^ v := by ring
    calc |MthInf sgn sh ellZ k.val (m + v)| * |MthInf sgn sh (ghatT t) (m + v) j.val|
        ≤ (2 * M_ell * q ^ v) * (2 * A_g * q ^ v) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 4 * M_ell * A_g * (q ^ 2) ^ v := by rw [← pow_mul, mul_comm 2 v, pow_mul, sq]; ring
  let a : ℕ → ℝ := fun v =>
    ∑ w : Fin m, (y0 v w + e2 v w) * ((Atilde sgn sh t m)⁻¹ *ᵥ (fun u => x0 v u + e1 v u)) w
  let b : ℕ → ℝ := fun v =>
    ∑' u : ℕ, OMA.S_mo_209086.ell (u + v + 1) *
      ∑ p ∈ Finset.range (u + 1), bCoeff t (v + p + 1) * bCoeff (-t) (u - p)
  have ha_eq : ∀ v : ℕ,
      (∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val)) = a v := fun v => by
    dsimp only [a]
    rw [← Equiv.sum_comp (revFin m)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp (revFin m)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Atilde_inv_apply hcase ht m w u, hx_eq v u, hy_eq v w]; ring
  have hT2_eq : (∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) =
      ∑' v : ℕ, a v := by
    have h1 : ∀ j k : Fin m,
        (Mth sgn sh (ghatT t) m)⁻¹ j k *
          ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val =
        ∑' v : ℕ, (Mth sgn sh (ghatT t) m)⁻¹ j k *
          (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) := fun j k => by
      rw [← tsum_mul_left]
    simp_rw [h1]
    have h2 : ∀ j : Fin m,
        (∑ k : Fin m, ∑' v : ℕ, (Mth sgn sh (ghatT t) m)⁻¹ j k *
          (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val)) =
        ∑' v : ℕ, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
          (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) := fun j =>
      (Summable.tsum_finsetSum (fun k _ => (hsum_M k j).mul_left _)).symm
    simp_rw [h2]
    have h3 := (Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun j : Fin m => fun v : ℕ => ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val))
      (fun j _ => summable_sum fun k _ => (hsum_M k j).mul_left _)).symm
    exact h3.trans (tsum_congr ha_eq)
  -- L2 norms of `x0 v`, `y0 v`, `e1 v`, `e2 v`
  have hx0_l2 : ∀ v : ℕ, √(∑ u : Fin m, (x0 v u) ^ 2) ≤ (M_ell / √(1 - q ^ 2)) * q ^ v := fun v => by
    have hsq : ∑ u : Fin m, (x0 v u) ^ 2 ≤ (M_ell ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2 := by
      have h1 : ∑ u : Fin m, (x0 v u) ^ 2 ≤ ∑ u : Fin m, (M_ell ^ 2 * (q ^ v) ^ 2) * (q ^ 2) ^ u.val := by
        refine Finset.sum_le_sum fun u _ => ?_
        have h := hdecay_ell (u.val + v + 1)
        have hsq' : (x0 v u) ^ 2 ≤ (M_ell * q ^ (u.val + v + 1)) ^ 2 := by
          rw [← sq_abs (x0 v u)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        calc (x0 v u) ^ 2 ≤ (M_ell * q ^ (u.val + v + 1)) ^ 2 := hsq'
          _ = M_ell ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ u.val * q ^ 2 := by
              rw [mul_pow, pow_add, pow_add, pow_one, mul_pow, mul_pow,
                show (q ^ u.val) ^ 2 = (q ^ 2) ^ u.val by rw [← pow_mul, mul_comm u.val 2, pow_mul]]; ring
          _ ≤ M_ell ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ u.val * 1 := mul_le_mul_of_nonneg_left hq2.le (by positivity)
          _ = M_ell ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ u.val := mul_one _
      calc ∑ u : Fin m, (x0 v u) ^ 2
          ≤ M_ell ^ 2 * (q ^ v) ^ 2 * ∑ u ∈ Finset.range m, (q ^ 2) ^ u := by
            rw [Fin.sum_univ_eq_sum_range (fun u => (M_ell ^ 2 * (q ^ v) ^ 2) * (q ^ 2) ^ u),
              ← Finset.mul_sum] at h1; exact h1
        _ ≤ M_ell ^ 2 * (q ^ v) ^ 2 * (1 / (1 - q ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [one_div, ← tsum_geometric_of_lt_one (sq_nonneg q) hq2]
            exact (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _ (fun _ _ => by positivity)
        _ = (M_ell ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2 := by ring
    calc √(∑ u : Fin m, (x0 v u) ^ 2)
        ≤ √((M_ell ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (M_ell / √(1 - q ^ 2)) * q ^ v := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hM.le,
            Real.sqrt_sq (pow_nonneg hq0.le v)]
  have hy0_l2 : ∀ v : ℕ, √(∑ w : Fin m, (y0 v w) ^ 2) ≤ (A_g / √(1 - q ^ 2)) * q ^ v := fun v => by
    have hsq : ∑ w : Fin m, (y0 v w) ^ 2 ≤ (A_g ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2 := by
      have h1 : ∑ w : Fin m, (y0 v w) ^ 2 ≤ ∑ w : Fin m, (A_g ^ 2 * (q ^ v) ^ 2) * (q ^ 2) ^ w.val := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h := hdecay_g t ht ((v + w.val + 1 : ℕ) : ℤ)
        rw [Int.natAbs_natCast] at h
        have hsq' : (y0 v w) ^ 2 ≤ (A_g * q ^ (v + w.val + 1)) ^ 2 := by
          rw [← sq_abs (y0 v w)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        calc (y0 v w) ^ 2 ≤ (A_g * q ^ (v + w.val + 1)) ^ 2 := hsq'
          _ = A_g ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ w.val * q ^ 2 := by
              rw [mul_pow, pow_add, pow_add, pow_one, mul_pow, mul_pow,
                show (q ^ w.val) ^ 2 = (q ^ 2) ^ w.val by rw [← pow_mul, mul_comm w.val 2, pow_mul]]; ring
          _ ≤ A_g ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ w.val * 1 := mul_le_mul_of_nonneg_left hq2.le (by positivity)
          _ = A_g ^ 2 * (q ^ v) ^ 2 * (q ^ 2) ^ w.val := mul_one _
      calc ∑ w : Fin m, (y0 v w) ^ 2
          ≤ A_g ^ 2 * (q ^ v) ^ 2 * ∑ w ∈ Finset.range m, (q ^ 2) ^ w := by
            rw [Fin.sum_univ_eq_sum_range (fun w => (A_g ^ 2 * (q ^ v) ^ 2) * (q ^ 2) ^ w),
              ← Finset.mul_sum] at h1; exact h1
        _ ≤ A_g ^ 2 * (q ^ v) ^ 2 * (1 / (1 - q ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [one_div, ← tsum_geometric_of_lt_one (sq_nonneg q) hq2]
            exact (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _ (fun _ _ => by positivity)
        _ = (A_g ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2 := by ring
    calc √(∑ w : Fin m, (y0 v w) ^ 2)
        ≤ √((A_g ^ 2 / (1 - q ^ 2)) * (q ^ v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (A_g / √(1 - q ^ 2)) * q ^ v := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hAg.le,
            Real.sqrt_sq (pow_nonneg hq0.le v)]
  have he1_l2 : ∀ v : ℕ, √(∑ u : Fin m, (e1 v u) ^ 2) ≤ (m : ℝ) * M_ell * q ^ m * q ^ v := fun v => by
    have hsq : ∑ u : Fin m, (e1 v u) ^ 2 ≤ ((m : ℝ) * M_ell * q ^ m * q ^ v) ^ 2 := by
      have hterm : ∀ u : Fin m, (e1 v u) ^ 2 ≤ (M_ell * q ^ m * q ^ v) ^ 2 := fun u => by
        rw [← sq_abs (e1 v u)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp only [e1]; rw [abs_mul, hsgn, one_mul]
        have hu := u.isLt
        have hexp : m + v ≤ 2 * m - 1 - u.val + v + sh := by omega
        exact (hdecay_ell _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) hM.le).trans_eq
          (by rw [pow_add]; ring))
      calc ∑ u : Fin m, (e1 v u) ^ 2
          ≤ ∑ _u : Fin m, (M_ell * q ^ m * q ^ v) ^ 2 := Finset.sum_le_sum fun u _ => hterm u
        _ = (m : ℝ) * (M_ell * q ^ m * q ^ v) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * (M_ell * q ^ m * q ^ v) ^ 2 := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            exact mul_le_mul_of_nonneg_right (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2) (sq_nonneg _)
        _ = ((m : ℝ) * M_ell * q ^ m * q ^ v) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have he2_l2 : ∀ v : ℕ, √(∑ w : Fin m, (e2 v w) ^ 2) ≤ (m : ℝ) * A_g * q ^ m * q ^ v := fun v => by
    have hsq : ∑ w : Fin m, (e2 v w) ^ 2 ≤ ((m : ℝ) * A_g * q ^ m * q ^ v) ^ 2 := by
      have hterm : ∀ w : Fin m, (e2 v w) ^ 2 ≤ (A_g * q ^ m * q ^ v) ^ 2 := fun w => by
        rw [← sq_abs (e2 v w)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp only [e2]; rw [abs_mul, hsgn, one_mul]
        have h := hdecay_g t ht ((2 * m - 1 + v - w.val + sh : ℕ) : ℤ)
        rw [Int.natAbs_natCast] at h
        have hw := w.isLt
        have hexp : m + v ≤ 2 * m - 1 + v - w.val + sh := by omega
        exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) hAg.le).trans_eq
          (by rw [pow_add]; ring))
      calc ∑ w : Fin m, (e2 v w) ^ 2
          ≤ ∑ _w : Fin m, (A_g * q ^ m * q ^ v) ^ 2 := Finset.sum_le_sum fun w _ => hterm w
        _ = (m : ℝ) * (A_g * q ^ m * q ^ v) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * (A_g * q ^ m * q ^ v) ^ 2 := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            exact mul_le_mul_of_nonneg_right (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2) (sq_nonneg _)
        _ = ((m : ℝ) * A_g * q ^ m * q ^ v) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  let Lc := Lmat (bCoeff (-t)) m
  let Uc := Umat (bCoeff (-t)) m
  let Delta := Atilde sgn sh t m - Umat (bCoeff t) m * Lmat (bCoeff t) m
  have hres_eq : (Atilde sgn sh t m)⁻¹ - Lc * Uc = -((Atilde sgn sh t m)⁻¹ * Delta * (Lc * Uc)) := by
    dsimp only [Delta, Lc, Uc]
    rw [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA), Matrix.one_mul,
      Matrix.mul_assoc (Atilde sgn sh t m)⁻¹ (Umat (bCoeff t) m * Lmat (bCoeff t) m),
      Umat_Lmat_mul_inv t m, Matrix.mul_one, neg_sub]
  -- Per-`v` error bound combining `P1, P2, P3` with `LcUc_vs_triple_bound`
  have hdiff_v : ∀ v : ℕ, |a v - b v| ≤ (C2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m)) * (q ^ 2) ^ v := fun v => by
    let A := Atilde sgn sh t m
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith
    have hm2_le : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + 1 := by linarith
    have hqm_le1 : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
    let P1 : ℝ := ∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ e1 v) w
    let P2a : ℝ := ∑ w : Fin m, e2 v w * (A⁻¹ *ᵥ x0 v) w
    let P2b : ℝ := ∑ w : Fin m, e2 v w * (A⁻¹ *ᵥ e1 v) w
    let P3 : ℝ := (∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ x0 v) w) - (∑ w : Fin m, y0 v w * ((Lc * Uc) *ᵥ x0 v) w)
    let P45 : ℝ := (∑ w : Fin m, y0 v w * ((Lc * Uc) *ᵥ x0 v) w) - b v
    have hdecomp : a v - b v = P1 + (P2a + P2b) + P3 + P45 := by
      have ha_exp : a v = (∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ x0 v) w) + P1 + P2a + P2b := by
        dsimp only [a, P1, P2a, P2b]
        have hlin : ∀ w : Fin m, (A⁻¹ *ᵥ (fun u => x0 v u + e1 v u)) w =
            (A⁻¹ *ᵥ x0 v) w + (A⁻¹ *ᵥ e1 v) w := fun w => by
          simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        calc ∑ w : Fin m, (y0 v w + e2 v w) * (A⁻¹ *ᵥ (fun u => x0 v u + e1 v u)) w
            = ∑ w : Fin m, ((y0 v w * (A⁻¹ *ᵥ x0 v) w + y0 v w * (A⁻¹ *ᵥ e1 v) w) +
                (e2 v w * (A⁻¹ *ᵥ x0 v) w + e2 v w * (A⁻¹ *ᵥ e1 v) w)) := by
              refine Finset.sum_congr rfl fun w _ => by rw [hlin w]; ring
          _ = (∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ x0 v) w) + (∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ e1 v) w) +
                (∑ w : Fin m, e2 v w * (A⁻¹ *ᵥ x0 v) w) + (∑ w : Fin m, e2 v w * (A⁻¹ *ᵥ e1 v) w) := by
              simp only [Finset.sum_add_distrib]; ring
      rw [ha_exp]; dsimp only [P3, P45]; ring
    have hP1 : |P1| ≤ K_e1 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
      have h1 := (inv_bilin_bound_of_coercive hc_pos hdetA hcoer (y0 v) (e1 v)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hy0_l2 v) (by positivity)) (he1_l2 v)
          (Real.sqrt_nonneg _) (by positivity))
      calc |P1| ≤ (K_e1 * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * (m : ℝ) := by
            refine h1.trans_eq ?_
            dsimp only [K_e1]; rw [← pow_mul, mul_comm 2 v, pow_mul, sq]; field_simp [h1mq2.ne']
        _ ≤ (K_e1 * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * ((m : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = K_e1 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by ring
    have hP2 : |P2a + P2b| ≤ K_e2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
      have h2a := (inv_bilin_bound_of_coercive hc_pos hdetA hcoer (e2 v) (x0 v)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (he2_l2 v) (by positivity)) (hx0_l2 v)
          (Real.sqrt_nonneg _) (by positivity))
      have h2b := (inv_bilin_bound_of_coercive hc_pos hdetA hcoer (e2 v) (e1 v)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (he2_l2 v) (by positivity)) (he1_l2 v)
          (Real.sqrt_nonneg _) (by positivity))
      have h2a' : |P2a| ≤ (1 / c_min) * A_g * (M_ell / √(1 - q ^ 2)) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
        calc |P2a| ≤ ((1 / c_min) * A_g * (M_ell / √(1 - q ^ 2)) * q ^ m * (q ^ 2) ^ v) * (m : ℝ) := by
              refine h2a.trans_eq ?_; rw [← pow_mul, mul_comm 2 v, pow_mul, sq]; ring
          _ ≤ ((1 / c_min) * A_g * (M_ell / √(1 - q ^ 2)) * q ^ m * (q ^ 2) ^ v) * ((m : ℝ) ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left hm_le (by positivity)
          _ = (1 / c_min) * A_g * (M_ell / √(1 - q ^ 2)) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by ring
      have h2b' : |P2b| ≤ (1 / c_min) * A_g * M_ell * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
        calc |P2b| ≤ ((1 / c_min) * A_g * M_ell * q ^ m * (q ^ 2) ^ v) * ((m : ℝ) ^ 2 * q ^ m) := by
              refine h2b.trans_eq ?_; rw [← pow_mul, mul_comm 2 v, pow_mul, sq]; ring
          _ ≤ ((1 / c_min) * A_g * M_ell * q ^ m * (q ^ 2) ^ v) * (((m : ℝ) ^ 2 + 1) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hm2_le hqm_le1 (pow_nonneg hq0.le m) (by positivity)) (by positivity)
          _ = (1 / c_min) * A_g * M_ell * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by ring
      calc |P2a + P2b| ≤ |P2a| + |P2b| := abs_add_le _ _
        _ ≤ (1 / c_min) * A_g * (M_ell / √(1 - q ^ 2)) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v +
            (1 / c_min) * A_g * M_ell * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := add_le_add h2a' h2b'
        _ = K_e2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
            dsimp only [K_e2]; field_simp [h1mq2.ne']
    have hP3 : |P3| ≤ K_res * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
      have hP3_eq : P3 = -(∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0 v)))) w) := by
        dsimp only [P3, A]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ((Atilde sgn sh t m)⁻¹ *ᵥ x0 v) w - ((Lc * Uc) *ᵥ x0 v) w =
            -(((Atilde sgn sh t m)⁻¹ *ᵥ (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0 v)))) w) := by
          have h2 : (((Atilde sgn sh t m)⁻¹ - Lc * Uc) *ᵥ x0 v) w =
              ((Atilde sgn sh t m)⁻¹ *ᵥ x0 v) w - ((Lc * Uc) *ᵥ x0 v) w := by
            simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
          have h3 : ((-( (Atilde sgn sh t m)⁻¹ * Delta * (Lc * Uc))) *ᵥ x0 v) w =
              -(((Atilde sgn sh t m)⁻¹ * Delta * (Lc * Uc)) *ᵥ x0 v) w := by
            simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
          rw [← h2, hres_eq, h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
        rw [← mul_sub, h1, mul_neg]
      rw [hP3_eq, abs_neg]
      have hDelta := Delta_Lc_Uc_l2_bound hq0 hq1 hM hAb hAg hdecay_ell hdecay_b hdecay_g hcase ht01 hm v
      have h3 := (inv_bilin_bound_of_coercive hc_pos hdetA hcoer (y0 v) (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0 v)))).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hy0_l2 v) (by positivity)) hDelta
          (Real.sqrt_nonneg _) (by positivity))
      calc |∑ w : Fin m, y0 v w * (A⁻¹ *ᵥ (Delta *ᵥ (Lc *ᵥ (Uc *ᵥ x0 v)))) w|
          ≤ (K_res * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * (m : ℝ) ^ 2 := by
            refine h3.trans_eq ?_
            dsimp only [K_res, C_Delta]; rw [← pow_mul, mul_comm 2 v, pow_mul, sq]; field_simp [h1mq2.ne']
        _ ≤ (K_res * (1 - q ^ 2) * q ^ m * (q ^ 2) ^ v) * ((m : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hm2_le (by positivity)
        _ = K_res * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by ring
    have hP45 : |P45| ≤ (K_w + K_u) * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v :=
      LcUc_vs_triple_bound hq0 hq1 hM hAb hAg hdecay_ell hdecay_b hdecay_g ht01 m v
    have hsum_K : K_e1 + K_e2 + K_res + K_w + K_u ≤ C2 := le_max_right _ _
    have htri : |a v - b v| ≤ |P1| + |P2a + P2b| + |P3| + |P45| := by
      rw [hdecomp]
      calc |P1 + (P2a + P2b) + P3 + P45|
          ≤ |P1 + (P2a + P2b) + P3| + |P45| := abs_add_le _ _
        _ ≤ |P1 + (P2a + P2b)| + |P3| + |P45| := by linarith [abs_add_le (P1 + (P2a + P2b)) P3]
        _ ≤ |P1| + |P2a + P2b| + |P3| + |P45| := by linarith [abs_add_le P1 (P2a + P2b)]
    calc |a v - b v|
        ≤ |P1| + |P2a + P2b| + |P3| + |P45| := htri
      _ ≤ (K_e1 + K_e2 + K_res + K_w + K_u) * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by
          linarith [hP1, hP2, hP3, hP45]
      _ ≤ (C2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m)) * (q ^ 2) ^ v := by
          have hnn : 0 ≤ (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m) * (q ^ 2) ^ v := by positivity
          nlinarith
  have hsum_a : Summable a := by
    have h1 : a = fun v => ∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        (MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) :=
      funext fun v => (ha_eq v).symm
    rw [h1]
    exact summable_sum fun j _ => summable_sum fun k _ => (hsum_M k j).mul_left _
  have hsum_diff : Summable fun v : ℕ => a v - b v :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (C2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m)))
      fun v => by rw [Real.norm_eq_abs]; exact hdiff_v v
  have hsum_b : Summable b := by
    have h : b = fun v => a v - (a v - b v) := by ext v; ring
    rw [h]; exact hsum_a.sub hsum_diff
  rw [hT2_eq, ← triple_sum_eq_beta ht]
  change |∑' v : ℕ, a v - ∑' v : ℕ, b v| ≤ _
  rw [← hsum_a.tsum_sub hsum_b]
  have hdom : Summable fun v : ℕ => (C2 * (1 - q ^ 2) * (((m : ℝ) ^ 2 + 1) * q ^ m)) * (q ^ 2) ^ v :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
  have hnorm := (norm_tsum_le_tsum_norm hsum_diff.norm).trans
    (Summable.tsum_le_tsum (fun v => by rw [Real.norm_eq_abs]; exact hdiff_v v) hsum_diff.norm hdom)
  rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2] at hnorm
  exact hnorm.trans_eq (by field_simp [h1mq2.ne'])

/-! ### Derivative of `log det Mth(ghatInt t, m)` and Mean Value Theorem asymptotics -/

lemma hasDerivAt_Mth_log_det {sgn : ℝ} {sh : ℕ} (hcase : isCase sgn sh)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    HasDerivAt (fun s => Real.log (Mth sgn sh (ghatInt s) m).det - (m : ℝ) * s * OMA.S_mo_209086.ell 0)
      ((∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh)) +
        ∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
          ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) t := by
  have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨q, M_ell, _, A_g, hq0, hq1, hM, _, hAg, hdecay_ell, _, hdecay_g⟩ := exists_ghatT_decay
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => Mth sgn sh (ghatInt s) m
  let A' : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun k j => MthInf sgn sh (fun d => ∑' r : ℤ, ellZ r * ghatT t (d - r)) k.val j.val
  have hAt : A t = Mth sgn sh (ghatT t) m := by
    ext i j; simp only [A, Mth, MthInf, Matrix.of_apply, ghatInt_eq_ghatT ht1]
  have hdiff : ∀ k j : Fin m, HasDerivAt (fun s => A s k j) (A' k j) t := fun k j => by
    simp only [A, A', Mth, MthInf, Matrix.of_apply]
    exact (hasDerivAt_ghatInt ht1 _).add ((hasDerivAt_ghatInt ht1 _).const_mul sgn)
  have hdet_pos : 0 < (A t).det := by rw [hAt]; exact Mth_det_pos hcase ht1 m
  have hd_log := hasDerivAt_log_det A A' t hdiff hdet_pos
  have hd_lin : HasDerivAt (fun s : ℝ => (m : ℝ) * s * OMA.S_mo_209086.ell 0) ((m : ℝ) * OMA.S_mo_209086.ell 0) t := by
    simpa [mul_comm, mul_assoc] using (hasDerivAt_id t).const_mul ((m : ℝ) * OMA.S_mo_209086.ell 0)
  refine (hd_log.sub hd_lin).congr_deriv ?_
  rw [hAt]
  have hA'_split : ∀ k j : Fin m, A' k j =
      (∑ r : Fin m, MthInf sgn sh ellZ k.val r.val * Mth sgn sh (ghatT t) m r j) +
      ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val := fun k j => by
    have hmul := MthInf_mul hcase hq0 hq1 hM.le hAg.le ellZ_neg (ghatT_neg t)
      (fun d => hdecay_ell d.natAbs) (fun d => hdecay_g t ht1 d) k.val j.val
    have hsum_r : Summable fun r : ℕ => MthInf sgn sh ellZ k.val r * MthInf sgn sh (ghatT t) r j.val := by
      have hsgn : |sgn| = 1 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hq2 : q ^ 2 < 1 := by nlinarith
      refine Summable.of_norm_bounded (g := fun r : ℕ => (4 * M_ell * A_g * q ^ (0 : ℕ)) * (q ^ 2) ^ r / q ^ (k.val + j.val))
        (((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _).div_const _) fun r => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |MthInf sgn sh ellZ k.val r| ≤ 2 * M_ell * q ^ r / q ^ k.val := by
        simp only [MthInf, ellZ]
        have ha : r ≤ ((k.val : ℤ) - (r : ℤ)).natAbs + k.val := by omega
        have hb : r ≤ ((k.val : ℤ) + (r : ℤ) + (sh : ℤ)).natAbs + k.val := by omega
        have hpa : q ^ ((k.val : ℤ) - (r : ℤ)).natAbs ≤ q ^ r / q ^ k.val := by
          rw [le_div_iff₀ (pow_pos hq0 k.val), ← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le ha
        have hpb : q ^ ((k.val : ℤ) + (r : ℤ) + (sh : ℤ)).natAbs ≤ q ^ r / q ^ k.val := by
          rw [le_div_iff₀ (pow_pos hq0 k.val), ← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le hb
        calc |OMA.S_mo_209086.ell ((k.val : ℤ) - (r : ℤ)).natAbs +
              sgn * OMA.S_mo_209086.ell ((k.val : ℤ) + (r : ℤ) + (sh : ℤ)).natAbs|
            ≤ |OMA.S_mo_209086.ell _| + |sgn| * |OMA.S_mo_209086.ell _| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ M_ell * (q ^ r / q ^ k.val) + M_ell * (q ^ r / q ^ k.val) := by
              rw [hsgn, one_mul]; exact add_le_add
                ((hdecay_ell _).trans (mul_le_mul_of_nonneg_left hpa hM.le))
                ((hdecay_ell _).trans (mul_le_mul_of_nonneg_left hpb hM.le))
          _ = 2 * M_ell * q ^ r / q ^ k.val := by ring
      have h2 : |MthInf sgn sh (ghatT t) r j.val| ≤ 2 * A_g * q ^ r / q ^ j.val := by
        simp only [MthInf]
        have ha : r ≤ ((r : ℤ) - (j.val : ℤ)).natAbs + j.val := by omega
        have hb : r ≤ ((r : ℤ) + (j.val : ℤ) + (sh : ℤ)).natAbs + j.val := by omega
        have hpa : q ^ ((r : ℤ) - (j.val : ℤ)).natAbs ≤ q ^ r / q ^ j.val := by
          rw [le_div_iff₀ (pow_pos hq0 j.val), ← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le ha
        have hpb : q ^ ((r : ℤ) + (j.val : ℤ) + (sh : ℤ)).natAbs ≤ q ^ r / q ^ j.val := by
          rw [le_div_iff₀ (pow_pos hq0 j.val), ← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le hb
        calc |ghatT t _ + sgn * ghatT t _|
            ≤ |ghatT t _| + |sgn| * |ghatT t _| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ A_g * (q ^ r / q ^ j.val) + A_g * (q ^ r / q ^ j.val) := by
              rw [hsgn, one_mul]; exact add_le_add
                ((hdecay_g t ht1 _).trans (mul_le_mul_of_nonneg_left hpa hAg.le))
                ((hdecay_g t ht1 _).trans (mul_le_mul_of_nonneg_left hpb hAg.le))
          _ = 2 * A_g * q ^ r / q ^ j.val := by ring
      calc |MthInf sgn sh ellZ k.val r| * |MthInf sgn sh (ghatT t) r j.val|
          ≤ (2 * M_ell * q ^ r / q ^ k.val) * (2 * A_g * q ^ r / q ^ j.val) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (4 * M_ell * A_g * q ^ (0 : ℕ)) * (q ^ 2) ^ r / q ^ (k.val + j.val) := by
            rw [pow_zero, pow_add, ← pow_mul, mul_comm 2 r, pow_mul, sq]
            field_simp [(pow_pos hq0 k.val).ne', (pow_pos hq0 j.val).ne']; ring
    have hsplit := hsum_r.sum_add_tsum_nat_add m
    simp only [A', Matrix.of_apply, ← hmul, ← hsplit]
    congr 1
    · simp only [Mth, Matrix.of_apply]
      exact (Fin.sum_univ_eq_sum_range (fun r => MthInf sgn sh ellZ k.val r * MthInf sgn sh (ghatT t) r j.val) m).symm
    · exact tsum_congr fun v => by rw [add_comm v m]
  simp_rw [hA'_split, mul_add, Finset.sum_add_distrib]
  have htrace : (∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        ∑ r : Fin m, MthInf sgn sh ellZ k.val r.val * Mth sgn sh (ghatT t) m r j) =
      (m : ℝ) * OMA.S_mo_209086.ell 0 + ∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh) := by
    let B := Mth sgn sh (ghatT t) m
    have hB_inv : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (Mth_det_pos hcase ht1 m).ne')
    calc ∑ j : Fin m, ∑ k : Fin m, B⁻¹ j k * ∑ r : Fin m, MthInf sgn sh ellZ k.val r.val * B r j
        = ∑ j : Fin m, ∑ k : Fin m, ∑ r : Fin m, MthInf sgn sh ellZ k.val r.val * (B r j * B⁻¹ j k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ j : Fin m, ∑ r : Fin m, ∑ k : Fin m, MthInf sgn sh ellZ k.val r.val * (B r j * B⁻¹ j k) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ j : Fin m, ∑ k : Fin m, MthInf sgn sh ellZ k.val r.val * (B r j * B⁻¹ j k) :=
          Finset.sum_comm
      _ = ∑ r : Fin m, ∑ k : Fin m, MthInf sgn sh ellZ k.val r.val * ∑ j : Fin m, B r j * B⁻¹ j k := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = ∑ r : Fin m, ∑ k : Fin m, MthInf sgn sh ellZ k.val r.val * (if r = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          have h1 := congrFun (congrFun hB_inv r) k
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
      _ = ∑ r : Fin m, MthInf sgn sh ellZ r.val r.val := by
          refine Finset.sum_congr rfl fun r _ => by simp
      _ = ∑ r : Fin m, (OMA.S_mo_209086.ell 0 + sgn * OMA.S_mo_209086.ell (2 * r.val + sh)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [MthInf, ellZ, sub_self, Int.natAbs_zero]
          have h2r : ((r.val : ℤ) + (r.val : ℤ) + (sh : ℤ)).natAbs = 2 * r.val + sh := by omega
          rw [h2r]
      _ = (m : ℝ) * OMA.S_mo_209086.ell 0 + ∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htrace]; ring

/-- Exponential-rate strong asymptotics for `log det Mth(ghatZ, m)` (both Case I and Case III). -/
theorem Mth_log_det_asymptotic :
    ∃ (q C_err : ℝ), 0 < q ∧ q < 1 ∧ 0 < C_err ∧
      ∀ (sgn : ℝ) (sh : ℕ), isCase sgn sh → ∀ m : ℕ, 1 ≤ m →
        |Real.log (Mth sgn sh ghatZ m).det -
          ((m : ℝ) * OMA.S_mo_209086.ell 0 +
            (∑' j : ℕ, sgn * OMA.S_mo_209086.ell (2 * j + sh)) +
            (∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2) / 2)| ≤
        C_err * (((m : ℝ) ^ 2 + 1) * q ^ m) := by
  obtain ⟨q2, C2, hq20, hq21, hC2, hT2⟩ := term2_uniform_bound
  obtain ⟨M_ell, hM, q_ell, hq_ell0, hq_ell1, hdecay_ell⟩ := ell_exponential_decay
  let q : ℝ := max q2 q_ell
  have hq0 : 0 < q := lt_of_lt_of_le hq20 (le_max_left _ _)
  have hq1 : q < 1 := max_lt hq21 hq_ell1
  have hq2_le : q2 ≤ q := le_max_left _ _
  have hqell_le : q_ell ≤ q := le_max_right _ _
  have hq_sq : q ^ 2 < 1 := by nlinarith
  let C1 : ℝ := M_ell / (1 - q ^ 2)
  let C_err : ℝ := C1 + C2
  refine ⟨q, C_err, hq0, hq1, by positivity, fun sgn sh hcase m hm => ?_⟩
  have hsgn : |sgn| = 1 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  let α : ℝ := ∑' j : ℕ, sgn * OMA.S_mo_209086.ell (2 * j + sh)
  let β : ℝ := ∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2
  let F : ℝ → ℝ := fun s =>
    Real.log (Mth sgn sh (ghatInt s) m).det - (m : ℝ) * s * OMA.S_mo_209086.ell 0 - s * α - (s ^ 2 / 2) * β
  have hF0 : F 0 = 0 := by
    simp only [F, Mth_ghatInt_zero hcase m, Matrix.det_one, Real.log_one, mul_zero, zero_mul,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]
  have hF1 : F 1 = Real.log (Mth sgn sh ghatZ m).det -
      ((m : ℝ) * OMA.S_mo_209086.ell 0 + α + β / 2) := by
    simp only [F, Mth_ghatInt_one, mul_one, one_mul, one_pow]; ring
  let F' : ℝ → ℝ := fun t =>
    ((∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh)) - α) +
    ((∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT t) m)⁻¹ j k *
        ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT t) (m + v) j.val) - t * β)
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht => by
    have hd1 := hasDerivAt_Mth_log_det hcase ht m
    have hd2 : HasDerivAt (fun s : ℝ => s * α) α t := by simpa using (hasDerivAt_id t).mul_const α
    have hd3 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * β) (t * β) t := by
      have h := (((hasDerivAt_pow 2 t).div_const 2).mul_const β)
      refine h.congr_deriv ?_; ring
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    dsimp only [F']; ring
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hF_cont
    (fun t ht => hF_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hF1_eq : F 1 = F' ξ := by rw [hF0, sub_zero, sub_zero, div_one] at hξ_eq; exact hξ_eq.symm
  -- Bound Term 1 error: `|(∑ j < m, sgn * ell (2*j + sh)) - α| ≤ C1 * q ^ m`
  have hT1_err : |(∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh)) - α| ≤ C1 * q ^ m := by
    have hsum_α : Summable fun j : ℕ => sgn * OMA.S_mo_209086.ell (2 * j + sh) := by
      refine Summable.of_norm_bounded (g := fun j : ℕ => M_ell * (q ^ 2) ^ j)
        ((summable_geometric_of_lt_one (sq_nonneg q) hq_sq).mul_left M_ell) fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, hsgn, one_mul]
      have h1 := (hdecay_ell (2 * j + sh)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_ell0.le hqell_le _) hM.le)
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hq0.le hq1.le (by omega : 2 * j ≤ 2 * j + sh)).trans_eq (pow_mul q 2 j)) hM.le)
    have hsplit := hsum_α.sum_add_tsum_nat_add m
    have hfin : ∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh) =
        ∑ j ∈ Finset.range m, sgn * OMA.S_mo_209086.ell (2 * j + sh) :=
      Fin.sum_univ_eq_sum_range (fun j => sgn * OMA.S_mo_209086.ell (2 * j + sh)) m
    have hdiff : (∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh)) - α =
        -(∑' k : ℕ, sgn * OMA.S_mo_209086.ell (2 * (k + m) + sh)) := by
      dsimp only [α]; rw [hfin]; linarith
    rw [hdiff, abs_neg]
    have hdom : Summable fun k : ℕ => (M_ell * q ^ m) * (q ^ 2) ^ k :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq_sq).mul_left _
    have hle : ∀ k : ℕ, ‖sgn * OMA.S_mo_209086.ell (2 * (k + m) + sh)‖ ≤ (M_ell * q ^ m) * (q ^ 2) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul, hsgn, one_mul]
      have h1 := (hdecay_ell (2 * (k + m) + sh)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_ell0.le hqell_le _) hM.le)
      have hexp : m + 2 * k ≤ 2 * (k + m) + sh := by omega
      exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hexp) hM.le).trans_eq
        (by rw [pow_add, pow_mul]; ring))
    have hnorm := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hle).norm).trans
      (Summable.tsum_le_tsum hle (Summable.of_norm_bounded hdom hle).norm hdom)
    rw [Real.norm_eq_abs, tsum_mul_left (a := M_ell * q ^ m), tsum_geometric_of_lt_one (sq_nonneg q) hq_sq] at hnorm
    exact hnorm.trans_eq (by dsimp only [C1]; ring)
  -- Bound Term 2 error at `ξ ∈ [0, 1]`
  have hT2_err := (hT2 sgn sh hcase ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩ m hm).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq20.le hq2_le m) (by positivity)) hC2.le)
  have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith
  rw [← hF1, hF1_eq]
  calc |F' ξ|
      ≤ |(∑ j : Fin m, sgn * OMA.S_mo_209086.ell (2 * j.val + sh)) - α| +
        |(∑ j : Fin m, ∑ k : Fin m, (Mth sgn sh (ghatT ξ) m)⁻¹ j k *
          ∑' v : ℕ, MthInf sgn sh ellZ k.val (m + v) * MthInf sgn sh (ghatT ξ) (m + v) j.val) - ξ * β| :=
        abs_add_le _ _
    _ ≤ C1 * q ^ m + C2 * (((m : ℝ) ^ 2 + 1) * q ^ m) := add_le_add hT1_err hT2_err
    _ ≤ C1 * (((m : ℝ) ^ 2 + 1) * q ^ m) + C2 * (((m : ℝ) ^ 2 + 1) * q ^ m) := by
        refine add_le_add ?_ le_rfl
        have : C1 * q ^ m = C1 * (1 * q ^ m) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le (pow_nonneg hq0.le m)) (by positivity)
    _ = C_err * (((m : ℝ) ^ 2 + 1) * q ^ m) := by dsimp only [C_err]; ring

/-! ### Final assembly of `OMA.S_mo_209086.main` -/

lemma ell_even_odd_identity :
    OMA.S_mo_209086.ell 0 / 2 + ∑' j : ℕ, OMA.S_mo_209086.ell (2 * j + 1) =
      ∑' j : ℕ, (-1 : ℝ) * OMA.S_mo_209086.ell (2 * j + 2) := by
  obtain ⟨M_ell, hM, q_ell, hq0, hq1, hdecay⟩ := ell_exponential_decay
  have hsum : Summable fun k : ℕ => OMA.S_mo_209086.ell (k + 1) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left M_ell) fun k => ?_
    rw [Real.norm_eq_abs]
    exact (hdecay (k + 1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hM.le)
  have hsplit := tsum_nat_even_add_odd hsum
  have heq : (∑' j : ℕ, OMA.S_mo_209086.ell (2 * j + 1 + 1)) = ∑' j : ℕ, OMA.S_mo_209086.ell (2 * j + 2) := rfl
  rw [heq] at hsplit
  rw [tsum_mul_left]
  linarith [ell_sum_zero, hsplit]

lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · push Not at hx
    rw [abs_of_neg hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx.le))]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

lemma poly_mul_geom_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((n : ℝ) ^ 2 + 1) * ρ ^ n ≤ K := by
  let a : ℝ := -Real.log ρ
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  let K : ℝ := max 1 (4 / a ^ 2)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
  have han : 0 ≤ a * (n : ℝ) := by positivity
  have h1 : 1 + (a * (n : ℝ)) / 2 ≤ Real.exp ((a * (n : ℝ)) / 2) := by
    linarith [Real.add_one_le_exp ((a * (n : ℝ)) / 2)]
  have h2 : (1 + (a * (n : ℝ)) / 2) ^ 2 ≤ Real.exp (a * (n : ℝ)) := by
    calc (1 + (a * (n : ℝ)) / 2) ^ 2
        ≤ (Real.exp ((a * (n : ℝ)) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (a * (n : ℝ)) := by rw [sq, ← Real.exp_add, add_halves]
  have h3 : 1 + (a ^ 2 / 4) * (n : ℝ) ^ 2 ≤ Real.exp (a * (n : ℝ)) := by nlinarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 4 / a ^ 2 ≤ K := le_max_right _ _
  have hKa : 1 ≤ K * (a ^ 2 / 4) := by
    have h := mul_le_mul_of_nonneg_right hK2 (by positivity : 0 ≤ a ^ 2 / 4)
    have hsimp : (4 / a ^ 2) * (a ^ 2 / 4) = 1 := by field_simp [ha.ne']
    linarith
  have hnum : (n : ℝ) ^ 2 + 1 ≤ K * Real.exp (a * (n : ℝ)) := by nlinarith [sq_nonneg (n : ℝ)]
  have hρn : ρ ^ n = (Real.exp (a * (n : ℝ)))⁻¹ := by
    have hρ_eq : ρ = (Real.exp a)⁻¹ := by
      dsimp only [a]; rw [Real.exp_neg, inv_inv, Real.exp_log hρ0]
    rw [hρ_eq, inv_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) a]
  rw [hρn, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hnum

/-- Complete proof of `OMA.S_mo_209086.main`. -/
theorem main_proof : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
    ∀ n : ℕ, 1 ≤ n → |OMA.S_mo_209086.integralValue n / OMA.S_mo_209086.prediction n - 1| ≤ C * r ^ n := by
  obtain ⟨q, C_err, hq0, hq1, hCerr, hasymp⟩ := Mth_log_det_asymptotic
  let sqq : ℝ := √q
  have hsqq0 : 0 < sqq := Real.sqrt_pos.mpr hq0
  have hsqq1 : sqq < 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hq0.le hq1
  let r : ℝ := (sqq + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hsqq_lt_r : sqq < r := by dsimp only [r]; linarith
  obtain ⟨K, hK0, hK⟩ := poly_mul_geom_le (div_pos hsqq0 hr0) ((div_lt_one hr0).mpr hsqq_lt_r)
  let B : ℝ := (C_err / sqq) * K
  have hB0 : 0 < B := by positivity
  let C_asymp : ℝ := B * Real.exp B
  have hCasymp : 0 < C_asymp := by positivity
  let C : ℝ := max (|OMA.S_mo_209086.integralValue 1 / OMA.S_mo_209086.prediction 1 - 1| / r) C_asymp
  refine ⟨C, r, lt_of_lt_of_le hCasymp (le_max_right _ _), hr0, hr1, fun n hn => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [pow_one]
    have hle : |OMA.S_mo_209086.integralValue 1 / OMA.S_mo_209086.prediction 1 - 1| / r ≤ C := le_max_left _ _
    exact (div_le_iff₀ hr0).mp hle
  · have hn2 : 2 ≤ n := by omega
    -- Show `∃ err, integralValue n / prediction n = exp err ∧ |err| ≤ B * r ^ n`
    have herr_ex : ∃ err : ℝ, OMA.S_mo_209086.integralValue n / OMA.S_mo_209086.prediction n = Real.exp err ∧
        |err| ≤ B * r ^ n := by
      have hpre_pos : ∀ k : ℕ, 0 < ((k.factorial : ℝ) / (2 : ℝ) ^ (k.choose 2) * (√π) ^ k *
          Real.exp ((((k : ℕ) : ℝ) ^ 3 - ((k : ℕ) : ℝ)) / 12)) := fun k => by positivity
      have hqm_bound : ∀ m : ℕ, 2 * m ≤ n → n ≤ 2 * m + 1 →
          C_err * (((m : ℝ) ^ 2 + 1) * q ^ m) ≤ B * r ^ n := fun m hlo hhi => by
        have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
        have hqm_le : q ^ m ≤ (1 / sqq) * sqq ^ n := by
          have h1 : q ^ m = sqq ^ (2 * m) := by
            rw [pow_mul, Real.sq_sqrt hq0.le]
          rw [h1]
          rcases (show n = 2 * m ∨ n = 2 * m + 1 by omega) with rfl | rfl
          · have h1le : 1 ≤ 1 / sqq := (one_le_div hsqq0).mpr hsqq1.le
            simpa using mul_le_mul_of_nonneg_right h1le (pow_nonneg hsqq0.le (2 * m))
          · exact le_of_eq (by rw [pow_succ]; field_simp [hsqq0.ne'])
        have hpoly : ((n : ℝ) ^ 2 + 1) * sqq ^ n ≤ K * r ^ n := by
          have h := hK n
          rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hr0 n)] at h
          exact h
        calc C_err * (((m : ℝ) ^ 2 + 1) * q ^ m)
            ≤ C_err * (((n : ℝ) ^ 2 + 1) * ((1 / sqq) * sqq ^ n)) := by
              refine mul_le_mul_of_nonneg_left ?_ hCerr.le
              exact mul_le_mul (by nlinarith) hqm_le (pow_nonneg hq0.le m) (by positivity)
          _ = (C_err / sqq) * (((n : ℝ) ^ 2 + 1) * sqq ^ n) := by ring
          _ ≤ (C_err / sqq) * (K * r ^ n) := mul_le_mul_of_nonneg_left hpoly (by positivity)
          _ = B * r ^ n := by dsimp only [B]; ring
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 1 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        have hqm := hqm_bound m (by omega) (by omega)
        rw [h2m] at hqm ⊢
        let target : ℝ := (m : ℝ) * OMA.S_mo_209086.ell 0 +
          (∑' j : ℕ, (1 : ℝ) * OMA.S_mo_209086.ell (2 * j + 1)) +
          (∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2) / 2
        refine ⟨Real.log (Mth 1 1 ghatZ m).det - target, ?_,
          (hasymp 1 1 (Or.inl ⟨rfl, rfl⟩) m hm).trans hqm⟩
        have hdet_pos : 0 < (Mth 1 1 ghatZ m).det := by rw [Mth_case1]; exact Mplus_ghatZ_det_pos m
        have hnum := integralValue_even m
        rw [← Mth_case1] at hnum
        have hpred : OMA.S_mo_209086.prediction (2 * m) =
            (((2 * m).factorial : ℝ) / (2 : ℝ) ^ ((2 * m).choose 2) * (√π) ^ (2 * m) *
              Real.exp ((((2 * m : ℕ) : ℝ) ^ 3 - ((2 * m : ℕ) : ℝ)) / 12)) * Real.exp target := by
          simp only [OMA.S_mo_209086.prediction, OMA.S_mo_209086.prefactor, target, one_mul]
          rw [mul_assoc, ← Real.exp_add]; symm; rw [mul_assoc, ← Real.exp_add]; symm
          congr 2; push_cast; ring
        rw [hnum, hpred, mul_div_mul_left _ _ (hpre_pos (2 * m)).ne', Real.exp_sub, Real.exp_log hdet_pos]
      · have hm : 1 ≤ m := by omega
        let target : ℝ := (m : ℝ) * OMA.S_mo_209086.ell 0 +
          (∑' j : ℕ, (-1 : ℝ) * OMA.S_mo_209086.ell (2 * j + 2)) +
          (∑' k : ℕ, (k : ℝ) * (OMA.S_mo_209086.ell k) ^ 2) / 2
        refine ⟨Real.log (Mth (-1) 2 ghatZ m).det - target, ?_,
          (hasymp (-1) 2 (Or.inr ⟨rfl, rfl⟩) m hm).trans (hqm_bound m (by omega) le_rfl)⟩
        have hdet_pos : 0 < (Mth (-1) 2 ghatZ m).det := by rw [Mth_case3]; exact Mminus_ghatZ_det_pos m
        have hnum := integralValue_odd m
        rw [← Mth_case3] at hnum
        have hpred : OMA.S_mo_209086.prediction (2 * m + 1) =
            (((2 * m + 1).factorial : ℝ) / (2 : ℝ) ^ ((2 * m + 1).choose 2) * (√π) ^ (2 * m + 1) *
              Real.exp ((((2 * m + 1 : ℕ) : ℝ) ^ 3 - ((2 * m + 1 : ℕ) : ℝ)) / 12)) * Real.exp target := by
          simp only [OMA.S_mo_209086.prediction, OMA.S_mo_209086.prefactor, target]
          rw [mul_assoc, ← Real.exp_add]; symm; rw [mul_assoc, ← Real.exp_add]; symm
          congr 2
          have hid := ell_even_odd_identity
          push_cast; linarith
        rw [hnum, hpred, mul_div_mul_left _ _ (hpre_pos (2 * m + 1)).ne', Real.exp_sub, Real.exp_log hdet_pos]
    obtain ⟨err, herr_eq, herr_le⟩ := herr_ex
    rw [herr_eq]
    have herr_B : |err| ≤ B := herr_le.trans (by
      have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
      nlinarith)
    calc |Real.exp err - 1|
        ≤ |err| * Real.exp |err| := abs_exp_sub_one_le err
      _ ≤ (B * r ^ n) * Real.exp B :=
          mul_le_mul herr_le (Real.exp_le_exp.mpr herr_B) (Real.exp_pos _).le (by positivity)
      _ = C_asymp * r ^ n := by dsimp only [C_asymp]; ring
      _ ≤ C * r ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0.le n)

end MO209086

theorem OMA.solution : type_of% @OMA.S_mo_209086.main :=
  MO209086.main_proof
