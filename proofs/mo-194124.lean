import OMAStatements.S_mo_194124
import Mathlib

-- Credit: @edjez
/-! Sum first on each divisor antidiagonal. The Möbius weights cancel off
the product one. On a fixed hyperbola, rescaling the integration variable
then turns the denominator's geometric series into the same dilation sum. -/

open OMA.S_mo_194124 Set MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace MobiusGammaProof

private lemma mu_bound (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

private lemma exp_power (n : ℕ+) (t : ℝ) :
    Real.exp (-(n : ℝ) * t) = Real.exp (-t) ^ (n : ℕ) := by
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]

private lemma geo {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ+ => Real.exp (-(n : ℝ) * t)) (Real.exp t - 1)⁻¹ := by
  simp_rw [exp_power]
  apply hasSum_pnat_iff_hasSum_succ.mpr
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (by simpa using (neg_lt_zero.mpr ht : -t < 0))).mul_right (Real.exp (-t))
  simp_rw [← pow_succ] at h
  suffices he : (Real.exp t - 1)⁻¹ = (1 - Real.exp (-t))⁻¹ * Real.exp (-t) by
    rwa [he]
  rw [Real.exp_neg]
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  field_simp

private lemma summable_mu {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ+ => (moebius n : ℝ) * Real.exp (-(n : ℝ) * t)) :=
  (geo ht).summable.of_norm_bounded fun n => by
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    simpa using mul_le_mul_of_nonneg_right (mu_bound n) (Real.exp_pos _).le

private lemma series_bound {t : ℝ} (ht : 0 < t) :
    |mobiusSeries t| ≤ 2 / t^2 := by
  have habs := norm_tsum_le_tsum_norm (summable_mu ht).norm
  rw [Real.norm_eq_abs] at habs
  refine habs.trans ((Summable.tsum_le_tsum (g := fun n : ℕ+ => Real.exp (-(n : ℝ) * t))
    (fun n => ?_) (summable_mu ht).norm (geo ht).summable).trans ?_)
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    simpa using mul_le_mul_of_nonneg_right (mu_bound n) (Real.exp_pos _).le
  · rw [(geo ht).tsum_eq]
    have htaylor := Real.sum_le_exp_of_nonneg ht.le 3
    norm_num [Finset.sum_range_succ] at htaylor
    have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    rw [inv_eq_one_div, div_le_div_iff₀ he (sq_pos_of_pos ht)]
    linarith

private lemma mu_divisor_sum (k : ℕ) :
    ∑ j ∈ k.divisors, (moebius j : ℝ) = if k = 1 then 1 else 0 := by
  have he := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at he
  split_ifs at he ⊢ <;> exact_mod_cast he

private lemma dilations {y : ℝ} (hy : 0 < y) :
    HasSum (fun m : ℕ+ => mobiusSeries ((m : ℝ) * y)) (Real.exp (-y)) := by
  let q := Real.exp (-y)
  have hq : ‖q‖ < 1 := by simp [q, Real.norm_eq_abs, Real.exp_lt_one_iff, hy]
  let f (p : ℕ+ × ℕ+) := (moebius p.2 : ℝ) * q ^ (p.1.val * p.2.val)
  have summ : Summable f := by
    have base : Summable (fun p : ℕ+ × ℕ+ => q ^ (p.1.val * p.2.val)) := by
      simpa using summable_prod_mul_pow (𝕜 := ℝ) 0 hq
    apply base.of_norm_bounded
    intro p
    rw [show f p = _ * _ from rfl, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
    simpa using mul_le_mul_of_nonneg_right (mu_bound p.2) (pow_nonneg (Real.exp_pos _).le _)
  have fiber (m n : ℕ+) : f (m,n) =
      (moebius n : ℝ) * Real.exp (-(n : ℝ) * ((m : ℝ) * y)) := by
    unfold f q
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have sumval : ∑' p, f p = q := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
    have hsum : Summable (fun c => f (sigmaAntidiagonalEquivProd c)) :=
      sigmaAntidiagonalEquivProd.summable_iff.mpr summ
    rw [hsum.tsum_sigma]
    calc
      _ = ∑' k : ℕ+, (if k = 1 then q else 0) := by
        apply tsum_congr
        intro k
        rw [tsum_fintype]
        calc
          _ = ∑ p : (k.val.divisorsAntidiagonal), (moebius p.val.2 : ℝ) * q ^ k.val := by
            apply Finset.sum_congr rfl
            intro p _
            change (moebius p.val.2 : ℝ) * q ^ (p.val.1 * p.val.2) = _
            rw [(Nat.mem_divisorsAntidiagonal.mp p.property).1]
          _ = (∑ j ∈ k.val.divisors, (moebius j : ℝ)) * q ^ k.val := by
            rw [← Finset.sum_mul]
            congr 1
            exact (Finset.sum_coe_sort k.val.divisorsAntidiagonal
              (fun p : ℕ × ℕ => (moebius p.2 : ℝ))).trans
              (Nat.sum_divisorsAntidiagonal' (fun _ j => (moebius j : ℝ)))
          _ = _ := by
            rw [mu_divisor_sum]
            by_cases h : k = 1
            · simp [h]
            · have : k.val ≠ 1 := fun e => h (PNat.eq e)
              simp [h, this]
      _ = q := tsum_ite_eq _ _
  change HasSum _ q
  rw [← sumval]
  apply summ.hasSum.prod_fiberwise
  intro m
  simp_rw [fiber]
  exact (summable_mu (mul_pos (by exact_mod_cast m.pos) hy)).hasSum

private lemma mellin_from_sequence {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {F : ℝ → ℂ} {s : ℂ} (hs : 1 < s.re) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hF : ∀ t, 0 < t → HasSum (fun n : ℕ+ => a n * Real.exp (-(n : ℝ) * t)) (F t)) :
    mellin F s = Complex.Gamma s * LSeries a s := by
  have hspos : 0 < s.re := by linarith
  have h := hasSum_mellin (a := a) (p := fun n : ℕ => (n : ℝ)) (F := F) (s := s)
    (fun n => by cases n with | zero => exact Or.inl ha0 | succ n => exact Or.inr (by positivity)) hspos
    (fun t ht => by
      apply (hasSum_subtype_iff_of_support_subset (s := {n : ℕ | 0 < n}) ?_).mp
      · exact hF t ht
      · intro n hn
        by_contra! hn0
        have : n = 0 := by simpa using hn0
        simp [this, ha0, Function.mem_support] at hn)
    ((Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    ring

private lemma gamma_double {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0,
      ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * mobiusSeries y) =
      Complex.Gamma s ^ 2 := by
  let z : ℕ → ℂ := fun n => (ArithmeticFunction.zeta n : ℂ)
  let mu : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hz := mellin_from_sequence (a := z) (by simp [z]) (F := fun x => (((Real.exp x - 1)⁻¹ : ℝ) : ℂ))
    hs (fun n => by by_cases hn : n = 0 <;> simp [z, ArithmeticFunction.zeta_apply, hn])
    (fun t ht => by
      convert (Complex.hasSum_ofReal.mpr (geo ht)) using 1
      funext n
      simp [z, ArithmeticFunction.zeta_apply, n.ne_zero])
  have hm := mellin_from_sequence (a := mu) (by simp [mu]) (F := fun y => (mobiusSeries y : ℂ))
    hs (fun n => by dsimp [mu]; norm_cast; exact abs_moebius_le_one)
    (fun t ht => by
      simpa [mu, Complex.ofReal_mul, mobiusSeries] using
        (Complex.hasSum_ofReal.mpr (summable_mu ht).hasSum))
  have hzm : LSeries z s * LSeries mu s = 1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  calc
    _ = mellin (fun x => (((Real.exp x - 1)⁻¹ : ℝ) : ℂ)) s *
          mellin (fun y => (mobiusSeries y : ℂ)) s := by
      rw [mellin, mellin, ← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [smul_eq_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le, Complex.ofReal_inv]
      ring
    _ = _ := by rw [hz, hm]; linear_combination (Complex.Gamma s)^2 * hzm

private theorem measurable_series : Measurable mobiusSeries := by
  unfold mobiusSeries
  apply Measurable.tsum
  intro n
  fun_prop

private theorem change_scale (g h : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hg : ∀ x, 0 < x → g x = m * h (m*x)) :
    (∫ x in Ioi 0, g x) = ∫ t in Ioi 0, h t := by
  calc
    _ = ∫ x in Ioi 0, m * h (m*x) := setIntegral_congr_fun measurableSet_Ioi hg
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi h 0 hm, mul_zero, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

private theorem hyperbola {u : ℝ} (hu : 0 < u) :
    (∫ x : ℝ in Ioi 0, mobiusSeries (u / x) / (Real.exp x - 1) / x) =
      ∫ t : ℝ in Ioi 0, Real.exp (-t - u / t) / t := by
  let a (m : ℕ+) (t : ℝ) := Real.exp (-t) * mobiusSeries ((m : ℝ)*u/t) / t
  let b (m : ℕ+) (x : ℝ) := Real.exp (-(m : ℝ)*x) * mobiusSeries (u/x) / x
  let c (m : ℕ+) := 2 / ((m : ℝ)*u)^2
  let g (t : ℝ) := Real.exp (-t) * t
  have hm (m : ℕ+) : 0 < (m : ℝ) := by exact_mod_cast m.pos
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := 2) (by norm_num))
  have bound (m : ℕ+) (t : ℝ) (ht : 0 < t) : ‖a m t‖ ≤ c m * g t := by
    simp only [a, Real.norm_eq_abs, abs_div, abs_mul, Real.abs_exp, abs_of_pos ht]
    calc
      _ ≤ Real.exp (-t) * (2 / ((m : ℝ)*u/t)^2) / t := by
        gcongr
        exact series_bound (div_pos (mul_pos (hm m) hu) ht)
      _ = _ := by dsimp [c,g]; field_simp
  have ma (m : ℕ+) : Measurable (a m) := by
    unfold a
    exact (Real.measurable_exp.comp measurable_id.neg |>.mul
      (measurable_series.comp (measurable_const.div measurable_id))).div measurable_id
  have ia (m : ℕ+) : IntegrableOn (a m) (Ioi 0) :=
    (hg.const_mul (c m)).mono' (ma m).aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono (bound m))
  have sc : Summable c := by
    have h := ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).subtype (fun n : ℕ => 0 < n)).mul_left (2/u^2)
    refine h.congr fun m => ?_
    change 2/u^2 * (1 / ((m.val : ℝ) ^ (2 : ℝ))) = 2 / ((m.val : ℝ)*u)^2
    rw [Real.rpow_two, mul_pow]
    ring
  have sa : Summable (fun m : ℕ+ => ∫ t in Ioi 0, ‖a m t‖) :=
    (sc.mul_right (∫ t in Ioi 0, g t)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (ia m).norm (hg.const_mul _) measurableSet_Ioi (bound m))
  have scaled (m : ℕ+) (x : ℝ) (hx : 0 < x) : b m x = (m : ℝ) * a m ((m : ℝ)*x) := by
    have he : (m : ℝ)*u / ((m : ℝ)*x) = u/x := by field_simp
    dsimp [a,b]
    rw [he, neg_mul]
    field_simp
  have ib (m : ℕ+) : IntegrableOn (b m) (Ioi 0) := by
    apply (integrableOn_congr_fun (scaled m) measurableSet_Ioi).mpr
    apply Integrable.const_mul
    apply (integrableOn_Ioi_comp_mul_left_iff (a m) 0 (hm m)).mpr
    simpa using ia m
  have sb : Summable (fun m : ℕ+ => ∫ x in Ioi 0, ‖b m x‖) := by
    refine sa.congr fun m => Eq.symm ?_
    apply change_scale _ _ _ (hm m)
    intro x hx
    rw [scaled m x hx, norm_mul, Real.norm_of_nonneg (hm m).le]
  have left (x : ℝ) (hx : 0 < x) :
      ∑' m, b m x = mobiusSeries (u/x) / (Real.exp x - 1) / x := by
    dsimp [b]
    rw [tsum_div_const, tsum_mul_right, (geo hx).tsum_eq]
    ring
  have right (t : ℝ) (ht : 0 < t) :
      ∑' m, a m t = Real.exp (-t-u/t)/t := by
    dsimp [a]
    simp_rw [show ∀ m : ℕ+, (m : ℝ)*u/t = (m : ℝ)*(u/t) from fun m => mul_div_assoc _ _ _]
    rw [tsum_div_const, tsum_mul_left, (dilations (div_pos hu ht)).tsum_eq, ← Real.exp_add]
    congr 2
  calc
    _ = ∫ x in Ioi 0, ∑' m, b m x := setIntegral_congr_fun measurableSet_Ioi (fun x hx => (left x hx).symm)
    _ = ∑' m, ∫ x in Ioi 0, b m x := (hasSum_integral_of_summable_integral_norm ib sb).tsum_eq.symm
    _ = ∑' m, ∫ t in Ioi 0, a m t := tsum_congr fun m => change_scale _ _ _ (hm m) (scaled m)
    _ = ∫ t in Ioi 0, ∑' m, a m t := (hasSum_integral_of_summable_integral_norm ia sa).tsum_eq
    _ = _ := setIntegral_congr_fun measurableSet_Ioi right

end MobiusGammaProof

open MobiusGammaProof in
theorem OMA.solution : type_of% @OMA.S_mo_194124.main :=
  ⟨fun _ => gamma_double, fun _ => hyperbola, fun _ => dilations⟩
