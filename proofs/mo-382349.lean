import OMAStatements.S_mo_382349

/-
Crux
    ∃ (R : ℝ) (B : ℂ → ℤ → ℂ),
      (∀ z : ℂ, ∃ (m : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → ℤ → ℂ),
        0 < r ∧ 0 ≤ C ∧
        (∀ᶠ w in 𝓝[≠] z, ∀ x, H w x = (w-z)^m * B w x) ∧
        (∀ w, Measurable (H w)) ∧
        (∀ x, DifferentiableOn ℂ (fun w => H w x) (Metric.ball z r)) ∧
        (∀ w ∈ Metric.ball z r, ∀ x, ‖H w x‖ ≤ C * freqCost x ^ N)) ∧
      ∀ s : ℂ, R < s.re → ∀ b : ℤ, b ≠ 0 → B s b =
        ∑' n : {n : PosOdd // Squarefree (n.val.gcd b.natAbs)}, oddR s b n.val

Here PosOdd is the set of odd natural numbers, and oddR is the number of
square roots of b modulo n divided by n^s.

The restricted coefficient is the convolution of the odd squarefree indicator
with the Jacobi symbol on odd denominators. For nonzero b the latter is
periodic modulo 4|b|. The key estimate is perReg_local. After removing the
common pole at 1, the periodic L-functions grow at most polynomially in the
period on a neighborhood of each point. On the right this follows by taking
the Mellin transform of the sums of the centered coefficients. On the left
the two finite Fourier transforms in the functional equation have mean zero
because the original sequence vanishes at zero.

Square extraction restores the unrestricted series. Its zero frequency and
its factor at 2 are treated separately. The resulting estimates control the
half-integral weight Eisenstein expansion in the unfolded Rankin integral.
-/
open OMA.S_mo_382349
open Complex Set Filter MeasureTheory
open scoped ENNReal Topology FourierTransform

private theorem gamma_step (z : ℂ) (m : ℕ)
    (hz : ∀ j : ℕ, j < m → z + (j : ℂ) ≠ 0) :
    Complex.Gamma (z + (m : ℂ)) =
      (∏ j ∈ Finset.range m, (z + (j : ℂ))) * Complex.Gamma z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hz m (Nat.lt_succ_self m)),
      ih (fun j hj => hz j (hj.trans (Nat.lt_succ_self m))), Finset.prod_range_succ]
    ring

private theorem meromorphic_gamma_affine (c d : ℂ) (hc : c ≠ 0) :
    Meromorphic (fun w : ℂ => Complex.Gamma (c * w + d)) := by
  intro z
  obtain ⟨m, hm⟩ := exists_nat_gt (-(c * z + d).re)
  have hg : AnalyticAt ℂ (fun w : ℂ => Complex.Gamma (c * w + d + (m : ℂ))) z := by
    apply DifferentiableOn.analyticOnNhd
      (s := {w : ℂ | 0 < (c * w + d + (m : ℂ)).re}) ?_ ?_ z ?_
    · intro w hw
      have hd : DifferentiableAt ℂ (fun v : ℂ => c * v + d + (m : ℂ)) w := by fun_prop
      refine (Complex.differentiableAt_Gamma _ ?_).comp w hd |>.differentiableWithinAt
      intro j hj
      have hpos : 0 < (c * w + d + (m : ℂ)).re := hw
      change c * w + d + (m : ℂ) = -(j : ℂ) at hj
      rw [hj, Complex.neg_re, Complex.natCast_re] at hpos
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg j))) hpos
    · apply isOpen_lt continuous_const
      fun_prop
    · change 0 < (c * z + d + (m : ℂ)).re
      rw [Complex.add_re, Complex.natCast_re]
      linarith
  have hp : AnalyticAt ℂ (fun w : ℂ => ∏ j ∈ Finset.range m, (c * w + d + (j : ℂ))) z := by
    fun_prop
  refine (hg.meromorphicAt.div hp.meromorphicAt).congr ?_
  have havoid (j : ℕ) : ∀ᶠ w : ℂ in 𝓝[≠] z, c * w + d + (j : ℂ) ≠ 0 := by
    by_cases hz : c * z + d + (j : ℂ) = 0
    · filter_upwards [self_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with w hw
      intro heq
      apply hw
      change w = z
      exact mul_left_cancel₀ hc (by linear_combination heq - hz)
    · have hopen : IsOpen {w : ℂ | c * w + d + (j : ℂ) ≠ 0} :=
        isOpen_compl_singleton.preimage (by fun_prop)
      exact nhdsWithin_le_nhds (hopen.mem_nhds hz)
  have havoidAll : ∀ᶠ w : ℂ in 𝓝[≠] z, ∀ j ∈ Finset.range m, c * w + d + (j : ℂ) ≠ 0 :=
    (Filter.eventually_all_finset _).mpr (fun j _ => havoid j)
  filter_upwards [havoidAll] with w hw
  have hprod : (∏ j ∈ Finset.range m, (c * w + d + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hw
  change Complex.Gamma (c * w + d + (m : ℂ)) / _ = _
  rw [gamma_step _ _ (fun j hj => hw j (Finset.mem_range.mpr hj)), mul_div_cancel_left₀ _ hprod]

private noncomputable def rankinFactor (ν s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-(s - ν / 2)) *
    Complex.Gamma (s - ν / 2) * Complex.Gamma s * Complex.Gamma (s - ν) /
      Complex.Gamma (2 * s - ν)

private theorem meromorphic_rankinFactor (ν : ℂ) : Meromorphic (rankinFactor ν) := by
  have hpow : ∀ s : ℂ, AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-(w - ν / 2))) s := by
    intro s
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    fun_prop
  intro s
  unfold rankinFactor
  have ha : MeromorphicAt (fun w => Complex.Gamma (w - ν / 2)) s := by
    simpa only [one_mul, sub_eq_add_neg] using meromorphic_gamma_affine 1 (-(ν / 2)) one_ne_zero s
  have hb : MeromorphicAt (fun w => Complex.Gamma (w - ν)) s := by
    simpa only [one_mul, sub_eq_add_neg] using meromorphic_gamma_affine 1 (-ν) one_ne_zero s
  have hc : MeromorphicAt (fun w => Complex.Gamma (2 * w - ν)) s := by
    simpa only [sub_eq_add_neg] using meromorphic_gamma_affine 2 (-ν) (by norm_num) s
  have hd : MeromorphicAt Complex.Gamma s := by
    simpa only [one_mul, add_zero] using meromorphic_gamma_affine 1 0 one_ne_zero s
  exact ((((hpow s).meromorphicAt.mul ha).mul hd).mul hb).div hc

private theorem rankinFactor_ne_zero {ν s : ℂ} (hs : max 0 ν.re < s.re) :
    rankinFactor ν s ≠ 0 := by
  have h0 : 0 < s.re := (le_max_left _ _).trans_lt hs
  have hν : ν.re < s.re := (le_max_right _ _).trans_lt hs
  have hhalf : (ν / 2).re = ν.re / 2 := by norm_num [Complex.div_re]
  have htwice : (2 * s - ν).re = 2 * s.re - ν.re := by simp [Complex.mul_re]
  unfold rankinFactor
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.sub_re, hhalf]
    linarith
  · exact Complex.Gamma_ne_zero_of_re_pos h0
  · apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.sub_re]
    linarith
  · apply Complex.Gamma_ne_zero_of_re_pos
    rw [htwice]
    linarith


private theorem divisorSum_bound (ν : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖divisorSum ν n‖ ≤ (n : ℝ) ^ (max 0 ν.re + 1) := by
  have hdiv (d : ℕ) (hd : d ∈ n.divisors) : 0 < d ∧ d ≤ n := by
    have hdn := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.pos_of_dvd_of_pos hdn hn, Nat.le_of_dvd hn hdn⟩
  have hcard : n.divisors.card ≤ n := by
    have hsub : n.divisors ⊆ Finset.Icc 1 n := by
      intro d hd
      exact Finset.mem_Icc.mpr (hdiv d hd)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  unfold divisorSum
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖(d : ℂ) ^ ν‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ max 0 ν.re := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (hdiv d hd).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hdpos]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hdiv d hd).1)
        (le_max_right _ _)).trans
        (Real.rpow_le_rpow hdpos.le (Nat.cast_le.mpr (hdiv d hd).2) (le_max_left _ _))
    _ ≤ (n : ℝ) * (n : ℝ) ^ max 0 ν.re := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by
      rw [Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one, mul_comm]

private theorem weighted_norm_summable (ν s : ℂ) (a : ℕ → ℂ) {C A : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C * (n : ℝ) ^ A)
    (hs : A + max 0 ν.re + 2 < s.re) :
    Summable fun n : ℕ => ‖a (n + 1) * divisorSum ν (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s‖ := by
  let r := max 0 ν.re + 1
  have hp : A + r - s.re < -1 := by dsimp [r]; linarith
  have hm : Summable (fun n : ℕ => C * ((n + 1 : ℕ) : ℝ) ^ (A + r - s.re)) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hm
  have hn : 0 < n + 1 := Nat.succ_pos n
  have hR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < ((n + 1 : ℕ) : ℝ) ^ s.re := Real.rpow_pos_of_pos hR _
  rw [norm_div, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hR]
  calc
    _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ A * ((n + 1 : ℕ) : ℝ) ^ r /
        ((n + 1 : ℕ) : ℝ) ^ s.re := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul (ha _ hn) (divisorSum_bound ν hn) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hR, mul_div_assoc, ← Real.rpow_sub hR]

private noncomputable def archRate (t : ℝ) : ℝ := Real.pi / (t * (1 - t))

private noncomputable def archWeight (v : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (v - 1) * (1 - (t : ℂ)) ^ (-v - 1)

private noncomputable def archProfile (v : ℂ) (y : ℝ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, archWeight v t * (Real.exp (-(archRate t * y)) : ℂ)

private noncomputable def archSlice (v u : ℂ) (y t : ℝ) : ℂ :=
  archWeight v t * ((y : ℂ) ^ (u - 1) * (Real.exp (-(archRate t * y)) : ℂ))

private noncomputable def betaPoint (p q : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (p - 1) * (1 - (t : ℂ)) ^ (q - 1)

private theorem archRate_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < archRate t :=
  div_pos Real.pi_pos (mul_pos ht.1 (sub_pos.mpr ht.2))

private theorem archRate_lower {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    4 * Real.pi ≤ archRate t := by
  have h : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  apply (le_div_iff₀ (mul_pos ht.1 (sub_pos.mpr ht.2))).mpr
  calc
    _ ≤ (4 * Real.pi) * (1 / 4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.pi := by ring

private theorem archWeight_norm_le {v : ℂ} {m : ℕ} (hm : |v.re| + 1 ≤ (m : ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖archWeight v t‖ ≤ (archRate t / Real.pi) ^ m := by
  have ht' := sub_pos.mpr ht.2
  have hleft : -(m : ℝ) ≤ v.re - 1 := by
    linarith [neg_abs_le v.re]
  have hright : -(m : ℝ) ≤ -v.re - 1 := by
    linarith [le_abs_self v.re]
  have hbase : archRate t / Real.pi = (t * (1 - t))⁻¹ := by
    unfold archRate
    rw [div_eq_mul_inv _ Real.pi, div_eq_mul_inv Real.pi]
    field_simp
  unfold archWeight
  rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_cpow_eq_rpow_re_of_pos ht', hbase]
  change t ^ (v - 1).re * (1 - t) ^ (-v - 1).re ≤ _
  rw [Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
    ← Real.rpow_natCast, Real.inv_rpow (mul_nonneg ht.1.le ht'.le),
    ← Real.rpow_neg (mul_nonneg ht.1.le ht'.le),
    Real.mul_rpow ht.1.le ht'.le]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hleft)
    (Real.rpow_le_rpow_of_exponent_ge ht' (by linarith [ht.1]) hright)
    (Real.rpow_nonneg ht'.le _) (Real.rpow_nonneg ht.1.le _)

private theorem archProfile_exp_bound {y₀ : ℝ} (hy₀ : 0 < y₀)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ) (y : ℝ),
      |v.re| + 1 ≤ (m : ℝ) → y₀ ≤ y →
      ‖archProfile v y‖ ≤ C * Real.exp (-(3 * Real.pi * y)) := by
  let δ := y₀ / 4
  let C := ((m.factorial : ℕ) : ℝ) / (Real.pi * δ) ^ m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun v y hm hy => ?_⟩
  have hinner (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖archWeight v t * (Real.exp (-(archRate t * y)) : ℂ)‖ ≤
        C * Real.exp (-(3 * Real.pi * y)) := by
    let q := archRate t
    let X := q * δ
    have hq : 0 < q := archRate_pos ht
    have hX : 0 < X := by dsimp [X]; positivity
    have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp X hX.le m)
    have hpoly : (q / Real.pi) ^ m * Real.exp (-X) ≤ C := by
      have he : q / Real.pi = X / (Real.pi * δ) := by
        dsimp [X]
        field_simp
      rw [he, div_pow, Real.exp_neg, ← div_eq_mul_inv]
      calc
        _ ≤ (Real.exp X * (m.factorial : ℝ)) / (Real.pi * δ) ^ m / Real.exp X := by
          gcongr
        _ = C := by
          dsimp [C]
          field_simp [Real.exp_ne_zero X]
    have hExp : -(q * y) ≤ -X + -(3 * Real.pi * y) := by
      have h1 := mul_le_mul_of_nonneg_left hy hq.le
      have h2 := mul_le_mul_of_nonneg_right (archRate_lower ht) (hy₀.le.trans hy)
      change 4 * Real.pi * y ≤ q * y at h2
      dsimp [X, δ]
      linarith [h1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (q / Real.pi) ^ m * Real.exp (-X + -(3 * Real.pi * y)) :=
        mul_le_mul (archWeight_norm_le hm ht) (Real.exp_le_exp.mpr hExp)
          (Real.exp_nonneg _) (by positivity)
      _ ≤ C * Real.exp (-(3 * Real.pi * y)) := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
  have hconst : IntegrableOn (fun _ : ℝ => C * Real.exp (-(3 * Real.pi * y)))
      (Ioo (0 : ℝ) 1) := integrableOn_const (by simp [Real.volume_Ioo])
  unfold archProfile
  calc
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, ‖archWeight v t *
          (Real.exp (-(archRate t * y)) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioo (0 : ℝ) 1, C * Real.exp (-(3 * Real.pi * y)) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hconst
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hinner t ht
    _ = _ := by simp [setIntegral_const, Real.volume_Ioo]

private theorem measurable_archProfile (v : ℂ) : Measurable (archProfile v) := by
  unfold archProfile
  have h : Measurable (fun p : ℝ × ℝ => archWeight v p.2 *
      (Real.exp (-(archRate p.2 * p.1)) : ℂ)) := by
    unfold archWeight archRate
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem ratio_image_Ioo : (fun t : ℝ => t / (1 - t)) '' Ioo 0 1 = Ioi 0 := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos ht.1 (sub_pos.mpr ht.2)
  · intro hz
    have h₀ : 0 < z := hz
    have hden : 0 < 1 + z := by linarith
    have h : z / (1 + z) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos h₀ hden, (div_lt_one hden).mpr (by linarith)⟩
    refine ⟨z / (1 + z), h, ?_⟩
    have hden' : 1 - z / (1 + z) ≠ 0 := (sub_pos.mpr h.2).ne'
    apply (div_eq_iff hden').mpr
    field_simp
    ring

private theorem ratio_derivative {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun t : ℝ => t / (1 - t)) ((1 - t) ^ 2)⁻¹ t := by
  have h := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    ((sub_pos.mpr ht.2).ne')
  change HasDerivAt (fun t : ℝ => t / (1 - t))
    ((1 * (1 - t) - t * (0 - 1)) / (1 - t) ^ 2) t at h
  rwa [show (1 * (1 - t) - t * (0 - 1)) = 1 by ring, one_div] at h

private theorem ratio_injOn : InjOn (fun t : ℝ => t / (1 - t)) (Ioo 0 1) := by
  intro x hx y hy h
  have he := (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne').mp h
  linear_combination he

private noncomputable def besselKernel (v : ℂ) (Y r : ℝ) : ℂ :=
  (r : ℂ) ^ (v - 1) * (Real.exp (-(Real.pi * Y * (r + r⁻¹))) : ℂ)

private theorem besselKernel_arch_change (v : ℂ) (Y : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    |(((1 - t) ^ 2)⁻¹ : ℝ)| • besselKernel v Y (t / (1 - t)) =
      (Real.exp (2 * Real.pi * Y) : ℂ) *
        (archWeight v t * (Real.exp (-(archRate t * Y)) : ℂ)) := by
  have hs : 0 < 1 - t := sub_pos.mpr ht.2
  have hr : 0 < t / (1 - t) := div_pos ht.1 hs
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hsc : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have horbit : t / (1 - t) + (t / (1 - t))⁻¹ = (t * (1 - t))⁻¹ - 2 := by
    rw [inv_div]
    field_simp [ht.1.ne', hs.ne']
    <;> ring
  have hExp : -(Real.pi * Y * (t / (1 - t) + (t / (1 - t))⁻¹)) =
      2 * Real.pi * Y + -(archRate t * Y) := by
    rw [horbit, archRate, div_eq_mul_inv]
    ring
  have hp : ((1 - t : ℝ) : ℂ) ^ (-v - 1) =
      (((1 - t : ℝ) : ℂ) ^ (v - 1))⁻¹ * (((1 - t : ℝ) : ℂ) ^ (2 : ℕ))⁻¹ := by
    conv_lhs => rw [show -v - 1 = -(v - 1) + (-(2 : ℂ)) by ring]
    rw [Complex.cpow_add _ _ hsc, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_two]
  unfold besselKernel archWeight
  rw [abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ht.1.le hs.le,
    show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, hp, hExp,
    Real.exp_add, Complex.ofReal_mul]
  ring

private theorem besselKernel_integral (v : ℂ) (Y : ℝ) :
    (∫ r in Ioi (0 : ℝ), besselKernel v Y r) =
      (Real.exp (2 * Real.pi * Y) : ℂ) * archProfile v Y := by
  rw [← ratio_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => (ratio_derivative ht).hasDerivWithinAt) ratio_injOn]
  unfold archProfile
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => besselKernel_arch_change v Y ht

private theorem archProfile_analytic {Y : ℝ} (hY : 0 < Y) : AnalyticOnNhd ℂ
    (fun v : ℂ => archProfile v Y) Set.univ := by
  let a := Real.pi * Y
  have ha : 0 < a := mul_pos Real.pi_pos hY
  let g (r : ℝ) : ℂ := (Real.exp (-(a * (r + r⁻¹))) : ℂ)
  have hg : LocallyIntegrableOn g (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    have hi : ContinuousOn (fun r : ℝ => r⁻¹) (Ioi 0) :=
      continuousOn_id.inv₀ fun r hr => (show 0 < r from hr).ne'
    have he : ContinuousOn (fun r : ℝ => -(a * (r + r⁻¹))) (Ioi 0) :=
      (continuousOn_const.mul (continuousOn_id.add hi)).neg
    exact continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn he)
  have hge (r : ℝ) (hr : 0 < r) :
      ‖g r‖ ≤ Real.exp (-a * r) ∧ ‖g r‖ ≤ Real.exp (-a * r⁻¹) := by
    have hri := inv_pos.mpr hr
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith [mul_pos ha hr, mul_pos ha hri]
  have ht : g =O[atTop] (fun r : ℝ => Real.exp (-a * r)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
    simpa only [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)] using (hge r hr).1
  have hb (b : ℝ) : g =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ (-b)) := by
    have h₁ : g =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => Real.exp (-a * r⁻¹)) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ioi 0)
      simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using (hge r hr).2
    refine h₁.trans ?_
    have h₂ := ((isLittleO_exp_neg_mul_rpow_atTop ha b).isBigO.comp_tendsto
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
    refine h₂.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ioi 0)
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow (show 0 ≤ r from le_of_lt hr), ← Real.rpow_neg (le_of_lt hr)]
  have hm : Differentiable ℂ (mellin g) := fun v =>
    mellin_differentiableAt_of_isBigO_rpow_exp ha hg ht (hb (v.re - 1)) (by linarith)
  have he : (fun v : ℂ => archProfile v Y) =
      fun v : ℂ => (Real.exp (2 * Real.pi * Y) : ℂ)⁻¹ * mellin g v := by
    ext v
    have h := besselKernel_integral v Y
    change mellin g v = _ at h
    rw [h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  rw [he]
  have hd : Differentiable ℂ (fun v : ℂ => (Real.exp (2 * Real.pi * Y) : ℂ)⁻¹ * mellin g v) :=
    (differentiable_const _).mul hm
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

private noncomputable def weightZeroMode (v : ℂ) (y c n t : ℝ) : ℂ :=
  (t : ℂ) ^ (v - 1) * (Real.exp (-(Real.pi * y * (c ^ 2 * t + n ^ 2 / t))) : ℂ)

private theorem weightZeroMode_integral (v : ℂ) (y : ℝ) {c n : ℝ}
    (hc : 0 < c) (hn : 0 < n) :
    (∫ t in Ioi (0 : ℝ), weightZeroMode v y c n t) =
      ((n / c : ℝ) : ℂ) ^ v *
        ((Real.exp (2 * Real.pi * (c * n * y)) : ℂ) * archProfile v (c * n * y)) := by
  let b := n / c
  have hb : 0 < b := div_pos hn hc
  have hb₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [← besselKernel_integral]
  calc
    _ = b • ∫ t in Ioi (0 : ℝ), weightZeroMode v y c n (b * t) := by
      rw [integral_comp_mul_left_Ioi' _ _ hb, mul_zero]
    _ = b • ∫ t in Ioi (0 : ℝ), (b : ℂ) ^ (v - 1) * besselKernel v (c * n * y) t := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t (ht : 0 < t)
      dsimp only [weightZeroMode, besselKernel]
      have he : Real.pi * y * (c ^ 2 * (b * t) + n ^ 2 / (b * t)) =
          Real.pi * (c * n * y) * (t + t⁻¹) := by
        dsimp [b]
        field_simp [hc.ne', hn.ne', ht.ne']
        <;> ring
      rw [he, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le ht.le, mul_assoc]
    _ = _ := by
      have hpow : (b : ℂ) * (b : ℂ) ^ (v - 1) = (b : ℂ) ^ v := by
        nth_rewrite 1 [← Complex.cpow_one (b : ℂ)]
        rw [← Complex.cpow_add _ _ hb₀, add_sub_cancel]
      rw [integral_const_mul, Complex.real_smul, ← mul_assoc, hpow]

private theorem divisor_modes_eq (v : ℂ) (m : ℕ) :
    (∑ c ∈ m.divisors, ((↑(m / c) : ℂ) / (c : ℂ)) ^ v) =
      divisorSum (2 * v) m / (m : ℂ) ^ v := by
  unfold divisorSum
  change _ = (∑ d ∈ m.divisors, (d : ℂ) ^ (2 * v)) / (m : ℂ) ^ v
  rw [← Nat.sum_div_divisors m (fun c : ℕ => (c : ℂ) ^ (2 * v)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hcm, hm⟩ := Nat.mem_divisors.mp hc
  have hc₀ : c ≠ 0 := fun h => hm (by simpa [h] using hcm)
  have hq := Nat.div_mul_cancel hcm
  have hq₀ : m / c ≠ 0 := fun h => hm (by simpa [h] using hq.symm)
  rw [← Complex.ofReal_natCast (m / c), ← Complex.ofReal_natCast c,
    Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity)]
  simp only [Complex.ofReal_natCast]
  have hpow : (m : ℂ) ^ v = ((m / c : ℕ) : ℂ) ^ v * (c : ℂ) ^ v := by
    conv_lhs => rw [← hq, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [show (2 : ℂ) * v = v + v by ring, Complex.cpow_add _ _
    (by exact_mod_cast hq₀), hpow]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (show ((m / c : ℕ) : ℂ) ≠ 0 by exact_mod_cast hq₀)),
    Complex.cpow_ne_zero_iff.mpr (Or.inl (show (c : ℂ) ≠ 0 by exact_mod_cast hc₀))]

private theorem weightZero_schwinger {w : ℂ} (hw : 0 < w.re)
    (c d : ℤ) (hcd : (c, d) ≠ (0, 0)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    (Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
      ((y / ‖(c : ℂ) * z + (d : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ w =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) *
        (Real.exp (-(Real.pi * ((c : ℝ) ^ 2 * y + ((c : ℝ) * x + d) ^ 2 / y) * t)) : ℂ) := by
  dsimp
  let N : ℝ := ((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2
  have hn : 0 < N := by
    by_cases hc : c = 0
    · subst c
      have hd : d ≠ 0 := fun h => hcd (by simp [h])
      simpa [N] using sq_pos_of_ne_zero (show (d : ℝ) ≠ 0 by exact_mod_cast hd)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero (by exact_mod_cast hc) hy.ne'))
  have hnorm :
      ‖(c : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (d : ℂ)‖ ^ (2 : ℕ) = N := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [N]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]
  have he : (c : ℝ) ^ 2 * y + ((c : ℝ) * x + d) ^ 2 / y = N / y := by
    unfold N
    field_simp [hy.ne']
    ring
  have hrate : 0 < Real.pi * (N / y) := mul_pos Real.pi_pos (div_pos hn hy)
  rw [hnorm, he]
  simp_rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  rw [← Complex.ofReal_mul Real.pi (N / y), Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hrate]
  have hr : 1 / ((Real.pi * (N / y) : ℝ) : ℂ) =
      ((Real.pi : ℂ)⁻¹) * ((y / N : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne', Complex.ofReal_ne_zero.mpr hy.ne',
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hr, ← Complex.ofReal_inv, Complex.mul_cpow_ofReal_nonneg
    (inv_nonneg_of_nonneg Real.pi_pos.le) (div_nonneg hy.le hn.le),
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg Real.pi_pos.le, ← Complex.cpow_neg]
  ring

private theorem archWeight_mul_rate (v u : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    archWeight v t * (archRate t : ℂ) ^ (-u) =
      (Real.pi : ℂ) ^ (-u) * betaPoint (u + v) (u - v) t := by
  have ht' := sub_pos.mpr ht.2
  have ht0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have ht1 : (1 - (t : ℂ)) ≠ 0 := by
    exact_mod_cast ht'.ne'
  have he1 : u + v - 1 = (v - 1) + u := by ring
  have he2 : u - v - 1 = (-v - 1) + u := by ring
  unfold archWeight archRate betaPoint
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg Real.pi_pos.le (mul_nonneg ht.1.le ht'.le),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.1.le ht'.le]
  push_cast
  rw [Complex.cpow_neg (t : ℂ) u, Complex.cpow_neg (1 - (t : ℂ)) u,
    he1, he2, Complex.cpow_add _ _ ht0, Complex.cpow_add _ _ ht1,
    ← mul_inv, div_inv_eq_mul]
  ring

private theorem gamma_mellin_convergent {u : ℂ} (hu : 0 < u.re) :
    MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) u := by
  simpa only [MellinConvergent, smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hu

private theorem archSlice_integrable (v : ℂ) {u : ℂ} (hu : 0 < u.re)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y => archSlice v u y t) (Ioi 0) := by
  have h := (MellinConvergent.comp_mul_left (archRate_pos ht)).mpr (gamma_mellin_convergent hu)
  exact h.const_mul (archWeight v t)

private theorem archSlice_integral (v : ℂ) {u : ℂ} (hu : 0 < u.re)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ y in Ioi (0 : ℝ), archSlice v u y t) =
      ((Real.pi : ℂ) ^ (-u) * Complex.Gamma u) * betaPoint (u + v) (u - v) t := by
  rw [show (fun y => archSlice v u y t) = fun y : ℝ =>
      archWeight v t * ((y : ℂ) ^ (u - 1) * (Real.exp (-(archRate t * y)) : ℂ)) from rfl,
    integral_const_mul]
  change archWeight v t * mellin (fun y => (Real.exp (-(archRate t * y)) : ℂ)) u = _
  rw [mellin_comp_mul_left (fun y => (Real.exp (-y) : ℂ)) u (archRate_pos ht),
    smul_eq_mul, ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hu,
    ← mul_assoc, archWeight_mul_rate v u ht]
  ring

private theorem norm_archSlice (v u : ℂ) {y t : ℝ} (hy : y ∈ Ioi (0 : ℝ))
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖archSlice v u y t‖ = (archSlice (v.re : ℂ) (u.re : ℂ) y t).re := by
  have ht' := sub_pos.mpr ht.2
  unfold archSlice archWeight
  have h1 : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [h1]
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos ht',
    norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.sub_re, Complex.neg_re, Complex.one_re]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow ht'.le, ← Complex.ofReal_cpow hy.le,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem archSlice_product_integrable {v u : ℂ} (hu : 0 < u.re)
    (hplus : 0 < (u + v).re) (hminus : 0 < (u - v).re) :
    Integrable (fun p : ℝ × ℝ => archSlice v u p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  have hm : Measurable (fun p : ℝ × ℝ => archSlice v u p.1 p.2) := by
    unfold archSlice archRate archWeight
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact archSlice_integrable v hu ht
  · have hur : 0 < (↑u.re : ℂ).re := hu
    have hpr : 0 < ((u.re : ℂ) + (v.re : ℂ)).re := by simpa using hplus
    have hmr : 0 < ((u.re : ℂ) - (v.re : ℂ)).re := by simpa using hminus
    have hb : IntegrableOn (betaPoint ((u.re : ℂ) + (v.re : ℂ)) ((u.re : ℂ) - (v.re : ℂ)))
        (Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (Complex.betaIntegral_convergent hpr hmr)
    apply (hb.const_mul ((Real.pi : ℂ) ^ (-(u.re : ℂ)) * Complex.Gamma (u.re : ℂ))).re.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← archSlice_integral _ hur ht, ← integral_re (archSlice_integrable _ hur ht)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => (norm_archSlice v u hy ht).symm)

private theorem archProfile_mellin {v u : ℂ} (hu : 0 < u.re)
    (hplus : 0 < (u + v).re) (hminus : 0 < (u - v).re) :
    MellinConvergent (archProfile v) u ∧
      mellin (archProfile v) u =
        (Real.pi : ℂ) ^ (-u) * Complex.Gamma u *
          (Complex.Gamma (u + v) * Complex.Gamma (u - v)) / Complex.Gamma (u + u) := by
  have hp := archSlice_product_integrable hu hplus hminus
  have hpoint (y : ℝ) : (y : ℂ) ^ (u - 1) * archProfile v y =
      ∫ t in Ioo (0 : ℝ) 1, archSlice v u y t := by
    rw [archProfile, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t _ => by unfold archSlice; ring)
  constructor
  · apply hp.integral_prod_left.congr
    exact Filter.Eventually.of_forall (fun y => (hpoint y).symm)
  · unfold mellin
    simp only [smul_eq_mul, hpoint]
    change (∫ y in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, archSlice v u y t) = _
    rw [integral_integral_swap (f := archSlice v u) hp]
    calc
      _ = ∫ t in Ioo (0 : ℝ) 1, ((Real.pi : ℂ) ^ (-u) * Complex.Gamma u) *
          betaPoint (u + v) (u - v) t :=
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => archSlice_integral v hu ht)
      _ = _ := by
        rw [integral_const_mul]
        have hb : (∫ t in Ioo (0 : ℝ) 1, betaPoint (u + v) (u - v) t) =
            Complex.betaIntegral (u + v) (u - v) := by
          unfold Complex.betaIntegral betaPoint
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        rw [hb]
        have hg := Complex.Gamma_mul_Gamma_eq_betaIntegral hplus hminus
        have harg : u + v + (u - v) = u + u := by ring
        rw [harg] at hg
        rw [hg, mul_div_assoc, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos ?_)]
        simp [Complex.add_re, hu]

private noncomputable def char (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ))

private theorem char_norm (m : ℤ) (x : ℝ) : ‖char m x‖ = 1 := by
  simp [char, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

section

open ContinuousMap TopologicalSpace

private theorem char_add (m : ℤ) (x y : ℝ) : char m (x + y) = char m x * char m y := by
  rw [char, char, char, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem char_fourier (m : ℤ) (x : ℝ) : (fourier m (x : UnitAddCircle)) = char m x := by
  rw [fourier_coe_apply, char]
  congr 1
  push_cast
  ring

private theorem fourier_real_eq_char (g : ℝ → ℂ) (m : ℤ) :
    𝓕 g (m : ℝ) = ∫ x, char (-m) x * g x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1 with x
  rw [smul_eq_mul, char]
  congr 2
  push_cast
  ring

private theorem fourier_shift (g : ℝ → ℂ) (m : ℤ) (r : ℝ) :
    𝓕 (fun x => g (x + r)) (m : ℝ) = char m r * 𝓕 g (m : ℝ) := by
  rw [fourier_real_eq_char, fourier_real_eq_char, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x : ℝ => char m r * (char (-m) x * g x)) r]
  congr 1 with x
  rw [char_add, ← mul_assoc]
  have h : char m r * (char (-m) x * char (-m) r) = char (-m) x := by
    unfold char
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]

private theorem periodization_fourier (g : C(ℝ, ℂ))
    (h : ∀ K : Compacts ℝ, Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight n)).restrict K‖)
    (m : ℤ) :
    (∫ x in Ioo (0 : ℝ) 1, char (-m) x * ∑' n : ℤ, g (x + n)) = 𝓕 (g : ℝ → ℂ) (m : ℝ) := by
  have hf := Real.fourierCoeff_tsum_comp_add h m
  rw [fourierCoeff_eq_intervalIntegral _ m 0] at hf
  simp only [div_one, one_smul, zero_add, Function.Periodic.lift_coe, zsmul_one, smul_eq_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, char_fourier] at hf
  have hs := ContinuousMap.summable_of_locally_summable_norm h
  convert hf using 1
  congr 1 with x
  rw [← ContinuousMap.tsum_apply hs]
  rfl

private theorem shifted_periodization_fourier (g : ℝ → ℂ) (hg : Continuous g) {b : ℝ}
    (hb : 1 < b) (hd : ∀ r : ℝ, (fun x => g (x + r)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-b)))
    (m : ℤ) (r : ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, char (-m) x * ∑' n : ℤ, g (x + n + r)) =
      char m r * 𝓕 g (m : ℝ) := by
  let gs : C(ℝ, ℂ) := ⟨fun x => g (x + r), hg.comp (continuous_id.add continuous_const)⟩
  have hs (K : Compacts ℝ) :
      Summable fun n : ℤ => ‖(gs.comp (ContinuousMap.addRight n)).restrict K‖ := by
    apply summable_of_isBigO (Real.summable_abs_int_rpow hb)
    exact ((isBigO_norm_restrict_cocompact gs (zero_lt_one.trans hb) (hd r) K).comp_tendsto
      Int.tendsto_coe_cofinite)
  simpa only [gs, coe_mk, fourier_shift] using periodization_fourier gs hs m

end

private noncomputable def weightZeroFourierTerm (v : ℂ) (x y : ℝ) (j : ℕ) : ℂ :=
  let n := j + 1
  (divisorSum (2 * v) n / (n : ℂ) ^ v) *
    ((Real.exp (2 * Real.pi * ((n : ℝ) * y)) : ℂ) * archProfile v ((n : ℝ) * y)) *
    (char (n : ℤ) x + char (-(n : ℤ)) x)

private noncomputable def weightZeroNonconstant (v : ℂ) (x y : ℝ) : ℂ :=
  ∑' j : ℕ, weightZeroFourierTerm v x y j

private theorem weightZeroFourierTerm_dom (m : ℕ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ) (x y : ℝ) (j : ℕ),
      |v.re| + 1 ≤ (m : ℝ) → y₀ ≤ y →
      ‖weightZeroFourierTerm v x y j‖ ≤
        C * ((j + 1 : ℕ) : ℝ) ^ (3 * m + 1) *
          Real.exp (-(Real.pi * ((j + 1 : ℕ) : ℝ) * y)) := by
  obtain ⟨B, hB, hbound⟩ := archProfile_exp_bound hy₀ m
  refine ⟨2 * B, by positivity, fun v x y j hv hy => ?_⟩
  let n := j + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hny : y₀ ≤ (n : ℝ) * y := by
    exact hy.trans (le_mul_of_one_le_left (hy₀.le.trans hy) hn1)
  have hm : max 0 (2 * v).re + 1 + (-v.re) ≤ ((3 * m + 1 : ℕ) : ℝ) := by
    have htwice : (2 * v).re = 2 * v.re := by simp [Complex.mul_re]
    rw [htwice]
    push_cast
    rcases le_total 0 (2 * v.re) with h | h
    · rw [max_eq_right h]
      linarith [le_abs_self v.re]
    · rw [max_eq_left h]
      linarith [neg_abs_le v.re]
  have hcoeff : ‖divisorSum (2 * v) n / (n : ℂ) ^ v‖ ≤ (n : ℝ) ^ (3 * m + 1) := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn',
      div_eq_mul_inv, ← Real.rpow_neg hn'.le, ← Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right (divisorSum_bound _ hn) (Real.rpow_nonneg hn'.le _)).trans ?_
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn1 hm
  have harch : ‖(Real.exp (2 * Real.pi * ((n : ℝ) * y)) : ℂ) *
      archProfile v ((n : ℝ) * y)‖ ≤ B * Real.exp (-(Real.pi * (n : ℝ) * y)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (2 * Real.pi * ((n : ℝ) * y)) *
          (B * Real.exp (-(3 * Real.pi * ((n : ℝ) * y)))) :=
        mul_le_mul_of_nonneg_left (hbound _ _ hv hny) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hchar : ‖char (n : ℤ) x + char (-(n : ℤ)) x‖ ≤ 2 := by
    exact (norm_add_le _ _).trans (by rw [char_norm, char_norm]; norm_num)
  unfold weightZeroFourierTerm
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ((n : ℝ) ^ (3 * m + 1) * (B * Real.exp (-(Real.pi * (n : ℝ) * y)))) * 2 :=
      mul_le_mul (mul_le_mul hcoeff harch (norm_nonneg _) (by positivity)) hchar
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem weightZeroNonconstant_analytic (x : ℝ) {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun v : ℂ => weightZeroNonconstant v x y) Set.univ := by
  intro v₀ _
  obtain ⟨m, hm⟩ := exists_nat_gt (|v₀.re| + 1)
  let U := {v : ℂ | |v.re| + 1 < (m : ℝ)}
  have hU : IsOpen U := isOpen_lt (Complex.continuous_re.abs.add continuous_const) continuous_const
  obtain ⟨C, hC, hdom⟩ := weightZeroFourierTerm_dom m hy
  let q := Real.exp (-(Real.pi * y))
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos Real.pi_pos hy))
  have hsum : Summable (fun j : ℕ => C * ((j + 1 : ℕ) : ℝ) ^ (3 * m + 1) * q ^ (j + 1)) := by
    simpa only [mul_assoc, Function.comp_apply] using
      ((summable_pow_mul_geometric_of_norm_lt_one (3 * m + 1) hq).comp_injective
        Nat.succ_injective).mul_left C
  apply (DifferentiableOn.analyticOnNhd _ hU) _ hm
  apply Complex.differentiableOn_tsum_of_summable_norm hsum _ hU
  swap
  · intro j
    let n := j + 1
    have h₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by simp [n])
    have hny : 0 < (n : ℝ) * y := mul_pos (by positivity) hy
    have hd : Differentiable ℂ (fun v : ℂ => divisorSum (2 * v) n) := by
      intro v
      unfold divisorSum
      apply DifferentiableAt.fun_sum
      intro d hd
      have hd₀ : (d : ℂ) ≠ 0 :=
        by exact_mod_cast (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by positivity)).ne'
      exact ((differentiable_const _).mul differentiable_id).differentiableAt.const_cpow (Or.inl hd₀)
    have hcp := differentiable_id.const_cpow (Or.inl h₀)
    have harch : Differentiable ℂ (fun v : ℂ => archProfile v ((n : ℝ) * y)) :=
      fun v => (archProfile_analytic hny v (Set.mem_univ _)).differentiableAt
    intro v hv
    exact (((hd.differentiableAt.div hcp.differentiableAt
      (Complex.cpow_ne_zero_iff.mpr (Or.inl h₀))).mul
      (harch.differentiableAt.const_mul _)).mul_const _).differentiableWithinAt
  · intro j v hv
    have he : q ^ (j + 1) = Real.exp (-(Real.pi * ((j + 1 : ℕ) : ℝ) * y)) := by
      rw [show q = Real.exp (-(Real.pi * y)) from rfl, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact hdom v x y j (show |v.re| + 1 < (m : ℝ) from hv).le le_rfl

private noncomputable def weightZeroConstantReg (y : ℝ) (w : ℂ) : ℂ :=
  (y : ℂ) ^ w * completedRiemannZeta₀ (2 * w) +
  (y : ℂ) ^ (1 - w) * completedRiemannZeta₀ (2 * w - 1) -
  dslope (fun r : ℂ => (y : ℂ) ^ r) 0 w / 2 +
  dslope (fun r : ℂ => (y : ℂ) ^ (1 - r)) 1 w / 2 +
  dslope (fun r : ℂ => (y : ℂ) ^ r - (y : ℂ) ^ (1 - r)) (1 / 2) w / 2

private theorem weightZeroConstantReg_analytic {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (weightZeroConstantReg y) univ := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h₀ : Differentiable ℂ (fun w : ℂ => (y : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl hy')
  have h₁ : Differentiable ℂ (fun w : ℂ => (y : ℂ) ^ (1 - w)) :=
    ((differentiable_const _).sub differentiable_id).const_cpow (Or.inl hy')
  have hs {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
      Differentiable ℂ (dslope g a) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact hg.differentiableOn
  have hl : Differentiable ℂ (fun w : ℂ => completedRiemannZeta₀ (2 * w)) :=
    differentiable_completedZeta₀.comp ((differentiable_const _).mul differentiable_id)
  have hr : Differentiable ℂ (fun w : ℂ => completedRiemannZeta₀ (2 * w - 1)) :=
    differentiable_completedZeta₀.comp
      (((differentiable_const _).mul differentiable_id).sub_const _)
  have hd : Differentiable ℂ (weightZeroConstantReg y) :=
    ((((h₀.mul hl).add (h₁.mul hr)).sub ((hs h₀ 0).div_const 2)).add
      ((hs h₁ 1).div_const 2)).add ((hs (h₀.sub h₁) (1 / 2)).div_const 2)
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

private theorem weightZeroConstantReg_eq (y : ℝ) {w : ℂ} (h₀ : w ≠ 0)
    (h₁ : w ≠ 1) (hh : w ≠ 1 / 2) :
    (y : ℂ) ^ w * completedRiemannZeta (2 * w) +
        (y : ℂ) ^ (1 - w) * completedRiemannZeta (2 * w - 1) =
      weightZeroConstantReg y w - 1 / (2 * w) + 1 / (2 * (w - 1)) := by
  unfold weightZeroConstantReg
  rw [completedRiemannZeta_eq, completedRiemannZeta_eq]
  rw [dslope_of_ne _ h₀, dslope_of_ne _ h₁, dslope_of_ne _ hh]
  simp only [slope_def_field, sub_zero, cpow_zero, sub_self]
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  rw [hhalf, sub_self, sub_zero]
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hsub' : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hh
  have hl : 2 * w - 1 ≠ 0 := by
    rw [show 2 * w - 1 = 2 * (w - 1 / 2) by ring]
    exact mul_ne_zero (by norm_num) hsub'
  have hr : 1 - 2 * w ≠ 0 := by
    rw [show 1 - 2 * w = -(2 * w - 1) by ring]
    exact neg_ne_zero.mpr hl
  have hlast : 1 - (2 * w - 1) ≠ 0 := by
    rw [show 1 - (2 * w - 1) = -2 * (w - 1) by ring]
    exact mul_ne_zero (by norm_num) hsub
  field_simp
  <;> ring

private theorem char_mul (m n : ℤ) (x : ℝ) : char m x * char n x = char (m + n) x := by
  unfold char
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private theorem char_integral (m : ℤ) :
    (∫ x in Ioo (0 : ℝ) 1, char m x) = if m = 0 then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · simp [hm, char]
  · let c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => char m y / c) (char m x) x := by
      have h := (((hasDerivAt_id (x : ℂ)).const_mul c).cexp.div_const c).comp_ofReal
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hc, char, c] using h
    have hcont : Continuous (char m) := by unfold char; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hcont.intervalIntegrable 0 1)]
    simp [char, hm, Complex.exp_int_mul_two_pi_mul_I]

private noncomputable def amplitude (a : ℕ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  a n * (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)

private theorem fourier_separate (a : ℕ → ℂ) (n : ℕ) (x y : ℝ) :
    a n * fourierExp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      amplitude a n y * char n x := by
  unfold fourierExp amplitude char
  rw [mul_assoc (a n), Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  apply congrArg (fun w : ℂ => a n * Complex.exp w)
  linear_combination (2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) * Complex.I_sq

private noncomputable def horizontalCoeff (f : ℂ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) 1, f ((x : ℂ) + (y : ℂ) * Complex.I) * char (-(n + 1 : ℤ)) x

private theorem horizontalCoeff_integer_eq (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo (0 : ℝ) 1, f ((x : ℂ) + (y : ℂ) * Complex.I) * char (-m) x) =
      ∑' j : ℕ, if (j + 1 : ℤ) = m then amplitude a (j + 1) y else 0 := by
  let b (j : ℕ) := amplitude a (j + 1) y
  let freq (j : ℕ) : ℤ := (j + 1 : ℤ) - m
  have hexp (x : ℝ) : HasSum (fun j : ℕ => b j * char ((j + 1 : ℕ) : ℤ) x)
      (f ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    refine (hf _ (by simpa [Complex.mul_im] using hy)).congr_fun ?_
    intro j
    exact (fourier_separate a (j + 1) x y).symm
  have hb : Summable (fun j => ‖b j‖) := by
    have hz := (hexp 0).summable.norm
    simpa [char] using hz
  have hsum (x : ℝ) : HasSum (fun j => b j * char (freq j) x)
      (f ((x : ℂ) + (y : ℂ) * Complex.I) * char (-m) x) := by
    refine ((hexp x).mul_right _).congr_fun ?_
    intro j
    rw [mul_assoc, char_mul]
    simp [freq, sub_eq_add_neg]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, ∑' j : ℕ, b j * char (freq j) x :=
      setIntegral_congr_fun measurableSet_Ioo (fun x _ => (hsum x).tsum_eq.symm)
    _ = ∑' j : ℕ, ∫ x in Ioo (0 : ℝ) 1, b j * char (freq j) x := by
      apply integral_tsum
      · intro j
        exact (show Continuous (fun x : ℝ => b j * char (freq j) x) by
          unfold char
          fun_prop).aestronglyMeasurable
      · have hterm (j : ℕ) :
            (∫⁻ x in Ioo (0 : ℝ) 1, ‖b j * char (freq j) x‖ₑ) = ENNReal.ofReal ‖b j‖ := by
          simp only [← ofReal_norm, norm_mul, char_norm, mul_one, lintegral_const,
            Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hb]
        exact ENNReal.ofReal_ne_top
    _ = _ := by
      have hfq (j : ℕ) : freq j = 0 ↔ (j + 1 : ℤ) = m := sub_eq_zero
      simp_rw [integral_const_mul, char_integral, hfq, mul_ite, mul_one, mul_zero, b]

private theorem horizontalCoeff_eq (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    horizontalCoeff f n y = amplitude a (n + 1) y := by
  rw [horizontalCoeff, horizontalCoeff_integer_eq f a hf _ hy]
  have hn (j : ℕ) : (j + 1 : ℤ) = (n + 1 : ℤ) ↔ j = n := by omega
  simp_rw [hn]
  simp

private theorem horizontal_constant_eq_zero (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo (0 : ℝ) 1, f ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have h := horizontalCoeff_integer_eq f a hf 0 hy
  have hn (j : ℕ) : ¬ (j + 1 : ℤ) = 0 := by omega
  simpa [char, hn] using h

private noncomputable def rankinStrip (ν : ℂ) (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∑' j : ℕ, horizontalCoeff f j y *
    (Real.exp (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * y) : ℂ) *
    (divisorSum ν (j + 1) / ((j + 1 : ℕ) : ℂ) ^ (ν / 2)) *
    archProfile (ν / 2) (((j + 1 : ℕ) : ℝ) * y)

private theorem rankin_unfold (ν s : ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    (hs : max 0 ν.re < s.re)
    (hsum : Summable fun j : ℕ =>
      ‖a (j + 1) * divisorSum ν (j + 1) / ((j + 1 : ℕ) : ℂ) ^ s‖) :
    mellin (rankinStrip ν f) (s - ν / 2) =
      (∑' j : ℕ, a (j + 1) * divisorSum ν (j + 1) / ((j + 1 : ℕ) : ℂ) ^ s) *
        rankinFactor ν s := by
  let v : ℂ := ν / 2
  let u : ℂ := s - v
  let N (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)
  have hN (j : ℕ) : 0 < N j := by dsimp [N]; positivity
  have hNc (j : ℕ) : (N j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN j).ne'
  let c (j : ℕ) := a (j + 1) * divisorSum ν (j + 1) / (N j : ℂ) ^ v
  let d (j : ℕ) := a (j + 1) * divisorSum ν (j + 1) / (N j : ℂ) ^ s
  have hd : Summable (fun j => ‖d j‖) := by simpa only [d, N, Complex.ofReal_natCast] using hsum
  let profile (y : ℝ) := (y : ℂ) ^ (u - 1) * archProfile v y
  let term (j : ℕ) (y : ℝ) := (y : ℂ) ^ (u - 1) * (c j * archProfile v (N j * y))
  have hv : v.re = ν.re / 2 := by norm_num [v, Complex.div_re]
  have hu : 0 < u.re := by
    change 0 < (s - v).re
    rw [Complex.sub_re, hv]
    have h₀ := (le_max_left 0 ν.re).trans_lt hs
    have h₁ := (le_max_right 0 ν.re).trans_lt hs
    linarith
  have hplus : u + v = s := sub_add_cancel _ _
  have hminus : u - v = s - ν := by dsimp [u, v]; ring
  have hdouble : u + u = 2 * s - ν := by dsimp [u, v]; ring
  obtain ⟨hprof, hvalue⟩ := archProfile_mellin (v := v) (u := u) hu
    (by rw [hplus]; exact (le_max_left _ _).trans_lt hs)
    (by rw [hminus, Complex.sub_re]; exact sub_pos.mpr ((le_max_right _ _).trans_lt hs))
  have hprofile : (∫ y in Ioi (0 : ℝ), profile y) = rankinFactor ν s := by
    change mellin (archProfile v) u = _
    rw [hvalue, hplus, hminus, hdouble, rankinFactor, ← mul_assoc]
  have hint (j : ℕ) : IntegrableOn (term j) (Ioi 0) := by
    have h := (MellinConvergent.comp_mul_left (hN j)).mpr hprof
    exact (h.const_mul (c j)).congr (Filter.Eventually.of_forall fun y => by dsimp [term]; ring)
  have hcoeff (j : ℕ) : c j = d j * (N j : ℂ) ^ u := by
    have hpow : (N j : ℂ) ^ s = (N j : ℂ) ^ v * (N j : ℂ) ^ u := by
      rw [← Complex.cpow_add _ _ (hNc j), add_comm v u, hplus]
    have hne (w : ℂ) : (N j : ℂ) ^ w ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (hNc j))
    dsimp only [c, d]
    rw [hpow]
    field_simp [hne]
  have hterm (j : ℕ) {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) :
      term j y = (d j * (N j : ℂ)) * profile (N j * y) := by
    have hp : (N j : ℂ) ^ u = (N j : ℂ) ^ (u - 1) * (N j : ℂ) := by
      simpa only [sub_add_cancel, Complex.cpow_one] using Complex.cpow_add (u - 1) 1 (hNc j)
    dsimp only [term, profile]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hN j).le hy.le, hcoeff, hp]
    ring
  have hnorm (j : ℕ) : (∫⁻ y in Ioi (0 : ℝ), ‖term j y‖ₑ) =
      ENNReal.ofReal ‖d j‖ * ENNReal.ofReal (∫ y in Ioi (0 : ℝ), ‖profile y‖) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hint j)]
    have heq : (∫ y in Ioi (0 : ℝ), ‖term j y‖) =
        ∫ y in Ioi (0 : ℝ), (‖d j‖ * N j) * ‖profile (N j * y)‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change ‖term j y‖ = (‖d j‖ * N j) * ‖profile (N j * y)‖
      rw [hterm j hy, norm_mul, norm_mul, Complex.norm_of_nonneg (hN j).le]
    rw [heq, integral_const_mul, integral_comp_mul_left_Ioi (fun y => ‖profile y‖) 0 (hN j),
      mul_zero, smul_eq_mul]
    have hn : N j ≠ 0 := (hN j).ne'
    rw [show ‖d j‖ * N j * ((N j)⁻¹ * ∫ y in Ioi (0 : ℝ), ‖profile y‖) =
      ‖d j‖ * ∫ y in Ioi (0 : ℝ), ‖profile y‖ by field_simp]
    exact ENNReal.ofReal_mul (norm_nonneg _)
  have hfinite : ∑' j : ℕ, ∫⁻ y in Ioi (0 : ℝ), ‖term j y‖ₑ ≠ ∞ := by
    simp_rw [hnorm]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hval (j : ℕ) : (∫ y in Ioi (0 : ℝ), term j y) = d j * rankinFactor ν s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hy => hterm j hy),
      integral_const_mul, integral_comp_mul_left_Ioi profile 0 (hN j),
      mul_zero, Complex.real_smul, Complex.ofReal_inv, hprofile]
    field_simp [hNc j]
  have hstrip (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (y : ℂ) ^ (u - 1) * rankinStrip ν f y = ∑' j : ℕ, term j y := by
    unfold rankinStrip
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [horizontalCoeff_eq f a hf j hy, amplitude, Real.exp_neg, Complex.ofReal_inv]
    have he : (Real.exp (2 * Real.pi * N j * y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    change (↑y : ℂ) ^ (u - 1) *
      (a (j + 1) * (↑(Real.exp (2 * Real.pi * N j * y)) : ℂ)⁻¹ *
        (↑(Real.exp (2 * Real.pi * N j * y)) : ℂ) *
        (divisorSum ν (j + 1) / ((j + 1 : ℕ) : ℂ) ^ v) *
        archProfile v (N j * y)) = _
    rw [mul_assoc (a (j + 1)), inv_mul_cancel₀ he, mul_one]
    simp only [term, c, N, Complex.ofReal_natCast]
    ring
  unfold mellin
  simp only [smul_eq_mul]
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∑' j : ℕ, term j y :=
      setIntegral_congr_fun measurableSet_Ioi hstrip
    _ = ∑' j : ℕ, ∫ y in Ioi (0 : ℝ), term j y :=
      integral_tsum (fun j => (hint j).aestronglyMeasurable) hfinite
    _ = _ := by
      simp_rw [hval]
      rw [tsum_mul_right]
      simp only [d, N, Complex.ofReal_natCast]

private theorem slash_denom_ne_zero (a b c d : ℤ) (hdet : a * d - b * c = 1)
    {z : ℂ} (hz : 0 < z.im) : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im, Complex.add_im] at hi
  have hc : c = 0 := hi.resolve_right hz.ne'
  subst c
  have hd : d = 0 := by exact_mod_cast (show (d : ℂ) = 0 by simpa using h)
  subst d
  simp at hdet

private theorem slAction_im (a b c d : ℤ) (hdet : a * d - b * c = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (slAction a b c d z).im = z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
  have hD : ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (slash_denom_ne_zero a b c d hdet hz))
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  rw [slAction, Complex.div_im, ← Complex.sq_norm]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_im, Complex.intCast_re, zero_mul, mul_zero, add_zero, sub_zero]
  apply (eq_div_iff hD).mpr
  rw [← sub_div]
  rw [div_mul_cancel₀ _ hD]
  linear_combination z.im * hdetR

private theorem jacobiTheta_shift (z : ℂ) (q : ℤ) :
    jacobiTheta (z + (q : ℂ) * 2) = jacobiTheta z := by
  have hp : Function.Periodic jacobiTheta 2 := by
    intro x
    simpa only [jacobiTheta_eq_jacobiTheta₂] using jacobiTheta₂_add_right 0 x
  exact (hp.int_mul q) z

private theorem jacobiTheta_fourth_inv {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta ((-z)⁻¹) ^ 4 = -(z ^ 2) * jacobiTheta z ^ 4 := by
  have h := jacobiTheta_S_smul (⟨z, hz⟩ : UpperHalfPlane)
  rw [UpperHalfPlane.modular_S_smul] at h
  change jacobiTheta ((-z)⁻¹) = (-Complex.I * z) ^ (1 / 2 : ℂ) * jacobiTheta z at h
  rw [h, mul_pow, ← Complex.cpow_nat_mul,
    show ((4 : ℕ) : ℂ) * (1 / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    mul_pow, neg_sq, Complex.I_sq, neg_one_mul]

private theorem centered_even_remainder (a c : ℤ) (hc : c ≠ 0) (hpar : a % 2 ≠ c % 2) :
    ∃ q : ℤ, (a + 2 * q * c).natAbs < c.natAbs := by
  let d : ℤ := c.natAbs
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Int.natAbs_pos.mpr hc)
  have hor : c = d ∨ c = -d := Int.natAbs_eq_iff.mp rfl
  have hdpar : d % 2 = c % 2 := by
    rcases hor with h | h <;> omega
  let r := a % (2 * d)
  let m := a / (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr2 : r < 2 * d := Int.emod_lt_of_pos _ (by omega)
  have hdec : r + 2 * (d * m) = a := by
    dsimp [r, m]
    rw [← mul_assoc, Int.emod_add_mul_ediv]
  have hrne : r ≠ d := by
    intro he
    apply hpar
    omega
  obtain ⟨q, hq⟩ : ∃ q : ℤ, |a + 2 * q * d| < d := by
    by_cases hlt : r < d
    · refine ⟨-m, abs_lt.mpr ?_⟩
      have he : a + 2 * -m * d = r := by linear_combination -hdec
      rw [he]
      omega
    · refine ⟨-m - 1, abs_lt.mpr ?_⟩
      have he : a + 2 * (-m - 1) * d = r - 2 * d := by linear_combination -hdec
      rw [he]
      omega
  rcases hor with hc' | hc'
  · refine ⟨q, ?_⟩
    have h : ((a + 2 * q * c).natAbs : ℤ) < (c.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, hc']
      exact hq
    exact_mod_cast h
  · refine ⟨-q, ?_⟩
    have h : ((a + 2 * -q * c).natAbs : ℤ) < (c.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      change |a + 2 * -q * c| < d
      rw [hc', show a + 2 * -q * -d = a + 2 * q * d by ring]
      exact hq
    exact_mod_cast h

private theorem jacobiTheta_fourth_sl (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hac : a % 2 ≠ c % 2) (had : a % 2 = d % 2) (hbc : b % 2 = c % 2)
    {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (slAction a b c d z) ^ 4 =
      (if c % 2 = 0 then 1 else -1) * ((c : ℂ) * z + (d : ℂ)) ^ 2 * jacobiTheta z ^ 4 := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at hdet
    have hb : 2 ∣ b := by omega
    obtain ⟨q, rfl⟩ := hb
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [slAction, mul_comm (2 : ℂ), jacobiTheta_shift]
    · simp only [slAction, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_mul,
        zero_mul, zero_add, neg_one_mul, div_neg, div_one, Int.zero_emod, if_true,
        neg_sq, one_pow, one_mul]
      rw [show -(-z + (↑(2 : ℤ) : ℂ) * (q : ℂ)) = z + (↑(-q) : ℂ) * 2 by push_cast; ring,
        jacobiTheta_shift]
  · obtain ⟨q, hq⟩ := centered_even_remainder a c hc hac
    have hdet' : -c * (b + 2 * q * d) - -d * (a + 2 * q * c) = 1 := by
      linear_combination hdet
    have hcp : (a + 2 * q * c) % 2 = a % 2 := by rw [mul_assoc]; omega
    have hdp : (b + 2 * q * d) % 2 = b % 2 := by rw [mul_assoc]; omega
    have hpar' : (-c) % 2 ≠ (a + 2 * q * c) % 2 := by omega
    have hd' : (-c) % 2 = (b + 2 * q * d) % 2 := by omega
    have hb' : (-d) % 2 = (a + 2 * q * c) % 2 := by omega
    have hrec := jacobiTheta_fourth_sl (-c) (-d) (a + 2 * q * c) (b + 2 * q * d)
      hdet' hpar' hd' hb' hz
    let v := slAction a b c d z
    let W := v + (q : ℂ) * 2
    let D := (c : ℂ) * z + (d : ℂ)
    have hD : D ≠ 0 := slash_denom_ne_zero a b c d hdet hz
    have hv : 0 < v.im := by
      rw [show v = slAction a b c d z from rfl, slAction_im _ _ _ _ hdet hz]
      exact div_pos hz (pow_pos (norm_pos_iff.mpr hD) _)
    have hWim : 0 < W.im := by simpa [W, Complex.mul_im] using hv
    have hW : W ≠ 0 := fun h => by simp [h] at hWim
    have hden : (↑(a + 2 * q * c) : ℂ) * z + ↑(b + 2 * q * d) = W * D := by
      dsimp only [W, v, D, slAction]
      push_cast
      field_simp [show (c : ℂ) * z + (d : ℂ) ≠ 0 from hD]
      ring
    have hact : slAction (-c) (-d) (a + 2 * q * c) (b + 2 * q * d) z = (-W)⁻¹ := by
      rw [slAction, hden]
      have hnum : (↑(-c) : ℂ) * z + ↑(-d) = -D := by push_cast; ring
      rw [hnum]
      field_simp
    have hp : jacobiTheta W = jacobiTheta v := jacobiTheta_shift _ q
    rw [hact, jacobiTheta_fourth_inv hWim, hden, hp, hcp] at hrec
    have hsign : (if a % 2 = 0 then (1 : ℂ) else -1) =
        -(if c % 2 = 0 then 1 else -1) := by
      split <;> split <;> first | omega | norm_num
    rw [hsign] at hrec
    change jacobiTheta v ^ 4 = _ * D ^ 2 * jacobiTheta z ^ 4
    apply mul_left_cancel₀ (pow_ne_zero 2 hW)
    linear_combination -hrec
termination_by c.natAbs

private theorem theta_eq_jacobiTheta (z : ℂ) : theta z = jacobiTheta (2 * z) := by
  unfold theta jacobiTheta
  apply tsum_congr
  intro m
  unfold fourierExp
  congr 1
  ring

private theorem theta_fourth_action (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hc : 4 ∣ c) {z : ℂ} (hz : 0 < z.im) :
    theta (slAction a b c d z) ^ 4 =
      ((c : ℂ) * z + (d : ℂ)) ^ 2 * theta z ^ 4 := by
  obtain ⟨r, rfl⟩ := hc
  have he : a * d - (2 * b) * (2 * r) = 1 := by linear_combination hdet
  have hpar : (a * d) % 2 = 1 := by
    have hr : a * d = 1 + 2 * (2 * (b * r)) := by linear_combination hdet
    omega
  have hodd : a % 2 = 1 ∧ d % 2 = 1 := by
    rw [Int.mul_emod] at hpar
    have ha : a % 2 ≠ 0 := fun h => by simp [h] at hpar
    have hd : d % 2 ≠ 0 := fun h => by simp [h] at hpar
    omega
  have h2 : 0 < (2 * z).im := by simpa [Complex.mul_im] using hz
  rw [theta_eq_jacobiTheta, theta_eq_jacobiTheta]
  have hact : 2 * slAction a b (4 * r) d z = slAction a (2 * b) (2 * r) d (2 * z) := by
    unfold slAction
    push_cast
    rw [← mul_div_assoc]
    congr 1 <;> ring
  rw [hact, jacobiTheta_fourth_sl _ _ _ _ he (by omega) (hodd.1.trans hodd.2.symm)
    (by omega) h2]
  rw [show (2 * r) % 2 = 0 by omega, if_pos rfl, one_mul]
  push_cast
  congr 3
  ring

private theorem theta_analytic : AnalyticOnNhd ℂ theta {z : ℂ | 0 < z.im} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_im)
  intro z hz
  have hz' : 0 < (2 * z).im := by simpa [Complex.mul_im] using (mul_pos (show (0 : ℝ) < 2 by norm_num) hz)
  change DifferentiableWithinAt ℂ theta _ z
  rw [show theta = (fun w : ℂ => jacobiTheta (2 * w)) from funext theta_eq_jacobiTheta]
  exact ((differentiableAt_jacobiTheta hz').comp z
    (show DifferentiableAt ℂ (fun z : ℂ => 2 * z) z by fun_prop)).differentiableWithinAt

private theorem theta_nonzero_somewhere : ∃ z : ℂ, 0 < z.im ∧ theta z ≠ 0 := by
  let y : ℝ := 2 / Real.pi
  let z : ℂ := (y : ℂ) * Complex.I
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z.im := by simpa [z, Complex.mul_im] using hy
  have hz2 : (2 * z).im = 2 * y := by simp [z, Complex.mul_im, two_mul]
  refine ⟨z, hz, ?_⟩
  intro h
  rw [theta_eq_jacobiTheta] at h
  have hb := norm_jacobiTheta_sub_one_le (τ := 2 * z) (hz2.symm ▸ mul_pos zero_lt_two hy)
  have hearg : -Real.pi * (2 * z).im = -4 := by
    rw [hz2]
    dsimp [y]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have he : Real.exp (-4) ≤ 1 / 5 := by
    have hp : (5 : ℝ) ≤ Real.exp 4 := by
      convert Real.add_one_le_exp (4 : ℝ) using 1 <;> norm_num
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos 4) (show (0 : ℝ) < 5 by norm_num)).mpr hp
  simp only [h, zero_sub, norm_neg, norm_one, hearg] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hb
  linarith

private noncomputable def gaussian (A x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (A : ℂ) * (x : ℂ) ^ 2)

private theorem gaussian_norm (A x : ℝ) : ‖gaussian A x‖ = Real.exp (-(Real.pi * A * x ^ 2)) := by
  simp [gaussian, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, neg_mul]

private theorem gaussian_periodization {A : ℝ} (hA : 0 < A) (x : ℝ) :
    (∑' n : ℤ, gaussian A (x + n)) =
      (1 / (A : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ, gaussian (1 / A) n * char n x := by
  have hdec {B : ℝ} (hB : 0 < B) :
      gaussian B =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)) := by
    have h := (@isLittleO_exp_neg_mul_sq_cocompact ((Real.pi * B : ℝ) : ℂ)
      (by simpa using mul_pos Real.pi_pos hB) (-2)).isBigO
    unfold gaussian
    simpa only [Complex.ofReal_mul, neg_mul] using h
  have hf : 𝓕 (gaussian A) =
      fun t : ℝ => (1 / (A : ℂ) ^ (1 / 2 : ℂ)) * gaussian (1 / A) t := by
    unfold gaussian
    rw [fourier_gaussian_pi (by simpa using hA : 0 < (A : ℂ).re)]
    ext t
    simp [gaussian, div_eq_mul_inv, neg_mul]
  have ht := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (show Continuous (gaussian A) by unfold gaussian; fun_prop)
    (show (1 : ℝ) < 2 by norm_num) (hdec hA) (hf ▸ ((hdec (one_div_pos.mpr hA)).const_mul_left _)) x
  rw [hf] at ht
  rw [ht, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_assoc, fourier_coe_apply]
  congr 2
  unfold char
  congr 1
  push_cast
  ring

private theorem summable_gaussian_int {A : ℝ} (hA : 0 < A) :
    Summable fun n : ℤ => ‖gaussian A n‖ := by
  have hh : 0 < (((A : ℂ) * Complex.I).im) := by simpa [Complex.mul_im] using hA
  have hs := (hasSum_jacobiTheta₂_term 0 hh).summable.norm
  refine hs.congr fun n => ?_
  congr 1
  unfold jacobiTheta₂_term gaussian
  simp only [mul_zero, zero_add, Complex.ofReal_intCast]
  congr 1
  linear_combination (Real.pi : ℂ) * (n : ℂ) ^ 2 * (A : ℂ) * Complex.I_sq

private theorem gaussian_twisted_tendsto_one (x : ℝ) :
    Tendsto (fun A : ℝ => ∑' n : ℤ, gaussian A n * char n x) atTop (𝓝 1) := by
  let f (n : ℤ) : ℂ := if n = 0 then 1 else 0
  have hf : ∑' n : ℤ, f n = 1 := by simp [f]
  rw [← hf]
  apply tendsto_tsum_of_dominated_convergence (summable_gaussian_int one_pos)
  · intro n
    by_cases hn : n = 0
    · subst n
      simp [gaussian, char, f]
    · have hneg : -(Real.pi * (n : ℝ) ^ 2) < 0 :=
        neg_neg_of_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero (by exact_mod_cast hn)))
      rw [show f n = 0 by simp [f, hn], tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_mul, char_norm, mul_one, gaussian_norm]
      have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      convert h using 1
      ext A
      congr 1
      change -(Real.pi * A * (n : ℝ) ^ 2) = -(Real.pi * (n : ℝ) ^ 2) * A
      ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA n
    simp only [norm_mul, char_norm, mul_one, gaussian_norm]
    gcongr
    simpa using mul_le_mul_of_nonneg_left hA Real.pi_pos.le

private def residueDecomposition (c : ℕ) (hc : 0 < c) : ℤ ≃ Fin c × ℤ where
  toFun n := (⟨(n % c).toNat, by
    exact_mod_cast (show ((n % (c : ℤ)).toNat : ℤ) < c by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hc.ne'))]
      exact Int.emod_lt_of_pos _ (by exact_mod_cast hc))⟩, n / c)
  invFun p := (p.1.val : ℤ) + (c : ℤ) * p.2
  left_inv n := by
    change ((n % (c : ℤ)).toNat : ℤ) + (c : ℤ) * (n / c) = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hc.ne'))]
    exact Int.emod_add_mul_ediv _ _
  right_inv p := by
    obtain ⟨r, n⟩ := p
    have hcz : (0 : ℤ) < c := by exact_mod_cast hc
    have hr : (r.val : ℤ) < c := by exact_mod_cast r.isLt
    apply Prod.ext
    · apply Fin.ext
      change (((r.val : ℤ) + (c : ℤ) * n) % c).toNat = r.val
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hr, Int.toNat_natCast]
    · change ((r.val : ℤ) + (c : ℤ) * n) / c = n
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hcz)]
      have hzero : (r.val : ℤ) / (c : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt_abs (by positivity) (by simpa [abs_of_pos hcz] using hr)
      rw [hzero, zero_add]

private noncomputable def quadraticGauss (c : ℕ) [NeZero c] (a : ZMod c) : ℂ :=
  ∑ x : ZMod c, ZMod.stdAddChar (a * x ^ 2)

private theorem theta_at_rational {c : ℕ} [NeZero c] (a : ℤ) {A : ℝ} (hA : 0 < A) :
    theta ((a : ℂ) / (c : ℂ) + ((A / (2 * (c : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) =
      (1 / (A : ℂ) ^ (1 / 2 : ℂ)) *
        ∑ r : Fin c, ZMod.stdAddChar ((a : ZMod c) * (r.val : ZMod c) ^ 2) *
          ∑' n : ℤ, gaussian (1 / A) n * char n ((r.val : ℝ) / c) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let z : ℂ := (a : ℂ) / (c : ℂ) + ((A / (2 * (c : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I
  have hz : 0 < z.im := by
    have hp : 0 < A / (2 * (c : ℝ) ^ 2) := by positivity
    simpa [z, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.mul_im] using hp
  let F (n : ℤ) := fourierExp ((n : ℂ) ^ 2 * z)
  have hF : Summable F := by
    have hpos : 0 < (2 * z).im := by simpa [Complex.mul_im] using mul_pos zero_lt_two hz
    refine (hasSum_jacobiTheta₂_term 0 hpos).summable.congr fun n => ?_
    simp only [F, fourierExp, jacobiTheta₂_term, mul_zero, zero_add]
    congr 1
    ring
  let e := (residueDecomposition c hc).symm
  have hterm (r : Fin c) (n : ℤ) :
      F (e (r, n)) = ZMod.stdAddChar ((a : ZMod c) * (r.val : ZMod c) ^ 2) *
        gaussian A ((r.val : ℝ) / c + n) := by
    let m : ℤ := (r.val : ℤ) + (c : ℤ) * n
    have hmod : (m : ZMod c) = (r.val : ZMod c) := by simp [m]
    rw [show e (r, n) = m from rfl, ← hmod, ← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    unfold F fourierExp gaussian z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    dsimp [m]
    push_cast
    field_simp [hcc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  change ∑' n, F n = _
  rw [← e.tsum_eq F]
  change (∑' p, (F ∘ e) p) = _
  rw [(hF.comp_injective e.injective).tsum_prod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Function.comp_apply, hterm]
  rw [tsum_mul_left, gaussian_periodization hA, mul_left_comm]

private theorem theta_vertical_tendsto_one (x : ℝ) :
    Tendsto (fun y : ℝ => theta ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 1) := by
  have hpath : Tendsto (fun y : ℝ => 2 * ((x : ℂ) + (y : ℂ) * Complex.I))
      atTop (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def, Complex.mul_im] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have h := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto hpath
  have hd : Tendsto (fun y : ℝ => theta ((x : ℂ) + (y : ℂ) * Complex.I) - 1) atTop (𝓝 0) := by
    simp only [theta_eq_jacobiTheta]
    apply h.trans_tendsto
    simpa [Function.comp_def, Complex.mul_im, mul_assoc, neg_mul] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos Real.pi_pos
          (show (0 : ℝ) < 2 by norm_num)))))
  simpa using hd.add (show Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1) from tendsto_const_nhds)

private noncomputable def thetaSlash (a b : ℤ) (c : ℕ) (d : ℤ) (z : ℂ) : ℂ :=
  theta (slAction a b c d z) / (((c : ℂ) * z + (d : ℂ)) / Complex.I) ^ (1 / 2 : ℂ)

private theorem thetaSlash_tendsto_gauss (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) :
    Tendsto (fun y : ℝ => thetaSlash a b c d
        (((-(d : ℝ) / c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 (quadraticGauss c (a : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ))) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let g (r : Fin c) : ℂ := ZMod.stdAddChar ((a : ZMod c) * (r.val : ZMod c) ^ 2)
  let v (y : ℝ) := ∑ r : Fin c, g r * ∑' n : ℤ, gaussian (y / 2) n * char n ((r.val : ℝ) / c)
  have hv : Tendsto v atTop (𝓝 (∑ r : Fin c, g r)) := by
    have ht : Tendsto (fun y : ℝ => y / 2) atTop atTop := by
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_id.const_mul_atTop (show 0 < (2 : ℝ)⁻¹ by positivity))
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin c)) (fun r _ =>
      tendsto_const_nhds.mul ((gaussian_twisted_tendsto_one ((r.val : ℝ) / c)).comp ht)
      : ∀ r ∈ (Finset.univ : Finset (Fin c)), Tendsto
          (fun y : ℝ => g r * ∑' n : ℤ, gaussian (y / 2) n * char n ((r.val : ℝ) / c))
          atTop (𝓝 (g r * 1)))
    simpa [v, mul_one] using hs
  have hsum : (∑ r : Fin c, g r) = quadraticGauss c (a : ZMod c) := by
    unfold quadraticGauss
    refine Fintype.sum_equiv (ZMod.finEquiv c).toEquiv _ _ (fun r => ?_)
    have he : ZMod.finEquiv c r = (r.val : ZMod c) := by
      cases c with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ c =>
        apply Fin.ext
        change r.val = (Nat.cast r.val : ZMod (c + 1)).val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
    change g r = ZMod.stdAddChar ((a : ZMod c) * (ZMod.finEquiv c r) ^ 2)
    rw [he]
  rw [← hsum]
  refine (hv.div_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  let z : ℂ := ((-(d : ℝ) / c : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hD : (c : ℂ) * z + (d : ℂ) = (↑((c : ℝ) * y) : ℂ) * Complex.I := by
    dsimp [z]
    push_cast
    field_simp [hcc]
    <;> ring
  have hγ : slAction a b c d z =
      (a : ℂ) / c + ((((2 / y) / (2 * (c : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I := by
    have he : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    unfold slAction
    push_cast
    rw [hD]
    dsimp [z]
    push_cast
    field_simp [hcc, hyc, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -he
  change v y / (Real.sqrt (2 * (c : ℝ)) : ℂ) = thetaSlash a b c d z
  rw [thetaSlash, hD, mul_div_cancel_right₀ _ Complex.I_ne_zero, hγ,
    theta_at_rational a (div_pos zero_lt_two hy)]
  have hre : 1 / (2 / y) = y / 2 := by rw [one_div_div]
  rw [hre]
  change v y / (Real.sqrt (2 * (c : ℝ)) : ℂ) = (1 / (↑(2 / y : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * v y /
    (↑((c : ℝ) * y) : ℂ) ^ (1 / 2 : ℂ)
  have hroot (x : ℝ) (hx : 0 ≤ x) :
      (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    push_cast
    rfl
  rw [hroot _ (div_nonneg zero_le_two hy.le), hroot _ (by positivity)]
  have hmul : Real.sqrt (2 / y) * Real.sqrt ((c : ℝ) * y) = Real.sqrt (2 * c) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 / y : ℝ))]
    congr 1
    field_simp
  rw [one_div, ← div_eq_inv_mul, div_div, ← Complex.ofReal_mul, hmul]

private theorem theta_gauss_action (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ))
    {z : ℂ} (hz : 0 < z.im) :
    theta (slAction a b c d z) =
      (quadraticGauss c (a : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) *
        ((((c : ℂ) * z + (d : ℂ)) / Complex.I) ^ (1 / 2 : ℂ)) * theta z := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let D (w : ℂ) := (c : ℂ) * w + (d : ℂ)
  let Q (w : ℂ) := D w / Complex.I
  let N := thetaSlash a b c d
  have hD (w : ℂ) (hw : w ∈ U) : D w ≠ 0 := by
    simpa [D] using slash_denom_ne_zero a b (c : ℤ) d hdet hw
  have hQ (w : ℂ) (hw : w ∈ U) : Q w ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    have hcr : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
    simpa [Q, D, Complex.div_I, Complex.mul_re, Complex.mul_im] using
      (mul_pos hcr (show 0 < w.im from hw))
  have hNa : AnalyticOnNhd ℂ N U := by
    intro w hw
    have ha : AnalyticAt ℂ (slAction a b c d) w := by
      unfold slAction
      push_cast
      exact (by fun_prop : AnalyticAt ℂ (fun v : ℂ => (a : ℂ) * v + (b : ℂ)) w).div
        (by fun_prop) (hD w hw)
    have hpos : 0 < (slAction a b c d w).im := by
      have h := slAction_im a b (c : ℤ) d hdet hw
      push_cast at h
      rw [h]
      exact div_pos hw (pow_pos (norm_pos_iff.mpr (hD w hw)) _)
    have hQa : AnalyticAt ℂ Q w := by unfold Q D; fun_prop
    exact ((theta_analytic _ hpos).comp ha).div (hQa.cpow analyticAt_const (hQ w hw))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (hQ w hw))))
  have hfour (w : ℂ) (hw : w ∈ U) : N w ^ 4 = - theta w ^ 4 := by
    have hθ := theta_fourth_action a b (c : ℤ) d hdet hc hw
    push_cast at hθ
    change theta (slAction a b c d w) ^ 4 = D w ^ 2 * theta w ^ 4 at hθ
    have h4 : (Q w ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(D w ^ 2) := by
      rw [← Complex.cpow_ofNat_mul, show (4 : ℂ) * (1 / 2) = 2 by norm_num, Complex.cpow_two]
      change (D w / Complex.I) ^ 2 = -(D w ^ 2)
      rw [Complex.div_I, neg_sq, mul_pow, Complex.I_sq, mul_neg_one]
    change (theta (slAction a b c d w) / Q w ^ (1 / 2 : ℂ)) ^ 4 = _
    rw [div_pow, h4, hθ, div_neg, mul_div_cancel_left₀ _ (pow_ne_zero _ (hD w hw))]
  obtain ⟨w₀, hw₀, hθ₀⟩ := theta_nonzero_somewhere
  let mult := N w₀ / theta w₀
  let B (w : ℂ) := mult * theta w
  have h₀ : B w₀ = N w₀ := div_mul_cancel₀ _ hθ₀
  have hN₀ : N w₀ ≠ 0 := by
    intro hzero
    simpa [hzero, hθ₀] using hfour w₀ hw₀
  have hmult : mult ^ 4 = -1 := by
    dsimp only [mult]
    rw [div_pow, hfour w₀ hw₀, neg_div, div_self (pow_ne_zero _ hθ₀)]
  have hBa : AnalyticOnNhd ℂ B U := fun w hw => analyticAt_const.mul (theta_analytic w hw)
  let L (w : ℂ) := (N w + B w) * (N w ^ 2 + B w ^ 2)
  have hL : ContinuousAt L w₀ :=
    ((hNa w₀ hw₀).continuousAt.add (hBa w₀ hw₀).continuousAt).mul
      (((hNa w₀ hw₀).continuousAt.pow 2).add ((hBa w₀ hw₀).continuousAt.pow 2))
  have hL₀ : L w₀ ≠ 0 := by
    dsimp [L]
    rw [h₀, ← two_mul, ← two_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hN₀)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hN₀))
  have hlocal : N =ᶠ[𝓝 w₀] B := by
    filter_upwards [hL.eventually_ne hL₀,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show w₀ ∈ U from hw₀)] with w hl hw
    have hp : B w ^ 4 = - theta w ^ 4 := by
      simp [B, mul_pow, hmult]
    have he : (N w - B w) * L w = 0 := by
      calc
        _ = N w ^ 4 - B w ^ 4 := by dsimp [L]; ring
        _ = 0 := by rw [hp, hfour w hw, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hl)
  have hall : EqOn N B U := hNa.eqOn_of_preconnected_of_eventuallyEq hBa
    (convex_halfSpace_im_gt 0).isPreconnected hw₀ hlocal
  have hlimit := thetaSlash_tendsto_gauss a b c d hdet
  have hmult_eq : mult = quadraticGauss c (a : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ) := by
    have ht := ((theta_vertical_tendsto_one (-(d : ℝ) / c)).const_mul mult)
    rw [mul_one] at ht
    refine tendsto_nhds_unique (ht.congr' ?_) hlimit
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hall (by simpa [U, Complex.mul_im] using hy)).symm
  have he := hall hz
  change theta (slAction a b c d z) / Q z ^ (1 / 2 : ℂ) = mult * theta z at he
  have hne : Q z ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.slitPlane_ne_zero (hQ z hz)))
  rw [hmult_eq] at he
  linear_combination (div_eq_iff hne).mp he

private theorem quadraticGauss_inverse (c : ℕ) [NeZero c] (a d : ZMod c) (h : a * d = 1) :
    quadraticGauss c a = quadraticGauss c d := by
  let e : ZMod c ≃ ZMod c :=
    { toFun := fun x => a * x
      invFun := fun x => d * x
      left_inv := fun x => by dsimp; rw [← mul_assoc, mul_comm d a, h, one_mul]
      right_inv := fun x => by dsimp; rw [← mul_assoc, h, one_mul] }
  unfold quadraticGauss
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  change ZMod.stdAddChar (a * x ^ 2) = ZMod.stdAddChar (d * (a * x) ^ 2)
  congr 1
  calc
    a * x ^ 2 = (a * d) * (a * x ^ 2) := by rw [h, one_mul]
    _ = d * (a * x) ^ 2 := by ring

private theorem normalizedGauss_fourth (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ)) :
    (quadraticGauss c (a : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) ^ (4 : ℕ) = -1 := by
  obtain ⟨z, hz, hθ⟩ := theta_nonzero_somewhere
  let D := (c : ℂ) * z + (d : ℂ)
  let q := D / Complex.I
  let g := quadraticGauss c (a : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)
  have hD : D ≠ 0 := by
    simpa [D] using slash_denom_ne_zero a b (c : ℤ) d hdet hz
  have hq : (q ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(D ^ 2) := by
    rw [← Complex.cpow_ofNat_mul, show (4 : ℂ) * (1 / 2) = 2 by norm_num, Complex.cpow_two]
    change (D / Complex.I) ^ 2 = -(D ^ 2)
    rw [Complex.div_I, neg_sq, mul_pow, Complex.I_sq, mul_neg_one]
  have h := theta_fourth_action a b (c : ℤ) d hdet hc hz
  push_cast at h
  change theta (slAction a b c d z) ^ 4 = D ^ 2 * theta z ^ 4 at h
  have haction := theta_gauss_action a b c d hdet hc hz
  change theta (slAction a b c d z) = g * q ^ (1 / 2 : ℂ) * theta z at haction
  rw [haction, mul_pow, mul_pow, hq, mul_neg, neg_mul] at h
  change g ^ 4 = -1
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 4 hθ))
  linear_combination -h

private theorem fourth_root_neg_one_odd_pow (u : ℂ) (hu : u ^ (4 : ℕ) = -1) (k : ℕ) :
    u ^ (2 * k + 1) =
      (-1 : ℂ) ^ (k / 2) * (if Even k then u else -(starRingEnd ℂ) u) := by
  have hn : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : (4 : ℕ) ≠ 0)).mp
    simpa only [norm_pow, norm_neg, norm_one, one_pow] using congrArg norm hu
  have hmul := Complex.mul_conj u
  rw [Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one] at hmul
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hn
  have hu₃ : u ^ (3 : ℕ) = -(starRingEnd ℂ) u := by
    apply mul_left_cancel₀ hu₀
    rw [mul_neg, hmul, ← pow_succ', hu]
  by_cases hk : Even k
  · have he : 2 * k + 1 = 4 * (k / 2) + 1 := by
      have hk' := Nat.even_iff.mp hk
      omega
    rw [if_pos hk, he, pow_add, pow_mul, hu, pow_one]
  · have he : 2 * k + 1 = 4 * (k / 2) + 3 := by
      have hk' : k % 2 ≠ 0 := fun h => hk (Nat.even_iff.mpr h)
      omega
    rw [if_neg hk, he, pow_add, pow_mul, hu, hu₃]

private def latticeRowTransform (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun u := (u.1 * a + u.2 * c, u.1 * b + u.2 * d)
  invFun u := (u.1 * d - u.2 * c, -(u.1 * b) + u.2 * a)
  left_inv u := by
    apply Prod.ext <;> dsimp
    · linear_combination u.1 * hdet
    · linear_combination u.2 * hdet
  right_inv u := by
    apply Prod.ext <;> dsimp
    · linear_combination u.1 * hdet
    · linear_combination u.2 * hdet

private noncomputable def weightZeroTerm (w z : ℂ) (u : ℤ × ℤ) : ℂ :=
  if u = 0 then 0 else ((z.im / ‖(u.1 : ℂ) * z + (u.2 : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ w

private noncomputable def weightZeroEisenstein (w z : ℂ) : ℂ :=
  ∑' u : ℤ × ℤ, weightZeroTerm w z u

private theorem weightZeroTerm_transport (w : ℂ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) {z : ℂ}
    (hD : (c : ℂ) * z + (d : ℂ) ≠ 0)
    (him : (slAction a b c d z).im = z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2)
    (u : ℤ × ℤ) : weightZeroTerm w (slAction a b c d z) u =
      weightZeroTerm w z (latticeRowTransform a b c d hdet u) := by
  let D := (c : ℂ) * z + (d : ℂ)
  have hD' : ‖D‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hD)
  have hzero : latticeRowTransform a b c d hdet u = 0 ↔ u = 0 := by
    have h : latticeRowTransform a b c d hdet 0 = 0 := by ext <;> simp [latticeRowTransform]
    calc
      _ ↔ latticeRowTransform a b c d hdet u = latticeRowTransform a b c d hdet 0 := by rw [h]
      _ ↔ u = 0 := (latticeRowTransform a b c d hdet).injective.eq_iff
  have hc : (u.1 : ℂ) * slAction a b c d z + (u.2 : ℂ) =
      ((↑(u.1 * a + u.2 * c) : ℂ) * z + (↑(u.1 * b + u.2 * d) : ℂ)) / D := by
    change (u.1 : ℂ) * (((a : ℂ) * z + ↑b) / D) + ↑u.2 = _
    field_simp [show D ≠ 0 from hD]
    dsimp [D]
    push_cast
    ring
  by_cases hu : u = 0
  · simp only [weightZeroTerm, if_pos hu, if_pos (hzero.mpr hu)]
  · simp only [weightZeroTerm, if_neg hu, if_neg (hzero.not.mpr hu), him, hc, norm_div, div_pow]
    congr 2
    change z.im / ‖D‖ ^ (2 : ℕ) / (_ / ‖D‖ ^ (2 : ℕ)) = _
    rw [div_div_div_cancel_right₀ hD']
    rfl

private theorem weightZeroEisenstein_invariant (w : ℂ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) {z : ℂ}
    (hD : (c : ℂ) * z + (d : ℂ) ≠ 0)
    (him : (slAction a b c d z).im = z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2) :
    weightZeroEisenstein w (slAction a b c d z) = weightZeroEisenstein w z := by
  unfold weightZeroEisenstein
  rw [← (latticeRowTransform a b c d hdet).tsum_eq (weightZeroTerm w z)]
  exact tsum_congr (weightZeroTerm_transport w a b c d hdet hD him)

private theorem weightZeroTerm_norm_summable(w : ℂ) (hw : 1 < w.re)
    (z : UpperHalfPlane) : Summable (fun u : ℤ × ℤ => ‖weightZeroTerm w z u‖) := by
  let e := finTwoArrowEquiv ℤ
  have hb := (EisensteinSeries.summable_one_div_norm_rpow (k := 2 * w.re)
    (by linarith)).mul_left ((z.im ^ w.re) * EisensteinSeries.r z ^ (-(2 * w.re)))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _ ) _ (e.symm.summable_iff.mpr hb)
  intro u
  by_cases hu : u = 0
  · simp only [weightZeroTerm, if_pos hu, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (Real.rpow_nonneg (EisensteinSeries.r_pos z).le _)) (Real.rpow_nonneg (norm_nonneg _) _)
  let v : Fin 2 → ℤ := e.symm u
  have hv : v ≠ 0 := by
    intro he
    apply hu
    have hve : e.symm u = e.symm 0 := by simpa [v, e, finTwoArrowEquiv] using he
    exact e.symm.injective hve
  have hbase := EisensteinSeries.r_mul_max_le z hv
  have hpos : 0 < ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ :=
    (mul_pos (EisensteinSeries.r_pos z) (norm_pos_iff.mpr hv)).trans_le hbase
  have hcoord : v 0 = u.1 ∧ v 1 = u.2 := by simp [v, e]
  change ‖weightZeroTerm w z u‖ ≤
    z.im ^ w.re * EisensteinSeries.r z ^ (-(2 * w.re)) * ‖v‖ ^ (-(2 * w.re))
  have hbound := EisensteinSeries.summand_bound z (show 0 ≤ 2 * w.re by linarith) v
  rw [weightZeroTerm, if_neg hu, ← hcoord.1, ← hcoord.2]
  change ‖((z.im / ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ w‖ ≤ _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos z.im_pos (pow_pos hpos _)),
    Real.div_rpow z.im_pos.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_assoc]
  push_cast
  rw [show (2 : ℝ) * -w.re = -(2 * w.re) by ring]
  exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg z.im_pos.le _)

private noncomputable def gammaKernel (w : ℂ) (r t : ℝ) : ℂ :=
  (t : ℂ) ^ (w - 1) * (Real.exp (-(r * t)) : ℂ)

private theorem gammaKernel_integrable {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (gammaKernel w r) (Ioi 0) := by
  have h := (MellinConvergent.comp_mul_left hr).mpr (gamma_mellin_convergent hw)
  apply h.congr_fun _ measurableSet_Ioi
  intro t ht
  simp [gammaKernel, Complex.ofReal_exp, Complex.ofReal_neg, smul_eq_mul]

private theorem gammaKernel_norm_eq {w : ℂ} {r t : ℝ} (ht : 0 < t) :
    (‖gammaKernel w r t‖ : ℂ) = gammaKernel (w.re : ℂ) r t := by
  rw [gammaKernel, gammaKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.ofReal_mul,
    Complex.ofReal_cpow ht.le]
  simp [Complex.sub_re]

private theorem gammaKernel_integral {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi 0, gammaKernel w r t) = ((r⁻¹ : ℝ) : ℂ) ^ w * Complex.Gamma w := by
  simpa only [gammaKernel, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    one_div, Complex.ofReal_inv] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hr

private noncomputable def heatRate (x y : ℝ) (c d : ℤ) : ℝ :=
  Real.pi * ((c : ℝ) ^ 2 * y + ((c : ℝ) * x + d) ^ 2 / y)

private theorem heatRate_pos {x y : ℝ} (hy : 0 < y) {c d : ℤ} (hu : (c,d) ≠ 0) :
    0 < heatRate x y c d := by
  unfold heatRate
  by_cases hc : c = 0
  · subst c
    have hd : d ≠ 0 := by simpa using hu
    simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add]
    exact mul_pos Real.pi_pos (div_pos (sq_pos_of_ne_zero (by exact_mod_cast hd)) hy)
  · exact mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hc)) hy) (by positivity))

private noncomputable def latticeHeat (w : ℂ) (x y : ℝ) (u : ℤ × ℤ) (t : ℝ) : ℂ :=
  if u = 0 then 0 else gammaKernel w (heatRate x y u.1 u.2) t

private theorem latticeHeat_integrable {w : ℂ} (hw : 0 < w.re) {x y : ℝ} (hy : 0 < y)
    (u : ℤ × ℤ) : IntegrableOn (latticeHeat w x y u) (Ioi 0) := by
  by_cases hu : u = 0
  · have he : latticeHeat w x y u = 0 := funext fun t => by simp [latticeHeat, hu]
    rw [he]
    exact integrableOn_zero
  · have he : latticeHeat w x y u = gammaKernel w (heatRate x y u.1 u.2) := funext fun t => by simp [latticeHeat, hu]
    rw [he]
    exact gammaKernel_integrable hw (heatRate_pos hy hu)

private theorem latticeHeat_integral {w : ℂ} (hw : 0 < w.re) {x y : ℝ} (hy : 0 < y)
    (u : ℤ × ℤ) :
    (∫ t in Ioi 0, latticeHeat w x y u t) =
      ((Real.pi : ℂ) ^ (-w) * Complex.Gamma w) *
        weightZeroTerm w ((x : ℂ) + (y : ℂ) * Complex.I) u := by
  by_cases hu : u = 0
  · simp [latticeHeat, weightZeroTerm, hu]
  · obtain ⟨c,d⟩ := u
    have hcd : (c,d) ≠ (0,0) := hu
    simpa only [latticeHeat, if_neg hu, heatRate, gammaKernel, weightZeroTerm,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using
      (weightZero_schwinger hw c d hcd x hy).symm

private theorem latticeHeat_norm_integral {w : ℂ} (hw : 0 < w.re) {x y : ℝ} (hy : 0 < y)
    (u : ℤ × ℤ) :
    (∫ t in Ioi 0, ‖latticeHeat w x y u t‖) =
      ‖((Real.pi : ℂ) ^ (-(w.re : ℂ)) * Complex.Gamma (w.re : ℂ)) *
        weightZeroTerm (w.re : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) u‖ := by
  have hr : 0 < (w.re : ℂ).re := by simpa using hw
  rw [← latticeHeat_integral hr hy u]
  have heq : (∫ t in Ioi (0 : ℝ), (‖latticeHeat w x y u t‖ : ℂ)) =
      ∫ t in Ioi (0 : ℝ), latticeHeat (w.re : ℂ) x y u t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    by_cases hu : u = 0
    · simp [latticeHeat, hu]
    · simp only [latticeHeat, if_neg hu]
      exact gammaKernel_norm_eq ht
  rw [← heq, integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg (fun _ => norm_nonneg _)

private theorem norm_latticeHeat {w : ℂ} {x y : ℝ} (u : ℤ × ℤ) {t : ℝ} (ht : 0 < t) :
    (‖latticeHeat w x y u t‖ : ℂ) = latticeHeat (w.re : ℂ) x y u t := by
  by_cases hu : u = 0
  · simp [latticeHeat, hu]
  · simp only [latticeHeat, if_neg hu]
    exact gammaKernel_norm_eq ht

private theorem latticeHeat_lintegral_finite (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : (∑' u : ℤ × ℤ, ∫⁻ t in Ioi 0, ‖latticeHeat w x y u t‖ₑ) ≠ ∞ := by
  have hwi : 0 < w.re := by linarith
  have h := weightZeroTerm_norm_summable (w.re : ℂ) (by simpa using hw)
    (⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩ : UpperHalfPlane)
  let b := (Real.pi : ℂ) ^ (-(w.re : ℂ)) * Complex.Gamma (w.re : ℂ)
  have hs := (h.mul_left ‖b‖).tsum_ofReal_ne_top
  suffices (∑' u : ℤ × ℤ, ENNReal.ofReal (‖b‖ * ‖weightZeroTerm (w.re : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) u‖)) =
        (∑' u : ℤ × ℤ, ∫⁻ t in Ioi 0, ‖latticeHeat w x y u t‖ₑ) by
    rwa [← this]
  apply tsum_congr
  intro u
  rw [← ofReal_integral_norm_eq_lintegral_enorm (latticeHeat_integrable hwi hy u),
    latticeHeat_norm_integral hwi hy]
  simp only [b, norm_mul]

private noncomputable def modeHeat (v : ℂ) (y : ℝ) (c n : ℤ) (t : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * weightZeroMode v y c n t

private theorem modeHeat_integrable (v : ℂ) (hv : 0 < v.re) {y : ℝ} (hy : 0 < y)
    (c n : ℤ) (hc : c ≠ 0) : IntegrableOn (modeHeat v y c n) (Ioi 0) := by
  let r := Real.pi * y * (c : ℝ) ^ 2
  have hr : 0 < r := mul_pos (mul_pos Real.pi_pos hy)
    (sq_pos_of_ne_zero (by exact_mod_cast hc))
  apply Integrable.mono' ((gammaKernel_integrable hv hr).const_mul (Real.sqrt y : ℂ)).norm
  · apply Measurable.aestronglyMeasurable
    unfold modeHeat weightZeroMode
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    simp only [modeHeat, weightZeroMode, gammaKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg y), Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg y)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp [r]
    have hn : 0 ≤ Real.pi * y * ((n : ℝ) ^ 2 / t) := by positivity
    nlinarith only [hn]

private theorem norm_modeHeat (v : ℂ) (y : ℝ) (c n : ℤ) {t : ℝ} (ht : 0 < t) :
    (‖modeHeat v y c n t‖ : ℂ) = modeHeat (v.re : ℂ) y c n t := by
  rw [modeHeat, modeHeat, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg y), Complex.ofReal_mul]
  simp only [weightZeroMode, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.ofReal_mul,
    Complex.ofReal_cpow ht.le, Complex.sub_re, Complex.one_re, Complex.ofReal_sub,
    Complex.ofReal_one]

private theorem latticeHeat_row_poisson (w : ℂ) (x : ℝ) {y t : ℝ} (hy : 0 < y)
    (ht : 0 < t) (c : ℤ) (hc : c ≠ 0) :
    (∑' d : ℤ, latticeHeat w x y (c,d) t) =
      ∑' n : ℤ, modeHeat (w - 1 / 2) y c n t * char n ((c : ℝ) * x) := by
  let A := t / y
  let u := (c : ℝ) * x
  let L := (t : ℂ) ^ (w - 1) * (Real.exp (-(Real.pi * (c : ℝ) ^ 2 * y * t)) : ℂ)
  have hA : 0 < A := div_pos ht hy
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hleft (d : ℤ) : latticeHeat w x y (c,d) t = L * gaussian A (u + d) := by
    have hcd : (c,d) ≠ 0 := fun h => hc (congrArg Prod.fst h)
    rw [latticeHeat, if_neg hcd, gammaKernel, heatRate]
    rw [show -(Real.pi * ((c : ℝ) ^ 2 * y + ((c : ℝ) * x + d) ^ 2 / y) * t) =
      -(Real.pi * (c : ℝ) ^ 2 * y * t) + -(Real.pi * A * (u + d) ^ 2) by
        dsimp [A,u]; ring]
    simp only [L, Real.exp_add, Complex.ofReal_mul, mul_assoc]
    congr 2
    rw [gaussian, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hp : L * (1 / (A : ℂ) ^ (1 / 2 : ℂ)) =
      (Real.sqrt y : ℂ) * (t : ℂ) ^ (w - 1 / 2 - 1) *
        (Real.exp (-(Real.pi * (c : ℝ) ^ 2 * y * t)) : ℂ) := by
    have hpow : (A : ℂ) ^ (1 / 2 : ℂ) =
        (t : ℂ) ^ (1 / 2 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ) := by
      exact_mod_cast Complex.div_cpow_ofReal_nonneg ht.le hy.le (r := 1 / 2)
    have hs : (y : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt y : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
      norm_num
    have hsub : (t : ℂ) ^ (w - 1 / 2 - 1) =
        (t : ℂ) ^ (w - 1) / (t : ℂ) ^ (1 / 2 : ℂ) := by
      rw [show w - 1 / 2 - 1 = (w - 1) - 1 / 2 by ring, Complex.cpow_sub _ _ h0]
    rw [hpow, hs, hsub]
    dsimp [L]
    simp only [one_div, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp_rw [hleft]
  rw [tsum_mul_left, gaussian_periodization hA u, ← mul_assoc, hp, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : gaussian (1 / A) (n : ℝ) = (Real.exp (-(Real.pi * y * ((n : ℝ) ^ 2 / t))) : ℂ) := by
    rw [gaussian, Complex.ofReal_exp]
    congr 1
    dsimp [A]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr hy.ne']
  rw [he, modeHeat, weightZeroMode]
  have hsum :
      -(Real.pi * (c : ℝ) ^ 2 * y * t) + -(Real.pi * y * ((n : ℝ) ^ 2 / t)) =
        -(Real.pi * y * ((c : ℝ) ^ 2 * t + (n : ℝ) ^ 2 / t)) := by ring
  rw [← hsum, Real.exp_add, Complex.ofReal_mul]
  ring

private theorem re_tsum_norm_row {f : ℤ → ℂ} (hf : Summable (fun n => ‖f n‖))
    (h : ∀ n, (‖f n‖ : ℂ) = f n) :
    (∑' n : ℤ, ‖f n‖ₑ) = ENNReal.ofReal (∑' n : ℤ, f n).re := by
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (f n)) hf,
    Complex.re_tsum hf.of_norm]
  congr 1
  exact tsum_congr fun n => by simpa using congrArg Complex.re (h n)

private theorem latticeHeat_row_enorm (w : ℂ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (c : ℤ) (hc : c ≠ 0) :
    (∑' n : ℤ, ‖modeHeat (w - 1 / 2) y c n t‖ₑ) =
      ∑' d : ℤ, ‖latticeHeat w 0 y (c,d) t‖ₑ := by
  let v := w - 1 / 2
  have hl (d : ℤ) := norm_latticeHeat (w := w) (x := 0) (y := y) (c,d) ht
  have hm (n : ℤ) := norm_modeHeat v y c n ht
  have hr : (v.re : ℂ) = (w.re : ℂ) - 1 / 2 := by simp [v, Complex.div_re]
  have hl' (d : ℤ) : ‖latticeHeat w 0 y (c,d) t‖ₑ = ‖latticeHeat (w.re : ℂ) 0 y (c,d) t‖ₑ := by
    calc
      _ = ENNReal.ofReal ‖latticeHeat w 0 y (c,d) t‖ := (ofReal_norm _).symm
      _ = _ := by rw [← hl, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hm' (n : ℤ) : ‖modeHeat v y c n t‖ₑ = ‖modeHeat (w.re - (1 / 2 : ℂ)) y c n t‖ₑ := by
    calc
      _ = ENNReal.ofReal ‖modeHeat v y c n t‖ := (ofReal_norm _).symm
      _ = _ := by rw [← hr, ← hm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [tsum_congr hl', tsum_congr hm']
  have hln : Summable (fun d : ℤ => ‖latticeHeat (w.re : ℂ) 0 y (c,d) t‖) := by
    have hs := (summable_gaussian_int (div_pos ht hy)).mul_left
      (‖(t : ℂ) ^ ((w.re : ℂ) - 1) * (Real.exp (-(Real.pi * (c : ℝ) ^ 2 * y * t)) : ℂ)‖)
    apply hs.congr
    intro d
    rw [← norm_mul]
    congr 1
    have hcd : (c,d) ≠ 0 := fun h => hc (congrArg Prod.fst h)
    rw [latticeHeat, if_neg hcd, gammaKernel, heatRate, gaussian]
    simp only [Prod.fst, Prod.snd, mul_zero, zero_add, Complex.ofReal_exp, ← Complex.exp_add,
      mul_assoc]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
    <;> ring
  have hmn : Summable (fun n : ℤ => ‖modeHeat (w.re - (1 / 2 : ℂ)) y c n t‖) := by
    have hs := (summable_gaussian_int (div_pos hy ht)).mul_left
      (‖(Real.sqrt y : ℂ) * (t : ℂ) ^ ((w.re : ℂ) - 1 / 2 - 1) *
        (Real.exp (-(Real.pi * y * ((c : ℝ) ^ 2 * t))) : ℂ)‖)
    apply hs.congr
    intro n
    rw [← norm_mul]
    congr 1
    rw [modeHeat, weightZeroMode, gaussian]
    simp only [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    <;> ring
  have hlp (d : ℤ) :
      (‖latticeHeat (w.re : ℂ) 0 y (c,d) t‖ : ℂ) = latticeHeat (w.re : ℂ) 0 y (c,d) t := by
    simpa only [Complex.ofReal_re] using norm_latticeHeat (w := (w.re : ℂ)) (x := 0) (y := y) (c,d) ht
  have hmp (n : ℤ) :
      (‖modeHeat ((w.re : ℂ) - 1 / 2) y c n t‖ : ℂ) =
        modeHeat ((w.re : ℂ) - 1 / 2) y c n t := by
    rw [← hr]
    simpa only [Complex.ofReal_re] using norm_modeHeat (v.re : ℂ) y c n ht
  rw [re_tsum_norm_row hln hlp, re_tsum_norm_row hmn hmp]
  have h := latticeHeat_row_poisson (w.re : ℂ) 0 hy ht c hc
  simpa [char] using congrArg (fun z : ℂ => ENNReal.ofReal z.re) h.symm

private noncomputable def transformedHeat (w : ℂ) (x y : ℝ) (u : ℤ × ℤ) (t : ℝ) : ℂ :=
  if u.1 = 0 then latticeHeat w x y u t
  else modeHeat (w - 1 / 2) y u.1 u.2 t * char u.2 ((u.1 : ℝ) * x)

private theorem transformedHeat_integrable {w : ℂ} (hw : 1 < w.re) {x y : ℝ} (hy : 0 < y)
    (u : ℤ × ℤ) : IntegrableOn (transformedHeat w x y u) (Ioi 0) := by
  by_cases hc : u.1 = 0
  · have he : transformedHeat w x y u = latticeHeat w x y u := funext fun _ => if_pos hc
    rw [he]
    exact latticeHeat_integrable (by linarith) hy u
  · have he : transformedHeat w x y u = fun t =>
        modeHeat (w - 1 / 2) y u.1 u.2 t * char u.2 ((u.1 : ℝ) * x) :=
      funext fun _ => if_neg hc
    rw [he]
    apply Integrable.mul_const
    apply modeHeat_integrable _ _ hy _ _ hc
    have hh : (w - 1 / 2).re = w.re - 1 / 2 := by simp [Complex.div_re]
    linarith

private theorem transformedHeat_lintegral_finite (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : (∑' u : ℤ × ℤ, ∫⁻ t in Ioi 0, ‖transformedHeat w x y u t‖ₑ) ≠ ∞ := by
  have hwi : 0 < w.re := by linarith
  have h := latticeHeat_lintegral_finite w hw 0 hy
  rw [ENNReal.tsum_prod'] at h ⊢
  refine fun htop => h ((tsum_congr fun c => ?_).trans htop)
  rw [← lintegral_tsum (fun d => (latticeHeat_integrable hwi hy (c,d)).aestronglyMeasurable.enorm),
    ← lintegral_tsum (fun n => (transformedHeat_integrable (x := x) hw hy (c,n)).aestronglyMeasurable.enorm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases hc : c = 0
  · subst c
    simp [transformedHeat, latticeHeat, heatRate]
  · simp only [transformedHeat, Prod.fst, Prod.snd, if_neg hc, enorm_mul]
    have hchar (n : ℤ) : ‖char n ((c : ℝ) * x)‖ₑ = 1 := by rw [← ofReal_norm, char_norm]; simp
    simp only [hchar, mul_one]
    exact (latticeHeat_row_enorm w hy ht c hc).symm

private theorem weightZeroEisenstein_poisson (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    ((Real.pi : ℂ) ^ (-w) * Complex.Gamma w) *
        weightZeroEisenstein w ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∑' u : ℤ × ℤ, ∫ t in Ioi 0, transformedHeat w x y u t := by
  have hwi : 0 < w.re := by linarith
  have hl := latticeHeat_lintegral_finite w hw x hy
  have hm := transformedHeat_lintegral_finite w hw x hy
  have hln := fun u => (latticeHeat_integrable (x := x) hwi hy u).aestronglyMeasurable
  have hmn := fun u => (transformedHeat_integrable (x := x) hw hy u).aestronglyMeasurable
  rw [← integral_tsum hmn hm, weightZeroEisenstein, ← tsum_mul_left]
  simp_rw [← latticeHeat_integral hwi hy]
  rw [← integral_tsum hln hl]
  apply integral_congr_ae
  have hsum {F : ℤ × ℤ → ℝ → ℂ} (hF : ∀ u, AEMeasurable (fun t => ‖F u t‖ₑ) (volume.restrict (Ioi 0)))
      (h : (∑' u, ∫⁻ t in Ioi 0, ‖F u t‖ₑ) ≠ ∞) :
      ∀ᵐ t ∂volume.restrict (Ioi 0), Summable (fun u => ‖F u t‖) := by
    have hh : (∫⁻ t in Ioi 0, ∑' u, ‖F u t‖ₑ) ≠ ∞ := by rwa [lintegral_tsum hF]
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hF) hh] with t hlt
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun u => ‖F u t‖₊)).mp hlt.ne
  filter_upwards [hsum (fun u => (hln u).enorm) hl, hsum (fun u => (hmn u).enorm) hm,
    ae_restrict_mem measurableSet_Ioi] with t hls hms ht
  rw [hls.of_norm.tsum_prod, hms.of_norm.tsum_prod]
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · simp [transformedHeat,hc]
  · simpa only [transformedHeat, Prod.fst, Prod.snd, if_neg hc] using latticeHeat_row_poisson w x hy ht c hc

private theorem transformedHeat_integral_norm_summable (w : ℂ) (hw : 1 < w.re) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun u : ℤ × ℤ => ‖∫ t in Ioi 0, transformedHeat w x y u t‖) := by
  apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun u => ‖∫ t in Ioi 0, transformedHeat w x y u t‖₊)).mp
  exact ((ENNReal.tsum_le_tsum fun u => enorm_integral_le_lintegral_enorm (transformedHeat w x y u)).trans_lt
    (transformedHeat_lintegral_finite w hw x hy).lt_top).ne

private theorem transformedHeat_neg (w : ℂ) (x y : ℝ) (c n : ℤ) (t : ℝ) :
    transformedHeat w x y (-c,-n) t = transformedHeat w x y (c,n) t := by
  by_cases hc : c = 0
  · subst c
    simp [transformedHeat, latticeHeat, heatRate]
  · have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
    simp only [transformedHeat, Prod.fst, Prod.snd, if_neg hc, if_neg hc', modeHeat,
      weightZeroMode, Int.cast_neg, neg_sq, char, neg_mul, Complex.ofReal_neg, mul_neg, neg_neg]

private theorem completedZeta_pnat {v : ℂ} (hv : 1 < (2 * v).re) :
    completedRiemannZeta (2 * v) =
      ((Real.pi : ℂ) ^ (-v) * Complex.Gamma v) *
        ∑' n : ℕ+, 1 / ((n : ℕ) : ℂ) ^ (2 * v) := by
  rw [completedZeta_eq_tsum_of_one_lt_re hv, show (2 * v) / 2 = v by ring,
    show -(2 * v) / 2 = -v by ring]
  congr 1
  rw [← tsum_zero_pnat_eq_tsum_nat (Complex.summable_one_div_nat_cpow.mpr hv),
    Nat.cast_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hv), div_zero, zero_add]

private theorem transformedHeat_integral_axis_left (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    (∑' n : ℤ, ∫ t in Ioi 0, transformedHeat w x y (0,n) t) =
      2 * ((y : ℂ) ^ w * completedRiemannZeta (2 * w)) := by
  let f (n : ℤ) := ∫ t in Ioi (0 : ℝ), transformedHeat w x y (0,n) t
  have hs := (transformedHeat_integral_norm_summable w hw x hy).of_norm.prod_factor (0 : ℤ)
  have heven : Function.Even f := by
    intro n
    unfold f
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simpa only [neg_zero] using transformedHeat_neg w x y 0 n t
  have hzero : f 0 = 0 := by simp [f, transformedHeat, latticeHeat]
  change (∑' n, f n) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (show Summable f from hs),
    hzero, zero_add, nsmul_eq_mul]
  congr 1
  rw [completedZeta_pnat (by simp [Complex.mul_re]; linarith), ← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast n.pos
  have hn' : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hnz : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have h0n : ((0 : ℤ),(n : ℤ)) ≠ 0 := fun h => hn.ne' (congrArg Prod.snd h)
  change (∫ t in Ioi 0, latticeHeat w x y (0,(n : ℤ)) t) = _
  rw [latticeHeat_integral (by linarith) hy, weightZeroTerm]
  simp only [if_neg h0n]
  simp only [Prod.fst, Prod.snd, Int.cast_zero, zero_mul, zero_add,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, Complex.ofReal_zero, Int.cast_natCast]
  rw [norm_natCast, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le (by positivity),
    Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul]
  norm_num
  ring

private theorem transformedHeat_integral_axis_right (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    (∑' c : ℕ+, ∫ t in Ioi 0, transformedHeat w x y ((c : ℤ),0) t) =
      (y : ℂ) ^ (1 - w) * completedRiemannZeta (2 * w - 1) := by
  let v := w - 1 / 2
  have hv : 0 < v.re := by
    change (0 : ℝ) < (w - 1 / 2).re
    rw [Complex.sub_re, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num [Complex.div_re]]
    linarith
  have hv₂ : 1 < (2 * v).re := by
    have h : (2 * v).re = 2 * w.re - 1 := by simp [v, Complex.mul_re, Complex.sub_re, Complex.div_re]; ring
    linarith
  rw [show 2 * w - 1 = 2 * v by dsimp [v]; ring, completedZeta_pnat hv₂, ← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro c
  have hc : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast c.pos.ne'
  let r := Real.pi * y * ((c : ℕ) : ℝ) ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hh : (y : ℂ) ^ (1 - w) = (Real.sqrt y : ℂ) * ((y : ℂ) ^ v)⁻¹ := by
    have h : (y : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt y : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
      norm_num
    rw [show 1 - w = 1 / 2 - v by dsimp [v]; ring,
      Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), h, div_eq_mul_inv]
  simp only [transformedHeat, Prod.fst, Prod.snd, if_neg hc', char, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, modeHeat]
  rw [integral_const_mul]
  have he : (∫ t in Ioi 0, weightZeroMode v y (c : ℤ) 0 t) = ∫ t in Ioi 0, gammaKernel v r t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [weightZeroMode, gammaKernel, Int.cast_natCast, Int.cast_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide),
      zero_div, add_zero]
    dsimp [r]
    ring_nf
  rw [he, gammaKernel_integral hv hr, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr.le,
    hh]
  simp only [r]
  rw [Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg Real.pi_pos.le hy.le) (by positivity),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hy.le,
    Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_neg, one_div]
  simp only [mul_inv_rev]
  norm_num
  ring

private noncomputable def positiveModes (v : ℂ) (x y : ℝ) (c n : ℕ+) : ℂ :=
  (((n : ℕ) : ℂ) / ((c : ℕ) : ℂ)) ^ v *
    ((Real.exp (2 * Real.pi * (((c : ℕ) : ℝ) * ((n : ℕ) : ℝ) * y)) : ℂ) *
      archProfile v (((c : ℕ) : ℝ) * ((n : ℕ) : ℝ) * y)) *
    (char ((c : ℤ) * (n : ℤ)) x + char (-((c : ℤ) * (n : ℤ))) x)

private theorem transformedHeat_integral_modes (w : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y)
    (c n : ℕ+) :
    (∫ t in Ioi 0, transformedHeat w x y ((c : ℤ),(n : ℤ)) t) +
        (∫ t in Ioi 0, transformedHeat w x y ((c : ℤ),-(n : ℤ)) t) =
      (Real.sqrt y : ℂ) * positiveModes (w - 1 / 2) x y c n := by
  have hc : (c : ℤ) ≠ 0 := by exact_mod_cast c.pos.ne'
  have hcp : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
  have hnp : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hchar (m : ℤ) : char m ((c : ℝ) * x) = char ((c : ℤ) * m) x := by
    unfold char
    push_cast
    congr 1
    ring
  have hmode : weightZeroMode (w - 1 / 2) y (c : ℝ) (-(n : ℝ)) =
      weightZeroMode (w - 1 / 2) y (c : ℝ) (n : ℝ) := by
    funext t
    simp only [weightZeroMode, Int.cast_neg, neg_sq]
  simp only [transformedHeat, Prod.fst, Prod.snd, if_neg hc, integral_mul_const, hchar,
    mul_neg, modeHeat, integral_const_mul, Int.cast_natCast]
  simp only [Int.cast_neg, Int.cast_natCast, hmode]
  rw [weightZeroMode_integral _ _ hcp hnp]
  simp only [positiveModes, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private theorem positiveModes_tsum (v : ℂ) (x y : ℝ)
    (hs : Summable (fun p : ℕ+ × ℕ+ => positiveModes v x y p.1 p.2)) :
    (∑' c : ℕ+, ∑' n : ℕ+, positiveModes v x y c n) = weightZeroNonconstant v x y := by
  have heq : weightZeroNonconstant v x y =
      ∑' m : ℕ+, weightZeroFourierTerm v x y (m.val - 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m => weightZeroFourierTerm v x y (m - 1))]
    simp [weightZeroNonconstant]
  rw [← hs.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq, heq]
  have hh : Summable (fun p : Σ n : ℕ+, (n : ℕ).divisorsAntidiagonal =>
      positiveModes v x y (sigmaAntidiagonalEquivProd p).1 (sigmaAntidiagonalEquivProd p).2) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  rw [hh.tsum_sigma]
  apply tsum_congr
  intro m
  have he (u : (m : ℕ).divisorsAntidiagonal) :
      positiveModes v x y (sigmaAntidiagonalEquivProd ⟨m,u⟩).1
        (sigmaAntidiagonalEquivProd ⟨m,u⟩).2 =
      ((u.1.2 : ℂ) / (u.1.1 : ℂ)) ^ v *
      (((Real.exp (2 * Real.pi * ((m : ℕ) : ℝ) * y) : ℝ) : ℂ) * archProfile v (((m : ℕ) : ℝ) * y)) *
      (char (m : ℤ) x + char (-(m : ℤ)) x) := by
    have h := (Nat.mem_divisorsAntidiagonal.mp u.2).1
    have hR : ((u.1.1 : ℝ) * (u.1.2 : ℝ)) = ((m : ℕ) : ℝ) := by exact_mod_cast h
    have hZ : ((u.1.1 : ℤ) * (u.1.2 : ℤ)) = (m : ℤ) := by exact_mod_cast h
    simp only [positiveModes, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
      Equiv.coe_fn_mk, PNat.mk_coe, hR, hZ]
    congr 2
    ring
  simp_rw [he]
  simp only [tsum_fintype, Finset.univ_eq_attach]
  rw [(m : ℕ).divisorsAntidiagonal.sum_attach
    (fun u : ℕ × ℕ => ((u.2 : ℂ) / (u.1 : ℂ)) ^ v *
      (((Real.exp (2 * Real.pi * ((m : ℕ) : ℝ) * y) : ℝ) : ℂ) * archProfile v (((m : ℕ) : ℝ) * y)) *
      (char (m : ℤ) x + char (-(m : ℤ)) x))]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (fun c n : ℕ => ((n : ℂ) / (c : ℂ)) ^ v), divisor_modes_eq]
  unfold weightZeroFourierTerm
  have hj : m.val - 1 + 1 = m.val := by have := m.pos; omega
  simp only [hj]
  congr 2
  ring

private theorem weightZeroEisenstein_fourier (w : ℂ) (hw : 1 < w.re) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    ((Real.pi : ℂ) ^ (-w) * Complex.Gamma w) *
        weightZeroEisenstein w ((x : ℂ) + (y : ℂ) * Complex.I) =
      2 * ((y : ℂ) ^ w * completedRiemannZeta (2 * w) +
        (y : ℂ) ^ (1 - w) * completedRiemannZeta (2 * w - 1) +
        (Real.sqrt y : ℂ) * weightZeroNonconstant (w - 1 / 2) x y) := by
  let f (c n : ℤ) := ∫ t in Ioi 0, transformedHeat w x y (c,n) t
  let v := w - 1 / 2
  let j : ℕ+ → ℤ := fun n => (n : ℤ)
  have hj : Function.Injective j := by
    intro a b h
    exact PNat.coe_injective (Int.ofNat_inj.mp h)
  have hf := (transformedHeat_integral_norm_summable w hw x hy).of_norm
  have hrow : Summable (fun c : ℤ => ∑' n : ℤ, f c n) := hf.prod
  have hneg (c n : ℤ) : f (-c) (-n) = f c n := by simp [f, transformedHeat_neg]
  have heven : Function.Even (fun c : ℤ => ∑' n : ℤ, f c n) := by
    intro c
    change (∑' n : ℤ, f (-c) n) = ∑' n : ℤ, f c n
    rw [← tsum_comp_neg (f := f (-c))]
    exact tsum_congr fun n => hneg c n
  have hroweq (c : ℕ+) :
      (∑' n : ℤ, f (j c) n) =
        f (j c) 0 + ∑' n : ℕ+, (Real.sqrt y : ℂ) * positiveModes v x y c n := by
    have h := hf.prod_factor (j c)
    have hpos : Summable (fun n : ℕ+ => f (j c) (j n)) := h.comp_injective hj
    have hneg' : Summable (fun n : ℕ+ => f (j c) (-(j n))) :=
      h.comp_injective (neg_injective.comp hj)
    rw [tsum_int_eq_zero_add_tsum_pnat h, add_assoc, ← hpos.tsum_add hneg']
    congr 1
    exact tsum_congr (transformedHeat_integral_modes w x hy c)
  have hP : Summable (fun p : ℕ+ × ℕ+ => positiveModes v x y p.1 p.2) := by
    have h₁ : Summable (fun p : ℕ+ × ℕ+ => f (j p.1) (j p.2)) :=
      hf.comp_injective (Prod.map_injective.mpr ⟨hj, hj⟩)
    have h₂ : Summable (fun p : ℕ+ × ℕ+ => f (j p.1) (-(j p.2))) :=
      hf.comp_injective (Prod.map_injective.mpr ⟨hj, neg_injective.comp hj⟩)
    have he := (h₁.add h₂).congr (fun p => transformedHeat_integral_modes w x hy p.1 p.2)
    have hsqrt : (Real.sqrt y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hy).ne'
    exact (he.mul_left (Real.sqrt y : ℂ)⁻¹).congr (fun p => by rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul])
  have haxis : Summable (fun c : ℕ+ => f (j c) 0) :=
    (hf.prod_symm.prod_factor (0 : ℤ)).comp_injective hj
  have hdouble : Summable (fun c : ℕ+ => ∑' n : ℕ+, (Real.sqrt y : ℂ) * positiveModes v x y c n) :=
    (hP.mul_left (Real.sqrt y : ℂ)).prod
  rw [weightZeroEisenstein_poisson w hw x hy]
  change (∑' u : ℤ × ℤ, f u.1 u.2) = _
  rw [hf.tsum_prod, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hrow, nsmul_eq_mul]
  change (∑' n : ℤ, f 0 n) + 2 * (∑' c : ℕ+, ∑' n : ℤ, f (j c) n) = _
  simp_rw [hroweq]
  rw [haxis.tsum_add hdouble]
  change (∑' n : ℤ, ∫ t in Ioi 0, transformedHeat w x y (0,n) t) +
      2 * ((∑' c : ℕ+, ∫ t in Ioi 0, transformedHeat w x y ((c : ℤ),0) t) +
        ∑' c : ℕ+, ∑' n : ℕ+, (Real.sqrt y : ℂ) * positiveModes v x y c n) = _
  rw [transformedHeat_integral_axis_left w hw x hy, transformedHeat_integral_axis_right w hw x hy]
  simp_rw [tsum_mul_left]
  rw [positiveModes_tsum v x y hP]
  ring

private noncomputable def weightZeroFourierReg (w : ℂ) (x y : ℝ) : ℂ :=
  weightZeroConstantReg y w + (Real.sqrt y : ℂ) * weightZeroNonconstant (w - 1 / 2) x y

private theorem weightZeroFourierReg_analytic (x : ℝ) {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun w : ℂ => weightZeroFourierReg w x y) univ := by
  intro w hw
  have hc := weightZeroConstantReg_analytic hy w hw
  have hs : AnalyticAt ℂ (fun w => w - 1 / 2) w := analyticAt_id.sub analyticAt_const
  have hf := weightZeroNonconstant_analytic x hy (w - 1 / 2) (mem_univ _)
  have hh : AnalyticAt ℂ (fun w => weightZeroNonconstant (w - 1 / 2) x y) w :=
    AnalyticAt.comp (f := fun u : ℂ => u - 1 / 2)
      (g := fun u : ℂ => weightZeroNonconstant u x y) hf hs
  exact hc.add (analyticAt_const.mul hh)

private theorem weightZeroFourierReg_invariant (w : ℂ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    weightZeroFourierReg w (slAction a b c d z).re (slAction a b c d z).im =
      weightZeroFourierReg w z.re z.im := by
  let z' := slAction a b c d z
  have hD := slash_denom_ne_zero a b c d hdet hz
  have him := slAction_im a b c d hdet hz
  have hz' : 0 < z'.im := by change 0 < (slAction a b c d z).im; rw [him]; positivity
  have he (u : ℂ) (hu : 1 < u.re) (q : ℂ) (hq : 0 < q.im) :
      weightZeroFourierReg u q.re q.im =
        ((Real.pi : ℂ) ^ (-u) * Complex.Gamma u) * weightZeroEisenstein u q / 2 +
          1 / (2 * u) - 1 / (2 * (u - 1)) := by
    have h := weightZeroEisenstein_fourier u hu q.re hq
    rw [Complex.re_add_im] at h
    have hconst := weightZeroConstantReg_eq q.im (w := u) (by intro heq; norm_num [heq] at hu)
      (by intro heq; norm_num [heq] at hu) (by intro heq; rw [heq] at hu; norm_num [Complex.div_re] at hu)
    unfold weightZeroFourierReg
    rw [h, hconst]
    ring
  have h₁ := weightZeroFourierReg_analytic z'.re hz'
  have h₂ := weightZeroFourierReg_analytic z.re hz
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ (mem_univ (2 : ℂ)) _ (mem_univ _)
  have hm : ∀ᶠ u : ℂ in 𝓝 (2 : ℂ), 1 < u.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hm] with u hu
  rw [he u hu z' hz', he u hu z hz, weightZeroEisenstein_invariant u a b c d hdet hD him]

private theorem cform_gauss_action {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ))
    {z : ℂ} (hz : 0 < z.im) :
    f (slAction a b c d z) =
      f z * ((quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) *
        ((((c : ℂ) * z + (d : ℂ)) / Complex.I) ^ (1 / 2 : ℂ))) ^ (2 * k + 1) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  let Q (w : ℂ) := ((c : ℂ) * w + (d : ℂ)) / Complex.I
  let g := quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)
  let F := f ∘ slAction a b c d
  let G (w : ℂ) := f w * (g * Q w ^ (1 / 2 : ℂ)) ^ (2 * k + 1)
  have hD (w : ℂ) (hw : w ∈ U) : (c : ℂ) * w + (d : ℂ) ≠ 0 := by
    simpa using slash_denom_ne_zero a b (c : ℤ) d hdet hw
  have hQ (w : ℂ) (hw : w ∈ U) : Q w ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    have hcr : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
    simpa [Q, Complex.div_I, Complex.mul_im] using mul_pos hcr (show 0 < w.im from hw)
  have hFa : AnalyticOnNhd ℂ F U := by
    intro w hw
    have ha : AnalyticAt ℂ (slAction a b c d) w := by
      unfold slAction
      push_cast
      exact (by fun_prop : AnalyticAt ℂ (fun v : ℂ => (a : ℂ) * v + (b : ℂ)) w).div
        (by fun_prop) (hD w hw)
    have hp : 0 < (slAction a b c d w).im := by
      have h := slAction_im a b (c : ℤ) d hdet hw
      push_cast at h
      rw [h]
      exact div_pos hw (pow_pos (norm_pos_iff.mpr (hD w hw)) _)
    exact (hf.1 _ hp).comp ha
  have hGa : AnalyticOnNhd ℂ G U := by
    intro w hw
    have hQa : AnalyticAt ℂ Q w := by unfold Q; fun_prop
    exact (hf.1 _ hw).mul ((analyticAt_const.mul (hQa.cpow analyticAt_const (hQ w hw))).pow _)
  have had : (a : ZMod c) * (d : ZMod c) = 1 := by
    have hmap := congrArg (fun u : ℤ => (u : ZMod c)) hdet
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      sub_zero, Int.cast_one] using hmap
  obtain ⟨w₀, hw₀, hθ₀⟩ := theta_nonzero_somewhere
  have helocal : F =ᶠ[𝓝 w₀] G := by
    filter_upwards [(theta_analytic _ hw₀).continuousAt.eventually_ne hθ₀,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show w₀ ∈ U from hw₀)] with w hθ hw
    have he := hf.2.1 a b (c : ℤ) d hdet hc w hw
    have hθact := theta_gauss_action a b c d hdet hc hw
    rw [quadraticGauss_inverse c (a : ZMod c) (d : ZMod c) had] at hθact
    change theta (slAction a b c d w) = g * Q w ^ (1 / 2 : ℂ) * theta w at hθact
    rw [hθact, mul_pow, ← mul_assoc] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hθ) he
  exact (hFa.eqOn_of_preconnected_of_eventuallyEq hGa
    (convex_halfSpace_im_gt 0).isPreconnected hw₀ helocal) hz

private noncomputable def halfKernel (k : ℕ) (w : ℂ) (y x : ℝ) : ℂ :=
  ((y : ℂ) - (x : ℂ) * Complex.I) ^ (-(w + (k : ℂ) + 1 / 2)) *
    ((y : ℂ) + (x : ℂ) * Complex.I) ^ (-w)

private theorem halfKernel_rewrite (k : ℕ) (w : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    halfKernel k w y x =
      (((y ^ 2 + x ^ 2 : ℝ) : ℂ) ^ w *
        ((((y : ℂ) - (x : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) ^ (2 * k + 1)))⁻¹ := by
  let q : ℂ := (y : ℂ) - (x : ℂ) * Complex.I
  let p : ℂ := (y : ℂ) + (x : ℂ) * Complex.I
  have hq : 0 < q.re := by simpa [q, Complex.mul_re] using hy
  have hp : 0 < p.re := by simpa [p, Complex.mul_re] using hy
  have hq₀ : q ≠ 0 := fun he => by simp [he] at hq
  have hp₀ : p ≠ 0 := fun he => by simp [he] at hp
  have hqp : (q * p) = ((y ^ 2 + x ^ 2 : ℝ) : ℂ) := by
    dsimp only [q, p]
    push_cast
    linear_combination - (x : ℂ) ^ 2 * Complex.I_sq
  have hs :
      (q ^ (1 / 2 : ℂ)) ^ (2 * k + 1 : ℕ) = q ^ ((k : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have hlog : Complex.log (q * p) = Complex.log q + Complex.log p := by
    apply (Complex.log_mul_eq_add_log_iff hq₀ hp₀).mpr
    have hqa := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq))
    have hpa := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
    exact ⟨by linarith [hqa.1, hpa.1], by linarith [hqa.2, hpa.2]⟩
  have hpow : (q * p) ^ w = q ^ w * p ^ w := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq₀ hp₀), hlog,
      Complex.cpow_def_of_ne_zero hq₀, Complex.cpow_def_of_ne_zero hp₀, add_mul, Complex.exp_add]
  change q ^ (-(w + (k : ℂ) + 1 / 2)) * p ^ (-w) = _
  rw [← hqp, hs, hpow, Complex.cpow_neg, Complex.cpow_neg,
    add_assoc, Complex.cpow_add _ _ hq₀]
  simp only [mul_inv_rev]
  ring

private theorem real_scale_cpow {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : q ≠ 0) (w : ℂ) :
    ((r : ℂ) * q) ^ w = (r : ℂ) ^ w * q ^ w := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hq), Complex.log_ofReal_mul hr hq,
    Complex.cpow_def_of_ne_zero hr', Complex.cpow_def_of_ne_zero hq,
    ← Complex.ofReal_log hr.le, add_mul, Complex.exp_add]

private noncomputable def gaussPhase (k c : ℕ) [NeZero c] (d : ℤ) : ℂ :=
  ((quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) ^ (2 * k + 1))⁻¹

private theorem half_eisenstein_term_eq (k : ℕ) (w : ℂ) (a b : ℤ) (c : ℕ) [NeZero c]
    (d : ℤ) (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ))
    (x : ℝ) {y : ℝ} (hy : 0 < y)
    (hθ : theta ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    ((slAction a b c d z).im : ℂ) ^ w /
        (theta (slAction a b c d z) / theta z) ^ (2 * k + 1) =
      ((y : ℂ) ^ w / (c : ℂ) ^ (2 * w + (k : ℂ) + 1 / 2)) *
        gaussPhase k c d * halfKernel k w y (x + (d : ℝ) / c) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let u : ℝ := x + (d : ℝ) / c
  let q : ℂ := (y : ℂ) - (u : ℂ) * Complex.I
  let D : ℂ := (c : ℂ) * z + (d : ℂ)
  let g := quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)
  have hcr : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hcr.ne'
  have hq : q ≠ 0 := by
    intro h
    have hp := congrArg Complex.re h
    simpa [q, Complex.mul_re, hy.ne'] using hp
  have hz : z.im = y := by simp [z, Complex.mul_im]
  have hzi : 0 < z.im := hz ▸ hy
  have hD : D / Complex.I = (c : ℂ) * q := by
    dsimp [D, q, u, z]
    rw [Complex.div_I]
    push_cast
    field_simp [hcc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hnorm : ‖D‖ ^ (2 : ℕ) = (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [D, z, u]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
      zero_mul, mul_one, add_zero, zero_add, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im]
    field_simp [hcr.ne']
    ring
  have hmul : (a : ZMod c) * (d : ZMod c) = 1 := by
    have hmap := congrArg (fun u : ℤ => (u : ZMod c)) hdet
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      sub_zero, Int.cast_one] using hmap
  have hθact := theta_gauss_action a b c d hdet hc hzi
  rw [quadraticGauss_inverse _ _ _ hmul] at hθact
  change theta (slAction a b c d z) = g * (D / Complex.I) ^ (1 / 2 : ℂ) * theta z at hθact
  have him := slAction_im a b (c : ℤ) d hdet hzi
  push_cast at him
  change (slAction a b c d z).im = z.im / ‖D‖ ^ 2 at him
  have hcpow :
      ((c : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * k + 1 : ℕ) = (c : ℂ) ^ ((k : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  change ((slAction a b c d z).im : ℂ) ^ w /
    (theta (slAction a b c d z) / theta z) ^ (2 * k + 1) = _
  rw [him, hz, hnorm, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hy.le (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul,
    hθact, mul_div_cancel_right₀ _ hθ, hD,
    ← Complex.ofReal_natCast c, real_scale_cpow hcr hq,
    mul_pow, mul_pow, Complex.ofReal_natCast, hcpow, halfKernel_rewrite _ _ _ hy]
  unfold gaussPhase
  change _ = _ * (g ^ (2 * k + 1))⁻¹ * _
  have hscale : (c : ℂ) ^ (2 * w + (k : ℂ) + 1 / 2) =
      (c : ℂ) ^ (2 * w) * (c : ℂ) ^ ((k : ℂ) + 1 / 2) := by
    rw [add_assoc, Complex.cpow_add _ _ hcc]
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  dsimp only [q, u]
  ring

private theorem cform_fourth_action {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 4 ∣ c) {z : ℂ} (hz : 0 < z.im) :
    f (slAction a b c d z) ^ 4 = f z ^ 4 *
      ((c : ℂ) * z + (d : ℂ)) ^ (4 * k + 2) := by
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] z, theta w ≠ 0 := by
    apply ((theta_analytic z hz).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro h
    have hzero := theta_analytic.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ : ℂ => (0 : ℂ)) (fun _ _ => analyticAt_const)
      (convex_halfSpace_im_gt 0).isPreconnected hz h
    obtain ⟨w, hw, hŵ⟩ := theta_nonzero_somewhere
    exact hŵ (hzero hw)
  have hu : ∀ᶠ w : ℂ in 𝓝[≠] z, 0 < w.im :=
    nhdsWithin_le_nhds (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_im) hz)
  have hident :
      (fun w => f (slAction a b c d w) ^ 4) =ᶠ[𝓝[≠] z]
        (fun w => f w ^ 4 * ((c : ℂ) * w + (d : ℂ)) ^ (4 * k + 2)) := by
    filter_upwards [hu, hne] with w hw hθ
    have hθ' :
        (theta (slAction a b c d w) ^ (2 * k + 1)) ^ 4 =
        ((c : ℂ) * w + (d : ℂ)) ^ (4 * k + 2) * (theta w ^ (2 * k + 1)) ^ 4 := by
      rw [← pow_mul, Nat.mul_comm (2 * k + 1) 4, pow_mul,
        theta_fourth_action a b c d hdet hc hw, mul_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm 4 (2 * k + 1), show 2 * (2 * k + 1) = 4 * k + 2 by omega]
      rw [pow_mul]
    have h := congrArg (fun u : ℂ => u ^ 4) (hf.2.1 a b c d hdet hc w hw)
    simp only [mul_pow] at h
    rw [hθ', ← mul_assoc] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hθ)) h
  have hleft : ContinuousAt (fun w => f (slAction a b c d w) ^ 4) z := by
    have hpos : 0 < (slAction a b c d z).im := by
      rw [slAction_im _ _ _ _ hdet hz]
      exact div_pos hz (pow_pos (norm_pos_iff.mpr (slash_denom_ne_zero _ _ _ _ hdet hz)) _)
    apply ((hf.1 _ hpos).continuousAt.comp ?_).pow
    unfold slAction
    exact (show Continuous (fun w : ℂ => (a : ℂ) * w + (b : ℂ)) by fun_prop).continuousAt.div
      (show Continuous (fun w : ℂ => (c : ℂ) * w + (d : ℂ)) by fun_prop).continuousAt
      (slash_denom_ne_zero _ _ _ _ hdet hz)
  have hright : ContinuousAt
      (fun w => f w ^ 4 * ((c : ℂ) * w + (d : ℂ)) ^ (4 * k + 2)) z :=
    ((hf.1 z hz).continuousAt.pow _).mul
      (show Continuous (fun w : ℂ => ((c : ℂ) * w + (d : ℂ)) ^ (4 * k + 2)) by fun_prop).continuousAt
  exact tendsto_nhds_unique ((hleft.tendsto.mono_left nhdsWithin_le_nhds).congr' hident)
    (hright.tendsto.mono_left nhdsWithin_le_nhds)

private theorem cform_norm_action {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 4 ∣ c) {z : ℂ} (hz : 0 < z.im) :
    ‖f (slAction a b c d z)‖ = ‖f z‖ *
      ‖(c : ℂ) * z + (d : ℂ)‖ ^ ((k : ℝ) + 1 / 2) := by
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  have h := congrArg norm (cform_fourth_action hf a b c d hdet hc hz)
  rw [norm_pow, norm_mul, norm_pow, norm_pow] at h
  let N := ‖(c : ℂ) * z + (d : ℂ)‖
  have he : (N ^ ((k : ℝ) + 1 / 2)) ^ (4 : ℕ) = N ^ (4 * k + 2) := by
    rw [← Real.rpow_natCast (N ^ ((k : ℝ) + 1 / 2)) 4,
      ← Real.rpow_mul (show 0 ≤ N from norm_nonneg _), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  change ‖f (slAction a b c d z)‖ ^ (4 : ℕ) = (‖f z‖ * N ^ ((k : ℝ) + 1 / 2)) ^ (4 : ℕ)
  rwa [mul_pow, he]

private theorem cusp_form_slash_exp_decay {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    ∃ C Y : ℝ, 0 < C ∧ ∀ z : ℂ, Y < z.im → 0 < z.im →
      ‖f (slAction a b c d z)‖ /
          ‖(c : ℂ) * z + (d : ℂ)‖ ^ ((k : ℝ) + 1 / 2) ≤
        C * Real.exp (-(Real.pi / 8) * z.im) := by
  let D (z : ℂ) := (c : ℂ) * z + (d : ℂ)
  let v := slAction a b c d
  let F (z : ℂ) := if 0 < z.im then f (v z) ^ 4 / D z ^ (4 * k + 2) else 0
  let κ : ℝ := (k : ℝ) + 1 / 2
  have hD {z : ℂ} (hz : 0 < z.im) : D z ≠ 0 := slash_denom_ne_zero _ _ _ _ hdet hz
  have hV {z : ℂ} (hz : 0 < z.im) : 0 < (v z).im := by
    rw [show v = slAction a b c d from rfl, slAction_im _ _ _ _ hdet hz]
    exact div_pos hz (pow_pos (norm_pos_iff.mpr (hD hz)) _)
  have hnorm {z : ℂ} (hz : 0 < z.im) : ‖F z‖ = (‖f (v z)‖ / ‖D z‖ ^ κ) ^ 4 := by
    simp only [F, if_pos hz]
    rw [norm_div, norm_pow, norm_pow, div_pow,
      ← Real.rpow_natCast (‖D z‖ ^ κ) 4, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast ‖D z‖ (4 * k + 2)]
    have hκ : ((4 * k + 2 : ℕ) : ℝ) = κ * 4 := by
      dsimp [κ]
      push_cast
      ring
    rw [hκ]
    norm_num
  have hp : Function.Periodic F ((4 : ℝ) : ℂ) := by
    intro z
    have hz' : (z + ((4 : ℝ) : ℂ)).im = z.im := by simp
    by_cases hz : 0 < z.im
    · have hzt : 0 < (z + ((4 : ℝ) : ℂ)).im := hz' ▸ hz
      let A : ℤ := 1 - 4 * a * c
      let B : ℤ := 4 * a ^ 2
      let C : ℤ := -(4 * c ^ 2)
      let E : ℤ := 1 + 4 * a * c
      have hdet' : A * E - B * C = 1 := by dsimp [A, B, C, E]; ring
      have hdiv : 4 ∣ C := dvd_neg.mpr (dvd_mul_right _ _)
      have hD' : (C : ℂ) * v z + (E : ℂ) = D (z + ((4 : ℝ) : ℂ)) / D z := by
        have he : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
        change (C : ℂ) * (((a : ℂ) * z + (b : ℂ)) / D z) + (E : ℂ) = _
        field_simp [hD hz]
        dsimp [C, E, D]
        push_cast
        linear_combination 4 * (c : ℂ) * he
      have hN' : (A : ℂ) * v z + (B : ℂ) =
          ((a : ℂ) * (z + ((4 : ℝ) : ℂ)) + (b : ℂ)) / D z := by
        have he : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
        change (A : ℂ) * (((a : ℂ) * z + (b : ℂ)) / D z) + (B : ℂ) = _
        field_simp [hD hz]
        dsimp [A, B, D]
        push_cast
        linear_combination 4 * (a : ℂ) * he
      have hact : slAction A B C E (v z) = v (z + ((4 : ℝ) : ℂ)) := by
        rw [slAction, hD', hN']
        change _ = _ / D (z + ((4 : ℝ) : ℂ))
        field_simp [hD hz, hD hzt]
      have h := cform_fourth_action hf A B C E hdet' hdiv (hV hz)
      rw [hact, hD'] at h
      simp only [F, if_pos hz, if_pos hzt, h, div_pow]
      rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (hD hzt))]
    · have hzt : ¬ 0 < (z + ((4 : ℝ) : ℂ)).im := hz' ▸ hz
      simp only [F, if_neg hz, if_neg hzt]
  have hH : ∀ᶠ z in comap Complex.im atTop, 0 < z.im := by
    rw [Filter.eventually_comap]
    exact Filter.eventually_atTop.mpr ⟨1, fun y hy z hz => hz.symm ▸ zero_lt_one.trans_le hy⟩
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ F z := by
    filter_upwards [hH] with z hz
    have hv : AnalyticAt ℂ v z := by
      unfold v slAction
      exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (a : ℂ) * w + (b : ℂ)) z).div
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (c : ℂ) * w + (d : ℂ)) z) (hD hz)
    have h : AnalyticAt ℂ (fun w => f (v w) ^ 4 / D w ^ (4 * k + 2)) z := by
      exact (((hf.1 _ (hV hz)).comp hv).pow _).div (by dsimp [D]; fun_prop)
        (pow_ne_zero _ (hD hz))
    apply h.differentiableAt.congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_im) hz] with w hw
    simp only [F, if_pos hw]
  have hzero : ZeroAtFilter (comap Complex.im atTop) F := by
    rw [ZeroAtFilter, Metric.tendsto_nhds]
    intro ε hε
    have hsmall : 0 < min 1 ε := lt_min zero_lt_one hε
    obtain ⟨Y, _, hY⟩ := hf.2.2 a b c d hdet (min 1 ε) hsmall
    have hlarge : ∀ᶠ z : ℂ in comap Complex.im atTop, Y < z.im := by
      rw [Filter.eventually_comap]
      exact Filter.eventually_atTop.mpr ⟨Y + 1, fun y hy z hz => by linarith⟩
    filter_upwards [hlarge, hH] with z hzy hz
    rw [dist_zero_right, hnorm hz]
    have hb := hY z hzy
    have hle : ‖f (v z)‖ / ‖D z‖ ^ κ ≤ 1 := hb.le.trans (min_le_left _ _)
    have hnonneg : 0 ≤ ‖f (v z)‖ / ‖D z‖ ^ κ := by positivity
    calc
      _ = (‖f (v z)‖ / ‖D z‖ ^ κ) ^ 3 * (‖f (v z)‖ / ‖D z‖ ^ κ) := pow_succ _ _
      _ ≤ 1 * (‖f (v z)‖ / ‖D z‖ ^ κ) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hnonneg hle) hnonneg
      _ < ε := by rw [one_mul]; exact hb.trans_le (min_le_right 1 ε)
  have hdecay := Function.Periodic.exp_decay_of_zero_at_inf (show (0 : ℝ) < 4 by norm_num)
    hp hhol hzero
  obtain ⟨M, hM, hMbound⟩ := Asymptotics.isBigO_iff'.mp hdecay
  rw [Filter.eventually_comap] at hMbound
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hMbound
  refine ⟨M ^ (1 / 4 : ℝ), Y, by positivity, ?_⟩
  intro z hzy hz
  have hb := hY z.im hzy.le z rfl
  rw [hnorm hz, Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
  have hm : (M ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  have he : Real.exp (-(Real.pi / 8) * z.im) ^ (4 : ℕ) =
      Real.exp (-2 * Real.pi * z.im / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rwa [mul_pow, hm, he]

open scoped MatrixGroups

private theorem slAction_eq_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    (↑(g • τ) : ℂ) = slAction (g 0 0) (g 0 1) (g 1 0) (g 1 1) τ := by
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl

private theorem cusp_form_growth {k : ℕ} {f : ℂ → ℂ} (hform : isHalfIntegralCuspForm k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im →
      ‖f z‖ ≤ C * z.im ^ (-(((k : ℝ) + 1 / 2) / 2)) := by
  let κ : ℝ := (k : ℝ) + 1 / 2
  let t : ℝ := κ / 2
  let gNorm : UpperHalfPlane → ℝ := fun τ => ‖f τ‖ * τ.im ^ t
  have hc : Continuous gNorm := by
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro τ
      exact ((hform.1 τ τ.im_pos).continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt).norm
    · exact UpperHalfPlane.continuous_im.rpow_const fun τ => .inl τ.im_pos.ne'
  have hdet (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have him (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
      (g • τ).im = τ.im / ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ ^ 2 := by
    change (↑(g • τ) : ℂ).im = _
    rw [slAction_eq_smul, slAction_im _ _ _ _ (hdet g) τ.im_pos]
    rfl
  have hsplit (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
      gNorm (g • τ) =
        (‖f (↑(g • τ) : ℂ)‖ / ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ ^ κ) *
          τ.im ^ t := by
    have hpos : 0 < ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ :=
      norm_pos_iff.mpr (slash_denom_ne_zero _ _ _ _ (hdet g) τ.im_pos)
    change ‖f (↑(g • τ) : ℂ)‖ * (g • τ).im ^ t = _
    rw [him g τ, Real.div_rpow τ.im_pos.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le]
    have hkt : (↑(2 : ℕ) : ℝ) * t = κ := by push_cast; dsimp [t]; ring
    rw [hkt]
    ring
  have hbig (g : SL(2, ℤ)) :
      Asymptotics.IsBigO UpperHalfPlane.atImInfty (fun τ => gNorm (g • τ))
        (fun τ : UpperHalfPlane => τ.im ^ (0 : ℝ)) := by
    obtain ⟨C, Y, hC, hY⟩ := cusp_form_slash_exp_decay hform _ _ _ _ (hdet g)
    let c := Real.pi / 8
    have hc : 0 < c := by dsimp [c]; positivity
    have hv := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero t c hc
    have hlim : ∀ᶠ y : ℝ in atTop, y ^ t * Real.exp (-c * y) < 1 :=
      hv.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.mp hlim
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨max (Y + 1) Z, fun y hy τ hτ => ?_⟩
    have hgt : Y < τ.im := by linarith [le_trans (le_max_left (Y + 1) Z) hy]
    have hge : Z ≤ τ.im := hτ ▸ le_trans (le_max_right (Y + 1) Z) hy
    have hb := hY τ hgt τ.im_pos
    rw [Real.rpow_zero, norm_one, mul_one,
      Real.norm_of_nonneg (show 0 ≤ gNorm (g • τ) by dsimp [gNorm]; positivity),
      hsplit, slAction_eq_smul]
    calc
      _ ≤ (C * Real.exp (-c * τ.im)) * τ.im ^ t :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg τ.im_pos.le t)
      _ = C * (τ.im ^ t * Real.exp (-c * τ.im)) := by ring
      _ ≤ C := mul_le_of_le_one_right hC.le (hZ _ hge).le
  have hinv (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 4) (τ : UpperHalfPlane) :
      gNorm (g • τ) = gNorm τ := by
    have hdvd : (4 : ℤ) ∣ g 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (CongruenceSubgroup.Gamma0_mem.mp hg)
    have hpos : 0 < ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ :=
      norm_pos_iff.mpr (slash_denom_ne_zero _ _ _ _ (hdet g) τ.im_pos)
    rw [hsplit, slAction_eq_smul,
      cform_norm_action hform _ _ _ _ (hdet g) hdvd τ.im_pos]
    change ((‖f (τ : ℂ)‖ * _ ^ κ) / _ ^ κ) * τ.im ^ t = _
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos _).ne']
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO hc le_rfl hbig hinv
  refine ⟨max 0 C, le_max_left _ _, fun z hz => ?_⟩
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hb := hC τ
  rw [Real.rpow_zero, mul_one,
    Real.norm_of_nonneg (show 0 ≤ gNorm τ by dsimp [gNorm]; positivity)] at hb
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz t)
  change ‖f z‖ * z.im ^ t ≤ (max 0 C * z.im ^ (-t)) * z.im ^ t
  rw [mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, mul_one]
  exact hb.trans (le_max_right _ _)

private theorem cusp_coefficients_polynomial (k : ℕ) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hform : isHalfIntegralCuspForm k f)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z)) :
    ∃ (C A : ℝ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C * (n : ℝ) ^ A := by
  obtain ⟨C, hC, hg⟩ := cusp_form_growth hform
  let t : ℝ := ((k : ℝ) + 1 / 2) / 2
  refine ⟨C / Real.exp (-(2 * Real.pi)), t, by positivity, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let y : ℝ := N⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  have hNy : N * y = 1 := mul_inv_cancel₀ hN.ne'
  have hy : 0 < y := inv_pos.mpr hN
  let K : ℝ := C * y ^ (-t)
  let g : ℝ → ℂ := fun x => f ((x : ℂ) + (y : ℂ) * Complex.I) * char (-(j + 1 : ℤ)) x
  have hg' (x : ℝ) : ‖g x‖ ≤ K := by
    dsimp [g, K]
    rw [norm_mul, char_norm, mul_one]
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.mul_im]
    calc
      _ ≤ C * ((x : ℂ) + (y : ℂ) * Complex.I).im ^ (-t) := hg _ (him.symm ▸ hy)
      _ = _ := congrArg (fun u : ℝ => C * u ^ (-t)) him
  have hK : Integrable (fun _ : ℝ => K) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hbound : ‖horizontalCoeff f j y‖ ≤ K := by
    change ‖∫ x in Ioo (0 : ℝ) 1, g x‖ ≤ K
    calc
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, K := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => norm_nonneg _) hK (Eventually.of_forall hg')
      _ = K := by simp [setIntegral_const, Real.volume_Ioo]
  rw [horizontalCoeff_eq f a hf j hy, amplitude, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hbound
  change ‖a (j + 1)‖ * Real.exp (-(2 * Real.pi * N * y)) ≤ K at hbound
  rw [mul_assoc, hNy, mul_one] at hbound
  dsimp [K, y] at hbound
  rw [← Real.rpow_neg_eq_inv_rpow, neg_neg] at hbound
  change ‖a (j + 1)‖ ≤ (C / Real.exp (-(2 * Real.pi))) * N ^ t
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  exact hbound

private theorem weightZeroNonconstant_decay (m : ℕ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v : ℂ) (x y : ℝ), |v.re| + 1 ≤ (m : ℝ) → y₀ ≤ y →
      ‖weightZeroNonconstant v x y‖ ≤ A * Real.exp (-(Real.pi / 2 * y)) := by
  obtain ⟨C, hC, hdom⟩ := weightZeroFourierTerm_dom m hy₀
  let q := Real.exp (-(Real.pi / 2 * y₀))
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_lt_one_iff.mpr
    have := mul_pos (half_pos Real.pi_pos) hy₀
    linarith
  let g (j : ℕ) : ℝ := C * ((j + 1 : ℕ) : ℝ) ^ (3 * m + 1) * q ^ (j + 1)
  have hg : Summable g := by
    simpa only [g, mul_assoc, Function.comp_apply] using
      ((summable_pow_mul_geometric_of_norm_lt_one (3 * m + 1) hq).comp_injective
        Nat.succ_injective).mul_left C
  have hg₀ (j : ℕ) : 0 ≤ g j := by dsimp [g, q]; positivity
  have hnng : 0 ≤ ∑' j, g j := tsum_nonneg hg₀
  refine ⟨1 + ∑' j, g j, by linarith, fun v x y hv hy => ?_⟩
  let B := Real.exp (-(Real.pi / 2 * y))
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hterm (j : ℕ) : ‖weightZeroFourierTerm v x y j‖ ≤ g j * B := by
    refine (hdom v x y j hv hy).trans ?_
    let n : ℝ := ((j + 1 : ℕ) : ℝ)
    have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_pos j
    have hexp : Real.exp (-(Real.pi * n * y)) ≤ q ^ (j + 1) * B := by
      rw [show q = Real.exp (-(Real.pi / 2 * y₀)) from rfl, ← Real.exp_nat_mul]
      change _ ≤ _ * Real.exp _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hny : y ≤ n * y := le_mul_of_one_le_left (hy₀.le.trans hy) hn
      have hny₀ : n * y₀ ≤ n * y := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hn)
      nlinarith [mul_le_mul_of_nonneg_left hny Real.pi_pos.le,
        mul_le_mul_of_nonneg_left hny₀ Real.pi_pos.le]
    simpa only [g, mul_assoc] using
      mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ C * ((j + 1 : ℕ) : ℝ) ^ (3 * m + 1) by positivity)
  have hsum := Summable.of_nonneg_of_le (fun j => norm_nonneg (weightZeroFourierTerm v x y j))
    hterm (hg.mul_right B)
  unfold weightZeroNonconstant
  calc
    _ ≤ ∑' j, ‖weightZeroFourierTerm v x y j‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j, g j * B := hsum.tsum_le_tsum hterm (hg.mul_right B)
    _ ≤ (1 + ∑' j, g j) * B := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (by linarith) hB

private theorem rankin_horizontal_pairing {k : ℕ} (ν : ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hform : isHalfIntegralCuspForm k f)
    (hf : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo (0 : ℝ) 1, f ((x : ℂ) + (y : ℂ) * Complex.I) *
      weightZeroFourierReg ((1 + ν) / 2) x y) =
        (Real.sqrt y : ℂ) * rankinStrip ν f y := by
  let F (x : ℝ) := f ((x : ℂ) + (y : ℂ) * Complex.I)
  let v : ℂ := ν / 2
  let T (j : ℕ) (x : ℝ) := weightZeroFourierTerm v x y j
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hform.1 _ (by simpa [Complex.mul_im] using hy)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) x)
  have hT (j : ℕ) : Continuous (T j) := by
    dsimp only [T, weightZeroFourierTerm]
    unfold char
    fun_prop
  obtain ⟨B, hB, hbound⟩ := cusp_form_growth hform
  have hFbound (x : ℝ) : ‖F x‖ ≤ B * y ^ (-(((k : ℝ) + 1 / 2) / 2)) := by
    have hi : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.mul_im]
    have h := hbound ((x : ℂ) + (y : ℂ) * Complex.I) (hi.symm ▸ hy)
    rw [hi] at h
    exact h
  let D := B * y ^ (-(((k : ℝ) + 1 / 2) / 2))
  have hD : 0 ≤ D := mul_nonneg hB (Real.rpow_nonneg hy.le _)
  obtain ⟨m, hm⟩ := exists_nat_gt (|v.re| + 1)
  obtain ⟨C, hC, hdom⟩ := weightZeroFourierTerm_dom m hy
  let q := Real.exp (-(Real.pi * y))
  let g (j : ℕ) := C * ((j + 1 : ℕ) : ℝ) ^ (3 * m + 1) * q ^ (j + 1)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos hy))
  have hg : Summable g := by
    simpa only [g, mul_assoc, Function.comp_apply] using
      ((summable_pow_mul_geometric_of_norm_lt_one (3 * m + 1) hq).comp_injective
        Nat.succ_injective).mul_left C
  have hg₀ (j : ℕ) : 0 ≤ g j := by dsimp only [g, q]; positivity
  have hTbound (j : ℕ) (x : ℝ) : ‖T j x‖ ≤ g j := by
    have h := hdom v x y j hm.le le_rfl
    convert h using 2
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hFTbound (j : ℕ) (x : ℝ) : ‖F x * T j x‖ ≤ D * g j := by
    rw [norm_mul]
    exact mul_le_mul (hFbound x) (hTbound j x) (norm_nonneg _) hD
  have hfinite :
      (∑' j, ∫⁻ x in Ioo (0 : ℝ) 1, ‖F x * T j x‖ₑ) ≠ ∞ := by
    have hlin (j : ℕ) : (∫⁻ x in Ioo (0 : ℝ) 1, ‖F x * T j x‖ₑ) ≤
        ENNReal.ofReal (D * g j) := by
      calc
        _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (D * g j) := by
          exact lintegral_mono (fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hFTbound j x))
        _ = _ := by
          simp [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ((ENNReal.tsum_le_tsum hlin).trans_lt
      ((hg.mul_left D).tsum_ofReal_ne_top).lt_top).ne
  have hsmooth (j : ℕ) :
      IntegrableOn (fun x => F x * T j x) (Ioo (0 : ℝ) 1) :=
    ((hF.mul (hT j)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have htsum : IntegrableOn (fun x => ∑' j, F x * T j x) (Ioo (0 : ℝ) 1) := by
    refine ⟨?_, ?_⟩
    · exact (Measurable.tsum (fun j => (hF.mul (hT j)).measurable)).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_enorm]
      refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
      rw [lintegral_tsum (fun j => (hsmooth j).aestronglyMeasurable.enorm)]
      exact hfinite.lt_top
  have hzero : (∫ x in Ioo (0 : ℝ) 1, F x) = 0 := horizontal_constant_eq_zero f a hf hy
  have hpos (j : ℕ) : (∫ x in Ioo (0 : ℝ) 1, F x * char ((j + 1 : ℕ) : ℤ) x) = 0 := by
    have h := horizontalCoeff_integer_eq f a hf (-((j + 1 : ℕ) : ℤ)) hy
    have hne (i : ℕ) : (i + 1 : ℤ) ≠ -((j + 1 : ℕ) : ℤ) := by omega
    simp_rw [hne, if_false] at h
    simpa [F] using h
  have hterm (j : ℕ) : (∫ x in Ioo (0 : ℝ) 1, F x * T j x) =
      horizontalCoeff f j y * (Real.exp (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * y) : ℂ) *
        (divisorSum ν (j + 1) / ((j + 1 : ℕ) : ℂ) ^ v) *
        archProfile v (((j + 1 : ℕ) : ℝ) * y) := by
    let n := j + 1
    let b := (divisorSum (2 * v) n / (n : ℂ) ^ v) *
      ((Real.exp (2 * Real.pi * ((n : ℝ) * y)) : ℂ) * archProfile v ((n : ℝ) * y))
    have hsm (i : ℤ) : IntegrableOn (fun x => F x * char i x) (Ioo (0 : ℝ) 1) := by
      have hch : Continuous (char i) := by unfold char; fun_prop
      exact (hF.mul hch).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc
      _ = b * ∫ x in Ioo (0 : ℝ) 1,
          (F x * char (n : ℤ) x + F x * char (-(n : ℤ)) x) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x _
        dsimp only [T, weightZeroFourierTerm, b, n]
        ring
      _ = _ := by
        rw [integral_add (hsm _) (hsm _), hpos j, zero_add]
        change b * horizontalCoeff f j y = _
        have hv : 2 * v = ν := by dsimp [v]; ring
        simp only [b, hv]
        dsimp only [n]
        push_cast
        ring
  let w := (1 + ν) / 2
  have hw : w - 1 / 2 = v := by dsimp [w, v]; ring
  let A := weightZeroConstantReg y w
  let B' := (Real.sqrt y : ℂ)
  change (∫ x in Ioo (0 : ℝ) 1, F x * weightZeroFourierReg w x y) = B' * _
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, A * F x + B' * (∑' j, F x * T j x) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x _
      unfold weightZeroFourierReg
      rw [hw]
      unfold weightZeroNonconstant
      simp only [tsum_mul_left]
      change F x * (A + B' * ∑' j, T j x) = _
      ring
    _ = _ := by
      rw [integral_add (((hF.integrableOn_Icc).mono_set Ioo_subset_Icc_self).const_mul A)
        (htsum.const_mul B'), integral_const_mul, integral_const_mul, hzero, mul_zero, zero_add,
        integral_tsum (fun j => (hsmooth j).aestronglyMeasurable) hfinite]
      congr 1
      exact tsum_congr hterm

private def PolynomialAtCusp (g : ℝ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 1 / 2 ≤ y →
    ‖g y‖ ≤ C * (1 + y) ^ N

private theorem PolynomialAtCusp.mul {g h : ℝ → ℂ}
    (hg : PolynomialAtCusp g) (hh : PolynomialAtCusp h) :
    PolynomialAtCusp (fun y => g y * h y) := by
  obtain ⟨C, m, hC, hm⟩ := hg
  obtain ⟨D, n, hD, hn⟩ := hh
  refine ⟨C * D, m + n, mul_nonneg hC hD, fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc
    _ ≤ (C * (1 + y) ^ m) * (D * (1 + y) ^ n) :=
      mul_le_mul (hm y hy) (hn y hy) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem PolynomialAtCusp.add {g h : ℝ → ℂ}
    (hg : PolynomialAtCusp g) (hh : PolynomialAtCusp h) :
    PolynomialAtCusp (fun y => g y + h y) := by
  obtain ⟨C, m, hC, hm⟩ := hg
  obtain ⟨D, n, hD, hn⟩ := hh
  refine ⟨C + D, max m n, add_nonneg hC hD, fun y hy => ?_⟩
  have hb : 1 ≤ 1 + y := by linarith
  calc
    _ ≤ ‖g y‖ + ‖h y‖ := norm_add_le _ _
    _ ≤ C * (1 + y) ^ m + D * (1 + y) ^ n := add_le_add (hm y hy) (hn y hy)
    _ ≤ (C + D) * (1 + y) ^ max m n := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_right _ _)) hD)

private theorem PolynomialAtCusp.neg {g : ℝ → ℂ} (hg : PolynomialAtCusp g) :
    PolynomialAtCusp (fun y => -g y) := by
  simpa only [PolynomialAtCusp, norm_neg] using hg

private theorem PolynomialAtCusp.sub {g h : ℝ → ℂ}
    (hg : PolynomialAtCusp g) (hh : PolynomialAtCusp h) :
    PolynomialAtCusp (fun y => g y - h y) := by
  simpa only [sub_eq_add_neg] using hg.add hh.neg

private theorem polynomialAtCusp_const (c : ℂ) : PolynomialAtCusp (fun _ => c) :=
  ⟨‖c‖, 0, norm_nonneg _, fun _ _ => by simp⟩

private theorem polynomialAtCusp_cpow (v : ℂ) :
    PolynomialAtCusp (fun y => (y : ℂ) ^ v) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |v.re|
  refine ⟨(2 : ℝ) ^ m, m, by positivity, fun y hy => ?_⟩
  have hy₀ : 0 < y := by linarith
  have hbase : 1 ≤ 2 * (1 + y) := by linarith
  have hyinv : y⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ hy₀ (by norm_num)).mpr
    norm_num
    exact hy
  rw [norm_cpow_eq_rpow_re_of_pos hy₀, ← mul_pow, ← Real.rpow_natCast]
  by_cases hv : 0 ≤ v.re
  · exact (Real.rpow_le_rpow hy₀.le (by linarith) hv).trans
      (Real.rpow_le_rpow_of_exponent_le hbase ((le_abs_self _).trans hm.le))
  · have h : y ^ v.re = (y⁻¹) ^ (-v.re) := by
      rw [Real.inv_rpow hy₀.le, Real.rpow_neg hy₀.le, inv_inv]
    rw [h]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hy₀.le) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hbase ((neg_le_abs _).trans hm.le))

private theorem polynomialAtCusp_log : PolynomialAtCusp (fun y => Complex.log (y : ℂ)) := by
  refine ⟨1, 1, zero_le_one, fun y hy => ?_⟩
  have hyp : 0 < y := by linarith
  have hyinv : y⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ hyp (by norm_num)).mpr
    norm_num
    exact hy
  dsimp only
  rw [← Complex.ofReal_log hyp.le, Complex.norm_real, Real.norm_eq_abs, one_mul, pow_one]
  apply abs_le.mpr
  have hl := Real.log_le_sub_one_of_pos hyp
  have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr hyp)
  rw [Real.log_inv] at hr
  constructor <;> linarith

private theorem polynomialAtCusp_dslope (p q a w : ℂ) :
    PolynomialAtCusp (fun y => dslope (fun r : ℂ => (y : ℂ) ^ (p * r + q)) a w) := by
  by_cases hw : w = a
  · subst w
    obtain ⟨C, m, hC, hm⟩ := (polynomialAtCusp_log.mul (polynomialAtCusp_const p)).mul
      (polynomialAtCusp_cpow (p * a + q))
    refine ⟨C, m, hC, fun y hy => ?_⟩
    have hd : HasDerivAt (fun r : ℂ => p * r + q) p a := by
      simpa using ((hasDerivAt_id a).const_mul p).add_const q
    dsimp only
    rw [dslope_same, Complex.deriv_const_cpow hd.differentiableAt, hd.deriv]
    exact hm y hy
  · obtain ⟨C, m, hC, hm⟩ :=
      ((polynomialAtCusp_cpow (p * w + q)).sub (polynomialAtCusp_cpow (p * a + q))).mul
        (polynomialAtCusp_const (w - a)⁻¹)
    refine ⟨C, m, hC, fun y hy => ?_⟩
    dsimp only
    rw [dslope_of_ne _ hw, slope_def_field, div_eq_mul_inv]
    exact hm y hy

private theorem weightZeroConstantReg_polynomial (w : ℂ) :
    PolynomialAtCusp (fun y => weightZeroConstantReg y w) := by
  have h₁ := (polynomialAtCusp_cpow w).mul (polynomialAtCusp_const (completedRiemannZeta₀ (2 * w)))
  have h₂ := (polynomialAtCusp_cpow (1 - w)).mul
    (polynomialAtCusp_const (completedRiemannZeta₀ (2 * w - 1)))
  have h₃ (a : ℂ) :
      PolynomialAtCusp (fun y => dslope (fun r : ℂ => (y : ℂ) ^ r) a w) := by
    simpa only [one_mul, add_zero] using polynomialAtCusp_dslope 1 0 a w
  have h₄ (a : ℂ) :
      PolynomialAtCusp (fun y => dslope (fun r : ℂ => (y : ℂ) ^ (1 - r)) a w) := by
    have hfun (y : ℝ) : (fun r : ℂ => (y : ℂ) ^ (1 - r)) =
        fun r : ℂ => (y : ℂ) ^ ((-1 : ℂ) * r + 1) := by
      funext r
      congr 1
      ring
    simp_rw [hfun]
    exact polynomialAtCusp_dslope (-1) 1 a w
  have he (y : ℝ) (hy : 1 / 2 ≤ y) :
      dslope (fun r : ℂ => (y : ℂ) ^ r - (y : ℂ) ^ (1 - r)) (1 / 2) w =
        dslope (fun r : ℂ => (y : ℂ) ^ r) (1 / 2) w -
        dslope (fun r : ℂ => (y : ℂ) ^ (1 - r)) (1 / 2) w := by
    by_cases h : w = 1 / 2
    · subst w
      simp only [dslope_same]
      have hy₀ : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      apply deriv_sub
      · exact differentiableAt_id.const_cpow (Or.inl hy₀)
      · exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hy₀)
    · simp only [dslope_of_ne _ h, slope_def_field]
      ring
  have hd := polynomialAtCusp_const ((2 : ℂ)⁻¹)
  obtain ⟨C,m,hC,hm⟩ :=
    ((((h₁.add h₂).sub ((h₃ 0).mul hd)).add ((h₄ 1).mul hd)).add
      (((h₃ (1 / 2)).sub (h₄ (1 / 2))).mul hd))
  refine ⟨C,m,hC,fun y hy => ?_⟩
  unfold weightZeroConstantReg
  dsimp only
  rw [he y hy]
  simpa only [div_eq_mul_inv] using hm y hy

private theorem weightZeroFourierReg_polynomial (w : ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (x y : ℝ), 1 / 2 ≤ y →
      ‖weightZeroFourierReg w x y‖ ≤ C * (1 + y) ^ N := by
  obtain ⟨B, n, hB, hb⟩ := weightZeroConstantReg_polynomial w
  obtain ⟨m, hm⟩ := exists_nat_gt (|(w - 1 / 2).re| + 1)
  obtain ⟨A, hA, ha⟩ := weightZeroNonconstant_decay m (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpow := polynomialAtCusp_cpow (1 / 2)
  obtain ⟨D, N, hD, hd⟩ := hpow
  have hu (x y : ℝ) (hy : 1 / 2 ≤ y) :
      ‖(Real.sqrt y : ℂ) * weightZeroNonconstant (w - 1 / 2) x y‖ ≤
        (D * A) * (1 + y) ^ N := by
    have hy₀ : 0 ≤ y := by linarith
    have hsq : (Real.sqrt y : ℂ) = (y : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy₀]
      norm_num
    have hdec := ha (w - 1 / 2) x y hm.le hy
    have hexp : Real.exp (-(Real.pi / 2 * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hy₀))
    rw [hsq, norm_mul]
    calc
      _ ≤ (D * (1 + y) ^ N) * A := mul_le_mul (hd y hy)
        (hdec.trans (by simpa using mul_le_mul_of_nonneg_left hexp hA.le))
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨B + D * A, max n N, by positivity, fun x y hy => ?_⟩
  have hb' : 1 ≤ 1 + y := by linarith
  unfold weightZeroFourierReg
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ B * (1 + y) ^ n + (D * A) * (1 + y) ^ N := add_le_add (hb y hy) (hu x y hy)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' (le_max_left _ _)) hB)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' (le_max_right _ _)) (by positivity))

private theorem slAction_im_le (a b c d : ℤ) (hdet : a * d - b * c = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (slAction a b c d z).im ≤ z.im + z.im⁻¹ := by
  rw [slAction_im _ _ _ _ hdet hz]
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with happ | hann
    · simp [happ.2, inv_nonneg.mpr hz.le]
    · simp [hann.2, inv_nonneg.mpr hz.le]
  · have hc' : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    have hnorm : z.im ≤ ‖(c : ℂ) * z + (d : ℂ)‖ := by
      have h := Complex.abs_im_le_norm ((c : ℂ) * z + (d : ℂ))
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero, abs_mul, abs_of_pos hz] at h
      exact (le_mul_of_one_le_left hz.le hc').trans h
    have hsq : z.im ^ 2 ≤ ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ hz.le hnorm 2
    calc
      _ ≤ z.im / z.im ^ 2 := div_le_div_of_nonneg_left hz.le (by positivity) hsq
      _ = z.im⁻¹ := by field_simp [hz.ne']
      _ ≤ _ := le_add_of_nonneg_left hz.le

private theorem weightZeroFourierReg_global_growth (w : ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im →
      ‖weightZeroFourierReg w z.re z.im‖ ≤ C * (1 + z.im + z.im⁻¹) ^ N := by
  obtain ⟨C, N, hC, h⟩ := weightZeroFourierReg_polynomial w
  refine ⟨C, N, hC, fun z hz => ?_⟩
  let τ : UpperHalfPlane := ⟨z, hz⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  let u := slAction (g 0 0) (g 0 1) (g 1 0) (g 1 1) z
  have hu : (↑(g • τ) : ℂ) = u := slAction_eq_smul g τ
  have hy : 1 / 2 ≤ (g • τ).im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg, (g • τ).im_pos]
  change 1 / 2 ≤ (↑(g • τ) : ℂ).im at hy
  rw [hu] at hy
  have hinv := weightZeroFourierReg_invariant w _ _ _ _ hdet hz
  change weightZeroFourierReg w u.re u.im = _ at hinv
  rw [← hinv]
  have htop : u.im ≤ z.im + z.im⁻¹ := slAction_im_le _ _ _ _ hdet hz
  exact (h u.re u.im hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) N) hC)

private theorem continuousOn_ofReal_cpow_const (w : ℂ) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ w) (Ioi 0) := by
  intro y hy
  exact (continuousAt_cpow_const (b := w)
    (by simpa [Complex.slitPlane] using (show 0 < y from hy))).comp
      Complex.continuous_ofReal.continuousAt |>.continuousWithinAt

private theorem continuousOn_weightZeroConstantReg (w : ℂ) :
    ContinuousOn (fun y : ℝ => weightZeroConstantReg y w) (Ioi 0) := by
  have hc (p q a : ℂ) :
      ContinuousOn (fun y : ℝ => dslope (fun r : ℂ => (y : ℂ) ^ (p * r + q)) a w) (Ioi 0) := by
    by_cases hw : w = a
    · have hd : HasDerivAt (fun r : ℂ => p * r + q) p a := by
        simpa using ((hasDerivAt_id a).const_mul p).add_const q
      have hh : ContinuousOn (fun y : ℝ =>
          ((Real.log y : ℝ) : ℂ) * p * (y : ℂ) ^ (p * a + q)) (Ioi 0) :=
        ((Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono (fun y hy => (show 0 < y from hy).ne'))).mul
          continuousOn_const).mul (continuousOn_ofReal_cpow_const _)
      refine hh.congr (fun y hy => ?_)
      dsimp only
      rw [hw, dslope_same, Complex.deriv_const_cpow hd.differentiableAt, hd.deriv,
        Complex.ofReal_log (show 0 < y from hy).le]
    · refine (((continuousOn_ofReal_cpow_const (p * w + q)).sub
        (continuousOn_ofReal_cpow_const (p * a + q))).div_const (w - a)).congr (fun y hy => ?_)
      dsimp only
      rw [dslope_of_ne _ hw, slope_def_field]
      rfl
  have h₀ (a : ℂ) : ContinuousOn (fun y : ℝ => dslope (fun r : ℂ => (y : ℂ) ^ r) a w) (Ioi 0) := by
    simpa only [one_mul, add_zero] using hc 1 0 a
  have h₁ (a : ℂ) :
      ContinuousOn (fun y : ℝ => dslope (fun r : ℂ => (y : ℂ) ^ (1 - r)) a w) (Ioi 0) := by
    have hfun (y : ℝ) : (fun r : ℂ => (y : ℂ) ^ (1 - r)) =
        fun r : ℂ => (y : ℂ) ^ ((-1 : ℂ) * r + 1) := by
      funext r
      congr 1
      ring
    simp_rw [hfun]
    exact hc (-1) 1 a
  have h₂ : ContinuousOn (fun y : ℝ =>
      dslope (fun r : ℂ => (y : ℂ) ^ r - (y : ℂ) ^ (1 - r)) (1 / 2) w) (Ioi 0) := by
    refine ((h₀ (1 / 2)).sub (h₁ (1 / 2))).congr (fun y hy => ?_)
    by_cases he : w = 1 / 2
    · rw [he]
      simp only [dslope_same, Pi.sub_apply]
      have hy₀ : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < y from hy).ne'
      exact deriv_sub (differentiableAt_id.const_cpow (Or.inl hy₀))
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hy₀))
    · simp only [dslope_of_ne _ he, slope_def_field, Pi.sub_apply]
      ring
  exact (((((continuousOn_ofReal_cpow_const w).mul continuousOn_const).add
    ((continuousOn_ofReal_cpow_const (1 - w)).mul continuousOn_const)).sub
    ((h₀ 0).div_const 2)).add ((h₁ 1).div_const 2)).add (h₂.div_const 2)

private theorem measurable_weightZeroFourierTerm (v : ℂ) (j : ℕ) :
    Measurable (fun τ : UpperHalfPlane => weightZeroFourierTerm v (τ : ℂ).re τ.im j) := by
  have him := UpperHalfPlane.continuous_im.measurable
  have harch : Measurable (fun τ : UpperHalfPlane => archProfile v
      (((j + 1 : ℕ) : ℝ) * τ.im)) :=
    (measurable_archProfile _).comp (measurable_const.mul him)
  have hchar (m : ℤ) : Measurable (fun τ : UpperHalfPlane => char m (τ : ℂ).re) := by
    unfold char
    fun_prop
  unfold weightZeroFourierTerm
  dsimp only
  apply Measurable.mul
  · apply Measurable.mul measurable_const
    exact Measurable.mul (by fun_prop) harch
  · exact (hchar _).add (hchar _)

private theorem measurable_weightZeroFourierReg (w : ℂ) :
    Measurable (fun τ : UpperHalfPlane => weightZeroFourierReg w (τ : ℂ).re τ.im) := by
  have hm : Measurable (fun τ : UpperHalfPlane => weightZeroConstantReg τ.im w) :=
    (continuousOn_univ.mp ((continuousOn_weightZeroConstantReg w).comp
      UpperHalfPlane.continuous_im.continuousOn (fun τ _ => τ.im_pos))).measurable
  have hs : Measurable (fun τ : UpperHalfPlane => (Real.sqrt τ.im : ℂ)) := by fun_prop
  have ht : Measurable (fun τ : UpperHalfPlane =>
      weightZeroNonconstant (w - 1 / 2) (τ : ℂ).re τ.im) :=
    Measurable.tsum (fun j => measurable_weightZeroFourierTerm (w - 1 / 2) j)
  exact hm.add (hs.mul ht)

private noncomputable def squareRootCount (N : ℕ) [NeZero N] (b : ZMod N) : ℕ :=
  (Finset.univ.filter fun x : ZMod N => x ^ 2 = b).card

private theorem quadraticGauss_fourier (N : ℕ) [NeZero N] (b : ZMod N) :
    (∑ d : ZMod N, quadraticGauss N d * ZMod.stdAddChar (-(d * b))) =
      (N : ℂ) * squareRootCount N b := by
  classical
  have hchar (d x : ZMod N) :
      ZMod.stdAddChar (d * x ^ 2) * ZMod.stdAddChar (-(d * b)) =
        ZMod.stdAddChar ((x ^ 2 - b) * d) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hsum (x : ZMod N) :
      (∑ d : ZMod N, ZMod.stdAddChar ((x ^ 2 - b) * d)) =
        if x ^ 2 = b then (N : ℂ) else 0 := by
    simp_rw [mul_comm (x ^ 2 - b)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
    by_cases h : x ^ 2 = b <;> simp [h, sub_eq_zero]
  simp_rw [quadraticGauss, Finset.sum_mul, hchar]
  rw [Finset.sum_comm]
  simp_rw [hsum]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem squareRootCount_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) (b : ℤ) :
    squareRootCount (m * n) (b : ZMod (m * n)) =
      squareRootCount m (b : ZMod m) * squareRootCount n (b : ZMod n) := by
  classical
  let e := ZMod.chineseRemainder h
  let e' : {x : ZMod (m * n) // x ^ 2 = (b : ZMod (m * n))} ≃
      {x : ZMod m // x ^ 2 = (b : ZMod m)} × {x : ZMod n // x ^ 2 = (b : ZMod n)} :=
    (e.toEquiv.subtypeEquiv (by
      intro x
      change x ^ 2 = (b : ZMod (m * n)) ↔
        (e x).1 ^ 2 = (b : ZMod m) ∧ (e x).2 ^ 2 = (b : ZMod n)
      rw [← Prod.mk.injEq]
      change _ ↔ e x ^ 2 = (b : ZMod m × ZMod n)
      rw [← map_pow, ← map_intCast e, e.injective.eq_iff])).trans
      (Equiv.subtypeProdEquivProd ..)
  simpa only [Fintype.card_prod, Fintype.card_subtype, squareRootCount] using Fintype.card_congr e'

private theorem stdAddChar_half (m : ℕ) [NeZero (2 * m)] (d : ZMod (2 * m)) :
    ZMod.stdAddChar (d * (m : ZMod (2 * m))) = (-1 : ℂ) ^ d.val := by
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 from fun h => NeZero.ne (2 * m) (by simp [h]))
  have hd : d * (m : ZMod (2 * m)) = ((↑(d.val * m) : ℤ) : ZMod (2 * m)) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [hd, ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  <;> ring

private theorem quadraticGauss_fourier_odd (m : ℕ) [NeZero (2 * m)] (b : ZMod (2 * m)) :
    (∑ d ∈ Finset.univ.filter (fun d : ZMod (2 * m) => d.val % 2 = 1),
      quadraticGauss (2 * m) d * ZMod.stdAddChar (-(d * b))) =
      (m : ℂ) * ((squareRootCount (2 * m) b : ℂ) -
        (squareRootCount (2 * m) (b - (m : ZMod (2 * m))) : ℂ)) := by
  classical
  let u (d : ZMod (2 * m)) := quadraticGauss (2 * m) d * ZMod.stdAddChar (-(d * b))
  let v (d : ZMod (2 * m)) :=
    quadraticGauss (2 * m) d * ZMod.stdAddChar (-(d * (b - (m : ZMod (2 * m)))))
  have h (d : ZMod (2 * m)) : u d - v d = if d.val % 2 = 1 then 2 * u d else 0 := by
    have hshift : -(d * (b - (m : ZMod (2 * m)))) = -(d * b) + d * m := by ring
    have hv : v d = u d * (-1 : ℂ) ^ d.val := by
      simp only [u, v, hshift, AddChar.map_add_eq_mul, stdAddChar_half, mul_assoc]
    rw [hv]
    by_cases hp : d.val % 2 = 1
    · have hp' : Odd d.val := Nat.odd_iff.mpr hp
      rw [if_pos hp, hp'.neg_one_pow]
      ring
    · have hp' : Even d.val := Nat.even_iff.mpr (by omega)
      rw [if_neg hp, hp'.neg_one_pow, mul_one, sub_self]
  have hu := quadraticGauss_fourier (2 * m) b
  have hv := quadraticGauss_fourier (2 * m) (b - (m : ZMod (2 * m)))
  change (∑ d, u d) = _ at hu
  change (∑ d, v d) = _ at hv
  change (∑ d ∈ Finset.univ.filter (fun d : ZMod (2 * m) => d.val % 2 = 1), u d) = _
  have he : (∑ d, (u d - v d)) =
      2 * ∑ d ∈ Finset.univ.filter (fun d : ZMod (2 * m) => d.val % 2 = 1), u d := by
    simp_rw [h, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hu, hv, Nat.cast_mul, Nat.cast_ofNat] at he
  linear_combination -he / 2

private theorem finEquiv_eq_natCast (n : ℕ) [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = (x.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply Fin.ext
    change x.val = (Nat.cast x.val : ZMod (n + 1)).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

private theorem sum_zmod_mul_reduction {G : Type*} [AddCommMonoid G]
    (q n : ℕ) [NeZero n] [NeZero (q * n)] (f : ZMod n → G) :
    (∑ x : ZMod (q * n), f (ZMod.castHom (dvd_mul_left n q) (ZMod n) x)) =
      q • ∑ x : ZMod n, f x := by
  let e : Fin q × ZMod n ≃ ZMod (q * n) :=
    (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv n).symm.toEquiv).trans
      (finProdFinEquiv.trans (ZMod.finEquiv (q * n)).toEquiv)
  have he (x : Fin q × ZMod n) : ZMod.castHom (dvd_mul_left n q) (ZMod n) (e x) = x.2 := by
    let y := (ZMod.finEquiv n).symm x.2
    change ZMod.castHom (dvd_mul_left n q) (ZMod n)
      (ZMod.finEquiv (q * n) (finProdFinEquiv (x.1, y))) = x.2
    rw [finEquiv_eq_natCast, map_natCast]
    change ((y.val + n * x.1.val : ℕ) : ZMod n) = x.2
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ← finEquiv_eq_natCast]
    exact (ZMod.finEquiv n).apply_symm_apply x.2
  rw [← Fintype.sum_equiv e (fun x : Fin q × ZMod n => f x.2) _ (fun x => by rw [he]),
    Fintype.sum_prod_type]
  change (∑ _ : Fin q, ∑ y : ZMod n, f y) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem squareRootCount_double (m : ℕ) [NeZero m] [NeZero (2 * m)]
    (b : ZMod (2 * m)) :
    squareRootCount (2 * m) b + squareRootCount (2 * m) (b - (m : ZMod (2 * m))) =
      2 * squareRootCount m (ZMod.castHom (dvd_mul_left m 2) (ZMod m) b) := by
  classical
  let ρ := ZMod.castHom (dvd_mul_left m 2) (ZMod m)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hker (x : ZMod (2 * m)) : ρ x = 0 ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
    have hval := x.val_lt
    have hx : (x.val : ZMod (2 * m)) = x := by rw [ZMod.natCast_val, ZMod.cast_id]
    rw [← hx, map_natCast, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hklt : k < 2 := by
        by_contra! h
        have hle : 2 * m ≤ m * k := by simpa only [Nat.mul_comm 2 m] using Nat.mul_le_mul_left m h
        exact (not_le_of_gt hval) (hk ▸ hle)
      interval_cases k <;> simp [hk]
    · rintro (h | h)
      · have he : x.val = 0 := (ZMod.val_eq_zero x).mpr (hx.symm.trans h)
        simp [he]
      · have he := congrArg ZMod.val h
        have hm : m < 2 * m := by omega
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hval,
          Nat.mod_eq_of_lt hm] at he
        rw [he]
  have hparts (x : ZMod (2 * m)) :
      ρ x ^ 2 = ρ b ↔ x ^ 2 = b ∨ x ^ 2 = b - (m : ZMod (2 * m)) := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, hker, sub_eq_zero]
    have htwo : (m : ZMod (2 * m)) + m = 0 := by
      have h := ZMod.natCast_self (2 * m)
      push_cast at h
      linear_combination h
    have hh : x ^ 2 - b = (m : ZMod (2 * m)) ↔ x ^ 2 = b - (m : ZMod (2 * m)) := by
      constructor
      · intro h
        linear_combination h + htwo
      · intro h
        linear_combination h - htwo
    rw [hh]
  have hm : (m : ZMod (2 * m)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt (show m < 2 * m from by omega))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) h)
  let f (y : ZMod m) : ℕ := if y ^ 2 = ρ b then 1 else 0
  have hsum := sum_zmod_mul_reduction 2 m f
  change (∑ x : ZMod (2 * m), f (ρ x)) = _ at hsum
  have hind (x : ZMod (2 * m)) : f (ρ x) =
      (if x ^ 2 = b then 1 else 0) + (if x ^ 2 = b - (m : ZMod (2 * m)) then 1 else 0) := by
    simp only [f, hparts]
    by_cases h₁ : x ^ 2 = b
    · have h₂ : x ^ 2 ≠ b - (m : ZMod (2 * m)) := by
        intro h
        apply hm
        rw [h₁] at h
        linear_combination h
      rw [if_pos (Or.inl h₁), if_pos h₁, if_neg h₂, add_zero]
    · simp [h₁]
  simp_rw [hind, Finset.sum_add_distrib, f, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum
  exact hsum

private theorem stdAddChar_mul_lift (q n : ℕ) [NeZero n] [NeZero (q * n)]
    (d : ZMod (q * n)) :
    ZMod.stdAddChar ((q : ZMod (q * n)) * d) =
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_left n q) (ZMod n) d) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective d
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 from fun h => NeZero.ne (q * n) (by simp [h]))
  rw [map_intCast, ← Int.cast_natCast q, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast NeZero.ne n]
  <;> ring

private theorem quadraticGauss_mul_lift (q n : ℕ) [NeZero n] [NeZero (q * n)]
    (d : ZMod (q * n)) :
    quadraticGauss (q * n) ((q : ZMod (q * n)) * d) =
      (q : ℂ) * quadraticGauss n (ZMod.castHom (dvd_mul_left n q) (ZMod n) d) := by
  let ρ := ZMod.castHom (dvd_mul_left n q) (ZMod n)
  calc
    _ = ∑ x : ZMod (q * n), ZMod.stdAddChar (ρ d * (ρ x) ^ 2) := by
      unfold quadraticGauss
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc, stdAddChar_mul_lift, map_mul, map_pow]
    _ = _ := by
      rw [sum_zmod_mul_reduction q n (fun x => ZMod.stdAddChar (ρ d * x ^ 2))]
      simp only [nsmul_eq_mul, quadraticGauss]
      rfl

private theorem quadraticGauss_fourier_odd_reduced (m : ℕ) [NeZero m] [NeZero (2 * m)]
    (b : ZMod (2 * m)) :
    (∑ d ∈ Finset.univ.filter (fun d : ZMod (2 * m) => d.val % 2 = 1),
      quadraticGauss (2 * m) d * ZMod.stdAddChar (-(d * b))) =
      (2 * (m : ℂ)) * ((squareRootCount (2 * m) b : ℂ) -
        (squareRootCount m (ZMod.castHom (dvd_mul_left m 2) (ZMod m) b) : ℂ)) := by
  rw [quadraticGauss_fourier_odd]
  have h := congrArg (Nat.cast : ℕ → ℂ) (squareRootCount_double m b)
  push_cast at h
  linear_combination -(m : ℂ) * h

private theorem existsUnique_square_lift (p N : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hN₀ : 0 < N) (hN : p ∣ N) (b x : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hx : (N : ℤ) ∣ x ^ 2 - b) :
    ∃! t : ZMod p, ((N : ℤ) * p) ∣ (x + (N : ℤ) * (t.val : ℤ)) ^ 2 - b := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨q, hq⟩ := hx
  have hNmod : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hN
  have hbmod : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have hxmod : (x : ZMod p) ≠ 0 := by
    intro h
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hq
    push_cast at hcast
    simp [hNmod, h] at hcast
    exact hbmod hcast
  have htwo : (2 : ZMod p) ≠ 0 := by
    change (Nat.cast 2 : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hh
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hh
    have hpge := hp.two_le
    omega
  let A : ZMod p := 2 * (x : ZMod p)
  have hA : A ≠ 0 := mul_ne_zero htwo hxmod
  have htest (t : ZMod p) :
      ((N : ℤ) * p) ∣ (x + (N : ℤ) * (t.val : ℤ)) ^ 2 - b ↔ (q : ZMod p) + A * t = 0 := by
    have he : (x + (N : ℤ) * (t.val : ℤ)) ^ 2 - b =
        (N : ℤ) * (q + 2 * x * (t.val : ℤ) + (N : ℤ) * (t.val : ℤ) ^ 2) := by
      linear_combination hq
    rw [he, mul_dvd_mul_iff_left (show (N : ℤ) ≠ 0 by exact_mod_cast hN₀.ne'),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hNmod, zero_mul, add_zero, ZMod.natCast_val, ZMod.cast_id]
  let t : ZMod p := -(q : ZMod p) / A
  have ht : (q : ZMod p) + A * t = 0 := by
    dsimp [t]
    field_simp
    ring
  refine ⟨t, (htest t).mpr ht, fun y hy => ?_⟩
  have hy' := (htest y).mp hy
  apply mul_left_cancel₀ hA
  linear_combination hy' - ht

private theorem squareRootCount_prime_step (p N : ℕ) [NeZero N] [NeZero (p * N)]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hN : p ∣ N) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    squareRootCount (p * N) (b : ZMod (p * N)) = squareRootCount N (b : ZMod N) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p × ZMod N ≃ ZMod (p * N) :=
    (Equiv.prodCongr (ZMod.finEquiv p).symm.toEquiv (ZMod.finEquiv N).symm.toEquiv).trans
      (finProdFinEquiv.trans (ZMod.finEquiv (p * N)).toEquiv)
  have hval (n : ℕ) [NeZero n] (x : ZMod n) : ((ZMod.finEquiv n).symm x).val = x.val := by
    let i := (ZMod.finEquiv n).symm x
    have h := congrArg ZMod.val (finEquiv_eq_natCast n i)
    rw [(ZMod.finEquiv n).apply_symm_apply x, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] at h
    exact h.symm
  have he (t : ZMod p) (x : ZMod N) :
      e (t, x) = ((x.val : ℤ) + (N : ℤ) * (t.val : ℤ) : ℤ) := by
    change ZMod.finEquiv (p * N) (finProdFinEquiv
      ((ZMod.finEquiv p).symm t, (ZMod.finEquiv N).symm x)) = _
    rw [finEquiv_eq_natCast]
    change ((↑(((ZMod.finEquiv N).symm x).val + N * ((ZMod.finEquiv p).symm t).val)) :
      ZMod (p * N)) = _
    rw [hval, hval]
    push_cast
    rfl
  have htest (t : ZMod p) (x : ZMod N) :
      e (t, x) ^ 2 = (b : ZMod (p * N)) ↔
        ((N : ℤ) * p) ∣ ((x.val : ℤ) + (N : ℤ) * (t.val : ℤ)) ^ 2 - b := by
    rw [he, ← sub_eq_zero, ← Int.cast_pow, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_mul, mul_comm (p : ℤ)]
  have hreduce (t : ZMod p) (x : ZMod N) (h : e (t, x) ^ 2 = (b : ZMod (p * N))) :
      x ^ 2 = (b : ZMod N) := by
    have h' := congrArg (ZMod.castHom (dvd_mul_left N p) (ZMod N)) h
    rw [he, map_pow, map_intCast, map_intCast] at h'
    push_cast at h'
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_val, ZMod.cast_id] at h'
    exact h'
  have hcount (x : ZMod N) :
      (∑ t : ZMod p, if e (t, x) ^ 2 = (b : ZMod (p * N)) then (1 : ℕ) else 0) =
        if x ^ 2 = (b : ZMod N) then 1 else 0 := by
    by_cases hx : x ^ 2 = (b : ZMod N)
    · have hx' : (N : ℤ) ∣ (x.val : ℤ) ^ 2 - b := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id, hx, sub_self]
      obtain ⟨t, ht, huniq⟩ := existsUnique_square_lift p N hp hp₂
        (Nat.pos_of_ne_zero (NeZero.ne N)) hN b x.val hb hx'
      rw [if_pos hx, Finset.sum_eq_single t]
      · rw [if_pos ((htest t x).mpr ht)]
      · intro u _ hut
        exact if_neg (fun h => hut (huniq u ((htest u x).mp h)))
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun t _ => if_neg (fun h => hx (hreduce t x h)))
  have hsum (n : ℕ) [NeZero n] (a : ZMod n) :
      squareRootCount n a = ∑ x : ZMod n, if x ^ 2 = a then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum, hsum, ← Fintype.sum_equiv e
    (fun v : ZMod p × ZMod N => if e v ^ 2 = (b : ZMod (p * N)) then (1 : ℕ) else 0)
    _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hcount]

private theorem squareRootCount_prime_pow (p r : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) [NeZero p] :
    squareRootCount (p ^ (r + 1)) (b : ZMod (p ^ (r + 1))) = squareRootCount p (b : ZMod p) := by
  have hcongr (m n : ℕ) [NeZero m] [NeZero n] (h : m = n) :
      squareRootCount m (b : ZMod m) = squareRootCount n (b : ZMod n) := by
    subst n
    rfl
  induction r with
  | zero => exact hcongr _ _ (pow_one p)
  | succ r ihr =>
    have hstep := squareRootCount_prime_step p (p ^ (r + 1)) hp hp₂
      (dvd_pow_self p (by omega)) b hb
    exact (hcongr _ _ (pow_succ' p (r + 1))).trans (hstep.trans ihr)

private theorem squareRootCount_prime_complex (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp₂ : p ≠ 2) (b : ℤ) :
    (squareRootCount p (b : ZMod p) : ℂ) = (legendreSym p b : ℂ) + 1 := by
  have hset : (Finset.univ.filter fun x : ZMod p => x ^ 2 = (b : ZMod p)) =
      ({x : ZMod p | x ^ 2 = (b : ZMod p)} : Set (ZMod p)).toFinset := by
    ext x
    simp
  have he : (squareRootCount p (b : ZMod p) : ℤ) = legendreSym p b + 1 := by
    rw [squareRootCount, hset]
    exact legendreSym.card_sqrts p hp₂ b
  exact_mod_cast he

private theorem squareRootCount_good_local_factor (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp₂ : p ≠ 2) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) {X : ℂ} (hX : ‖X‖ < 1) :
    HasSum (fun e : ℕ => (squareRootCount (p ^ e) (b : ZMod (p ^ e)) : ℂ) * X ^ e)
      ((1 + (legendreSym p b : ℂ) * X) / (1 - X)) := by
  let A : ℂ := (legendreSym p b : ℂ)
  have hne : 1 - X ≠ 0 := by
    intro h
    have hx : X = 1 := (sub_eq_zero.mp h).symm
    simp [hx] at hX
  have hgeo := (hasSum_geometric_of_norm_lt_one hX).mul_left ((A + 1) * X)
  have ht : HasSum (fun e : ℕ => (squareRootCount (p ^ (e + 1)) (b : ZMod (p ^ (e + 1))) : ℂ) *
      X ^ (e + 1)) ((A + 1) * X / (1 - X)) := by
    have he (e : ℕ) : (squareRootCount (p ^ (e + 1)) (b : ZMod (p ^ (e + 1))) : ℂ) *
        X ^ (e + 1) = (A + 1) * X * X ^ e := by
      rw [squareRootCount_prime_pow p e Fact.out hp₂ b hb, squareRootCount_prime_complex p hp₂ b,
        pow_succ]
      change (A + 1) * (X ^ e * X) = (A + 1) * X * X ^ e
      ring
    simpa only [div_eq_mul_inv, he] using hgeo
  have hzero : squareRootCount (p ^ 0) (b : ZMod (p ^ 0)) = 1 := by
    have he : ∀ x : ZMod (p ^ 0), x ^ 2 = (b : ZMod (p ^ 0)) := by
      intro x
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    rw [squareRootCount, Finset.filter_true_of_mem (fun x _ => he x), Finset.card_univ,
      ZMod.card, pow_zero]
  let F (e : ℕ) := (squareRootCount (p ^ e) (b : ZMod (p ^ e)) : ℂ) * X ^ e
  have h := (hasSum_nat_add_iff (f := F) 1).mp ht
  unfold F at h
  rw [Finset.sum_range_one, hzero, Nat.cast_one, pow_zero, mul_one] at h
  have hv : (1 + A * X) / (1 - X) = (A + 1) * X / (1 - X) + 1 := by
    field_simp
    <;> ring
  rw [show (legendreSym p b : ℂ) = A from rfl, hv]
  exact h

private theorem squareRootCount_good_euler_factor (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp₂ : p ≠ 2) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) {X : ℂ} (hX : ‖X‖ < 1) :
    HasSum (fun e : ℕ => (squareRootCount (p ^ e) (b : ZMod (p ^ e)) : ℂ) * X ^ e)
      ((1 - X ^ 2) / ((1 - X) * (1 - (legendreSym p b : ℂ) * X))) := by
  have hunit : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have hne : 1 - X ≠ 0 := by
    intro h
    have he : X = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hX
  have hne' : 1 + X ≠ 0 := by
    intro h
    have he : X = -1 := by linear_combination h
    simp [he] at hX
  have he : (1 - X ^ 2) / ((1 - X) * (1 - (legendreSym p b : ℂ) * X)) =
      (1 + (legendreSym p b : ℂ) * X) / (1 - X) := by
    rcases legendreSym.eq_one_or_neg_one p hunit with h | h
    · simp only [h, Int.cast_one, one_mul]
      field_simp
      <;> ring
    · simp only [h, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
      field_simp
      <;> ring
  rw [he]
  exact squareRootCount_good_local_factor p hp₂ b hb hX

private theorem stdAddChar_conj (N : ℕ) [NeZero N] (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  have he := Complex.mul_conj (ZMod.stdAddChar x)
  rw [Complex.normSq_eq_norm_sq, h] at he
  simp only [one_pow, Complex.ofReal_one] at he
  have hx : ZMod.stdAddChar x ≠ 0 := by
    intro hz
    simp [hz] at h
  apply mul_left_cancel₀ hx
  rw [he, AddChar.map_neg_eq_inv, mul_inv_cancel₀ hx]


private noncomputable def linearGaussPhase (k c : ℕ) [NeZero c] (d : ℤ) : ℂ :=
  (-1 : ℂ) ^ (k / 2) *
    (if Even k then quadraticGauss c (-(d : ZMod c)) else -quadraticGauss c (d : ZMod c)) /
      (Real.sqrt (2 * (c : ℝ)) : ℂ)

private theorem quadraticGauss_conj (c : ℕ) [NeZero c] (d : ZMod c) :
    (starRingEnd ℂ) (quadraticGauss c d) = quadraticGauss c (-d) := by
  simp only [quadraticGauss, map_sum, stdAddChar_conj, neg_mul]

private theorem gaussPhase_eq_linear (k c : ℕ) [NeZero c] (a b d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ)) :
    gaussPhase k c d = linearGaussPhase k c d := by
  let u := quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)
  have hu : u ^ (4 : ℕ) = -1 :=
    normalizedGauss_fourth d b c a (by rwa [mul_comm d a]) hc
  have hn : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : (4 : ℕ) ≠ 0)).mp
    simpa only [norm_pow, norm_neg, norm_one, one_pow] using congrArg norm hu
  have hunit := Complex.mul_conj u
  rw [Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one] at hunit
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hn
  have hconj : (starRingEnd ℂ) u = u⁻¹ := by
    apply mul_left_cancel₀ hu₀
    rw [hunit, mul_inv_cancel₀ hu₀]
  have hu' : ((starRingEnd ℂ) u) ^ (4 : ℕ) = -1 := by
    rw [← map_pow, hu, map_neg, map_one]
  change (u ^ (2 * k + 1))⁻¹ = _
  rw [← inv_pow, ← hconj, fourth_root_neg_one_odd_pow _ hu']
  simp only [Complex.conj_conj]
  unfold linearGaussPhase u
  simp only [map_div₀, quadraticGauss_conj, Complex.conj_ofReal]
  split_ifs <;> ring

private theorem linearGaussPhase_dilate (k q c : ℕ) [NeZero c] [NeZero (q * c)]
    (d : ℤ) : linearGaussPhase k (q * c) ((q : ℤ) * d) =
      (Real.sqrt (q : ℝ) : ℂ) * linearGaussPhase k c d := by
  have hq : 0 < q := Nat.pos_of_ne_zero (fun he => NeZero.ne (q * c) (by simp [he]))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hqR).ne'
  have hsq : (Real.sqrt (q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hqR.le, Complex.ofReal_natCast]
  have h (d : ℤ) :
      quadraticGauss (q * c) ((q : ZMod (q * c)) * (d : ZMod (q * c))) =
        (q : ℂ) * quadraticGauss c (d : ZMod c) := by
    simpa only [map_intCast] using quadraticGauss_mul_lift q c (d : ZMod (q * c))
  have hsqrt : (Real.sqrt (2 * (↑(q * c) : ℝ)) : ℂ) =
      (Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (2 * (c : ℝ)) : ℂ) := by
    push_cast
    rw [show 2 * ((q : ℝ) * c) = (q : ℝ) * (2 * c) by ring, Real.sqrt_mul hqR.le, Complex.ofReal_mul]
  unfold linearGaussPhase
  push_cast
  have hn : quadraticGauss (q * c) ((q : ZMod (q * c)) * -(d : ZMod (q * c))) =
      (q : ℂ) * quadraticGauss c (-(d : ZMod c)) := by
    simpa only [Int.cast_neg] using h (-d)
  simp only [Nat.cast_mul] at hsqrt
  rw [← mul_neg, h d, hn, hsqrt, ← hsq]
  split_ifs <;> rw [div_eq_mul_inv, mul_inv_rev, pow_two] <;> field_simp [hs] <;> ring

private theorem linearGaussPhase_weighted_dilate (k q c : ℕ) [NeZero c] [NeZero (q * c)]
    (d : ℤ) (w : ℂ) :
    linearGaussPhase k (q * c) ((q : ℤ) * d) / ((q * c : ℕ) : ℂ) ^ w =
      (q : ℂ) ^ (1 / 2 - w) * (linearGaussPhase k c d / (c : ℂ) ^ w) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (fun he => NeZero.ne (q * c) (by simp [he]))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqpow : (q : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Real.sqrt_eq_rpow, Complex.ofReal_cpow hqR.le]
    norm_num
  rw [linearGaussPhase_dilate, ← hqpow, Nat.cast_mul,
    ← Complex.ofReal_natCast q, ← Complex.ofReal_natCast c,
    Complex.mul_cpow_ofReal_nonneg hqR.le (by positivity),
    Complex.cpow_sub _ _ (by simpa using hqC)]
  ring

private abbrev OddBottomRow :=
  {u : ℕ × ℕ // 0 < u.1 ∧ 4 ∣ u.1 ∧ u.2 < u.1 ∧ Odd u.2}

private abbrev PrimitiveOddBottomRow :=
  {u : OddBottomRow // Nat.Coprime u.1.1 u.1.2}

private def oddBottomRowDilation :
    {q : ℕ // Odd q} × PrimitiveOddBottomRow ≃ OddBottomRow where
  toFun p := by
    obtain ⟨⟨q,hq⟩,⟨⟨⟨c,d⟩,hc,h₄,hd,ho⟩,hcd⟩⟩ := p
    exact ⟨(q * c, q * d), mul_pos (hq.pos) hc, dvd_mul_of_dvd_right h₄ q,
      Nat.mul_lt_mul_of_pos_left hd (hq.pos), hq.mul ho⟩
  invFun p := by
    obtain ⟨⟨c,d⟩,hc,h₄,hd,ho⟩ := p
    dsimp at *
    let q := Nat.gcd c d
    have hq₀ : 0 < q := Nat.gcd_pos_of_pos_left d hc
    have hq : Odd q := ho.of_dvd_nat (Nat.gcd_dvd_right c d)
    have hqd : q ∣ d := Nat.gcd_dvd_right c d
    have hqc : q ∣ c := Nat.gcd_dvd_left c d
    have h₄' : 4 ∣ c / q := by
      have h₄c : 4 ∣ q * (c / q) := by rwa [Nat.mul_div_cancel' hqc]
      exact (show Nat.Coprime 4 q from by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact hq.coprime_two_left.pow_left _).dvd_of_dvd_mul_left h₄c
    have ho' : Odd (d / q) :=
      ho.of_dvd_nat (Nat.div_dvd_of_dvd hqd)
    have hd' : d / q < c / q := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left q hn
      rw [Nat.mul_div_cancel' hqc, Nat.mul_div_cancel' hqd] at hh
      exact (not_le_of_gt hd) hh
    exact (⟨q,hq⟩, ⟨⟨(c / q,d / q), Nat.zero_lt_of_lt hd', h₄', hd', ho'⟩,
      Nat.coprime_div_gcd_div_gcd hq₀⟩)
  left_inv p := by
    obtain ⟨⟨q,hq⟩,⟨⟨⟨c,d⟩,hc,h₄,hd,ho⟩,hcd⟩⟩ := p
    have he : Nat.gcd (q * c) (q * d) = q := by
      rw [Nat.gcd_mul_left, hcd.gcd_eq_one, mul_one]
    have hq₀ := hq.pos
    apply Prod.ext
    · exact Subtype.ext he
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext <;> dsimp <;> rw [he, Nat.mul_div_cancel_left _ hq₀]
  right_inv p := by
    obtain ⟨⟨c,d⟩,hc,h₄,hd,ho⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right c d)

private noncomputable def halfArithmeticTerm (k : ℕ) (m : ℤ) (w : ℂ)
    (u : OddBottomRow) : ℂ :=
  letI : NeZero u.1.1 := ⟨u.2.1.ne'⟩
  linearGaussPhase k u.1.1 (u.1.2 : ℤ) / (u.1.1 : ℂ) ^ w *
    ZMod.stdAddChar ((m : ZMod u.1.1) * (u.1.2 : ZMod u.1.1))

private theorem halfArithmeticTerm_dilate (k : ℕ) (m : ℤ) (w : ℂ)
    (q : {q : ℕ // Odd q}) (u : PrimitiveOddBottomRow) :
    halfArithmeticTerm k m w (oddBottomRowDilation (q, u)) =
      (q.1 : ℂ) ^ (1 / 2 - w) * halfArithmeticTerm k m w u.1 := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨⟨⟨c,d⟩,hc,h₄,hd,ho⟩,hcd⟩ := u
  letI : NeZero c := ⟨hc.ne'⟩
  letI : NeZero (q * c) := ⟨(mul_pos hq.pos hc).ne'⟩
  change linearGaussPhase k (q * c) (↑(q * d) : ℤ) / (↑(q * c) : ℂ) ^ w *
      ZMod.stdAddChar ((m : ZMod (q * c)) * (↑(q * d) : ZMod (q * c))) =
    (q : ℂ) ^ (1 / 2 - w) * (linearGaussPhase k c (d : ℤ) / (c : ℂ) ^ w *
      ZMod.stdAddChar ((m : ZMod c) * (d : ZMod c)))
  have hchar : ZMod.stdAddChar ((q : ZMod (q * c)) * ((m : ZMod (q * c)) * (d : ZMod (q * c)))) =
      ZMod.stdAddChar ((m : ZMod c) * (d : ZMod c)) := by
    simpa only [map_mul, map_intCast, map_natCast] using
      stdAddChar_mul_lift q c ((m : ZMod (q * c)) * (d : ZMod (q * c)))
  rw [show (↑(q * d) : ℤ) = (q : ℤ) * d from Nat.cast_mul _ _,
    linearGaussPhase_weighted_dilate,
    show (↑(q * d) : ZMod (q * c)) = (q : ZMod (q * c)) * d from Nat.cast_mul _ _,
    show (m : ZMod (q * c)) * ((q : ZMod (q * c)) * d) = (q : ZMod (q * c)) * ((m : ZMod (q * c)) * (d : ZMod (q * c))) by ring, hchar, mul_assoc]

private theorem halfArithmeticTerm_factor (k : ℕ) (m : ℤ) (w : ℂ)
    (hs : Summable (halfArithmeticTerm k m w)) :
    (∑' u : OddBottomRow, halfArithmeticTerm k m w u) =
      (∑' q : {q : ℕ // Odd q}, (q.1 : ℂ) ^ (1 / 2 - w)) *
        (∑' u : PrimitiveOddBottomRow, halfArithmeticTerm k m w u.1) := by
  have hp := oddBottomRowDilation.summable_iff.mpr hs
  change Summable (fun p : {q : ℕ // Odd q} × PrimitiveOddBottomRow =>
    halfArithmeticTerm k m w (oddBottomRowDilation p)) at hp
  rw [← oddBottomRowDilation.tsum_eq, hp.tsum_prod]
  simp only [halfArithmeticTerm_dilate, tsum_mul_left, tsum_mul_right]

private theorem linearGaussPhase_fourier (k n : ℕ) [NeZero n] [NeZero (2 * n)] (m : ℤ) :
    let b := if Even k then m else -m
    (∑ d ∈ Finset.univ.filter (fun d : ZMod (2 * n) => d.val % 2 = 1),
      linearGaussPhase k (2 * n) (d.val : ℤ) *
        ZMod.stdAddChar ((m : ZMod (2 * n)) * d)) =
      (-1 : ℂ) ^ (k / 2) * (if Even k then 1 else -1) *
        ((2 * (n : ℂ)) / (Real.sqrt (2 * (↑(2 * n) : ℝ)) : ℂ)) *
        ((squareRootCount (2 * n) (b : ZMod (2 * n)) : ℂ) -
          (squareRootCount n (b : ZMod n) : ℂ)) := by
  let S := Finset.univ.filter (fun d : ZMod (2 * n) => d.val % 2 = 1)
  let D : ℂ := Real.sqrt (2 * (↑(2 * n) : ℝ))
  have h (b : ℤ) :
      (∑ d ∈ S, quadraticGauss (2 * n) d * ZMod.stdAddChar (-(d * (b : ZMod (2 * n))))) =
        (2 * (n : ℂ)) * ((squareRootCount (2 * n) (b : ZMod (2 * n)) : ℂ) -
          (squareRootCount n (b : ZMod n) : ℂ)) := by
    simpa only [S, map_intCast] using quadraticGauss_fourier_odd_reduced n (b : ZMod (2 * n))
  have he :
      (∑ d ∈ S, quadraticGauss (2 * n) (-d) * ZMod.stdAddChar ((m : ZMod (2 * n)) * d)) =
        (2 * (n : ℂ)) * ((squareRootCount (2 * n) (m : ZMod (2 * n)) : ℂ) -
          (squareRootCount n (m : ZMod n) : ℂ)) := by
    have hm := congrArg (starRingEnd ℂ) (h m)
    simp only [map_sum, map_mul, map_sub, map_ofNat, map_natCast, quadraticGauss_conj,
      stdAddChar_conj, neg_neg] at hm
    simpa only [mul_comm (↑m : ZMod (2 * n))] using hm
  have ho :
      (∑ d ∈ S, quadraticGauss (2 * n) d * ZMod.stdAddChar ((m : ZMod (2 * n)) * d)) =
        (2 * (n : ℂ)) * ((squareRootCount (2 * n) ((-m : ℤ) : ZMod (2 * n)) : ℂ) -
          (squareRootCount n ((-m : ℤ) : ZMod n) : ℂ)) := by
    simpa only [Int.cast_neg, mul_neg, neg_neg, mul_comm (↑m : ZMod (2 * n))] using h (-m)
  change (∑ d ∈ S, linearGaussPhase k (2 * n) (d.val : ℤ) *
      ZMod.stdAddChar ((m : ZMod (2 * n)) * d)) = _
  have hd (d : ZMod (2 * n)) : ((d.val : ℤ) : ZMod (2 * n)) = d := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [linearGaussPhase, hd]
  by_cases hk : Even k
  · simp only [hk, if_true, mul_one]
    calc
      _ = ((-1 : ℂ) ^ (k / 2) / D) *
          ∑ d ∈ S, quadraticGauss (2 * n) (-d) *
            ZMod.stdAddChar ((m : ZMod (2 * n)) * d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by rw [he]; dsimp only [D]; ring
  · simp only [hk, if_false]
    calc
      _ = (-((-1 : ℂ) ^ (k / 2)) / D) *
          ∑ d ∈ S, quadraticGauss (2 * n) d *
            ZMod.stdAddChar ((m : ZMod (2 * n)) * d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by rw [ho]; dsimp only [D]; ring


open scoped UpperHalfPlane Pointwise
private theorem exists_folding_weight {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (D : Set X) (hD : MeasurableSet D)
    (hf : ∀ x : X, {g : G | g • x ∈ D}.Finite)
    (hcov : ∀ x : X, ∃ g : G, g • x ∈ D) :
    ∃ W : X → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ 1) ∧
      (∀ x, x ∉ D → W x = 0) ∧ ∀ x, HasSum (fun g : G => W (g • x)) 1 := by
  classical
  let A := D.indicator (fun _ => (1 : ℝ))
  let B := fun x : X => ∑' g : G, A (g • x)
  have hA : Measurable A := measurable_const.indicator hD
  have hn : ∀ x, 0 ≤ A x := fun x => indicator_nonneg (fun _ _ => zero_le_one) _
  have hs (x : X) : Summable (fun g : G => A (g • x)) := by
    refine summable_of_ne_finset_zero (s := (hf x).toFinset) ?_
    intro g hg
    exact indicator_of_notMem (by simpa using hg : g • x ∉ D) _
  have hb (x : X) : 1 ≤ B x := by
    obtain ⟨g,hg⟩ := hcov x
    have h := (hs x).le_tsum g (fun i _ => hn _)
    rwa [show A (g • x) = 1 from indicator_of_mem hg _] at h
  have hinv (g : G) (x : X) : B (g • x) = B x := by
    unfold B
    simp only [← mul_smul]
    exact (Equiv.mulRight g).tsum_eq (fun a : G => A (a • x))
  refine ⟨fun x => A x / B x, hA.div (Measurable.tsum fun g => hA.comp (measurable_const_smul g)),
    fun x => div_nonneg (hn _) (zero_le_one.trans (hb x)), ?_, ?_, ?_⟩
  · intro x
    apply (div_le_one (zero_lt_one.trans_le (hb x))).mpr
    exact le_trans (by by_cases h : x ∈ D <;> simp [A,h] : A x ≤ 1) (hb x)
  · intro x hx
    simp [A,hx]
  · intro x
    simp_rw [hinv]
    have h := (hs x).hasSum.div_const (B x)
    rwa [show (∑' g : G, A (g • x)) / B x = 1 from div_self
      (zero_lt_one.trans_le (hb x)).ne'] at h

private theorem integral_fold_group {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
    (hgp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {W : X → ℝ} (hW : Measurable W) (hn : ∀ x, 0 ≤ W x)
    (hs : ∀ x, HasSum (fun g : G => W (g • x)) 1)
    {K : X → ℂ} (hK : Integrable K μ) :
    (∫ x, (W x : ℂ) * ∑' g : G, K (g • x) ∂μ) = ∫ x, K x ∂μ := by
  let F (g : G) (x : X) := (W x : ℂ) * K (g • x)
  let H (g : G) (x : X) := (W (g⁻¹ • x) : ℂ) * K x
  have hF (g : G) : AEStronglyMeasurable (F g) μ :=
    (Complex.continuous_ofReal.measurable.comp hW).aestronglyMeasurable.mul
      (hK.aestronglyMeasurable.comp_measurePreserving (hgp g))
  have hH (g : G) : AEStronglyMeasurable (H g) μ :=
    (Complex.continuous_ofReal.measurable.comp
      (hW.comp (measurable_const_smul g⁻¹))).aestronglyMeasurable.mul hK.aestronglyMeasurable
  have hsum (x : X) : HasSum (fun g : G => W (g⁻¹ • x)) 1 :=
    (Equiv.inv G).hasSum_iff.mpr (hs x)
  have hh (x : X) : (∑' g : G, H g x) = K x := by
    simpa only [H, ofReal_one, one_mul] using ((Complex.hasSum_ofReal.mpr (hsum x)).mul_right (K x)).tsum_eq
  have he (x : X) : (∑' g : G, ‖H g x‖ₑ) = ‖K x‖ₑ := by
    simp only [H, enorm_mul]
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hn _)]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun g => hn _) (hsum x).summable,
      (hsum x).tsum_eq, ENNReal.ofReal_one, one_mul]
  have hb : (∑' g : G, ∫⁻ x, ‖H g x‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun g => (hH g).enorm)]
    simp_rw [he]
    exact (hasFiniteIntegral_iff_enorm.mp hK.hasFiniteIntegral).ne
  have hf (g : G) : F g = fun x => H g (g • x) := by
    funext x
    simp [F,H]
  have h₁ (g : G) : (∫⁻ x, ‖F g x‖ₑ ∂μ) = ∫⁻ x, ‖H g x‖ₑ ∂μ := by
    rw [hf]
    exact (hgp g).lintegral_comp_emb (MeasurableEquiv.smul g).measurableEmbedding (fun x => ‖H g x‖ₑ)
  have h₂ (g : G) : (∫ x, F g x ∂μ) = ∫ x, H g x ∂μ := by
    rw [hf]
    exact (hgp g).integral_comp (MeasurableEquiv.smul g).measurableEmbedding (H g)
  have hbf : (∑' g : G, ∫⁻ x, ‖F g x‖ₑ ∂μ) ≠ ⊤ := by simp_rw [h₁]; exact hb
  calc
    _ = ∫ x, ∑' g : G, F g x ∂μ := by simp only [F, tsum_mul_left]
    _ = ∑' g : G, ∫ x, F g x ∂μ := integral_tsum hF hbf
    _ = ∑' g : G, ∫ x, H g x ∂μ := tsum_congr h₂
    _ = ∫ x, ∑' g : G, H g x ∂μ := (integral_tsum hH hb).symm
    _ = _ := by simp_rw [hh]

open Matrix.SpecialLinearGroup

private abbrev LevelFour := CongruenceSubgroup.Gamma0 4

private theorem sl_countable : Countable SL(2, ℤ) := by
  let m (g : SL(2, ℤ)) := fun i j => g i j
  refine Function.Injective.countable (f := m) ?_
  intro g h he
  ext i j
  exact congrFun (congrFun he i) j

private theorem sl_mp (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (mapGL ℝ g) volume

private theorem sl_meas : MeasurableConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => (sl_mp g).measurable⟩

private theorem gamma_meas : MeasurableConstSMul LevelFour ℍ :=
  ⟨fun g => (sl_mp g.val).measurable⟩

private theorem finite_visits_fd (z : ℍ) :
    {g : SL(2, ℤ) | g • z ∈ ModularGroup.fd}.Finite := by
  let inc := (mapGL (n := Fin 2) (R := ℤ) ℝ).rangeRestrict
  have hinj : Function.Injective inc := by
    intro g h he
    exact mapGL_injective (congrArg Subtype.val he)
  let T := z.im + z.im⁻¹
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := (mapGL (n := Fin 2) (R := ℤ) ℝ).range) (isCompact_singleton (x := z))
    (ModularGroup.isCompact_truncatedFundamentalDomain T)
  refine (hfin.preimage hinj.injOn).subset ?_
  intro g hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  refine ⟨g • z, ⟨z, rfl, rfl⟩, hg, ?_⟩
  change (↑(g • z) : ℂ).im ≤ T
  rw [slAction_eq_smul]
  exact slAction_im_le _ _ _ _ hdet z.im_pos

private abbrev FourCosets := SL(2, ℤ) ⧸ LevelFour

private def fourRegion : Set ℍ :=
  ⋃ q : FourCosets, (fun z : ℍ => (Quotient.out q : SL(2, ℤ)) • z) ⁻¹' ModularGroup.fd

private theorem fourRegion_measurable : MeasurableSet fourRegion :=
  MeasurableSet.iUnion fun q => ModularGroup.isClosed_fd.measurableSet.preimage
    (sl_mp (Quotient.out q)).measurable

private theorem fourRegion_covers (z : ℍ) : ∃ g : LevelFour, g • z ∈ fourRegion := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul LevelFour g
  refine ⟨h⁻¹, mem_iUnion.mpr ⟨(g : FourCosets), ?_⟩⟩
  change (Quotient.out (g : FourCosets)) • ((h.val)⁻¹ • z) ∈ ModularGroup.fd
  rw [hh, mul_smul, smul_inv_smul]
  exact hg

private theorem fourRegion_finite (z : ℍ) : {g : LevelFour | g • z ∈ fourRegion}.Finite := by
  have h (q : FourCosets) :
      {g : LevelFour | (Quotient.out q : SL(2, ℤ)) • (g • z) ∈ ModularGroup.fd}.Finite := by
    let f := fun g : LevelFour => (Quotient.out q : SL(2, ℤ)) * g.val
    have hi : Function.Injective f := fun g h he => Subtype.ext (mul_left_cancel he)
    exact ((finite_visits_fd z).preimage hi.injOn).subset fun g hg => by
      change ((Quotient.out q : SL(2, ℤ)) * g.val) • z ∈ ModularGroup.fd
      rw [mul_smul]
      exact hg
  refine (Set.finite_iUnion h).subset ?_
  intro g hg
  obtain ⟨q,hq⟩ := mem_iUnion.mp hg
  exact mem_iUnion.mpr ⟨q,hq⟩


open scoped NNReal
private def halfCoords (τ : ℍ) : ℝ × ℝ := (τ.re, τ.im)

private theorem halfCoords_embedding : MeasurableEmbedding halfCoords :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

private theorem halfCoords_mp :
    MeasurePreserving halfCoords (volume.comap UpperHalfPlane.coe)
      (volume.restrict (univ ×ˢ Ioi 0)) := by
  have hr : Set.range UpperHalfPlane.coe =
      Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi 0) := by
    ext z
    exact ⟨fun ⟨τ,hτ⟩ => hτ ▸ ⟨mem_univ _,τ.im_pos⟩, fun hz => ⟨⟨z,hz.2⟩,rfl⟩⟩
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurableEmbedding_coe.measurable,
      UpperHalfPlane.measurableEmbedding_coe.map_comap volume⟩
  rw [hr] at hc
  exact (Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (MeasurableSet.univ.prod measurableSet_Ioi)).comp hc

private noncomputable abbrev halfDensity (τ : ℍ) : ℝ≥0 := (1 / (NNReal.mk τ.im τ.im_pos.le)) ^ 2

private theorem halfDensity_measurable : Measurable halfDensity := by
  have h : Measurable (fun τ : ℍ => (NNReal.mk τ.im τ.im_pos.le)) :=
    by exact UpperHalfPlane.continuous_im.measurable.subtype_mk
  exact (measurable_const.div h).pow_const _

private theorem halfCoords_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : ℍ → X) (L : ℝ × ℝ → X) (he : ∀ τ, L (halfCoords τ) = (1 / τ.im : ℝ) ^ 2 • K τ) :
    Integrable K ↔ IntegrableOn L (univ ×ˢ Ioi 0) := by
  rw [UpperHalfPlane.volume_def, integrable_withDensity_iff_integrable_smul halfDensity_measurable]
  have h : (fun τ => halfDensity τ • K τ) = L ∘ halfCoords := by
    funext τ
    rw [Function.comp_apply, he, NNReal.smul_def]
    simp [halfDensity]
  rw [h]
  unfold IntegrableOn
  rw [← halfCoords_mp.map_eq, halfCoords_embedding.integrable_map_iff]

private theorem halfCoords_integral (K : ℍ → ℂ) (L : ℝ × ℝ → ℂ)
    (he : ∀ τ, L (halfCoords τ) = (1 / τ.im : ℝ) ^ 2 • K τ) :
    (∫ τ, K τ) = ∫ p in univ ×ˢ Ioi 0, L p := by
  rw [UpperHalfPlane.volume_def,
    integral_withDensity_eq_integral_toReal_smul (halfDensity_measurable.coe_nnreal_ennreal)
      (Eventually.of_forall fun τ => ENNReal.coe_lt_top),
    ← halfCoords_mp.integral_comp halfCoords_embedding L]
  congr 1 with τ
  rw [he]
  simp [halfDensity]


private noncomputable def stripMass (z : ℍ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => min (z.im ^ 2) 1) z.re

private theorem stripMass_integrable : Integrable stripMass := by
  let T := Icc (-1 : ℝ) 1
  let h (y : ℝ) := (1 / y) ^ 2 * min (y ^ 2) 1
  have hi : IntegrableOn h (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union
    · refine (integrableOn_const (C := (1 : ℝ)) (s := Ioc (0 : ℝ) 1) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun ?_ measurableSet_Ioc
      intro y hy
      have h₁ := hy.1
      have h₂ : y ^ 2 ≤ 1 := pow_le_one₀ h₁.le hy.2
      simp only [h,min_eq_left h₂]
      field_simp
    · refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).congr_fun ?_ measurableSet_Ioi
      intro y hy
      have h₁ : 1 < y := hy
      dsimp only
      rw [Real.rpow_neg (by linarith : 0 ≤ y), Real.rpow_two]
      simp [h,min_eq_right (one_le_pow₀ h₁.le)]
  let L (p : ℝ × ℝ) := (T.indicator (fun _ => (1 : ℝ)) p.1) * h p.2
  rw [halfCoords_integrable stripMass L]
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have ht : Integrable (T.indicator (fun _ => (1 : ℝ))) (volume.restrict univ) := by
      rw [Measure.restrict_univ, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    exact ht.mul_prod hi
  · intro τ
    by_cases ht : τ.re ∈ T
    · simp [L,halfCoords,stripMass,h,ht,show τ.re ∈ Icc (-1 : ℝ) 1 from ht]
    · simp [L,halfCoords,stripMass,ht,show τ.re ∉ Icc (-1 : ℝ) 1 from ht]

private theorem fd_volume_lt_top : volume ModularGroup.fd < ⊤ := by
  have h : IntegrableOn (fun _ : ℍ => (1 : ℝ)) ModularGroup.fd := by
    refine ((stripMass_integrable.const_mul 4).integrableOn).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := volume) ModularGroup.isClosed_fd.measurableSet] with τ hτ
    have hx : |τ.re| ≤ 1 / 2 := hτ.2
    have ht : τ.re ∈ Icc (-1 : ℝ) 1 := by
      rcases abs_le.mp hx with ⟨h₁,h₂⟩
      constructor <;> linarith
    have hy := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    rw [norm_one, stripMass, indicator_of_mem ht]
    rcases le_total (τ.im ^ 2) 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; norm_num
  simpa using ((integrableOn_const_iff (C := (1 : ℝ)) (by simp)).mp h)


private theorem fourRegion_volume_lt_top : volume fourRegion < ⊤ := by
  letI := Fintype.ofFinite FourCosets
  apply lt_of_le_of_lt (measure_iUnion_fintype_le volume _)
  apply ENNReal.sum_lt_top.mpr
  intro q hq
  rw [(sl_mp (Quotient.out q)).measure_preimage ModularGroup.isClosed_fd.measurableSet.nullMeasurableSet]
  exact fd_volume_lt_top

private theorem levelFour_weight :
    ∃ W : ℍ → ℝ, Measurable W ∧ (∀ z, 0 ≤ W z) ∧ (∀ z, W z ≤ 1) ∧
      (∀ z, z ∉ fourRegion → W z = 0) ∧
      ∀ K : ℍ → ℂ, Integrable K →
        (∫ z, (W z : ℂ) * ∑' g : LevelFour, K (g • z)) = ∫ z, K z := by
  letI := sl_countable
  letI := gamma_meas
  obtain ⟨W,hm,hn,hu,hs,hw⟩ :=
    exists_folding_weight fourRegion fourRegion_measurable fourRegion_finite fourRegion_covers
  exact ⟨W,hm,hn,hu,hs,fun K hK =>
    integral_fold_group (fun g : LevelFour => sl_mp g.val) hm hn hw hK⟩
private noncomputable def heightCost (τ : ℍ) : ℝ := 1 + τ.im + τ.im⁻¹

private theorem heightCost_one (τ : ℍ) : 1 ≤ heightCost τ :=
  (le_add_of_nonneg_right τ.im_pos.le).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr τ.im_pos.le))

private theorem heightCost_pos (τ : ℍ) : 0 < heightCost τ :=
  zero_lt_one.trans_le (heightCost_one _)

private theorem heightCost_inv (τ : ℍ) : τ.im⁻¹ ≤ heightCost τ :=
  le_add_of_nonneg_left (add_nonneg zero_le_one τ.im_pos.le)

private theorem heightCost_self (τ : ℍ) : τ.im ≤ heightCost τ :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr τ.im_pos.le))

private theorem sl_height_estimate (g : SL(2, ℤ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 1 / 2 ≤ τ.im →
      ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ ≤ A * τ.im ∧
      heightCost (g • τ) ≤ A * τ.im := by
  let c : ℂ := g 1 0
  let d : ℂ := g 1 1
  let B := ‖c‖ * 3 + ‖d‖ * 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 7 + B ^ 2, by positivity, fun τ hx hy => ?_⟩
  have hpos := τ.im_pos
  have hτ : ‖(τ : ℂ)‖ ≤ 3 * τ.im := by
    have ha := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
    rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos hpos] at ha
    linarith
  have hD : ‖c * (τ : ℂ) + d‖ ≤ B * τ.im := by
    calc
      _ ≤ ‖c‖ * ‖(τ : ℂ)‖ + ‖d‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖c‖ * (3 * τ.im) + ‖d‖ * (2 * τ.im) :=
        add_le_add (mul_le_mul_of_nonneg_left hτ (norm_nonneg _))
          (le_mul_of_one_le_right (norm_nonneg _) (by linarith))
      _ = _ := by dsimp [B]; ring
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have hinv : (g • τ).im⁻¹ ≤ B ^ 2 * τ.im := by
    change (↑(g • τ) : ℂ).im⁻¹ ≤ B ^ 2 * τ.im
    rw [slAction_eq_smul, slAction_im _ _ _ _ hdet hpos, inv_div, UpperHalfPlane.coe_im, div_le_iff₀ hpos]
    calc
      _ ≤ (B * τ.im) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD _
      _ = _ := by ring
  have hup : (g • τ).im ≤ τ.im + τ.im⁻¹ := by
    change (↑(g • τ) : ℂ).im ≤ _
    rw [slAction_eq_smul]
    exact slAction_im_le _ _ _ _ hdet hpos
  have hle : τ.im⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; norm_num; exact hy
  have hb := mul_nonneg hB hpos.le
  constructor
  · exact hD.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) hpos.le)
  · unfold heightCost
    linarith

private theorem cform_height_estimate {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (g : SL(2, ℤ)) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 1 / 2 ≤ τ.im →
      ‖f (↑(g • τ) : ℂ)‖ * heightCost (g • τ) ^ N ≤ M := by
  let κ : ℝ := k + 1 / 2
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  obtain ⟨A,hA,ha⟩ := sl_height_estimate g
  obtain ⟨C,Y,hC,hdec⟩ := cusp_form_slash_exp_decay hf _ _ _ _ hdet
  obtain ⟨B,hB,hg⟩ := cusp_form_growth hf
  let b := Real.pi / 8
  have hb : 0 < b := by dsimp [b]; positivity
  have hd := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (κ + N) b hb
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp (hd.eventually (gt_mem_nhds zero_lt_one))
  let T := max 1 (max (Y + 1) U)
  have ht : 1 ≤ T := le_max_left _ _
  have hT : 0 < T := zero_lt_one.trans_le ht
  refine ⟨B * (A * T) ^ (κ / 2) * (A * T) ^ N + C * A ^ (κ + (N : ℝ)),
    by positivity, fun τ hx hy => ?_⟩
  have hpos := τ.im_pos
  have ⟨hd₁,hd₂⟩ := ha τ hx hy
  have hc := heightCost_pos (g • τ)
  by_cases hle : τ.im ≤ T
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hu := hd₂.trans (mul_le_mul_of_nonneg_left hle hA.le)
    have ha' := hg (↑(g • τ) : ℂ) (g • τ).im_pos
    change ‖f (↑(g • τ) : ℂ)‖ ≤ B * (g • τ).im ^ (-(κ / 2)) at ha'
    rw [Real.rpow_neg (g • τ).im_pos.le, ← Real.inv_rpow (g • τ).im_pos.le] at ha'
    exact mul_le_mul (ha'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (inv_nonneg.mpr (g • τ).im_pos.le)
        ((heightCost_inv _).trans hu) (by positivity)) hB))
      (pow_le_pow_left₀ hc.le hu N) (by positivity) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hY : Y < τ.im := by
      have ht : Y + 1 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hu : U ≤ τ.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_not_ge hle)
    have hlim : τ.im ^ (κ + (N : ℝ)) * Real.exp (-b * τ.im) < 1 := hU _ hu
    let D := ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖
    have hD : 0 < D := norm_pos_iff.mpr (slash_denom_ne_zero _ _ _ _ hdet τ.im_pos)
    have h₀ : ‖f (↑(g • τ) : ℂ)‖ / D ^ κ ≤ C * Real.exp (-b * τ.im) := by
      rw [slAction_eq_smul]
      exact hdec τ hY τ.im_pos
    have h₁ := (div_le_iff₀ (Real.rpow_pos_of_pos hD κ)).mp h₀
    calc
      _ ≤ C * Real.exp (-b * τ.im) * (A * τ.im) ^ κ * (A * τ.im) ^ N :=
        mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hD.le hd₁ hκ) (by positivity)))
          (pow_le_pow_left₀ hc.le hd₂ N) (by positivity) (by positivity)
      _ = C * A ^ (κ + (N : ℝ)) * (τ.im ^ (κ + (N : ℝ)) * Real.exp (-b * τ.im)) := by
        rw [mul_assoc _ ((A * τ.im) ^ κ), ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
          Real.mul_rpow hA.le hpos.le]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hlim.le

private theorem cform_fourRegion_bound {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ fourRegion, ‖f τ‖ * heightCost τ ^ N ≤ M := by
  choose B hB hb using fun q : FourCosets =>
    cform_height_estimate hf (Quotient.out q : SL(2, ℤ))⁻¹ N
  obtain ⟨M,h⟩ := Finite.bddAbove_range B
  refine ⟨max 0 M,le_max_left _ _,fun τ hτ => ?_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hτ
  let g : SL(2, ℤ) := Quotient.out q
  change g • τ ∈ ModularGroup.fd at hq
  have hx : |(g • τ).re| ≤ 1 := le_trans hq.2 (by norm_num)
  have hy : 1 / 2 ≤ (g • τ).im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hq, (g • τ).im_pos]
  have he := hb q (g • τ) hx hy
  change ‖f (↑(g⁻¹ • g • τ) : ℂ)‖ * heightCost (g⁻¹ • g • τ) ^ N ≤ _ at he
  rw [inv_smul_smul] at he
  exact he.trans ((h (mem_range_self q)).trans (le_max_right _ _))


private noncomputable def zeroFactor (ν : ℂ) (τ : ℍ) : ℂ :=
  weightZeroFourierReg ((1 + ν) / 2) τ.re τ.im

private theorem zeroFactor_invariant (ν : ℂ) (g : LevelFour) (τ : ℍ) :
    zeroFactor ν (g • τ) = zeroFactor ν τ := by
  let G := g.val
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using G.det_coe
  change weightZeroFourierReg _ (↑(G • τ) : ℂ).re (↑(G • τ) : ℂ).im = _
  rw [slAction_eq_smul]
  exact weightZeroFourierReg_invariant _ _ _ _ _ hdet τ.im_pos

private theorem zeroFactor_growth (ν : ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ τ : ℍ, ‖zeroFactor ν τ‖ ≤ C * heightCost τ ^ N := by
  obtain ⟨C,N,hC,h⟩ := weightZeroFourierReg_global_growth ((1 + ν) / 2)
  exact ⟨C,N,hC,fun τ => h τ τ.im_pos⟩

private theorem measurable_zeroFactor (ν : ℂ) : Measurable (zeroFactor ν) :=
  measurable_weightZeroFourierReg ((1 + ν) / 2)

private noncomputable def halfSeed (f : ℂ → ℂ) (w : ℂ) (τ : ℍ) : ℂ :=
  (Ico (0 : ℝ) 1).indicator (fun _ => f τ * (τ.im : ℂ) ^ w) τ.re

private noncomputable def stripKernel (ν : ℂ) (f : ℂ → ℂ) (w : ℂ) (τ : ℍ) : ℂ :=
  zeroFactor ν τ * halfSeed f w τ

private theorem stripKernel_measurable {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (ν w : ℂ) : Measurable (stripKernel ν f w) := by
  have hF : Continuous (fun τ : ℍ => f τ) := by
    apply continuous_iff_continuousAt.mpr
    exact fun τ => (hf.1 τ τ.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hP : Continuous (fun τ : ℍ => (τ.im : ℂ) ^ w) :=
    continuousOn_univ.mp ((continuousOn_ofReal_cpow_const w).comp
      UpperHalfPlane.continuous_im.continuousOn (fun τ _ => τ.im_pos))
  have h : halfSeed f w = (UpperHalfPlane.re ⁻¹' Ico (0 : ℝ) 1).indicator
      (fun τ : ℍ => f τ * (τ.im : ℂ) ^ w) := by
    funext τ
    by_cases h : τ.re ∈ Ico 0 1 <;> simp [halfSeed,h]
  unfold stripKernel
  rw [h]
  exact (measurable_zeroFactor ν).mul ((hF.mul hP).measurable.indicator
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable))

private theorem stripKernel_integrable {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (ν : ℂ) : ∃ R : ℝ, ∀ w : ℂ, R < w.re → Integrable (stripKernel ν f w) := by
  let t : ℝ := ((k : ℝ) + 1 / 2) / 2
  obtain ⟨C,N,hC,hc⟩ := zeroFactor_growth ν
  obtain ⟨B,hB,hb⟩ := cusp_form_growth hf
  refine ⟨t + N + 2,fun w hw => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt w.re
  obtain ⟨M,hM,hg⟩ := cform_height_estimate hf 1 (N + m)
  let A := C * 3 ^ N * B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw₀ : 0 ≤ w.re := by have : 0 ≤ t := by dsimp [t]; positivity
                            linarith [(Nat.cast_nonneg (α := ℝ) N)]
  refine (stripMass_integrable.const_mul (A + C * M)).mono'
    (stripKernel_measurable hf ν w).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hy := τ.im_pos
  have hmass : 0 ≤ stripMass τ :=
    indicator_nonneg (fun _ _ => le_min (sq_nonneg _) zero_le_one) _
  by_cases hx : τ.re ∈ Ico 0 1
  · have hx' : |τ.re| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2.le
    have hx₁ : τ.re ∈ Icc (-1 : ℝ) 1 := abs_le.mp hx'
    dsimp only [stripKernel, halfSeed, stripMass]
    rw [indicator_of_mem hx, indicator_of_mem hx₁, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hy]
    rcases le_total τ.im 1 with h | h
    · rw [min_eq_left (pow_le_one₀ hy.le h)]
      have hcost : heightCost τ ≤ 3 * τ.im⁻¹ := by
        have h₀ : 1 ≤ τ.im⁻¹ := (one_le_inv₀ hy).mpr h
        unfold heightCost
        linarith
      have hfac : ‖zeroFactor ν τ‖ ≤ C * 3 ^ N * (τ.im ^ (-(N : ℝ))) := by
        refine (hc τ).trans ?_
        rw [Real.rpow_neg hy.le, Real.rpow_natCast, mul_assoc, ← inv_pow, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (heightCost_pos _).le hcost N) hC
      have hff : ‖f τ‖ ≤ B * τ.im ^ (-t) := hb τ hy
      calc
        _ ≤ (C * 3 ^ N * (τ.im ^ (-(N : ℝ)))) * (B * τ.im ^ (-t) * τ.im ^ w.re) :=
          mul_le_mul hfac (mul_le_mul_of_nonneg_right hff (by positivity)) (by positivity) (by positivity)
        _ = A * τ.im ^ (-(N : ℝ) + -t + w.re) := by
          rw [Real.rpow_add hy,Real.rpow_add hy]
          dsimp [A]
          ring
        _ ≤ (A + C * M) * τ.im ^ 2 := by
          rw [← Real.rpow_two]
          exact mul_le_mul (le_add_of_nonneg_right (by positivity))
            (Real.rpow_le_rpow_of_exponent_ge hy h (by linarith)) (by positivity) (by positivity)
    · rw [min_eq_right (one_le_pow₀ h), mul_one]
      have hp : τ.im ^ w.re ≤ heightCost τ ^ m := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow hy.le (heightCost_self _) hw₀).trans
          (Real.rpow_le_rpow_of_exponent_le (heightCost_one _) hm.le)
      have hg' : ‖f τ‖ * heightCost τ ^ (N + m) ≤ M := by
        simpa only [one_smul] using hg τ hx' (by linarith)
      calc
        _ ≤ C * heightCost τ ^ N * (‖f τ‖ * heightCost τ ^ m) :=
          mul_le_mul (hc τ) (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by positivity)
            (mul_nonneg hC (pow_nonneg (heightCost_pos _).le _))
        _ = C * (‖f τ‖ * heightCost τ ^ (N + m)) := by rw [pow_add]; ring
        _ ≤ _ := le_add_of_nonneg_of_le hA (mul_le_mul_of_nonneg_left hg' hC)
  · simp only [stripKernel,halfSeed,indicator_of_notMem hx,mul_zero,norm_zero]
    exact mul_nonneg (add_nonneg hA (mul_nonneg hC hM)) hmass

private theorem stripKernel_integral {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (a : ℕ → ℂ) (ha : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => a (n + 1) * fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z))
    (ν w : ℂ) (hi : Integrable (stripKernel ν f w)) :
    (∫ τ, stripKernel ν f w τ) = mellin (rankinStrip ν f) (w - 1 / 2) := by
  let G (x y : ℝ) := f ((x : ℂ) + (y : ℂ) * I) * weightZeroFourierReg ((1 + ν) / 2) x y
  let A (y : ℝ) := (((1 / y) ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ w
  let L (p : ℝ × ℝ) := (Ico (0 : ℝ) 1).indicator (fun x => A p.2 * G x p.2) p.1
  have hL (τ : ℍ) : L (halfCoords τ) = (1 / τ.im : ℝ) ^ 2 • stripKernel ν f w τ := by
    dsimp only [L,halfCoords,G,A,stripKernel,zeroFactor,halfSeed]
    rw [Complex.real_smul]
    have he : (τ.re : ℂ) + (τ.im : ℂ) * I = τ := Complex.re_add_im _
    by_cases h : τ.re ∈ Ico 0 1
    · rw [indicator_of_mem h, indicator_of_mem h, he]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,mul_zero]
  have hi' := (halfCoords_integrable _ _ hL).mp hi
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi'
  rw [halfCoords_integral _ _ hL, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod_symm L hi', mellin]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have hc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy'.ne'
  have he : (∫ x in Ioo (0 : ℝ) 1, G x y) = (Real.sqrt y : ℂ) * rankinStrip ν f y :=
    rankin_horizontal_pairing ν f a hf ha hy'
  dsimp only [L]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo, integral_const_mul, he,
    smul_eq_mul, ← mul_assoc]
  have hsq : (Real.sqrt y : ℂ) = (y : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy'.le]
    norm_num
  rw [hsq]
  congr 1
  have hA : A y = (y : ℂ) ^ (-2 + w : ℂ) := by
    rw [Complex.cpow_add _ _ hc, Complex.cpow_neg, Complex.cpow_two]
    simp [A]
  rw [hA, ← Complex.cpow_add _ _ hc]
  congr 1
  ring

private theorem meromorphicAt_parametric_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : ℂ → X → ℂ} {s₀ : ℂ} {m : ℕ} {r : ℝ} (hr : 0 < r)
    {H H' : ℂ → X → ℂ} {envelope : X → ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] s₀, ∀ᵐ x ∂μ, H s x = (s - s₀) ^ m * K s x)
    (hH : ∀ s ∈ Metric.ball s₀ r, Integrable (H s) μ)
    (hH' : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (H' s) μ)
    (hderiv : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun w => H w x) (H' s x) s)
    (hdom : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ r, ‖H' s x‖ ≤ envelope x)
    (henvelope : Integrable envelope μ) :
    MeromorphicAt (fun s => ∫ x, K s x ∂μ) s₀ := by
  have ha : AnalyticAt ℂ (fun s => ∫ x, H s x ∂μ) s₀ := by
    apply DifferentiableOn.analyticAt _ (Metric.ball_mem_nhds s₀ hr)
    intro s hs
    have hball := Metric.isOpen_ball.mem_nhds hs
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
      ((show ∀ᶠ w in 𝓝 s, w ∈ Metric.ball s₀ r from hball).mono
        fun w hw => (hH w hw).aestronglyMeasurable)
      (hH s hs) (hH' s hs) hdom henvelope hderiv).2.differentiableAt.differentiableWithinAt
  have he : (fun s => ∫ x, H s x ∂μ) =ᶠ[𝓝[≠] s₀]
      (fun s => (s - s₀) ^ m • ∫ x, K s x ∂μ) := by
    filter_upwards [hK] with s hs
    rw [smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae hs
  have hv := ha.meromorphicAt
  have heq := hv.congr he
  exact heq.div (((analyticAt_id.sub analyticAt_const).pow m).meromorphicAt) |>.congr (by
    filter_upwards [self_mem_nhdsWithin (s := ({s₀} : Set ℂ)ᶜ)] with s hs
    have hn : s ≠ s₀ := by simpa using hs
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn)))

private theorem meromorphicAt_of_dominated_holomorphic_period {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : ℂ → X → ℂ} {s₀ : ℂ} {m : ℕ} {r : ℝ} (hr : 0 < r)
    {H : ℂ → X → ℂ} {envelope : X → ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] s₀, ∀ᵐ x ∂μ, H s x = (s - s₀) ^ m * K s x)
    (hH : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (H s) μ)
    (hH' : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (fun x => deriv (fun w => H w x) s) μ)
    (holo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun s => H s x) (Metric.ball s₀ r))
    (hdom : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ r, ‖H s x‖ ≤ envelope x)
    (henvelope : Integrable envelope μ) :
    MeromorphicAt (fun s => ∫ x, K s x ∂μ) s₀ := by
  have hr2 : 0 < r / 2 := by positivity
  have hsubset : Metric.ball s₀ (r / 2) ⊆ Metric.ball s₀ r :=
    Metric.ball_subset_ball (by linarith)
  refine meromorphicAt_parametric_integral hr2 hK ?_ (fun s hs => hH' s (hsubset hs))
    ?_ ?_ (henvelope.const_mul (4 / r))
  · intro s hs
    exact henvelope.mono' (hH s (hsubset hs)) (hdom.mono fun x hx => hx s (hsubset hs))
  · filter_upwards [holo] with x hx s hs
    exact (hx.differentiableAt (Metric.isOpen_ball.mem_nhds (hsubset hs))).hasDerivAt
  · filter_upwards [holo, hdom] with x hx hb s hs
    have hsub : Metric.ball s (r / 2) ⊆ Metric.ball s₀ r := by
      intro w hw
      have hsw := Metric.mem_ball.mp hw
      have hs0 := Metric.mem_ball.mp hs
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle w s s₀) (by linarith))
    have hmaps : MapsTo (fun w => H w x) (Metric.ball s (r / 2))
        (Metric.closedBall (H s x) (2 * envelope x)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb w (hsub hw), hb s (hsubset hs)])
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hx.mono hsub) hmaps hr2
    convert h using 1
    field_simp
    <;> ring


private theorem measurable_parameter_deriv {X : Type*} [MeasurableSpace X]
    {H : ℂ → X → ℂ} (hH : ∀ s, Measurable (H s)) {s : ℂ}
    (hd : ∀ x, DifferentiableAt ℂ (fun w => H w x) s) :
    Measurable (fun x => deriv (fun w => H w x) s) := by
  let D (t : ℂ) (x : X) := t⁻¹ * (H (s+t) x - H s x)
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℂ)) (f:=D)
  · intro t
    exact measurable_const.mul ((hH _).sub (hH _))
  · rw [tendsto_pi_nhds]
    intro x
    simpa only [smul_eq_mul, D] using (hd x).hasDerivAt.tendsto_slope_zero

private def RegularHalfFamily (f : ℂ → ℂ) (E : ℂ → ℍ → ℂ) : Prop :=
  ∀ w₀ : ℂ, ∃ (m : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → ℍ → ℂ),
    0 < r ∧ 0 ≤ C ∧
    (∀ᶠ w in 𝓝[≠] w₀, ∀ τ, H w τ = (w - w₀) ^ m * E w τ) ∧
    (∀ w, Measurable (H w)) ∧
    (∀ τ, DifferentiableOn ℂ (fun w => H w τ) (Metric.ball w₀ r)) ∧
    (∀ w ∈ Metric.ball w₀ r, ∀ τ, ‖H w τ‖ ≤ C * ‖f τ‖ * heightCost τ ^ N)


private abbrev PrimitiveFour := {v : ℤ × ℤ // 4 ∣ v.1 ∧ IsCoprime v.1 v.2}

private def fourRow (g : LevelFour) : PrimitiveFour :=
  ⟨(g.val 1 0, g.val 1 1),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (CongruenceSubgroup.Gamma0_mem.mp g.property),
    ModularGroup.bottom_row_coprime g.val⟩

private def stripMatrices (τ : ℍ) : Set LevelFour :=
  {g | (g • τ).re ∈ Ico (0 : ℝ) 1}

private theorem translate_row (a b c d t : ℤ) (h : a * d - b * c = 1)
    {z : ℂ} (hz : 0 < z.im) :
    slAction (a + t * c) (b + t * d) c d z = slAction a b c d z + (t : ℂ) := by
  have hn := slash_denom_ne_zero _ _ _ _ h hz
  unfold slAction
  push_cast
  field_simp
  <;> ring

private theorem equal_rows_translate {a b A B c d : ℤ}
    (hg : a * d - b * c = 1) (hh : A * d - B * c = 1) :
    ∃ t : ℤ, a = A + t * c ∧ b = B + t * d := by
  refine ⟨b * A - a * B, ?_, ?_⟩
  · linear_combination A * hg - a * hh
  · linear_combination B * hg - b * hh

private theorem fourRow_bijective (τ : ℍ) :
    Function.Bijective (fun g : stripMatrices τ => fourRow g.val) := by
  constructor
  · intro g h he
    let G := g.val.val
    let H := h.val.val
    have hc : G 1 0 = H 1 0 := congrArg (fun p : PrimitiveFour => p.val.1) he
    have hd : G 1 1 = H 1 1 := congrArg (fun p : PrimitiveFour => p.val.2) he
    have hg : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using G.det_coe
    have hh : H 0 0 * H 1 1 - H 0 1 * H 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using H.det_coe
    rw [hc, hd] at hg
    obtain ⟨t,ha,hb⟩ := equal_rows_translate hg hh
    have hs : (↑(G • τ) : ℂ) = (↑(H • τ) : ℂ) + t := by
      rw [slAction_eq_smul, slAction_eq_smul, ha,hb,hc,hd, translate_row _ _ _ _ _ hh τ.im_pos]
    have hx : (G • τ).re = (H • τ).re + t := by
      simpa only [Complex.add_re, Complex.intCast_re] using! congrArg Complex.re hs
    have hg' : (G • τ).re ∈ Ico (0 : ℝ) 1 := g.property
    have hh' : (H • τ).re ∈ Ico (0 : ℝ) 1 := h.property
    have h₁ : (-1 : ℝ) < t := by linarith [hg'.1, hh'.2]
    have h₂ : (t : ℝ) < 1 := by linarith [hg'.2, hh'.1]
    have ht : t = 0 := by
      have : -1 < t := by exact_mod_cast h₁
      have : t < 1 := by exact_mod_cast h₂
      omega
    simp only [ht,zero_mul,add_zero] at ha hb
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext G H
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · rintro ⟨⟨c,d⟩,hc,hcd⟩
    change (4 : ℤ) ∣ c at hc
    change IsCoprime c d at hcd
    obtain ⟨u,v,h⟩ := hcd
    have hdet : v * d - (-u) * c = 1 := by linear_combination h
    let t := -⌊(slAction v (-u) c d τ).re⌋
    let G : SL(2, ℤ) := ⟨!![v + t * c, -u + t * d; c, d], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet⟩
    have hm : G ∈ LevelFour := CongruenceSubgroup.Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd c 4).mpr hc)
    let g : LevelFour := ⟨G, hm⟩
    have hs : g ∈ stripMatrices τ := by
      change (↑(G • τ) : ℂ).re ∈ Ico (0 : ℝ) 1
      rw [slAction_eq_smul]
      change (slAction (v + t * c) (-u + t * d) c d τ).re ∈ _
      rw [translate_row _ _ _ _ _ hdet τ.im_pos, Complex.add_re, Complex.intCast_re]
      dsimp only [t]
      rw [Int.cast_neg, ← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    exact ⟨⟨g,hs⟩, rfl⟩

private theorem halfKernel_reflected (k : ℕ) (w : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    halfKernel k (w - ((k : ℂ) + 1 / 2)) y (-x) =
      ((((y : ℂ) - (x : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) ^ (2 * k + 1)) /
        ((y ^ 2 + x ^ 2 : ℝ) : ℂ) ^ w := by
  let q : ℂ := (y : ℂ) - (x : ℂ) * Complex.I
  let p : ℂ := (y : ℂ) + (x : ℂ) * Complex.I
  have hq : 0 < q.re := by simpa [q, Complex.mul_re] using hy
  have hp : 0 < p.re := by simpa [p, Complex.mul_re] using hy
  have hq₀ : q ≠ 0 := fun he => by simp [he] at hq
  have hp₀ : p ≠ 0 := fun he => by simp [he] at hp
  have hqp : (q * p) = ((y ^ 2 + x ^ 2 : ℝ) : ℂ) := by
    dsimp only [q, p]
    push_cast
    linear_combination - (x : ℂ) ^ 2 * Complex.I_sq
  have hs :
      (q ^ (1 / 2 : ℂ)) ^ (2 * k + 1 : ℕ) = q ^ ((k : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have hlog : Complex.log (q * p) = Complex.log q + Complex.log p := by
    apply (Complex.log_mul_eq_add_log_iff hq₀ hp₀).mpr
    have hqa := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq))
    have hpa := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
    exact ⟨by linarith [hqa.1, hpa.1], by linarith [hqa.2, hpa.2]⟩
  have hpow : (q * p) ^ w = q ^ w * p ^ w := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq₀ hp₀), hlog,
      Complex.cpow_def_of_ne_zero hq₀, Complex.cpow_def_of_ne_zero hp₀, add_mul, Complex.exp_add]
  unfold halfKernel
  rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, ← hqp, hpow, hs]
  change p ^ (-(w - ((k : ℂ) + 1 / 2) + (k : ℂ) + 1 / 2)) *
    q ^ (-(w - ((k : ℂ) + 1 / 2))) = _
  rw [show -(w - ((k : ℂ) + 1 / 2) + (k : ℂ) + 1 / 2) = -w by ring,
    show -(w - ((k : ℂ) + 1 / 2)) = ((k : ℂ) + 1 / 2) + -w by ring,
    Complex.cpow_add _ _ hq₀, Complex.cpow_neg, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def positiveRowTerm (k : ℕ) (w : ℂ) (τ : ℍ)
    (c : ℕ) [NeZero c] (d : ℤ) : ℂ :=
  ((τ.im : ℂ) ^ w / (c : ℂ) ^ (2 * w - ((k : ℂ) + 1 / 2))) *
    linearGaussPhase k c (-d) *
      halfKernel k (w - ((k : ℂ) + 1 / 2)) τ.im (-(τ.re + (d : ℝ) / c))

private theorem positiveRowTerm_raw (k : ℕ) (w : ℂ) (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ)) (τ : ℍ) :
    ((quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) *
      ((((c : ℂ) * τ + (d : ℂ)) / Complex.I) ^ (1 / 2 : ℂ))) ^ (2 * k + 1) *
      ((slAction a b c d τ).im : ℂ) ^ w = positiveRowTerm k w τ c d := by
  let x := τ.re
  let y := τ.im
  have hy : 0 < y := τ.im_pos
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let u : ℝ := x + (d : ℝ) / c
  let q : ℂ := (y : ℂ) - (u : ℂ) * Complex.I
  let D : ℂ := (c : ℂ) * z + (d : ℂ)
  let g := quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)
  have hcr : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hcr.ne'
  have hq : q ≠ 0 := by
    intro h
    have hp := congrArg Complex.re h
    simpa [q, Complex.mul_re, hy.ne'] using hp
  have he : z = τ := Complex.re_add_im _
  have hz : z.im = y := by rw [he]; rfl
  have hzi : 0 < z.im := hz ▸ hy
  have hD : D / Complex.I = (c : ℂ) * q := by
    dsimp [D, q, u, z]
    rw [Complex.div_I]
    push_cast
    field_simp [hcc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hnorm : ‖D‖ ^ (2 : ℕ) = (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [D, z, u]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
      zero_mul, mul_one, add_zero, zero_add, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im]
    field_simp [hcr.ne']
    ring

  have hg : g ^ (2 * k + 1) = linearGaussPhase k c (-d) := by
    have hfour : g ^ (4 : ℕ) = -1 :=
      normalizedGauss_fourth d b c a (by rwa [mul_comm d a]) hc
    rw [fourth_root_neg_one_odd_pow _ hfour]
    unfold linearGaussPhase g
    simp only [Int.cast_neg,neg_neg,map_div₀,quadraticGauss_conj,Complex.conj_ofReal]
    split_ifs <;> ring
  have him := slAction_im a b (c : ℤ) d hdet hzi
  push_cast at him
  change (slAction a b c d z).im = z.im / ‖D‖ ^ 2 at him
  have hcpow :
      ((c : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * k + 1 : ℕ) = (c : ℂ) ^ ((k : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  rw [← he]
  change (g * (D / Complex.I) ^ (1 / 2 : ℂ)) ^ (2 * k + 1) * ((slAction a b c d z).im : ℂ) ^ w = _
  unfold positiveRowTerm
  rw [halfKernel_reflected _ _ _ τ.im_pos,
    him, hz, hnorm, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hy.le (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul, hD,
    ← Complex.ofReal_natCast c, real_scale_cpow hcr hq,
    mul_pow, mul_pow, Complex.ofReal_natCast, hcpow, hg, Complex.cpow_sub _ _ hcc]
  simp only [div_eq_mul_inv, mul_inv_rev,inv_inv]
  dsimp only [q, u, x, y]
  ring

private theorem cform_positive_row {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (w : ℂ) (a b : ℤ) (c : ℕ) [NeZero c] (d : ℤ)
    (hdet : a * d - b * (c : ℤ) = 1) (hc : (4 : ℤ) ∣ (c : ℤ)) (τ : ℍ) :
    f (slAction a b c d τ) * ((slAction a b c d τ).im : ℂ) ^ w =
      f τ * positiveRowTerm k w τ c d := by
  rw [cform_gauss_action hf a b c d hdet hc τ.im_pos, mul_assoc,
    positiveRowTerm_raw k w a b c d hdet hc τ]

private theorem cform_translate {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (t : ℤ) {z : ℂ} (hz : 0 < z.im) : f (z + t) = f z := by
  let U : Set ℂ := {v : ℂ | 0 < v.im}
  have ha : AnalyticOnNhd ℂ (fun v => f (v + t)) U := by
    intro v hv
    have hp : 0 < (v + t).im := by simpa using (show 0 < v.im from hv)
    exact (hf.1 _ hp).comp (f := fun u : ℂ => u + t) (by fun_prop)
  obtain ⟨w,hw,hn⟩ := theta_nonzero_somewhere
  have he : (fun v => f (v + t)) =ᶠ[𝓝 w] f := by
    filter_upwards [(theta_analytic _ hw).continuousAt.eventually_ne hn,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show w ∈ U from hw)] with v hθ hv
    have ht : theta (v + t) = theta v := by
      rw [theta_eq_jacobiTheta, theta_eq_jacobiTheta, mul_add, mul_comm 2 (t : ℂ),
        jacobiTheta_shift]
    have h := hf.2.1 1 t 0 1 (by ring) (dvd_zero _) v hv
    simp only [slAction,Int.cast_zero, Int.cast_one, one_mul, zero_mul,zero_add,div_one,ht] at h
    exact mul_right_cancel₀ (pow_ne_zero _ hθ) h
  exact (ha.eqOn_of_preconnected_of_eventuallyEq hf.1 (convex_halfSpace_im_gt 0).isPreconnected
    hw he) hz

private noncomputable def nonnegativeRowTerm (k : ℕ) (w : ℂ) (τ : ℍ) (c : ℕ) (d : ℤ) : ℂ :=
  if h : c = 0 then (τ.im : ℂ) ^ w else
    letI : NeZero c := ⟨h⟩
    positiveRowTerm k w τ c d

private noncomputable def primitiveTerm (k : ℕ) (w : ℂ) (τ : ℍ) (p : PrimitiveFour) : ℂ :=
  nonnegativeRowTerm k w τ p.val.1.natAbs (if 0 ≤ p.val.1 then p.val.2 else -p.val.2)

private theorem cform_nonnegative_row {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (w : ℂ) (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : (4 : ℤ) ∣ c)
    (hp : 0 ≤ c) (τ : ℍ) :
    f (slAction a b c d τ) * ((slAction a b c d τ).im : ℂ) ^ w =
      f τ * nonnegativeRowTerm k w τ c.natAbs d := by
  by_cases h : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at hdet
    have hu : IsUnit d := ⟨⟨d,a,by rwa [mul_comm],hdet⟩, rfl⟩
    rcases Int.isUnit_iff.mp hu with h | h
    · subst d
      simp only [mul_one] at hdet
      subst a
      simp [slAction, nonnegativeRowTerm, cform_translate hf b τ.im_pos]
    · subst d
      simp only [mul_neg,mul_one,neg_eq_iff_eq_neg] at hdet
      subst a
      have he : slAction (-1) b 0 (-1) τ = (τ : ℂ) + ((-b : ℤ) : ℂ) := by
        simp [slAction, sub_eq_add_neg]
        <;> ring
      rw [he, cform_translate hf (-b) τ.im_pos]
      simp [nonnegativeRowTerm]
  · haveI : NeZero c.natAbs := ⟨by omega⟩
    have he := cform_positive_row hf w a b c.natAbs d
      (by rwa [Int.natAbs_of_nonneg hp]) (by rwa [Int.natAbs_of_nonneg hp]) τ
    unfold nonnegativeRowTerm
    rw [dif_neg (NeZero.ne _)]
    rwa [Int.natAbs_of_nonneg hp] at he

private theorem cform_row_term {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (w : ℂ) (g : LevelFour) (τ : ℍ) :
    f (↑(g • τ) : ℂ) * ((g • τ).im : ℂ) ^ w = f τ * primitiveTerm k w τ (fourRow g) := by
  let G := g.val
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using G.det_coe
  have hc : (4 : ℤ) ∣ G 1 0 := (fourRow g).property.1
  change f (↑(G • τ) : ℂ) * ((↑(G • τ) : ℂ).im : ℂ) ^ w =
    f τ * nonnegativeRowTerm k w τ (G 1 0).natAbs (if 0 ≤ G 1 0 then G 1 1 else -G 1 1)
  rw [slAction_eq_smul]
  split_ifs with h
  · exact cform_nonnegative_row hf w _ _ _ _ hdet hc h τ
  · have he := cform_nonnegative_row hf w (-(G 0 0)) (-(G 0 1)) (-(G 1 0)) (-(G 1 1))
      (by simpa only [neg_mul_neg] using hdet) (dvd_neg.mpr hc) (by omega) τ
    have hid : slAction (-(G 0 0)) (-(G 0 1)) (-(G 1 0)) (-(G 1 1)) τ =
        slAction (G 0 0) (G 0 1) (G 1 0) (G 1 1) τ := by
      simp only [slAction,Int.cast_neg,neg_mul,← neg_add,neg_div_neg_eq]
    rwa [hid, Int.natAbs_neg] at he

private theorem halfSeed_rows {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (w : ℂ) (τ : ℍ) :
    (∑' g : LevelFour, halfSeed f w (g • τ)) = f τ * ∑' p : PrimitiveFour, primitiveTerm k w τ p := by
  let e : stripMatrices τ ≃ PrimitiveFour := Equiv.ofBijective _ (fourRow_bijective τ)
  have hs : Function.support (fun g : LevelFour => halfSeed f w (g • τ)) ⊆ stripMatrices τ := by
    intro g hg
    by_contra h
    exact hg (indicator_of_notMem (show (g • τ).re ∉ Ico (0 : ℝ) 1 from h) _)
  rw [← tsum_subtype_eq_of_support_subset hs, ← e.tsum_eq (primitiveTerm k w τ), ← tsum_mul_left]
  refine tsum_congr fun g => ?_
  exact (indicator_of_mem (show (g.val • τ).re ∈ Ico (0 : ℝ) 1 from g.property)
    (fun _ => f (↑(g.val • τ) : ℂ) * ((g.val • τ).im : ℂ) ^ w)).trans
      (cform_row_term hf w g.val τ)

private theorem positiveRowTerm_norm (k : ℕ) (w : ℂ) (τ : ℍ)
    (c : ℕ) [NeZero c] (d : ℤ) (hc : (4 : ℤ) ∣ (c : ℤ)) (hcd : IsCoprime (c : ℤ) d) :
    ‖positiveRowTerm k w τ c d‖ =
      τ.im ^ w.re * ‖(c : ℂ) * τ + (d : ℂ)‖ ^ (-(2 * w.re - ((k : ℝ) + 1 / 2))) := by
  obtain ⟨u,a,hu⟩ := hcd
  have hdet : a * d - (-u) * (c : ℤ) = 1 := by linear_combination hu
  have hfour := normalizedGauss_fourth d (-u) c a (by rwa [mul_comm d a]) hc
  have hn : ‖quadraticGauss c (d : ZMod c) / (Real.sqrt (2 * (c : ℝ)) : ℂ)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (4 : ℕ) ≠ 0)).mp
    simpa only [norm_pow, norm_neg, norm_one, one_pow] using congrArg norm hfour
  let N := ‖(c : ℂ) * τ + (d : ℂ)‖
  have hN : 0 < N := by
    apply norm_pos_iff.mpr
    simpa using slash_denom_ne_zero a (-u) c d hdet τ.im_pos
  have him : (slAction a (-u) c d τ).im = τ.im / N ^ 2 := by
    simpa [N] using slAction_im a (-u) c d hdet τ.im_pos
  have hs : (N ^ (1 / 2 : ℝ)) ^ (2 * k + 1) = N ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have ht : (N ^ (2 : ℕ)) ^ w.re = N ^ ((2 : ℝ) * w.re) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, Nat.cast_ofNat]
  rw [← positiveRowTerm_raw k w a (-u) c d hdet hc, norm_mul, norm_pow, norm_mul, hn,
    one_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
    norm_div, Complex.norm_I, div_one, hs, him,
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos τ.im_pos (pow_pos hN _)),
    Real.div_rpow τ.im_pos.le (by positivity), ht, neg_sub,
    Real.rpow_sub hN]
  ring

private theorem nonnegativeRowTerm_norm (k : ℕ) (w : ℂ) (τ : ℍ)
    (c d : ℤ) (hp : 0 ≤ c) (hc : (4 : ℤ) ∣ c) (hcd : IsCoprime c d) :
    ‖nonnegativeRowTerm k w τ c.natAbs d‖ =
      τ.im ^ w.re * ‖(c : ℂ) * τ + (d : ℂ)‖ ^ (-(2 * w.re - ((k : ℝ) + 1 / 2))) := by
  by_cases he : c = 0
  · subst c
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcd) with h | h <;>
      subst d <;> simp [nonnegativeRowTerm,Complex.norm_cpow_eq_rpow_re_of_pos τ.im_pos]
  · haveI : NeZero c.natAbs := ⟨by omega⟩
    have hn := positiveRowTerm_norm k w τ c.natAbs d
      (by rwa [Int.natAbs_of_nonneg hp]) (by rwa [Int.natAbs_of_nonneg hp])
    unfold nonnegativeRowTerm
    rw [dif_neg (NeZero.ne _),hn,← Int.cast_natCast,Int.natAbs_of_nonneg hp]

private theorem primitiveTerm_norm (k : ℕ) (w : ℂ) (τ : ℍ) (p : PrimitiveFour) :
    ‖primitiveTerm k w τ p‖ =
      τ.im ^ w.re * ‖(p.val.1 : ℂ) * τ + (p.val.2 : ℂ)‖ ^
        (-(2 * w.re - ((k : ℝ) + 1 / 2))) := by
  obtain ⟨⟨c,d⟩,hc,hcd⟩ := p
  change (4 : ℤ) ∣ c at hc
  change IsCoprime c d at hcd
  dsimp only [primitiveTerm]
  split_ifs with hp
  · exact nonnegativeRowTerm_norm k w τ c d hp hc hcd
  · have hn := nonnegativeRowTerm_norm k w τ (-c) (-d) (by omega) (dvd_neg.mpr hc)
      hcd.neg_left.neg_right
    simpa only [Int.natAbs_neg, Int.cast_neg,neg_mul,← neg_add,norm_neg] using hn

private theorem primitiveTerm_summable (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 2 < 2 * w.re - ((k : ℝ) + 1 / 2)) :
    Summable (primitiveTerm k w τ) := by
  let A : ℝ := 2 * w.re - ((k : ℝ) + 1 / 2)
  let i (p : PrimitiveFour) := (![p.val.1,p.val.2] : Fin 2 → ℤ)
  have hi : Function.Injective i := by
    intro p q h
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hs := ((EisensteinSeries.summable_one_div_norm_rpow hw).mul_left
    (τ.im ^ w.re * (EisensteinSeries.r τ) ^ (-A))).comp_injective hi
  apply summable_norm_iff.mp
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  simp only [primitiveTerm_norm,Function.comp_apply,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg τ.im_pos.le _)
  exact EisensteinSeries.summand_bound τ (show 0 ≤ A by dsimp [A]; linarith) (i p)

private abbrev PositiveFour :=
  {p : ℕ × ℤ // 0 < p.1 ∧ (4 : ℤ) ∣ (p.1 : ℤ) ∧ IsCoprime (p.1 : ℤ) p.2}

private def axisRows : Set PrimitiveFour := {p | p.val.1 = 0}

private def axisRowMap (b : Bool) : axisRows :=
  if b then ⟨⟨(0,1),dvd_zero _,isCoprime_zero_left.mpr isUnit_one⟩,rfl⟩
  else ⟨⟨(0,-1),dvd_zero _,isCoprime_zero_left.mpr isUnit_one.neg⟩,rfl⟩

private theorem axisRowMap_bijective : Function.Bijective axisRowMap := by
  constructor
  · intro x y h
    have he := congrArg (fun p : axisRows => p.val.val.2) h
    clear h
    cases x <;> cases y
    · rfl
    · change (-1 : ℤ) = 1 at he
      omega
    · change (1 : ℤ) = -1 at he
      omega
    · rfl
  · rintro ⟨⟨⟨c,d⟩,_,h⟩,hc⟩
    change c = 0 at hc
    subst c
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp h) with he | he
    · change d = 1 at he
      subst d
      exact ⟨true,rfl⟩
    · change d = -1 at he
      subst d
      exact ⟨false,rfl⟩

private def signedRowMap (u : Bool × PositiveFour) : ↥(axisRowsᶜ) :=
  if u.1 then
    ⟨⟨(-(u.2.val.1 : ℤ),-u.2.val.2),dvd_neg.mpr u.2.property.2.1,
      u.2.property.2.2.neg_left.neg_right⟩,
      show -(u.2.val.1 : ℤ) ≠ 0 by have h := u.2.property.1; omega⟩
  else
    ⟨⟨((u.2.val.1 : ℤ),u.2.val.2),u.2.property.2.1,u.2.property.2.2⟩,
      show (u.2.val.1 : ℤ) ≠ 0 by have h := u.2.property.1; omega⟩

private theorem signedRowMap_bijective : Function.Bijective signedRowMap := by
  constructor
  · rintro ⟨s,⟨⟨c,d⟩,hp,h⟩⟩ ⟨t,⟨⟨a,b⟩,hq,h'⟩⟩ he
    have h₁ := congrArg (fun p : ↥(axisRowsᶜ) => p.val.val.1) he
    have h₂ := congrArg (fun p : ↥(axisRowsᶜ) => p.val.val.2) he
    change 0 < c at hp
    change 0 < a at hq
    cases s <;> cases t <;> simp [signedRowMap] at h₁ h₂ ⊢ <;> omega
  · rintro ⟨⟨⟨c,d⟩,hc,h⟩,hne⟩
    change c ≠ 0 at hne
    change (4 : ℤ) ∣ c at hc
    change IsCoprime c d at h
    rcases lt_or_gt_of_ne hne with hp | hp
    · have he : (c.natAbs : ℤ) = -c := by omega
      refine ⟨(true,⟨(c.natAbs,-d), show 0 < c.natAbs by omega, ?_, ?_⟩), ?_⟩
      · simpa only [he] using dvd_neg.mpr hc
      · simpa only [he] using h.neg_left.neg_right
      · apply Subtype.ext
        apply Subtype.ext
        simp [signedRowMap,he]
    · have he : (c.natAbs : ℤ) = c := by omega
      refine ⟨(false,⟨(c.natAbs,d), show 0 < c.natAbs by omega, ?_, ?_⟩), ?_⟩
      · simpa only [he] using hc
      · simpa only [he] using h
      · apply Subtype.ext
        apply Subtype.ext
        simp [signedRowMap,he]

private noncomputable def upperRowTerm (k : ℕ) (w : ℂ) (τ : ℍ) (p : PositiveFour) : ℂ :=
  letI : NeZero p.val.1 := ⟨p.property.1.ne'⟩
  positiveRowTerm k w τ p.val.1 p.val.2

private theorem signedRowTerm_eq (k : ℕ) (w : ℂ) (τ : ℍ) (s : Bool) (p : PositiveFour) :
    primitiveTerm k w τ (signedRowMap (s,p)).val = upperRowTerm k w τ p := by
  obtain ⟨⟨c,d⟩,hp,h⟩ := p
  change 0 < c at hp
  have hn : ¬ (0 : ℤ) ≤ -(c : ℤ) := by omega
  cases s <;> simp [primitiveTerm, signedRowMap, nonnegativeRowTerm, upperRowTerm, hn, hp.ne']

private theorem split_signed_rows {F : PrimitiveFour → ℂ} (hs : Summable F)
    (x : ℂ) (U : PositiveFour → ℂ)
    (ha : ∀ s, F (axisRowMap s).val = x)
    (he : ∀ s p, F (signedRowMap (s,p)).val = U p) :
    (∑' p, F p) = 2 * (x + ∑' p, U p) := by
  let a : Bool ≃ axisRows := Equiv.ofBijective _ axisRowMap_bijective
  let e : Bool × PositiveFour ≃ ↥(axisRowsᶜ) := Equiv.ofBijective _ signedRowMap_bijective
  have ht : Summable (fun u => F (e u).val) :=
    (hs.subtype (axisRowsᶜ)).comp_injective e.injective
  have h1 : (∑' p : axisRows, F p.val) = x + x := by
    rw [← a.tsum_eq (fun p => F p.val), tsum_bool]
    exact congrArg₂ (· + ·) (ha false) (ha true)
  have h2 : (∑' p : ↥(axisRowsᶜ), F p.val) = (∑' p, U p) + ∑' p, U p := by
    rw [← e.tsum_eq (fun p => F p.val), ht.tsum_prod, tsum_bool]
    exact congrArg₂ (· + ·) (tsum_congr (he false)) (tsum_congr (he true))
  rw [← hs.tsum_subtype_add_tsum_subtype_compl axisRows, h1,h2]
  ring

private theorem primitiveTerm_split (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 2 < 2 * w.re - ((k : ℝ) + 1 / 2)) :
    (∑' p : PrimitiveFour, primitiveTerm k w τ p) =
      2 * ((τ.im : ℂ) ^ w + ∑' p : PositiveFour, upperRowTerm k w τ p) := by
  refine split_signed_rows (primitiveTerm_summable k w τ hw) _ _ ?_ (signedRowTerm_eq k w τ)
  intro s
  cases s <;> simp [axisRowMap,primitiveTerm,nonnegativeRowTerm]

private theorem coprime_natcast_pair (c d : ℕ) :
    IsCoprime (c : ℤ) (d : ℤ) ↔ Nat.Coprime c d := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simp [Int.gcd,Nat.Coprime]

private def rowLift (p : PrimitiveOddBottomRow × ℤ) : PositiveFour :=
  let c := p.1.val.val.1
  let d := p.1.val.val.2
  ⟨(c,-((d : ℤ) + c * p.2)),p.1.val.property.1,
    Nat.cast_dvd_cast p.1.val.property.2.1,
    (((coprime_natcast_pair c d).mpr p.1.property).add_mul_left_right p.2).neg_right⟩

private theorem rowLift_bijective : Function.Bijective rowLift := by
  constructor
  · rintro ⟨⟨⟨⟨c,d⟩,hc,_,hd,_⟩,_⟩,u⟩ ⟨⟨⟨⟨a,b⟩,ha,_,hb,_⟩,_⟩,v⟩ he
    have h₁ : c = a := congrArg (fun p : PositiveFour => p.val.1) he
    subst a
    change 0 < c at hc
    change d < c at hd
    change b < c at hb
    have h₂ : -((d : ℤ) + (c : ℤ) * u) = -((b : ℤ) + (c : ℤ) * v) :=
      congrArg (fun p : PositiveFour => p.val.2) he
    have h₃ := neg_injective h₂
    have h₄ := congrArg (fun j : ℤ => j % c) h₃
    rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg d) (by exact_mod_cast hd),
      Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb)] at h₄
    have hdb : d = b := by exact_mod_cast h₄
    subst b
    have huv : u = v := mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega) (add_left_cancel h₃)
    subst v
    rfl
  · rintro ⟨⟨c,d⟩,hc,h₄,h⟩
    change 0 < c at hc
    change (4 : ℤ) ∣ (c : ℤ) at h₄
    change IsCoprime (c : ℤ) d at h
    have h₄' : 4 ∣ c := by exact_mod_cast h₄
    have hp : 0 < (c : ℤ) := by exact_mod_cast hc
    let r := (-d % (c : ℤ)).toNat
    have hr : (r : ℤ) = -d % (c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    have hr' : r < c := by
      have := Int.emod_lt_of_pos (-d) hp
      omega
    have he : (r : ℤ) + c * (-d / (c : ℤ)) = -d := by
      rw [hr,Int.emod_add_mul_ediv]
    have hcr : Nat.Coprime c r := by
      apply (coprime_natcast_pair _ _).mp
      apply IsCoprime.of_add_mul_left_right (z := -d / (c : ℤ))
      rw [he]
      exact h.neg_right
    have ho : Odd r := Nat.coprime_two_left.mp
      (Nat.Coprime.of_dvd_left (dvd_trans (by decide : 2 ∣ 4) h₄') hcr)
    refine ⟨(⟨⟨(c,r),hc,h₄',hr',ho⟩,hcr⟩,-d / c), ?_⟩
    apply Subtype.ext
    change (c,-((r : ℤ) + c * (-d / (c : ℤ)))) = (c,d)
    rw [he,neg_neg]

private noncomputable def residueKernel (k : ℕ) (w : ℂ) (τ : ℍ)
    (u : PrimitiveOddBottomRow) (j : ℤ) : ℂ :=
  let c := u.val.val.1
  let d := u.val.val.2
  letI : NeZero c := ⟨u.val.property.1.ne'⟩
  ((τ.im : ℂ) ^ w / (c : ℂ) ^ (2 * w - ((k : ℂ) + 1 / 2))) *
    linearGaussPhase k c (d : ℤ) *
      halfKernel k (w - ((k : ℂ) + 1 / 2)) τ.im ((d : ℝ) / c - τ.re + j)

private theorem rowLift_term (k : ℕ) (w : ℂ) (τ : ℍ) (u : PrimitiveOddBottomRow) (j : ℤ) :
    upperRowTerm k w τ (rowLift (u,j)) = residueKernel k w τ u j := by
  obtain ⟨⟨⟨c,d⟩,hc,_⟩,_⟩ := u
  change 0 < c at hc
  haveI : NeZero c := ⟨hc.ne'⟩
  have hn : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h : -(τ.re + ((-((d : ℤ) + c * j) : ℤ) : ℝ) / c) = (d : ℝ) / c - τ.re + j := by
    push_cast
    field_simp
    <;> ring
  dsimp only [upperRowTerm,rowLift,positiveRowTerm,residueKernel]
  rw [h, neg_neg]
  simp only [linearGaussPhase, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero]

private theorem primitiveTerm_periodized (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 2 < 2 * w.re - ((k : ℝ) + 1 / 2)) :
    (∑' p : PrimitiveFour, primitiveTerm k w τ p) =
      2 * ((τ.im : ℂ) ^ w +
        ∑' u : PrimitiveOddBottomRow, ∑' j : ℤ, residueKernel k w τ u j) := by
  have hs := primitiveTerm_summable k w τ hw
  have ht : Summable (fun u => primitiveTerm k w τ (signedRowMap u).val) :=
    (hs.subtype (axisRowsᶜ)).comp_injective signedRowMap_bijective.1
  have hu : Summable (upperRowTerm k w τ) :=
    (ht.prod_factor false).congr (signedRowTerm_eq k w τ false)
  let e := Equiv.ofBijective _ rowLift_bijective
  have hv : Summable (fun u => upperRowTerm k w τ (e u)) := hu.comp_injective e.injective
  rw [primitiveTerm_split k w τ hw, ← e.tsum_eq (upperRowTerm k w τ),hv.tsum_prod]
  simp only [e,Equiv.ofBijective_apply,rowLift_term]


private noncomputable def qMinus (t : ℝ) : ℂ := 1 - t * I
private noncomputable def qPlus (t : ℝ) : ℂ := 1 + t * I
private theorem qMinus_re (t : ℝ) : (qMinus t).re = 1 := by simp [qMinus]
private theorem qPlus_re (t : ℝ) : (qPlus t).re = 1 := by simp [qPlus]
private theorem qMinus_ne (t : ℝ) : qMinus t ≠ 0 := by
  intro h
  simpa [h] using qMinus_re t
private theorem qPlus_ne (t : ℝ) : qPlus t ≠ 0 := by
  intro h
  simpa [h] using qPlus_re t
private theorem qMinus_slit (t : ℝ) : qMinus t ∈ Complex.slitPlane :=
  Or.inl (by rw [qMinus_re]; exact zero_lt_one)
private theorem qPlus_slit (t : ℝ) : qPlus t ∈ Complex.slitPlane :=
  Or.inl (by rw [qPlus_re]; exact zero_lt_one)

private noncomputable def unitKernel (a b : ℂ) (t : ℝ) : ℂ :=
  qMinus t ^ (-a) * qPlus t ^ (-b)

private theorem unitKernel_differentiableAt (a b : ℂ) (t : ℝ) :
    Differentiable ℂ (fun w => unitKernel (w+a) (w+b) t) := by
  simp only [unitKernel, Complex.cpow_def_of_ne_zero (qMinus_ne _),
    Complex.cpow_def_of_ne_zero (qPlus_ne _)]
  fun_prop

private theorem unitKernel_hasDerivAt (a b : ℂ) (t : ℝ) :
    HasDerivAt (unitKernel a b)
      (I*a*unitKernel (a+1) b t - I*b*unitKernel a (b+1) t) t := by
  have hm : HasDerivAt (fun z : ℂ => 1 - z * I) (-I) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_sub (1 : ℂ)
  have hp : HasDerivAt (fun z : ℂ => 1 + z * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (1 : ℂ)
  have h := ((hm.cpow_const (c := -a) (qMinus_slit t)).mul
    (hp.cpow_const (c := -b) (qPlus_slit t))).comp_ofReal
  convert h using 1
  · rfl
  simp only [unitKernel, qMinus, qPlus, neg_add, sub_eq_add_neg]
  ring

private theorem unitKernel_continuous (a b : ℂ) : Continuous (unitKernel a b) :=
  continuous_iff_continuousAt.mpr fun t => (unitKernel_hasDerivAt a b t).continuousAt

private noncomputable def kMajor (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹
private theorem kMajor_integrable : Integrable kMajor := by
  have hi : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  unfold kMajor
  simpa only [Real.norm_eq_abs, sq_abs, show -(2 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one, kMajor] using hi

private theorem unitKernel_bound (a b : ℂ) (hab : 2 ≤ (a+b).re) (t : ℝ) :
    ‖unitKernel a b t‖ ≤ Real.exp (Real.pi * |(a-b).im|) * kMajor t := by
  have hc : qPlus t = (starRingEnd ℂ) (qMinus t) := by simp [qPlus,qMinus]
  have hn : ‖qMinus t‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [qMinus]
    <;> ring
  have h1 : 1 ≤ ‖qMinus t‖ := by nlinarith [norm_nonneg (qMinus t)]
  have ha : (qPlus t).arg = -(qMinus t).arg := by
    rw [hc, Complex.arg_conj]
    have hq := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (qMinus t).re by
      rw [qMinus_re]; norm_num))
    split <;> first | rfl | exfalso; linarith [(abs_lt.mp hq).2, Real.pi_pos]
  have h2 : (qMinus t).arg * (a-b).im ≤ Real.pi * |(a-b).im| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩) (abs_nonneg _)
  rw [unitKernel, norm_mul, Complex.norm_cpow_of_ne_zero (qMinus_ne t),
    Complex.norm_cpow_of_ne_zero (qPlus_ne t), ha, show ‖qPlus t‖ = ‖qMinus t‖ by
      rw [hc,Complex.norm_conj], div_mul_div_comm, ←Real.exp_add, ← Real.rpow_add
        (zero_lt_one.trans_le h1), div_eq_mul_inv, ←Real.exp_neg, mul_comm]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [show -((qMinus t).arg * (-a).im + -(qMinus t).arg * (-b).im) =
        (qMinus t).arg * (a-b).im by simp [Complex.sub_im]; ring]
    exact Real.exp_le_exp.mpr h2
  · unfold kMajor
    rw [←hn, ← Real.rpow_neg_one, ← Real.rpow_natCast_mul (norm_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le h1
    simp only [Complex.add_re, Complex.neg_re] at *
    norm_num
    linarith

private theorem unitKernel_integrable (a b : ℂ) (hab : 2 ≤ (a+b).re) :
    Integrable (unitKernel a b) :=
  (kMajor_integrable.const_mul _).mono' (unitKernel_continuous a b).aestronglyMeasurable
    (Eventually.of_forall (unitKernel_bound a b hab))


private theorem integral_holo_dom {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : ℂ → X → ℂ} {envelope : X → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ w, Measurable (H w))
    (hd : ∀ x, DifferentiableOn ℂ (fun w => H w x) (Metric.ball z r))
    (hb : ∀ w ∈ Metric.ball z r, ∀ x, ‖H w x‖ ≤ envelope x)
    (hi : Integrable envelope μ) :
    DifferentiableAt ℂ (fun w => ∫ x, H w x ∂μ) z := by
  have hs : Metric.ball z (r/2) ⊆ Metric.ball z r := Metric.ball_subset_ball (by linarith)
  have hp : 0 < r/2 := by positivity
  have h₀ : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hi₀ := hi.mono' (hm z).aestronglyMeasurable (Eventually.of_forall (hb z h₀))
  have hm' := measurable_parameter_deriv hm (s:=z)
    (fun x => (hd x).differentiableAt (Metric.ball_mem_nhds z hr))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=H) (F':=fun w x => deriv (fun v => H v x) w) (Metric.ball_mem_nhds z hp)
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    hi₀ hm'.aestronglyMeasurable ?_ (hi.const_mul (4 / r)) ?_).2.differentiableAt
  · refine Eventually.of_forall fun x w hw => ?_
    have hsub : Metric.ball w (r/2) ⊆ Metric.ball z r := by
      intro v hv
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle v w z)
        (by linarith [Metric.mem_ball.mp hv, Metric.mem_ball.mp hw]))
    have hmaps : MapsTo (fun s => H s x) (Metric.ball w (r/2))
        (Metric.closedBall (H w x) (2 * envelope x)) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb v (hsub hv) x, hb w (hs hw) x])
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball ((hd x).mono hsub) hmaps hp
    convert h using 1
    field_simp
    <;> ring
  · exact Eventually.of_forall fun x w hw =>
      ((hd x).differentiableAt (Metric.isOpen_ball.mem_nhds (hs hw))).hasDerivAt


private noncomputable def kOsc (r t : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * r : ℝ) : ℂ) * I)

private theorem kOsc_norm (r t : ℝ) : ‖kOsc r t‖ = 1 := by
  simp [kOsc, Complex.norm_exp]

private noncomputable def kFT (a b : ℂ) (r : ℝ) : ℂ := 𝓕 (unitKernel a b) r
private theorem kFT_eq (a b : ℂ) (r : ℝ) :
    kFT a b r = ∫ x, kOsc r x * unitKernel a b x := by
  rw [kFT, Real.fourier_real_eq_integral_exp_smul]
  rfl

private theorem kFT_measurable (a b : ℂ) : Measurable (kFT a b) := by
  simp_rw [show kFT a b = fun r => ∫ x, kOsc r x * unitKernel a b x from funext (kFT_eq a b)]
  have h : Continuous (fun p : ℝ × ℝ => kOsc p.1 p.2 * unitKernel a b p.2) :=
    Continuous.mul (by unfold kOsc; fun_prop) ((unitKernel_continuous a b).comp continuous_snd)
  exact h.stronglyMeasurable.integral_prod_right' |>.measurable

private theorem kFT_holo (a b : ℂ) (r : ℝ) {z : ℂ}
    (hz : 2 < (z+a+(z+b)).re) :
    DifferentiableAt ℂ (fun w => kFT (w+a) (w+b) r) z := by
  have ho : IsOpen {w : ℂ | 2 < (w+a+(w+b)).re} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  simp_rw [kFT_eq]
  refine integral_holo_dom (H:=fun w t => kOsc r t * unitKernel (w+a) (w+b) t)
    hδ ?_ ?_ ?_ (kMajor_integrable.const_mul (Real.exp (Real.pi * |(a-b).im|)))
  · exact fun w => (Continuous.mul (show Continuous (kOsc r) by unfold kOsc; fun_prop)
      (unitKernel_continuous _ _)).measurable
  · exact fun t => ((unitKernel_differentiableAt a b t).const_mul _).differentiableOn
  · intro w hw t
    have he : 2 < (w+a+(w+b)).re := hs hw
    rw [norm_mul,kOsc_norm,one_mul]
    simpa only [show w+a-(w+b) = a-b by ring] using unitKernel_bound _ _ he.le t

private theorem kFT_bound (a b : ℂ) (hab : 2 ≤ (a+b).re) (r : ℝ) :
    ‖kFT a b r‖ ≤ Real.exp (Real.pi * |(a-b).im|) * ∫ t, kMajor t := by
  rw [kFT_eq, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (kMajor_integrable.const_mul _)
  refine Eventually.of_forall fun t => ?_
  rw [norm_mul, kOsc_norm, one_mul]
  exact unitKernel_bound _ _ hab t


private theorem kFT_parts (a b : ℂ) (hab : 2 ≤ (a+b).re) (r : ℝ) :
    (2 * (Real.pi : ℂ) * I * r) * kFT a b r =
      I*a*kFT (a+1) b r - I*b*kFT a (b+1) r := by
  have hi := unitKernel_integrable a b hab
  have h₁ := unitKernel_integrable (a+1) b (by simp only [Complex.add_re, Complex.one_re] at *; linarith)
  have h₂ := unitKernel_integrable a (b+1) (by simp only [Complex.add_re, Complex.one_re] at *; linarith)
  have hd : Differentiable ℝ (unitKernel a b) :=
    fun t => (unitKernel_hasDerivAt _ _ t).differentiableAt
  have he : deriv (unitKernel a b) =
      fun t => I*a*unitKernel (a+1) b t - I*b*unitKernel a (b+1) t :=
    funext fun t => (unitKernel_hasDerivAt _ _ _).deriv
  have hi' : Integrable (deriv (unitKernel a b)) := by
    rw [he]
    exact (h₁.const_mul _).sub (h₂.const_mul _)
  have hos (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun t => kOsc r t * f t) := by
    apply hf.norm.mono' (((show Continuous (kOsc r) by unfold kOsc; fun_prop).aestronglyMeasurable).mul
      hf.aestronglyMeasurable)
    exact Eventually.of_forall fun t => by rw [Pi.mul_apply,norm_mul, kOsc_norm, one_mul]
  have h := congrFun (Real.fourier_deriv hi hd hi') r
  change 𝓕 (deriv (unitKernel a b)) r = (2 * (Real.pi : ℂ) * I * r) * kFT a b r at h
  rw [←h, Real.fourier_real_eq_integral_exp_smul, he, kFT_eq, kFT_eq,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hos _ h₁).const_mul _) ((hos _ h₂).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [smul_eq_mul, kOsc]
  ring

private theorem kFT_zeroStep (a b : ℂ) (hab : 3 < (a+b).re) :
    kFT a b 0 = (2*b*kFT a (b+1) 0) / (a+b-1) := by
  have h₁ : 2 ≤ (a+(b+1)).re := by simp only [Complex.add_re, Complex.one_re] at *; linarith
  have h₂ : 2 ≤ (a+b).re := by linarith
  have he : kFT (a-1) (b+1) 0 = 2 * kFT a (b+1) 0 - kFT a b 0 := by
    have hmul (t : ℝ) : unitKernel (a-1) (b+1) t =
        2 * unitKernel a (b+1) t - unitKernel a b t := by
      have ht : qMinus t = 2 - qPlus t := by unfold qMinus qPlus; ring
      have ha : qMinus t ^ (-(a-1)) = qMinus t ^ (-a) * qMinus t := by
        rw [show -(a-1) = -a + 1 by ring, Complex.cpow_add _ _ (qMinus_ne _), Complex.cpow_one]
      have hb : qPlus t ^ (-b) = qPlus t ^ (-(b+1)) * qPlus t := by
        rw [show -b = -(b+1) + 1 by ring, Complex.cpow_add _ _ (qPlus_ne t),
          Complex.cpow_one]
      unfold unitKernel
      rw [ha, hb, ht]
      ring
    simp only [kFT_eq, kOsc, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [← integral_const_mul, ← integral_sub ((unitKernel_integrable _ _ h₁).const_mul _)
      (unitKernel_integrable _ _ h₂)]
    exact integral_congr_ae (Eventually.of_forall hmul)
  have h := kFT_parts (a-1) b (by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at *; linarith) 0
  rw [sub_add_cancel,he,Complex.ofReal_zero, mul_zero,zero_mul] at h
  have hn : a+b-1 ≠ 0 := by
    intro hn
    rw [sub_eq_zero.mp hn, Complex.one_re] at hab
    norm_num at hab
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -h


private noncomputable def kLift : ℕ → ℂ → ℂ → ℝ → ℂ
  | 0, a, b, r => kFT a b r
  | n+1, a, b, r => if r = 0 then 2*b*kLift n a (b+1) r / (a+b-1) else
      (a*kLift n (a+1) b r - b*kLift n a (b+1) r) / (2 * (Real.pi : ℂ) * r)

private theorem kLift_stable (n : ℕ) (a b : ℂ) (r : ℝ)
    (h : 3 < (a+b).re + n) :
    kLift (n+1) a b r = kLift n a b r := by
  induction n generalizing a b with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h
    simp only [kLift]
    split
    · subst r
      exact (kFT_zeroStep a b h).symm
    · rename_i hr
      have hn : (2 * (Real.pi : ℂ) * r) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr hr)
      apply (div_eq_iff hn).mpr
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination -(kFT_parts a b (by linarith) r)
  | succ n ih =>
    have h₁ : 3 < (a+1+b).re + n := by
      simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *
      linarith
    have h₂ : 3 < (a+(b+1)).re + n := by
      simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *
      linarith
    rw [kLift, ih _ _ h₁, ih _ _ h₂]
    rfl

private theorem kLift_eq (m n : ℕ) (a b : ℂ) (r : ℝ)
    (hm : 3 < (a+b).re + m) (hn : 3 < (a+b).re + n) :
    kLift m a b r = kLift n a b r := by
  have inc (i j : ℕ) (hij : i ≤ j) (hi : 3 < (a+b).re + i) :
      kLift j a b r = kLift i a b r := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [kLift_stable _ _ _ _ (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij]), ih]
  rcases le_total m n with h|h
  · exact (inc _ _ h hm).symm
  · exact inc _ _ h hn

private noncomputable def kExt (a b : ℂ) (r : ℝ) : ℂ :=
  kLift (Classical.choose (exists_nat_gt (3-(a+b).re))) a b r

private theorem kExt_eq (n : ℕ) (a b : ℂ) (r : ℝ) (h : 3 < (a+b).re + n) :
    kExt a b r = kLift n a b r :=
  kLift_eq _ _ a b r (by linarith [Classical.choose_spec (exists_nat_gt (3-(a+b).re))]) h

private theorem kExt_right (a b : ℂ) (h : 3 < (a+b).re) :
    kExt a b = 𝓕 (unitKernel a b) := by
  funext r
  rw [kExt_eq 0 _ _ _ (by simpa using h)]
  rfl


private theorem kLift_measurable (n : ℕ) (a b : ℂ) : Measurable (kLift n a b) := by
  induction n generalizing a b with
  | zero => exact kFT_measurable a b
  | succ n ih =>
    simp only [show kLift (n+1) a b = fun r => if r = 0 then
        2*b*kLift n a (b+1) r / (a+b-1) else
        (a*kLift n (a+1) b r - b*kLift n a (b+1) r) / (2 * (Real.pi : ℂ) * r)
        from funext fun r => by rw [kLift]]
    exact Measurable.ite (measurableSet_singleton 0)
      ((measurable_const.mul (ih _ _)).div_const _)
      (((measurable_const.mul (ih _ _)).sub (measurable_const.mul (ih _ _))).div
      (measurable_const.mul Complex.measurable_ofReal))

private theorem kExt_measurable (a b : ℂ) : Measurable (kExt a b) := kLift_measurable _ _ _

private theorem kLift_holo (n : ℕ) (a b : ℂ) {r : ℝ} (hr : r ≠ 0) {z : ℂ}
    (hz : 3 < (z+a+(z+b)).re + n) :
    DifferentiableAt ℂ (fun w => kLift n (w+a) (w+b) r) z := by
  induction n generalizing a b with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hz
    exact kFT_holo a b r (by linarith)
  | succ n ih =>
    have h₁ := ih (a+1) b (by
      simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *
      linarith)
    have h₂ := ih a (b+1) (by
      simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *
      linarith)
    simp only [kLift,if_neg hr,add_assoc]
    exact ((((differentiableAt_id.add_const a).mul h₁).sub
      ((differentiableAt_id.add_const b).mul h₂))).div_const _

private theorem kLift_zero_meromorphic (n : ℕ) (a b : ℂ) {z : ℂ}
    (hz : 3 < (z+a+(z+b)).re + n) :
    MeromorphicAt (fun w => kLift n (w+a) (w+b) 0) z := by
  induction n generalizing a b with
  | zero =>
    have h : IsOpen {w : ℂ | 2 < (w+a+(w+b)).re} := isOpen_lt continuous_const (by fun_prop)
    have hd : DifferentiableOn ℂ (fun w => kFT (w+a) (w+b) 0)
        {w : ℂ | 2 < (w+a+(w+b)).re} :=
      fun w hw => (kFT_holo a b 0 hw).differentiableWithinAt
    exact (hd.analyticAt (h.mem_nhds (by
      change 2 < (z+a+(z+b)).re
      simp only [Nat.cast_zero, add_zero] at hz
      linarith))).meromorphicAt
  | succ n ih =>
    have h₂ := ih a (b+1) (by
      simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *
      linarith)
    have ha : AnalyticAt ℂ (fun w : ℂ => 2*(w+b)) z := by fun_prop
    have hb : AnalyticAt ℂ (fun w : ℂ => w+a+(w+b)-1) z := by fun_prop
    simp only [kLift, if_true, show ∀ w : ℂ, w+b+1 = w+(b+1) from fun w => add_assoc _ _ _]
    exact (ha.meromorphicAt.mul h₂).div hb.meromorphicAt

private theorem kExt_loc (a b z : ℂ) (r : ℝ) :
    ∃ n : ℕ, 3 < (z+a+(z+b)).re + n ∧
      (fun w => kExt (w+a) (w+b) r) =ᶠ[𝓝 z] (fun w => kLift n (w+a) (w+b) r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 - (z+a+(z+b)).re)
  have hz : 3 < (z+a+(z+b)).re + n := by linarith
  have ho : IsOpen {w : ℂ | 3 < (w+a+(w+b)).re + n} :=
    isOpen_lt continuous_const (by fun_prop)
  refine ⟨n,hz,?_⟩
  filter_upwards [ho.mem_nhds hz] with w hw
  exact kExt_eq n _ _ r hw

private theorem kExt_holo (a b : ℂ) {r : ℝ} (hr : r ≠ 0) :
    Differentiable ℂ (fun w => kExt (w+a) (w+b) r) := by
  intro z
  obtain ⟨n,hn,he⟩ := kExt_loc a b z r
  exact (kLift_holo n a b hr hn).congr_of_eventuallyEq he

private theorem kExt_zero_meromorphic (a b : ℂ) :
    Meromorphic (fun w => kExt (w+a) (w+b) 0) := by
  intro z
  obtain ⟨n,hn,he⟩ := kExt_loc a b z 0
  exact (kLift_zero_meromorphic n a b hn).congr (he.symm.filter_mono nhdsWithin_le_nhds)


private theorem kLift_bound (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R →
      3 < (a+b).re + n → ∀ r : ℝ, r ≠ 0 → ‖kLift n a b r‖ * |r| ^ n ≤ C := by
  induction n generalizing R with
  | zero =>
    have hI : 0 ≤ ∫ t, kMajor t := integral_nonneg fun t => by unfold kMajor; positivity
    refine ⟨Real.exp (Real.pi * (R+R)) * ∫ t, kMajor t, by positivity, ?_⟩
    intro a b ha hb hab r hr
    simp only [Nat.cast_zero, add_zero, kLift, pow_zero, mul_one] at *
    refine (kFT_bound a b (by linarith) r).trans (mul_le_mul_of_nonneg_right ?_ hI)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      ((norm_sub_le _ _).trans (add_le_add ha hb))) Real.pi_pos.le
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (R+1) (by positivity)
    refine ⟨(R*C+R*C)/(2*Real.pi),by positivity,?_⟩
    intro a b ha hb hab r hr
    have h₁ := h (a+1) b ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (by linarith)
      (by simp only [Complex.add_re, Complex.one_re, Nat.cast_succ] at *; linarith) r hr
    have h₂ := h a (b+1) (by linarith) ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
      (by simp only [Complex.add_re, Complex.one_re, Nat.cast_succ] at *; linarith) r hr
    have hπ : 0 < Real.pi := Real.pi_pos
    have h₀ : 0 < |r| := abs_pos.mpr hr
    rw [kLift, if_neg hr, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hπ, pow_succ]
    rw [show ∀ d : ℝ, d / (2 * Real.pi * |r|) * (|r| ^ n * |r|) =
          d * |r| ^ n / (2 * Real.pi) by intro d; field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [add_mul, norm_mul, norm_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul ha h₁ (by positivity) hR) (mul_le_mul hb h₂ (by positivity) hR)

private theorem kExt_decay (a b z : ℂ) (M : ℕ) :
    ∃ (n : ℕ) (C : ℝ), M ≤ n ∧ 0 ≤ C ∧ ∀ w ∈ Metric.ball z 1, ∀ r : ℝ, r ≠ 0 →
      ‖kExt (w+a) (w+b) r‖ * |r| ^ n ≤ C := by
  let R := ‖z‖ + 1 + ‖a‖ + ‖b‖
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (3+R+R)
  obtain ⟨C,hC,h⟩ := kLift_bound (j+M) R hR
  refine ⟨j+M,C,by omega,hC,?_⟩
  intro w hw r hr
  have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith [norm_sub_norm_le w z]
  have ha : ‖w+a‖ ≤ R := (norm_add_le _ _).trans (by unfold R; linarith [norm_nonneg b])
  have hb : ‖w+b‖ ≤ R := (norm_add_le _ _).trans (by unfold R; linarith [norm_nonneg a])
  have hN : 3 < (w+a+(w+b)).re + ↑(j+M) := by
    rw [Nat.cast_add,Complex.add_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm (w+a))).1,
      (abs_le.mp (Complex.abs_re_le_norm (w+b))).1, Nat.cast_nonneg (α:=ℝ) M]
  rw [kExt_eq _ _ _ _ hN]
  exact h _ _ ha hb hN r hr


private noncomputable def freqCost (m : ℤ) : ℝ := max 1 |(m : ℝ)|

private theorem freqCost_one (m : ℤ) : 1 ≤ freqCost m := le_max_left _ _
private theorem freqCost_eq {m : ℤ} (hm : m ≠ 0) : freqCost m = |(m : ℝ)| := by
  have h : (1 : ℤ) ≤ |m| := by have := abs_pos.mpr hm; omega
  apply max_eq_right
  exact_mod_cast h

private theorem kExt_dom (a b z : ℂ) (M : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w ∈ Metric.ball z 1, ∀ (τ : ℍ) (m : ℤ), m ≠ 0 →
      freqCost m ^ M * ‖kExt (w+a) (w+b) ((m : ℝ)*τ.im)‖ ≤
        C * heightCost τ ^ n * |(m : ℝ)| ^ (-(2 : ℝ)) := by
  obtain ⟨n,C,hn,hC,h⟩ := kExt_decay a b z (M+2)
  refine ⟨n,C,hC,?_⟩
  intro w hw τ m hm
  have hy := τ.im_pos
  have h₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h₁ := freqCost_one m
  rw [freqCost_eq hm] at h₁ ⊢
  have h₂ := h w hw _ (mul_ne_zero h₀ hy.ne')
  rw [abs_mul, abs_of_pos hy, mul_pow, ←mul_assoc] at h₂
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm (|(m : ℝ)| ^ M), mul_assoc, ←pow_add]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hn) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hy.le) (heightCost_inv τ) n) hC)
  rw [inv_pow, ←div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h₂

private theorem kExt_summable (a b : ℂ) (τ : ℍ) :
    Summable (fun m : ℤ => kExt a b ((m : ℝ)*τ.im)) := by
  obtain ⟨n,C,hC,h⟩ := kExt_dom a b 0 0
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow one_lt_two).mul_left (C * heightCost τ ^ n)) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with m hm
  simpa only [zero_add, pow_zero, one_mul] using h 0 (Metric.mem_ball_self zero_lt_one) τ m hm


private noncomputable def scaledK (a b : ℂ) (y t : ℝ) : ℂ :=
  (y : ℂ) ^ (-(a+b)) * unitKernel a b (t/y)

private theorem halfKernel_scaled (k : ℕ) (w : ℂ) {y : ℝ} (hy : 0 < y) :
    halfKernel k (w - ((k : ℂ) + 1/2)) y = scaledK w (w - ((k : ℂ) + 1/2)) y := by
  funext t
  have hc := Complex.ofReal_ne_zero.mpr hy.ne'
  have h₁ : (y : ℂ) - t * I = (y : ℂ) * qMinus (t/y) := by
    rw [qMinus,Complex.ofReal_div]
    field_simp
    <;> ring
  have h₂ : (y : ℂ) + t * I = (y : ℂ) * qPlus (t/y) := by
    rw [qPlus,Complex.ofReal_div]
    field_simp
    <;> ring
  rw [halfKernel,scaledK,unitKernel,h₁,h₂,real_scale_cpow hy (qMinus_ne _),
    real_scale_cpow hy (qPlus_ne _),
    show w - ((k : ℂ)+1/2)+k+1/2 = w by ring,neg_add,Complex.cpow_add _ _ hc]
  ring

private theorem scaledK_fourier (a b : ℂ) {y : ℝ} (hy : 0 < y) (r : ℝ) :
    𝓕 (scaledK a b y) r = (y : ℂ) ^ (1-(a+b)) * kFT a b (r*y) := by
  have hc := Complex.ofReal_ne_zero.mpr hy.ne'
  have h := Measure.integral_comp_div (fun t => kOsc (r*y) t * unitKernel a b t) y
  rw [abs_of_pos hy,Complex.real_smul] at h
  rw [Real.fourier_real_eq_integral_exp_smul,kFT_eq,sub_eq_add_neg,Complex.cpow_add _ _ hc,
    Complex.cpow_one,mul_comm (y : ℂ),mul_assoc,← h,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have ht : -2 * Real.pi * (t / y) * (r*y) = -2 * Real.pi * t * r := by
    field_simp
    <;> ring
  simp only [smul_eq_mul,kOsc,ht,scaledK]
  ring

private theorem scaledK_decay (a b : ℂ) (h : 3 < (a+b).re) {y : ℝ} (hy : 0 < y) :
    scaledK a b y =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
  unfold scaledK
  apply Asymptotics.IsBigO.const_mul_left
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (Real.pi * |(a-b).im|) * y^2,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
  have ht' : t ≠ 0 := norm_pos_iff.mp ht
  refine (unitKernel_bound a b (by linarith) (t/y)).trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |t| ^ (-(2 : ℝ))), Real.rpow_neg (abs_nonneg _),
    Real.rpow_two,sq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold kMajor
  calc
    _ ≤ ((t/y)^2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      linarith
    _ = _ := by rw [div_pow,inv_div,div_eq_mul_inv]

private theorem scaledK_poisson (a b : ℂ) (h : 3 < (a+b).re) (τ : ℍ) (x : ℝ) :
    (∑' j : ℤ, scaledK a b τ.im (x+j)) =
      (τ.im : ℂ) ^ (1-(a+b)) *
        ∑' m : ℤ, kExt a b ((m : ℝ)*τ.im) * char m x := by
  have hc : Continuous (scaledK a b τ.im) := continuous_const.mul
    ((unitKernel_continuous a b).comp (continuous_id.div_const _))
  have hf : 𝓕 (scaledK a b τ.im) = fun r : ℝ =>
      (τ.im : ℂ) ^ (1-(a+b)) * kExt a b (r*τ.im) := by
    funext r
    rw [scaledK_fourier _ _ τ.im_pos, kExt_right a b h]
    rfl
  have hs : Summable (fun m : ℤ => 𝓕 (scaledK a b τ.im) (m : ℝ)) := by
    rw [hf]
    exact (kExt_summable a b τ).mul_left _
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two
    (scaledK_decay a b h τ.im_pos) hs,hf, ←tsum_mul_left]
  exact tsum_congr fun m => by rw [char_fourier,mul_assoc]


private def Tame {X : Type*} [MeasurableSpace X] (B : X → ℝ) (F : ℂ → X → ℂ) : Prop :=
  ∀ z : ℂ, ∃ (m : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → X → ℂ),
    0 < r ∧ 0 ≤ C ∧
    (∀ᶠ w in 𝓝[≠] z, ∀ x, H w x = (w-z)^m * F w x) ∧
    (∀ w, Measurable (H w)) ∧
    (∀ x, DifferentiableOn ℂ (fun w => H w x) (Metric.ball z r)) ∧
    (∀ w ∈ Metric.ball z r, ∀ x, ‖H w x‖ ≤ C * B x ^ N)

private theorem Tame.mul {X : Type*} [MeasurableSpace X] {B : X → ℝ} (hB : ∀ x, 1 ≤ B x)
    {F G : ℂ → X → ℂ} (hf : Tame B F) (hg : Tame B G) :
    Tame B (fun w x => F w x * G w x) := by
  intro z
  obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hf z
  obtain ⟨j,t,D,L,J,ht,hD,he',hm',hd',hb'⟩ := hg z
  have hs : Metric.ball z (min r t) ⊆ Metric.ball z r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs' : Metric.ball z (min r t) ⊆ Metric.ball z t :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨m+j,min r t,C*D,N+L,fun w x => H w x * J w x,lt_min hr ht,by positivity,?_,
    fun w => (hm w).mul (hm' w),fun x => ((hd x).mono hs).mul ((hd' x).mono hs'),?_⟩
  · filter_upwards [he,he'] with w hw hw' x
    rw [hw,hw',pow_add]
    ring
  · intro w hw x
    have hx := hB x
    rw [norm_mul,pow_add]
    exact (mul_le_mul (hb w (hs hw) x) (hb' w (hs' hw) x) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

private theorem Tame.add {X : Type*} [MeasurableSpace X] {B : X → ℝ} (hB : ∀ x, 1 ≤ B x)
    {F G : ℂ → X → ℂ} (hf : Tame B F) (hg : Tame B G) :
    Tame B (fun w x => F w x + G w x) := by
  intro z
  obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hf z
  obtain ⟨j,t,D,L,J,ht,hD,he',hm',hd',hb'⟩ := hg z
  let U := Metric.ball z (min 1 (min r t))
  have hs : U ⊆ Metric.ball z r :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hs' : U ⊆ Metric.ball z t :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨m+j, min 1 (min r t),C+D,max N L,fun w x => (w-z)^j * H w x + (w-z)^m * J w x,
    lt_min zero_lt_one (lt_min hr ht),by positivity,?_,fun w =>
      (measurable_const.mul (hm w)).add (measurable_const.mul (hm' w)),?_,?_⟩
  · filter_upwards [he,he'] with w hw hw' x
    rw [hw,hw',pow_add]
    ring
  · intro x
    have hp (n : ℕ) : DifferentiableOn ℂ (fun w => (w-z)^n) U := by fun_prop
    exact ((hp j).mul ((hd x).mono hs)).add ((hp m).mul ((hd' x).mono hs'))
  · intro w hw x
    have hle : ‖w-z‖ ≤ 1 := by
      rw [←dist_eq_norm]
      exact (Metric.mem_ball.mp hw).le.trans (min_le_left _ _)
    have hp (i : ℕ) (a : ℂ) : ‖(w-z)^i * a‖ ≤ ‖a‖ := by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hp _ _).trans ((hb _ (hs hw) x).trans ?_))
      ((hp _ _).trans ((hb' _ (hs' hw) x).trans ?_)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hB x) (le_max_left _ _)) hC
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hB x) (le_max_right _ _)) hD

private theorem tame_scalar {X : Type*} [MeasurableSpace X] (B : X → ℝ)
    {f : ℂ → ℂ} (h : Meromorphic f) : Tame B (fun w _ => f w) := by
  intro z
  obtain ⟨m,hm⟩ := h z
  let g (w : ℂ) := (w-z)^m * f w
  change AnalyticAt ℂ g z at hm
  have he : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w ∧ g w ∈ Metric.ball (g z) 1 :=
    hm.eventually_analyticAt.and (hm.continuousAt (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨m,r,‖g z‖+1,0,fun w _ => g w,hr,by positivity,Eventually.of_forall fun _ _ => rfl,
    fun _ => measurable_const,fun _ w hw => (hs hw).1.differentiableAt.differentiableWithinAt,?_⟩
  intro w hw x
  rw [pow_zero, mul_one]
  exact norm_le_of_mem_closedBall (Metric.ball_subset_closedBall (hs hw).2)


private theorem Tame.eval {X : Type*} [MeasurableSpace X] {B : X → ℝ}
    {F : ℂ → X → ℂ} (hf : Tame B F) (x : X) : Meromorphic (fun w => F w x) := by
  intro z
  obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hf z
  have ha := (hd x).analyticAt (Metric.ball_mem_nhds z hr)
  have hp : AnalyticAt ℂ (fun w => (w-z)^m) z := by fun_prop
  apply (ha.meromorphicAt.div hp.meromorphicAt).congr
  filter_upwards [he,self_mem_nhdsWithin (s:=({z} : Set ℂ)ᶜ)] with w hw hn
  change H w x / (w-z)^m = F w x
  rw [hw x,mul_div_cancel_left₀ _ (pow_ne_zero m (sub_ne_zero.mpr (by simpa using hn)))]

private theorem tame_height {p : ℂ → ℂ} (hp : Differentiable ℂ p) :
    Tame heightCost (fun w τ => (τ.im : ℂ) ^ p w) := by
  intro z
  obtain ⟨n,hn⟩ := exists_nat_gt (‖p z‖+1)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((hp z).continuousAt (Metric.ball_mem_nhds _ zero_lt_one))
  refine ⟨0,r,1,n,fun w τ => (τ.im : ℂ) ^ p w,hr,zero_le_one,
    Eventually.of_forall (by simp),?_,?_,?_⟩
  · intro w
    exact (continuousOn_univ.mp ((continuousOn_ofReal_cpow_const _).comp
      UpperHalfPlane.continuous_im.continuousOn (fun τ _ => τ.im_pos))).measurable
  · intro τ
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')]
    exact (hp.const_mul _).cexp.differentiableOn
  · intro w hw τ
    have hm := (Complex.abs_re_le_norm (p w)).trans
      ((norm_le_of_mem_closedBall (Metric.ball_subset_closedBall (hs hw))).trans hn.le)
    rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos τ.im_pos, ← Real.rpow_natCast]
    rcases le_total 0 (p w).re with h|h
    · exact (Real.rpow_le_rpow τ.im_pos.le (heightCost_self τ) h).trans
        (Real.rpow_le_rpow_of_exponent_le (heightCost_one τ) ((le_abs_self _).trans hm))
    · rw [← neg_neg (p w).re,Real.rpow_neg τ.im_pos.le,← Real.inv_rpow τ.im_pos.le]
      exact (Real.rpow_le_rpow (inv_nonneg.mpr τ.im_pos.le) (heightCost_inv τ) (neg_nonneg.mpr h)).trans
        (Real.rpow_le_rpow_of_exponent_le (heightCost_one τ) (by linarith [(abs_le.mp hm).1]))

private noncomputable def oscPart (a b : ℂ) (A : ℂ → ℤ → ℂ) (w : ℂ) (τ : ℍ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else A w m *
    (kExt (w+a) (w+b) ((m : ℝ)*τ.im) * char m (-τ.re))

private theorem tame_osc (a b : ℂ) {A : ℂ → ℤ → ℂ} (hA : Tame freqCost A) :
    Tame heightCost (fun w τ => ∑' m : ℤ, oscPart a b A w τ m) := by
  intro z
  obtain ⟨j,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hA z
  obtain ⟨n,D,hD,hk⟩ := kExt_dom a b z N
  let U := Metric.ball z (min r 1)
  have hs : U ⊆ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _)
  have hs' : U ⊆ Metric.ball z 1 := Metric.ball_subset_ball (min_le_right _ _)
  let g (m : ℤ) := |(m : ℝ)| ^ (-(2 : ℝ))
  have hg : Summable g := Real.summable_abs_int_rpow one_lt_two
  have hg' (m : ℤ) : 0 ≤ g m := by unfold g; positivity
  have hdom (τ : ℍ) (m : ℤ) (w : ℂ) (hw : w ∈ U) :
      ‖oscPart a b H w τ m‖ ≤ (C * D * heightCost τ ^ n) * g m := by
    have ht := heightCost_pos τ
    by_cases h : m = 0
    · rw [oscPart, if_pos h, norm_zero]
      exact mul_nonneg (by positivity) (hg' _)
    rw [oscPart, if_neg h,norm_mul,norm_mul,char_norm,mul_one]
    calc
      _ ≤ C * freqCost m ^ N * ‖kExt (w+a) (w+b) ((m : ℝ)*τ.im)‖ :=
        mul_le_mul_of_nonneg_right (hb w (hs hw) m) (norm_nonneg _)
      _ ≤ C * (D * heightCost τ ^ n * g m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hk w (hs' hw) τ m h) hC
      _ = _ := by ring
  have hd' (τ : ℍ) (m : ℤ) :
      DifferentiableOn ℂ (fun w => oscPart a b H w τ m) U := by
    by_cases h : m = 0
    · simp only [oscPart,h,if_true]
      exact differentiableOn_const _
    have h₀ : (m : ℝ)*τ.im ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) τ.im_pos.ne'
    simp only [oscPart,if_neg h]
    exact ((hd m).mono hs).mul (((kExt_holo a b h₀).mul_const _).differentiableOn)
  have hpos : 0 ≤ ∑' m, g m := tsum_nonneg hg'
  refine ⟨j,min r 1,C*D*(∑' m, g m),n,fun w τ => ∑' m, oscPart a b H w τ m,
    lt_min hr zero_lt_one,by positivity,?_,?_,?_,?_⟩
  · filter_upwards [he] with w hw τ
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    unfold oscPart
    split_ifs <;> simp [hw, mul_assoc]
  · intro w
    apply Measurable.tsum
    intro m
    by_cases hh : m = 0
    · simp only [oscPart,hh,if_true]
      exact measurable_const
    simp only [oscPart,if_neg hh]
    have hc : Continuous (fun τ : ℍ => char m (-τ.re)) := by unfold char; fun_prop
    exact measurable_const.mul (((kExt_measurable _ _).comp
      (measurable_const.mul UpperHalfPlane.continuous_im.measurable)).mul hc.measurable)
  · intro τ
    exact Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun m w => oscPart a b H w τ m) (hg.mul_left _) (hd' τ) Metric.isOpen_ball (hdom τ)
  · intro w hw τ
    have hd₀ : ∀ m, ‖oscPart a b H w τ m‖ ≤ C * D * heightCost τ ^ n * g m :=
      fun m => hdom τ m w hw
    have hi := hg.mul_left (C * D * heightCost τ ^ n)
    have hj := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd₀ hi
    refine (norm_tsum_le_tsum_norm hj).trans ((hj.tsum_le_tsum hd₀ hi).trans ?_)
    rw [tsum_mul_left]
    exact le_of_eq (by ring)

private noncomputable def halfExpansion (k : ℕ) (A : ℂ → ℤ → ℂ) (w : ℂ) (τ : ℍ) : ℂ :=
  let b : ℂ := -((k : ℂ) + 1/2)
  2 * ((τ.im : ℂ)^w +
    (τ.im : ℂ)^(1-(w+b)) *
    (A w 0 * kExt w (w+b) 0 + ∑' m : ℤ, oscPart 0 b A w τ m))

private theorem tame_halfExpansion (k : ℕ) {A : ℂ → ℤ → ℂ} (hA : Tame freqCost A) :
    Tame heightCost (halfExpansion k A) := by
  let b : ℂ := -((k : ℂ)+1/2)
  have hK : Meromorphic (fun w => kExt w (w+b) 0) := by
    simpa only [add_zero] using kExt_zero_meromorphic 0 b
  have h₀ := tame_scalar heightCost ((hA.eval 0).mul hK)
  have h₁ := Tame.add heightCost_one h₀ (tame_osc 0 b hA)
  have h₂ := Tame.mul heightCost_one
    (tame_height (p:= fun w => 1-(w+b)) (by fun_prop)) h₁
  have h₃ := Tame.add heightCost_one (tame_height (p:=fun w => w) (by fun_prop)) h₂
  exact Tame.mul heightCost_one (tame_scalar heightCost
    (show Meromorphic (fun _ : ℂ => (2 : ℂ)) from fun _ => analyticAt_const.meromorphicAt)) h₃


private theorem linearGaussPhase_bound (k c : ℕ) [NeZero c] (d : ℤ) :
    ‖linearGaussPhase k c d‖ ≤ (c : ℝ) := by
  have h₀ : 1 ≤ (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have h : 1 ≤ Real.sqrt (2 * (c : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hg (x : ZMod c) : ‖quadraticGauss c x‖ ≤ (c : ℝ) := by
    unfold quadraticGauss
    refine (norm_sum_le _ _).trans ?_
    simp [Circle.norm_coe, ZMod.card]
  rw [linearGaussPhase,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (div_le_self (norm_nonneg _) h).trans ?_
  split
  · exact hg _
  · rw [norm_neg]; exact hg _

private theorem stdAddChar_norm {c : ℕ} [NeZero c] (x : ZMod c) :
    ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _

private theorem arithmetic_norm (k : ℕ) (m : ℤ) (S : ℂ) (u : OddBottomRow) :
    ‖halfArithmeticTerm k m S u‖ = ‖halfArithmeticTerm k 0 S u‖ := by
  haveI : NeZero u.1.1 := ⟨u.2.1.ne'⟩
  simp only [halfArithmeticTerm,norm_mul,stdAddChar_norm]

private theorem arithmetic_summable (k : ℕ) (m : ℤ) {S : ℂ} (hS : 3 < S.re) :
    Summable (halfArithmeticTerm k m S) := by
  let g (u : Σ c : ℕ, Fin c) := (u.1 : ℝ) ^ (1-S.re)
  have hs : Summable g := by
    apply (summable_sigma_of_nonneg (fun p => by unfold g; positivity)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    have h := Real.summable_nat_rpow.mpr (show 2-S.re < -1 by linarith)
    apply h.congr
    intro c
    simp only [g, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    by_cases hc : c = 0
    · simp [hc,Real.zero_rpow (by linarith : 2-S.re ≠ 0)]
    rw [show 2-S.re = 1+(1-S.re) by ring,Real.rpow_add (by positivity : 0 < (c : ℝ)),
      Real.rpow_one]
  let i (u : OddBottomRow) : Σ c : ℕ, Fin c := ⟨u.1.1,⟨u.1.2,u.2.2.2.1⟩⟩
  have hi : Function.Injective i := by
    intro u v he
    exact Subtype.ext (congrArg (fun p : Σ c : ℕ, Fin c => (p.1,p.2.val)) he)
  apply Summable.of_norm_bounded (hs.comp_injective hi)
  intro u
  haveI : NeZero u.1.1 := ⟨u.2.1.ne'⟩
  have hp : 0 < (u.1.1 : ℝ) := by exact_mod_cast u.2.1
  simp only [halfArithmeticTerm,norm_mul,stdAddChar_norm,mul_one,norm_div,Function.comp_apply,
    g,i,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  rw [Real.rpow_sub hp, Real.rpow_one]
  exact div_le_div_of_nonneg_right (linearGaussPhase_bound _ _ _) (by positivity)

private theorem char_fraction (c d : ℕ) [NeZero c] (m : ℤ) :
    char m ((d : ℝ)/c) = ZMod.stdAddChar ((m : ZMod c) * (d : ZMod c)) := by
  rw [show (m : ZMod c) * (d : ZMod c) = ((m*(d:ℤ):ℤ):ZMod c) by push_cast; rfl,
    ZMod.stdAddChar_coe,char]
  congr 1
  push_cast
  ring


private noncomputable def pairedTerm (k : ℕ) (w : ℂ) (τ : ℍ)
    (u : PrimitiveOddBottomRow) (m : ℤ) : ℂ :=
  halfArithmeticTerm k m (2*w - ((k : ℂ)+1/2)) u.val *
    (kExt w (w - ((k : ℂ)+1/2)) ((m : ℝ)*τ.im) * char m (-τ.re))

private theorem pairedTerm_summable (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 3 < (2*w - ((k : ℂ)+1/2)).re) :
    Summable (Function.uncurry (pairedTerm k w τ)) := by
  have h₁ := ((arithmetic_summable k 0 hw).subtype
    (fun u : OddBottomRow => Nat.Coprime u.1.1 u.1.2)).norm
  have h₂ := (kExt_summable w (w-((k : ℂ)+1/2)) τ).norm
  apply summable_norm_iff.mp
  apply (h₁.mul_norm h₂).congr
  intro p
  simp only [Function.uncurry,Function.comp_apply,pairedTerm,norm_mul,char_norm,mul_one,arithmetic_norm k p.2]

private theorem residue_poisson (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 3 < (2*w - ((k : ℂ)+1/2)).re) (u : PrimitiveOddBottomRow) :
    (∑' j : ℤ, residueKernel k w τ u j) =
      (τ.im : ℂ) ^ (1-(w-((k : ℂ)+1/2))) * ∑' m : ℤ, pairedTerm k w τ u m := by
  haveI : NeZero u.val.val.1 := ⟨u.val.property.1.ne'⟩
  have ht : 3 < (w+(w-((k : ℂ)+1/2))).re := by rw [←add_sub_assoc,←two_mul]; exact hw
  simp only [residueKernel,halfKernel_scaled k w τ.im_pos]
  rw [tsum_mul_left,scaledK_poisson _ _ ht τ, ←mul_assoc,←tsum_mul_left,←tsum_mul_left]
  have hp : (τ.im : ℂ)^(1-(w-((k : ℂ)+1/2))) =
      (τ.im : ℂ)^w * (τ.im : ℂ)^(1-(w+(w-((k : ℂ)+1/2)))) := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')]
    congr 1
    ring
  apply tsum_congr
  intro m
  rw [hp, sub_eq_add_neg ((u.val.val.2 : ℝ) / _),char_add,char_fraction]
  simp only [pairedTerm,halfArithmeticTerm]
  ring

private theorem halfExpansion_eq (k : ℕ) (w : ℂ) (τ : ℍ)
    (hw : 3 < (2*w - ((k : ℂ)+1/2)).re) {A : ℂ → ℤ → ℂ}
    (hA : ∀ m, A w m = ∑' u : PrimitiveOddBottomRow,
      halfArithmeticTerm k m (2*w - ((k : ℂ)+1/2)) u.val) :
    halfExpansion k A w τ =
      2 * ((τ.im : ℂ) ^ w + ∑' u : PrimitiveOddBottomRow, ∑' j : ℤ, residueKernel k w τ u j) := by
  have h := pairedTerm_summable k w τ hw
  have hs : Summable (fun m : ℤ => ∑' u : PrimitiveOddBottomRow, pairedTerm k w τ u m) :=
    (h.comp_injective (Equiv.prodComm _ _).injective).prod
  simp_rw [residue_poisson k w τ hw]
  rw [tsum_mul_left, ←h.tsum_comm,hs.tsum_eq_add_tsum_ite 0]
  have hm (m : ℤ) : (∑' u : PrimitiveOddBottomRow, pairedTerm k w τ u m) =
      A w m * (kExt w (w-((k : ℂ)+1/2)) ((m : ℝ)*τ.im) * char m (-τ.re)) := by
    rw [hA, ←tsum_mul_right]
    rfl
  simp only [halfExpansion,oscPart,hm,add_zero,Int.cast_zero,zero_mul,
    show ∀ x, char 0 x = 1 by intro x; simp [char], mul_one, sub_eq_add_neg]



private abbrev OddColumn (n : ℕ+) :=
  {d : ZMod (2 * (2 * (n : ℕ))) // d.val % 2 = 1}

private def oddColumnMap (p : Σ n : ℕ+, OddColumn n) : OddBottomRow :=
  ⟨(2 * (2 * (p.1 : ℕ)),p.2.1.val),by positivity,by
    change 4 ∣ 2 * (2 * (p.1 : ℕ))
    rw [←mul_assoc]
    exact dvd_mul_right 4 _, ZMod.val_lt _, Nat.odd_iff.mpr p.2.2⟩

private theorem oddColumnMap_bijective : Function.Bijective oddColumnMap := by
  constructor
  · rintro ⟨n,d⟩ ⟨m,e⟩ he
    have h : 2*(2*(n:ℕ)) = 2*(2*(m:ℕ)) :=
      congrArg (fun u : OddBottomRow => u.1.1) he
    have hnm : n = m := Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h))
    subst m
    have hde : d = e := Subtype.ext (ZMod.val_injective _
      (congrArg (fun u : OddBottomRow => u.1.2) he))
    rw [hde]
  · rintro ⟨⟨c,d⟩,hc,h₄,hd,ho⟩
    dsimp at hc h₄ hd ho
    obtain ⟨n,rfl⟩ := h₄
    let N : ℕ+ := ⟨n,by omega⟩
    have hd' : d < 2 * (2 * (N : ℕ)) := by change d < 2*(2*n); omega
    refine ⟨⟨N,⟨d,?_⟩⟩,?_⟩
    · rw [ZMod.val_natCast_of_lt hd']
      exact Nat.odd_iff.mp ho
    · apply Subtype.ext
      apply Prod.ext
      · change 2*(2*n) = 4*n
        omega
      · exact ZMod.val_natCast_of_lt hd'

private noncomputable def rootTerm (s : ℂ) (b : ℤ) (n : ℕ+) : ℂ :=
  ((squareRootCount (2*(2*(n:ℕ))) (b : ZMod (2*(2*(n:ℕ)))) : ℂ) -
    (squareRootCount (2*(n:ℕ)) (b : ZMod (2*(n:ℕ))) : ℂ)) /
    ((2*(2*(n:ℕ)):ℕ) : ℂ) ^ s

private noncomputable def phaseConst (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k/2) * (if Even k then 1 else -1) / (Real.sqrt 2 : ℂ)

private theorem cpow_phase_div (c : ℕ) [NeZero c] (w : ℂ) :
    ((c : ℂ) / (Real.sqrt (2 * (c : ℝ)) : ℂ)) / (c : ℂ) ^ w =
      1 / (Real.sqrt 2 : ℂ) / (c : ℂ) ^ (w-1/2) := by
  have h : 0 < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hs : (c : ℂ) ^ (1/2 : ℂ) = (Real.sqrt (c : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Real.sqrt_eq_rpow, Complex.ofReal_cpow h.le]
    norm_num
  have he : (Real.sqrt (c : ℝ) : ℂ) ^ 2 = (c : ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt h.le,Complex.ofReal_natCast]
  have ht : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos h).ne'
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Complex.ofReal_mul,
    Complex.cpow_sub _ _ hn,hs, div_div_eq_mul_div]
  conv_lhs => lhs; lhs; rw [←he]
  rw [pow_two,mul_comm (Real.sqrt 2 : ℂ),div_mul_eq_div_div,mul_div_cancel_right₀ _ ht]
  ring

private theorem sum_oddColumn (k : ℕ) (m : ℤ) (w : ℂ) (n : ℕ+) :
    (∑' d : OddColumn n, halfArithmeticTerm k m w (oddColumnMap ⟨n,d⟩)) =
      phaseConst k * rootTerm (w-1/2) (if Even k then m else -m) n := by
  let N := 2 * (n : ℕ)
  let S := Finset.univ.filter (fun d : ZMod (2*N) => d.val % 2 = 1)
  let f (d : ZMod (2*N)) := linearGaussPhase k (2*N) (d.val : ℤ) *
      ZMod.stdAddChar ((m : ZMod (2*N)) * d)
  have he : (∑' d : OddColumn n, halfArithmeticTerm k m w (oddColumnMap ⟨n,d⟩)) =
      (∑ d ∈ S, f d) / ((2*N:ℕ) : ℂ) ^ w := by
    rw [tsum_fintype,Finset.sum_subtype (p:=fun d : ZMod (2*N) => d.val % 2 = 1)
      S (by simp [S]) f,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    change linearGaussPhase k (2*N) (d.1.val : ℤ) / ((2*N:ℕ) : ℂ) ^ w *
      ZMod.stdAddChar ((m : ZMod (2*N)) * (d.1.val : ZMod (2*N))) = f d.val / _
    rw [ZMod.natCast_zmod_val]
    unfold f
    ring
  rw [he]
  unfold S f
  rw [linearGaussPhase_fourier k N m]
  dsimp only [phaseConst,rootTerm]
  rw [show (2:ℂ) * (N:ℂ) = ((2*N:ℕ):ℂ) by push_cast; rfl]
  have h := cpow_phase_div (2*N) w
  unfold N at *
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination ((-1 : ℂ) ^ (k/2) * (if Even k then 1 else -1) *
    ((squareRootCount (2*(2*(n:ℕ))) ((if Even k then m else -m : ℤ) : ZMod (2*(2*(n:ℕ)))) : ℂ) -
      (squareRootCount (2*(n:ℕ)) ((if Even k then m else -m : ℤ) : ZMod (2*(n:ℕ))) : ℂ))) * h

private theorem arithmetic_eq_root (k : ℕ) (m : ℤ) {w : ℂ} (hw : 3 < w.re) :
    (∑' u : OddBottomRow, halfArithmeticTerm k m w u) =
      phaseConst k * ∑' n : ℕ+, rootTerm (w-1/2) (if Even k then m else -m) n := by
  let e := Equiv.ofBijective _ oddColumnMap_bijective
  have hs := e.summable_iff.mpr (arithmetic_summable k m hw)
  change Summable (fun p => halfArithmeticTerm k m w (e p)) at hs
  rw [←e.tsum_eq (halfArithmeticTerm k m w),hs.tsum_sigma]
  simp only [e,Equiv.ofBijective_apply,sum_oddColumn,tsum_mul_left]

private noncomputable def zetaOdd (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 2 s / (s-1)

private theorem zetaOdd_meromorphic : Meromorphic zetaOdd := by
  intro s
  have h : AnalyticAt ℂ (DirichletCharacter.LFunctionTrivChar₁ 2) s :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 2).analyticAt s
  exact h.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt

private theorem zetaOdd_eq {s : ℂ} (hs : 1 < s.re) :
    zetaOdd s = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 2) s := by
  have h : s ≠ 1 := by intro he; simp [he] at hs
  rw [zetaOdd,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)

private theorem zetaOdd_ne {s : ℂ} (hs : 1 < s.re) : zetaOdd s ≠ 0 := by
  rw [zetaOdd_eq hs]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr (by
    intro he; simp [he] at hs)) hs.le

private theorem zetaOdd_tsum {s : ℂ} (hs : 1 < s.re) :
    zetaOdd s = ∑' q : {q : ℕ // Odd q}, (q.1 : ℂ) ^ (-s) := by
  rw [zetaOdd_eq hs, DirichletCharacter.LFunction_eq_LSeries _ hs,LSeries]
  refine Eq.trans ?_ (tsum_subtype {n : ℕ | Odd n} (fun n => (n : ℂ)^(-s))).symm
  apply tsum_congr
  intro n
  by_cases hn : Odd n
  · have hu : IsUnit (n : ZMod 2) := (ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.coprime_two_right.mpr hn)
    rw [Set.indicator_of_mem (show n ∈ {n : ℕ | Odd n} from hn),LSeries.term,
      if_neg hn.pos.ne',Complex.cpow_neg, MulChar.one_apply hu, one_div]
  · have hu : ¬IsUnit (n : ZMod 2) := by
      rwa [ZMod.isUnit_iff_coprime,Nat.coprime_two_right]
    rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | Odd n} from hn),LSeries.term]
    split
    · rfl
    · rw [MulChar.map_nonunit _ hu,zero_div]

private theorem tame_affine {F : ℂ → ℤ → ℂ} (hF : Tame freqCost F)
    (a c : ℂ) (ha : a ≠ 0) (f : ℤ → ℤ) (hf : ∀ b, freqCost (f b) = freqCost b) :
    Tame freqCost (fun w b => F (a*w+c) (f b)) := by
  intro z
  let g (w : ℂ) := a*w+c
  obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hF (g z)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hg.continuous.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (mul_left_cancel₀ ha (add_right_cancel (show a*w+c = a*z+c from h)))
  obtain ⟨r',hr',hs⟩ := Metric.mem_nhds_iff.mp
    (hg.continuous.continuousAt (Metric.ball_mem_nhds (g z) hr))
  refine ⟨m,r',‖(a^m)⁻¹‖*C,N,fun w b => (a^m)⁻¹*H (g w) (f b),hr',by positivity,?_,
    fun _ => measurable_of_countable _,?_,?_⟩
  · filter_upwards [ht.eventually he] with w hw b
    rw [hw,show g w - g z = a*(w-z) by unfold g; ring,mul_pow,←mul_assoc,
      ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha),one_mul]
  · intro b
    exact ((hd (f b)).comp hg.differentiableOn hs).const_mul _
  · intro w hw b
    rw [norm_mul,mul_assoc,←hf b]
    exact mul_le_mul_of_nonneg_left (hb _ (hs hw) _) (norm_nonneg _)


private noncomputable def rho (n : ℕ) [NeZero n] (b : ℤ) : ℂ :=
  squareRootCount n (b : ZMod n)

private theorem rho_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n=m) (b : ℤ) :
    rho n b = rho m b := by subst m; rfl

private theorem rho_norm (n : ℕ) [NeZero n] (b : ℤ) : ‖rho n b‖ ≤ (n : ℝ) := by
  unfold rho squareRootCount
  rw [Complex.norm_natCast]
  norm_cast
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ,ZMod.card])

private theorem rho_mul {n m : ℕ} [NeZero n] [NeZero m] [NeZero (n*m)] (h : n.Coprime m)
    (b : ℤ) : rho (n*m) b = rho n b * rho m b := by
  unfold rho
  rw [squareRootCount_mul h,Nat.cast_mul]

private abbrev PosOdd := {n : ℕ // Odd n}

private def dyMap (p : ℕ × PosOdd) : ℕ+ :=
  ⟨2 ^ p.1 * p.2.1, mul_pos (by positivity) p.2.2.pos⟩

private theorem dyMap_bijective : Function.Bijective dyMap := by
  constructor
  · rintro ⟨r,⟨m,hm⟩⟩ ⟨s,⟨n,hn⟩⟩ he
    have h : 2 ^ r * m = 2 ^ s * n := congrArg (fun x : ℕ+ => (x:ℕ)) he
    have aux (r s m n : ℕ) (hn : Odd n) (h : 2 ^ r * m = 2 ^ s * n) : r ≤ s := by
      by_contra! hs
      have hd : 2^r ∣ 2^s * n := by rw [←h]; exact dvd_mul_right _ _
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ r by omega)
      rw [ha,pow_add,pow_succ,mul_assoc,mul_dvd_mul_iff_left (by positivity : 2^s ≠ (0:ℕ))] at hd
      exact (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hn)) ((dvd_mul_right _ _).trans hd)
    have heq := le_antisymm (aux _ _ _ _ hn h) (aux _ _ _ _ hm h.symm)
    subst s
    have heq' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^r) h
    subst n
    rfl
  · intro n
    obtain ⟨r,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.ne_zero 2 (by decide)
    exact ⟨(r,⟨m,Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm)⟩),Subtype.ext he.symm⟩

private noncomputable def oddR (s : ℂ) (b : ℤ) (n : PosOdd) : ℂ :=
  letI : NeZero n.val := ⟨n.2.pos.ne'⟩
  rho n.val b / (n.val : ℂ)^s

private noncomputable def dyR (j : ℕ) (b : ℤ) : ℂ :=
  rho (2^(j+2)) b - rho (2^(j+1)) b

private noncomputable def dyTerm (s : ℂ) (b : ℤ) (j : ℕ) : ℂ :=
  dyR j b / ((2^(j+2):ℕ):ℂ)^s

private theorem dyMap_term (s : ℂ) (b : ℤ) (j : ℕ) (n : PosOdd) :
    rootTerm s b (dyMap (j,n)) = dyTerm s b j * oddR s b n := by
  letI : NeZero n.val := ⟨n.2.pos.ne'⟩
  have h₁ : 2*(2^j * n.val) = 2^(j+1)*n.val := by ring
  have h₂ : 2*(2*(2^j * n.val)) = 2^(j+2)*n.val := by ring
  have hp : 0 ≤ (n.val : ℝ) := by positivity
  change (rho (2*(2*(2^j * n.val))) b - rho (2*(2^j * n.val)) b) /
    ((2*(2*(2^j * n.val)):ℕ):ℂ)^s = _
  rw [rho_congr h₂,rho_congr h₁,h₂,rho_mul (n.2.coprime_two_left.pow_left _),
    rho_mul (n.2.coprime_two_left.pow_left _),Nat.cast_mul,←Complex.ofReal_natCast n.val,
    ←Complex.ofReal_natCast (2^(j+2)),Complex.mul_cpow_ofReal_nonneg (by positivity) hp]
  simp only [dyTerm,dyR,oddR,Complex.ofReal_natCast]
  ring

private theorem rootTerm_summable {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    Summable (rootTerm s b) := by
  have h := (Real.summable_nat_rpow.mpr (show 1-s.re < -1 by linarith)).mul_left 2
  let i (n : ℕ+) := 2*(2*(n:ℕ))
  have hi : Function.Injective i := by
    intro a b h
    apply Subtype.ext
    change (a:ℕ) = (b:ℕ)
    unfold i at h
    omega
  refine Summable.of_norm_bounded (h.comp_injective hi) ?_
  intro n
  have hp : 0 < (i n : ℝ) := by unfold i; positivity
  haveI : NeZero (i n) := ⟨by unfold i; positivity⟩
  change ‖(rho (i n) b - rho (2*(n:ℕ)) b) / (i n : ℂ)^s‖ ≤ 2*(i n : ℝ)^(1-s.re)
  rw [norm_div,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Real.rpow_sub hp,Real.rpow_one,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  have hle := add_le_add (rho_norm (i n) b) (rho_norm (2*(n:ℕ)) b)
  refine hle.trans ?_
  unfold i
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (n:ℕ)]

private theorem rootTerm_factor {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    (∑' n : ℕ+, rootTerm s b n) =
      (∑' j, dyTerm s b j) * (∑' n, oddR s b n) := by
  let e := Equiv.ofBijective _ dyMap_bijective
  have h : Summable (fun p => rootTerm s b (e p)) := e.summable_iff.mpr (rootTerm_summable hs b)
  rw [←e.tsum_eq (rootTerm s b),h.tsum_prod]
  simp only [e,Equiv.ofBijective_apply,dyMap_term,tsum_mul_left,tsum_mul_right]

private theorem dyTerm_summable {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    Summable (dyTerm s b) := by
  let i (j : ℕ) : ℕ+ := ⟨2^j,by positivity⟩
  have hi : Function.Injective i := by
    intro j k h
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
      (congrArg (fun n : ℕ+ => (n:ℕ)) h)
  apply ((rootTerm_summable hs b).comp_injective hi).congr
  intro j
  change (rho (2*(2*2^j)) b - rho (2*2^j) b) / ((2*(2*2^j):ℕ):ℂ)^s = _
  rw [rho_congr (show 2*(2*2^j) = (2:ℕ)^(j+2) by ring),
    rho_congr (show 2*2^j = (2:ℕ)^(j+1) by ring),
    show 2*(2*2^j) = (2:ℕ)^(j+2) by ring]
  rfl

private theorem rho_sum (n : ℕ) [NeZero n] (b : ℤ) :
    rho n b = ∑ x : ZMod n, if x^2 = (b : ZMod n) then (1:ℂ) else 0 := by
  rw [rho,squareRootCount,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

private theorem rho_square_mul (p n : ℕ) [NeZero p] [NeZero n] (hp : p.Prime) (b : ℤ) :
    rho (p*(p*n)) ((p:ℤ)^2*b) = (p:ℂ)*rho n b := by
  let e (x : ZMod (p*n)) : ZMod (p*(p*n)) := ((p*x.val : ℕ) : ZMod (p*(p*n)))
  have hi : Function.Injective e := by
    intro x y he
    have h := congrArg ZMod.val he
    unfold e at h
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp.pos),
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hp.pos)] at h
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos h)
  let f (x : ZMod n) := if x^2 = (b : ZMod n) then (1:ℂ) else 0
  rw [rho_sum,rho_sum n,←nsmul_eq_mul]
  change _ = p • ∑ x : ZMod n, f x
  rw [←sum_zmod_mul_reduction p n f]
  symm
  apply Fintype.sum_of_injective e hi
  · intro x hx
    apply if_neg
    intro he
    have hd : p ∣ x.val := by
      have h := congrArg (ZMod.castHom (dvd_mul_right p (p*n)) (ZMod p)) he
      rw [map_pow,map_intCast] at h
      push_cast at h
      rw [ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
      have h' : (x.val : ZMod p)^2 = 0 := by
        have h₁ := congrArg (ZMod.castHom (dvd_mul_right p (p*n)) (ZMod p))
          (ZMod.natCast_zmod_val x)
        rw [map_natCast] at h₁
        rw [h₁,h]
      exact hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff (x.val^2) p).mp
        (by rw [Nat.cast_pow,h']))
    obtain ⟨u,hu⟩ := hd
    have hu' : u < p*n := by
      have ht := ZMod.val_lt x
      rw [hu] at ht
      exact Nat.lt_of_mul_lt_mul_left ht
    apply hx
    refine ⟨u,?_⟩
    unfold e
    rw [ZMod.val_natCast_of_lt hu',←hu,ZMod.natCast_zmod_val]
  · intro x
    have h : ZMod.castHom (dvd_mul_left n p) (ZMod n) x = ((x.val : ℤ) : ZMod n) := by
      rw [Int.cast_natCast,←map_natCast (ZMod.castHom (dvd_mul_left n p) (ZMod n)),
        ZMod.natCast_zmod_val]
    have he : e x = (((p:ℤ)*x.val:ℤ) : ZMod (p*(p*n))) := by unfold e; push_cast; rfl
    unfold f
    rw [h,he]
    congr 1
    apply propext
    rw [←sub_eq_zero,←Int.cast_pow,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ←sub_eq_zero,
      ←Int.cast_pow,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_pow,←mul_sub,←mul_assoc,←pow_two,
      mul_dvd_mul_iff_left (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))]

private theorem rho_primitive_two (t : ℕ) [NeZero t] (b : ℤ) (hb : ¬ (4 : ℤ) ∣ b) :
    rho (2*(8*t)) b = rho (8*t) b := by
  let N := 2*(8*t)
  let u : ZMod N := 4*(t : ZMod N)
  let v : ZMod N := ((8*t:ℕ) : ZMod N)
  have hz : (16:ZMod N)*t = 0 := by
    have h := ZMod.natCast_self N
    unfold N at h
    push_cast at h
    linear_combination h
  have hu : u^2 = 0 := by unfold u; linear_combination (t : ZMod N)*hz
  have hv : v+v = 0 := by unfold v; push_cast; linear_combination hz
  let π := ZMod.castHom (show 4 ∣ N by unfold N; omega) (ZMod 4)
  have hv₄ : π v = 0 := by
    unfold v
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    omega
  have hodd (x : ZMod N) (hx : π x ^ 2 = (b : ZMod 4)) :
      2*x*u = v := by
    have ho : Odd x.val := by
      rw [Nat.odd_iff,←Nat.two_dvd_ne_zero]
      rintro ⟨a,ha⟩
      apply hb
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd b 4).mp
      rw [←hx]
      have he : π x = 2*(a : ZMod 4) := by
        rw [←ZMod.natCast_zmod_val x,map_natCast,ha]
        push_cast
        rfl
      rw [he,mul_pow,show (2:ZMod 4)^2 = 0 by decide,zero_mul]
    obtain ⟨a,ha⟩ := ho
    have he : x = 2*(a : ZMod N)+1 := by
      calc
        _ = (x.val : ZMod N) := (ZMod.natCast_zmod_val x).symm
        _ = _ := by rw [ha]; push_cast; rfl
    rw [he]
    unfold u v
    push_cast
    linear_combination (a : ZMod N)*hz
  have hs : squareRootCount N (b : ZMod N) = squareRootCount N ((b : ZMod N)-v) := by
    unfold squareRootCount
    refine Finset.card_bij (fun x _ => x+u) ?_ ?_ ?_
    · intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have h₄ := congrArg π he
      rw [map_pow,map_intCast] at h₄
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [add_sq,he,hodd x h₄,hu]
      linear_combination hv
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro y hy
      have he := (Finset.mem_filter.mp hy).2
      have h₄ := congrArg π he
      rw [map_pow,map_sub,map_intCast,hv₄,sub_zero] at h₄
      refine ⟨y-u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,sub_add_cancel _ _⟩
      rw [sub_sq,he,hodd y h₄,hu]
      linear_combination -hv
  have h := squareRootCount_double (8*t) (b : ZMod N)
  rw [map_intCast] at h
  unfold v N at hs
  rw [← hs] at h
  have he : squareRootCount (2*(8*t)) (b : ZMod (2*(8*t))) =
      squareRootCount (8*t) (b : ZMod (8*t)) := by omega
  exact congrArg (Nat.cast : ℕ → ℂ) he

private theorem dyR_mul_four (j : ℕ) (b : ℤ) :
    dyR (j+2) (4*b) = 2 * dyR j b := by
  have he (n : ℕ) :
      rho (2^(n+2)) (4*b) = 2 * rho (2^n) b := by
    rw [rho_congr (show (2:ℕ)^(n+2) = 2*(2*2^n) by ring)]
    simpa [show (2:ℤ)^2 = 4 by norm_num] using rho_square_mul 2 (2^n) Nat.prime_two b
  unfold dyR
  rw [he,he (j+1),mul_sub]

private theorem dyR_zero (j : ℕ) (b : ℤ) (h : 2*b.natAbs < 2^j) (hb : b ≠ 0) :
    dyR j b = 0 := by
  induction j using Nat.strong_induction_on generalizing b with
  | h j ih =>
    match j with
    | 0 => norm_num at h; omega
    | 1 => norm_num at h; omega
    | j+2 =>
      by_cases hd : (4:ℤ) ∣ b
      · obtain ⟨u,rfl⟩ := hd
        rw [dyR_mul_four,ih j (by omega) u _ (by omega),mul_zero]
        rw [Int.natAbs_mul,pow_add] at h
        norm_num at h
        omega
      · unfold dyR
        rw [rho_congr (show (2:ℕ)^(j+2+2) = 2*(8*2^j) by ring),
          rho_congr (show (2:ℕ)^(j+2+1) = 8*2^j by ring),rho_primitive_two _ _ hd,sub_self]

private noncomputable def reducedDy (j : ℕ) (b : ℤ) : ℂ :=
  dyR j b - if j < 2 then 0 else 2 * dyR (j-2) b

private theorem reducedDy_zero (j : ℕ) (b : ℤ) (h : 8*(b.natAbs+1) < 2^j) :
    reducedDy j b = 0 := by
  match j with
  | 0 => norm_num at h <;> omega
  | 1 => norm_num at h <;> omega
  | j+2 =>
    rw [reducedDy,if_neg (by omega : ¬j+2<2),Nat.add_sub_cancel]
    by_cases hb : b = 0
    · subst b
      exact sub_eq_zero.mpr (by simpa using dyR_mul_four j 0)
    rw [dyR_zero (j+2) b (by omega) hb,dyR_zero j b _ hb,mul_zero,sub_self]
    rw [pow_add] at h
    norm_num at h
    omega

private noncomputable def dyWeight (s : ℂ) : ℂ := 2 / (4:ℂ)^s

private noncomputable def reducedTerm (s : ℂ) (b : ℤ) (j : ℕ) : ℂ :=
  reducedDy j b / ((2^(j+2):ℕ):ℂ)^s

private noncomputable def dyPoly (s : ℂ) (b : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (8*(b.natAbs+1)), reducedTerm s b j

private theorem reducedTerm_step (s : ℂ) (b : ℤ) (j : ℕ) :
    reducedTerm s b (j+2) = dyTerm s b (j+2) - dyWeight s * dyTerm s b j := by
  rw [reducedTerm,reducedDy,if_neg (by omega : ¬j+2<2),Nat.add_sub_cancel,sub_div]
  unfold dyTerm dyWeight
  congr 1
  have he : ((2^(j+2+2):ℕ) : ℂ)^s = (4:ℂ)^s * ((2^(j+2):ℕ) : ℂ)^s := by
    rw [show (2:ℕ)^(j+2+2) = 4*2^(j+2) by ring,Nat.cast_mul,←Complex.ofReal_natCast 4,
      ←Complex.ofReal_natCast (2^(j+2)),Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    norm_num
  rw [he]
  ring

private theorem dyPoly_eq {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    dyPoly s b = (1 - dyWeight s) * ∑' j, dyTerm s b j := by
  have h := dyTerm_summable hs b
  have h' := (summable_nat_add_iff 2).mpr h
  have ht : Summable (fun j => reducedTerm s b (j+2)) := by
    simp_rw [reducedTerm_step]
    exact h'.sub (h.mul_left _)
  have hr : Summable (reducedTerm s b) := (summable_nat_add_iff 2).mp ht
  have he : dyPoly s b = ∑' j, reducedTerm s b j := by
    symm
    apply tsum_eq_sum
    intro j hj
    rw [Finset.mem_range,not_lt] at hj
    rw [reducedTerm,reducedDy_zero j b (lt_of_le_of_lt hj (Nat.lt_two_pow_self)),zero_div]
  have hi : (∑ j ∈ Finset.range 2, reducedTerm s b j) =
      ∑ j ∈ Finset.range 2, dyTerm s b j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [reducedTerm,reducedDy,if_pos (Finset.mem_range.mp hj),sub_zero]
    rfl
  rw [he,←hr.sum_add_tsum_nat_add 2,hi]
  simp_rw [reducedTerm_step]
  rw [h'.tsum_sub (h.mul_left _),tsum_mul_left,←add_sub_assoc,h.sum_add_tsum_nat_add]
  ring

private theorem dyWeight_diff : Differentiable ℂ dyWeight := by
  unfold dyWeight
  have h : Differentiable ℂ (fun s : ℂ => (4:ℂ)^s) := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (4:ℂ) ≠ 0)]
    fun_prop
  exact (differentiable_const (2:ℂ)).div h
    (fun z => (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))))

private theorem dyWeight_ne {s : ℂ} (hs : 2 < s.re) : 1 - dyWeight s ≠ 0 := by
  have hn : ‖dyWeight s‖ < 1 := by
    have h : (4:ℝ) < (4:ℝ)^s.re := by
      simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<4)
        (show 1 < s.re by linarith))
    have he : ‖(4:ℂ)^s‖ = (4:ℝ)^s.re := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<4) s
    rw [dyWeight,norm_div,he]
    norm_num
    exact (div_lt_one (by linarith)).mpr (by linarith)
  exact sub_ne_zero.mpr (fun he => by rw [←he,norm_one] at hn; exact (lt_irrefl _) hn)

private theorem dyR_bound (j : ℕ) (b : ℤ) : ‖dyR j b‖ ≤ 6 * (2:ℝ)^j := by
  unfold dyR
  refine (norm_sub_le _ _).trans ((add_le_add (rho_norm _ _) (rho_norm _ _)).trans ?_)
  push_cast
  exact le_of_eq (by ring)

private theorem reducedDy_bound (j : ℕ) (b : ℤ) :
    ‖reducedDy j b‖ ≤ 18 * (2:ℝ)^j := by
  unfold reducedDy
  split
  · rw [sub_zero]
    exact (dyR_bound j b).trans (by gcongr; norm_num)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    have h := (dyR_bound (j-2) b).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.sub_le j 2)) (by norm_num))
    linarith [dyR_bound j b]

private theorem dyLimit (b : ℤ) : ((8*(b.natAbs+1):ℕ) : ℝ) ≤ 16*freqCost b := by
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs]
  linarith [freqCost_one b,show |(b:ℝ)| ≤ freqCost b from le_max_right _ _]

private theorem reducedTerm_bound (s : ℂ) (b : ℤ) (j m : ℕ) (hm : -s.re ≤ (m:ℝ)) :
    ‖reducedTerm s b j‖ ≤ 288*freqCost b * (64*freqCost b)^m := by
  have hp := freqCost_one b
  by_cases hj : 8*(b.natAbs+1) < 2^j
  · rw [reducedTerm,reducedDy_zero _ _ hj,zero_div,norm_zero]
    have hb : 0 ≤ freqCost b := by linarith
    positivity
  have h : (2:ℝ)^j ≤ 16*freqCost b :=
    (show (2:ℝ)^j ≤ ((8*(b.natAbs+1):ℕ) : ℝ) by exact_mod_cast not_lt.mp hj).trans (dyLimit b)
  have hq : (2:ℝ)^(j+2) ≤ 64*freqCost b := by rw [pow_add]; linarith
  have he : ‖((2^(j+2):ℕ):ℂ)^s‖ = ((2:ℝ)^(j+2))^s.re := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    push_cast
    rfl
  rw [reducedTerm,norm_div,he,div_eq_mul_inv,←Real.rpow_neg (by positivity)]
  refine mul_le_mul ((reducedDy_bound _ _).trans (by linarith)) ?_
    (by positivity) (by linarith)
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) hm).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) hq m

private theorem dyPoly_diff (b : ℤ) : Differentiable ℂ (fun s => dyPoly s b) := by
  unfold dyPoly
  apply Differentiable.fun_sum
  intro j _
  have hn : ((2^(j+2):ℕ):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero (j+2) (by decide : (2:ℕ) ≠ 0)
  unfold reducedTerm
  have h : Differentiable ℂ (fun s : ℂ => ((2^(j+2):ℕ):ℂ)^s) := by
    simp only [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  exact (differentiable_const (reducedDy j b)).div h
    (fun s => Complex.cpow_ne_zero_iff.mpr (.inl hn))

private theorem dyPoly_tame : Tame freqCost dyPoly := by
  intro z
  obtain ⟨m,hm⟩ := exists_nat_gt (‖z‖+1)
  refine ⟨0,1,16*288*64^m,m+2,dyPoly,by norm_num,by positivity,
    Eventually.of_forall (by simp),fun _ => measurable_of_countable _,
    fun b => (dyPoly_diff b).differentiableOn,?_⟩
  intro s hs b
  have hs' : -s.re ≤ (m:ℝ) := (neg_le_abs _).trans ((Complex.abs_re_le_norm s).trans
    ((norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hs)).trans hm.le))
  have hb : 0 ≤ freqCost b := le_trans zero_le_one (freqCost_one _)
  unfold dyPoly
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j _ => reducedTerm_bound s b j m hs')).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (dyLimit b) (by positivity :
    0 ≤ 288*freqCost b * (64*freqCost b)^m)).trans (le_of_eq (by ring))

private noncomputable def dyCont (s : ℂ) (b : ℤ) : ℂ :=
  (1-dyWeight s)⁻¹ * dyPoly s b

private theorem dyCont_tame : Tame freqCost dyCont := by
  have h : Meromorphic (fun s => (1-dyWeight s)⁻¹) := by
    intro s
    exact (analyticAt_const.sub (dyWeight_diff.analyticAt s)).meromorphicAt.inv
  exact Tame.mul freqCost_one (tame_scalar freqCost h) dyPoly_tame

private theorem dyCont_eq {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    dyCont s b = ∑' j, dyTerm s b j := by
  rw [dyCont,dyPoly_eq hs,inv_mul_cancel_left₀ (dyWeight_ne hs)]


private theorem rho_sq_dilate (q n : ℕ) [hq₀ : NeZero q] [NeZero n] (b : ℤ) :
    rho (q^2*n) ((q:ℤ)^2*b) = (q:ℂ) * rho n b := by
  revert hq₀
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq₀
    by_cases hq : q = 1
    · subst q
      rw [rho_congr (show (1:ℕ)^2*n=n by ring)]
      simp
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq
    obtain ⟨u,rfl⟩ := hd
    have hu : u ≠ 0 := by
      intro h
      exact NeZero.ne (p*u) (by simp [h])
    letI : NeZero u := ⟨hu⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hlt : u < p*u := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hu)
    rw [rho_congr (show (p*u)^2*n=p*(p*(u^2*n)) by ring),
      show ((↑(p*u):ℤ)^2*b) = (p:ℤ)^2*((u:ℤ)^2*b) by push_cast; ring,
      rho_square_mul _ _ hp,ih u hlt,Nat.cast_mul,mul_assoc]

private theorem rho_zero_sqfree (n : ℕ) [NeZero n] (hn : Squarefree n) :
    rho n 0 = 1 := by
  have he (x : ZMod n) : x^2 = 0 ↔ x = 0 := by
    refine ⟨fun hx => ?_,by intro h; simp [h]⟩
    have hd : n ∣ x.val^2 := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_pow,ZMod.natCast_zmod_val,hx])
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ((hn.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd)
    rwa [ZMod.natCast_zmod_val] at h
  rw [rho_sum]
  simp [he]

private abbrev SqFreeOdd := {n : PosOdd // Squarefree n.val}

private def sqOddMap (p : PosOdd × SqFreeOdd) : PosOdd :=
  ⟨p.1.val ^ 2 * p.2.val.val,p.1.property.pow.mul p.2.val.property⟩

private theorem sqOdd_rho (q : PosOdd) (n : SqFreeOdd) :
    letI : NeZero q.val := ⟨q.2.pos.ne'⟩
    letI : NeZero n.val.val := ⟨n.val.2.pos.ne'⟩
    rho (q.val ^ 2 * n.val.val) 0 = (q.val : ℂ) := by
  letI : NeZero q.val := ⟨q.2.pos.ne'⟩
  letI : NeZero n.val.val := ⟨n.val.2.pos.ne'⟩
  simpa [rho_zero_sqfree _ n.2] using rho_sq_dilate q.val n.val.val 0

private theorem sqOddMap_bijective : Function.Bijective sqOddMap := by
  constructor
  · rintro ⟨q,n⟩ ⟨r,m⟩ he
    have h : q.val^2 * n.val.val = r.val^2 * m.val.val :=
      congrArg (fun a : PosOdd => a.val) he
    letI : NeZero q.val := ⟨q.2.pos.ne'⟩
    letI : NeZero n.val.val := ⟨n.val.2.pos.ne'⟩
    letI : NeZero r.val := ⟨r.2.pos.ne'⟩
    letI : NeZero m.val.val := ⟨m.val.2.pos.ne'⟩
    have hh := rho_congr h 0
    rw [sqOdd_rho,sqOdd_rho] at hh
    have hq : q = r := Subtype.ext (by exact_mod_cast hh)
    subst r
    have hnm : n = m := Subtype.ext (Subtype.ext
      (Nat.eq_of_mul_eq_mul_left (pow_pos q.2.pos _) h))
    subst m
    rfl
  · intro n
    obtain ⟨a,b,he,ha⟩ := Nat.sq_mul_squarefree n.val
    have h : Odd (b^2*a) := he.symm ▸ n.2
    rw [pow_two,Nat.odd_mul,Nat.odd_mul] at h
    exact ⟨(⟨b,h.1.1⟩,⟨⟨a,h.2⟩,ha⟩),Subtype.ext he⟩

private theorem sqOdd_cpow (q : PosOdd) (n : SqFreeOdd) (s : ℂ) :
    ((sqOddMap (q,n)).val : ℂ)^s =
      (q.val : ℂ)^((2:ℂ)*s) * (n.val.val : ℂ)^s := by
  have he := Complex.natCast_cpow_natCast_mul q.val 2 s
  norm_num at he
  change ((q.val^2*n.val.val : ℕ) : ℂ)^s = _
  rw [he,Nat.cast_mul,Nat.cast_pow,←Complex.ofReal_natCast q.val,
    ←Complex.ofReal_pow,←Complex.ofReal_natCast n.val.val]
  exact Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity) _

private theorem oddR_summable {s : ℂ} (hs : 2 < s.re) (b : ℤ) : Summable (oddR s b) := by
  have h := Real.summable_nat_rpow.mpr (show 1 - s.re < -1 by linarith)
  refine Summable.of_norm_bounded (h.subtype Odd) ?_
  intro n
  letI : NeZero n.val := ⟨n.2.pos.ne'⟩
  have hp : 0 < (n.val : ℝ) := by exact_mod_cast n.2.pos
  change ‖rho n.val b / (n.val : ℂ)^s‖ ≤ (n.val : ℝ)^(1-s.re)
  rw [norm_div,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Real.rpow_sub hp,Real.rpow_one]
  exact div_le_div_of_nonneg_right (rho_norm _ _) (by positivity)

private theorem zetaOdd_sqfree {s : ℂ} (hs : 2 < s.re) :
    zetaOdd s = zetaOdd (2*s) * ∑' n : SqFreeOdd, (n.val.val : ℂ)^(-s) := by
  have h₂ : 1 < (2*s).re := by simp; linarith
  let e := Equiv.ofBijective _ sqOddMap_bijective
  let f (n : PosOdd) := (n.val : ℂ)^(-s)
  have h : Summable f := by
    refine summable_norm_iff.mp (((Real.summable_nat_rpow.mpr
      (show -s.re < -1 by linarith)).subtype Odd).congr ?_)
    intro n
    change (n.val : ℝ)^(-s.re) = ‖(n.val : ℂ)^(-s)‖
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast n.2.pos),Complex.neg_re]
  have he : Summable (fun p => f (e p)) := e.summable_iff.mpr h
  rw [zetaOdd_tsum (by linarith : 1 < s.re),zetaOdd_tsum h₂]
  change (∑' n : PosOdd, f n) = _
  rw [←e.tsum_eq f,he.tsum_prod]
  simp only [f,e,Equiv.ofBijective_apply,sqOdd_cpow,mul_neg,tsum_mul_left,tsum_mul_right]

private noncomputable def zeroOdd (s : ℂ) : ℂ :=
  zetaOdd (2*s-1) * (zetaOdd s / zetaOdd (2*s))

private theorem zeroOdd_meromorphic : Meromorphic zeroOdd := by
  intro s
  exact ((zetaOdd_meromorphic (2*s-1)).comp_analyticAt (g:=fun w => 2*w-1) (by fun_prop)).mul
    ((zetaOdd_meromorphic s).div
      ((zetaOdd_meromorphic (2*s)).comp_analyticAt (g:=fun w => 2*w) (by fun_prop)))

private theorem sqOdd_term (s : ℂ) (q : PosOdd) (n : SqFreeOdd) :
    oddR s 0 (sqOddMap (q,n)) = (q.val:ℂ)^(-(2*s-1)) * (n.val.val : ℂ)^(-s) := by
  have h : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.2.pos.ne'
  letI : NeZero q.val := ⟨q.2.pos.ne'⟩
  letI : NeZero n.val.val := ⟨n.val.2.pos.ne'⟩
  unfold oddR
  rw [sqOdd_cpow,show -(2*s-1) = 1-2*s by ring,Complex.cpow_sub _ _ h,Complex.cpow_one,
    Complex.cpow_neg]
  change rho (q.val^2*n.val.val) 0 / _ = _
  rw [sqOdd_rho]
  ring

private theorem zeroOdd_eq {s : ℂ} (hs : 2 < s.re) :
    zeroOdd s = ∑' n : PosOdd, oddR s 0 n := by
  have h₂ : 1 < (2*s).re := by simp; linarith
  have h₃ : 1 < (2*s-1).re := by simp; linarith
  let e := Equiv.ofBijective _ sqOddMap_bijective
  have he : Summable (fun p => oddR s 0 (e p)) :=
    e.summable_iff.mpr (oddR_summable hs 0)
  rw [zeroOdd,zetaOdd_sqfree hs,mul_div_cancel_left₀ _ (zetaOdd_ne h₂),
    zetaOdd_tsum h₃,←e.tsum_eq (oddR s 0),he.tsum_prod]
  simp only [e,Equiv.ofBijective_apply,sqOdd_term,tsum_mul_left,tsum_mul_right]


/- Write the gcd as q²a with a squarefree. The chosen q is unique because
the number of roots of zero modulo the gcd is exactly q. -/
private def goodOdd (b : ℤ) (n : PosOdd) : Prop :=
  Squarefree (n.val.gcd b.natAbs)

private def divOdds (b : ℤ) : Finset ℕ :=
  (Finset.range (b.natAbs + 1)).filter (fun q => Odd q ∧ (q:ℤ)^2 ∣ b)

private abbrev sqDiv (b : ℤ) := {q : ℕ // q ∈ divOdds b}

private theorem sqDiv_props {b : ℤ} (q : sqDiv b) :
    Odd q.val ∧ (q.val:ℤ)^2 ∣ b := (Finset.mem_filter.mp q.2).2

private def sqQuot (b : ℤ) (q : ℕ) : ℤ := b / (q:ℤ)^2

private theorem sqDiv_mul {b : ℤ} (q : sqDiv b) :
    (q.val:ℤ)^2 * sqQuot b q.val = b :=
  Int.mul_ediv_cancel' (sqDiv_props q).2

private theorem sqDiv_abs {b : ℤ} (q : sqDiv b) :
    q.val^2 * (sqQuot b q.val).natAbs = b.natAbs := by
  simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs (sqDiv_mul q)

private abbrev sqFib (b : ℤ) :=
  Σ q : sqDiv b, {n : PosOdd // goodOdd (sqQuot b q.val) n}

private def squareExtract (b : ℤ) (p : sqFib b) : PosOdd :=
  ⟨p.1.val^2 * p.2.val.val,(sqDiv_props p.1).1.pow.mul p.2.val.2⟩

private theorem squareExtract_gcd {b : ℤ} (p : sqFib b) :
    (squareExtract b p).val.gcd b.natAbs =
      p.1.val^2 * (p.2.val.val.gcd (sqQuot b p.1.val).natAbs) := by
  rw [←Nat.gcd_mul_left,sqDiv_abs]
  rfl

private theorem squareExtract_bijective {b : ℤ} (hb : b ≠ 0) :
    Function.Bijective (squareExtract b) := by
  have hk (p : sqFib b) : let g := (squareExtract b p).val.gcd b.natAbs
                          ∀ [hg : NeZero g], rho g 0 = (p.1.val : ℂ) := by
    intro g hg
    let a := p.2.val.val.gcd (sqQuot b p.1.val).natAbs
    have ha : Squarefree a := p.2.property
    haveI : NeZero a := ⟨(Nat.gcd_pos_of_pos_left _ p.2.val.2.pos).ne'⟩
    haveI : NeZero p.1.val := ⟨(sqDiv_props _).1.pos.ne'⟩
    rw [rho_congr (show g = p.1.val^2*a from squareExtract_gcd p)]
    simpa [rho_zero_sqfree a ha] using rho_sq_dilate p.1.val a 0
  constructor
  · rintro ⟨p,m⟩ ⟨q,n⟩ h
    letI hi (x : PosOdd) : NeZero (x.val.gcd b.natAbs) :=
      ⟨(Nat.gcd_pos_of_pos_left _ x.2.pos).ne'⟩
    have hp := hk ⟨p,m⟩ (hg:=hi _)
    have hq := hk ⟨q,n⟩ (hg:=hi _)
    have he := congrArg (fun x : PosOdd => x.val.gcd b.natAbs) h
    have ht : (p.val:ℂ) = q.val := hp.symm.trans ((rho_congr he 0).trans hq)
    have hq' : p = q := Subtype.ext (by exact_mod_cast ht)
    subst q
    have hm : m = n := Subtype.ext (Subtype.ext
      (Nat.eq_of_mul_eq_mul_left (pow_pos (sqDiv_props p).1.pos 2)
        (congrArg (fun x : PosOdd => x.val) h)))
    subst n
    rfl
  · intro n
    obtain ⟨a,d,he,ha⟩ := Nat.sq_mul_squarefree (n.val.gcd b.natAbs)
    have hd : d^2 ∣ n.val := dvd_trans (show d^2 ∣ n.val.gcd b.natAbs from ⟨a,he.symm⟩) (Nat.gcd_dvd_left _ _)
    have hd' : d^2 ∣ b.natAbs := dvd_trans (show d^2 ∣ n.val.gcd b.natAbs from ⟨a,he.symm⟩) (Nat.gcd_dvd_right _ _)
    have ho := n.2.of_dvd_nat ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hd)
    have hdℤ : (d:ℤ)^2 ∣ b := by
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
      exact hd'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
      ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hd')
    let q : sqDiv b := ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho,hdℤ⟩⟩
    obtain ⟨m,hm⟩ := hd
    have hgood : goodOdd (sqQuot b d) ⟨m,n.2.of_dvd_nat ⟨d^2,by rw [hm,mul_comm]⟩⟩ := by
      have h : d^2*(sqQuot b d).natAbs = b.natAbs := sqDiv_abs q
      rw [hm,←h,Nat.gcd_mul_left] at he
      change Squarefree (m.gcd (sqQuot b d).natAbs)
      rw [←Nat.eq_of_mul_eq_mul_left (pow_pos ho.pos 2) he]
      exact ha
    refine ⟨⟨q,⟨_,hgood⟩⟩,Subtype.ext hm.symm⟩

private noncomputable def goodSeries (s : ℂ) (b : ℤ) : ℂ :=
  ∑' n : {n : PosOdd // goodOdd b n}, oddR s b n.val

private theorem squareExtract_term (s : ℂ) (b : ℤ) (q : sqDiv b)
    (n : {n : PosOdd // goodOdd (sqQuot b q.val) n}) :
    oddR s b (squareExtract b ⟨q,n⟩) =
      (q.val:ℂ)^(1-2*s) * oddR s (sqQuot b q.val) n.val := by
  letI : NeZero q.val := ⟨(sqDiv_props q).1.pos.ne'⟩
  letI : NeZero n.val.val := ⟨n.val.2.pos.ne'⟩
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast (sqDiv_props q).1.pos.ne'
  have h₁ := rho_sq_dilate q.val n.val.val (sqQuot b q.val)
  rw [sqDiv_mul] at h₁
  have h₂ : ((q.val^2*n.val.val : ℕ) : ℂ)^s =
      (q.val : ℂ)^((2:ℂ)*s) * (n.val.val : ℂ)^s := by
    have he := Complex.natCast_cpow_natCast_mul q.val 2 s
    norm_num at he
    rw [he,Nat.cast_mul,Nat.cast_pow,←Complex.ofReal_natCast q.val,
      ←Complex.ofReal_pow,←Complex.ofReal_natCast n.val.val]
    exact Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity) _
  change rho (q.val^2*n.val.val) b / ((q.val^2*n.val.val:ℕ):ℂ)^s = _
  rw [h₁,h₂,Complex.cpow_sub _ _ hq,Complex.cpow_one]
  unfold oddR
  ring

private theorem oddR_eq_sum_goodSeries {s : ℂ} (hs : 2 < s.re) (b : ℤ) (hb : b ≠ 0) :
    (∑' n, oddR s b n) =
      ∑ q ∈ divOdds b, (q:ℂ)^(1-2*s) * goodSeries s (sqQuot b q) := by
  classical
  letI : Fintype (sqDiv b) := Fintype.ofFinset (divOdds b) (fun _ => Iff.rfl)
  let e := Equiv.ofBijective _ (squareExtract_bijective hb)
  have he : Summable (fun p => oddR s b (e p)) :=
    e.summable_iff.mpr (oddR_summable hs b)
  rw [←e.tsum_eq (oddR s b),he.tsum_sigma,tsum_fintype,
    Finset.sum_subtype (F:=inferInstanceAs (Fintype (sqDiv b))) (p:=fun q => q ∈ divOdds b) (divOdds b) (by simp)]
  simp only [e,Equiv.ofBijective_apply,squareExtract_term,tsum_mul_left,goodSeries]

private noncomputable def sqCombo (F : ℂ → ℤ → ℂ) (s : ℂ) (b : ℤ) :=
  ∑ q ∈ divOdds b, (q:ℂ)^(1-2*s) * F s (sqQuot b q)

private theorem sqCombo_tame {F : ℂ → ℤ → ℂ} (hF : Tame freqCost F) :
    Tame freqCost (sqCombo F) := by
  intro z
  obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hF z
  obtain ⟨M,hM⟩ := exists_nat_gt (1+2*(‖z‖+r))
  refine ⟨m,r,2*C,1+M+N,sqCombo H,hr,by positivity,?_,fun _ => measurable_of_countable _,?_,?_⟩
  · filter_upwards [he] with w hw b
    unfold sqCombo
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hw]
    ring
  · intro b
    unfold sqCombo
    apply DifferentiableOn.fun_sum
    intro q hq
    have hp : (q:ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos.ne'
    apply DifferentiableOn.mul _ (hd _)
    simp only [Complex.cpow_def_of_ne_zero hp]
    fun_prop
  · intro w hw b
    have h₁ := freqCost_one b
    have hp : 0 ≤ freqCost b := by linarith
    have h₂ : (1-2*w).re ≤ (M:ℝ) := by
      have h₃ := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hw)
      simp
      linarith [Complex.abs_re_le_norm w,neg_le_abs w.re]
    have hc : ((divOdds b).card:ℝ) ≤ 2*freqCost b := by
      have h : (divOdds b).card ≤ b.natAbs+1 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      refine (Nat.cast_le.mpr h).trans ?_
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs]
      linarith [show |(b:ℝ)| ≤ freqCost b from le_max_right _ _]
    have hterm (q : ℕ) (hq : q ∈ divOdds b) :
        ‖(q:ℂ)^(1-2*w) * H w (sqQuot b q)‖ ≤ freqCost b^M * (C*freqCost b^N) := by
      have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
      have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
      have hq₂ : (q:ℝ) ≤ freqCost b := by
        have h : q ≤ b.natAbs := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        refine (Nat.cast_le.mpr h).trans ?_
        rw [Nat.cast_natAbs,Int.cast_abs]
        exact le_max_right _ _
      have hq₃ : freqCost (sqQuot b q) ≤ freqCost b := by
        have h : ((sqQuot b q).natAbs:ℝ) ≤ (b.natAbs:ℝ) :=
          Nat.cast_le.mpr (Int.natAbs_ediv_le_natAbs b _)
        simp only [Nat.cast_natAbs,Int.cast_abs] at h
        exact max_le_max le_rfl h
      rw [norm_mul,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hq₀]
      refine mul_le_mul ?_ ((hb w hw _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (freqCost_one _)) hq₃ N) hC)) (norm_nonneg _) (by positivity)
      refine (Real.rpow_le_rpow_of_exponent_le hq₁ h₂).trans ?_
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hq₀.le hq₂ M
    unfold sqCombo
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ freqCost b^M * (C*freqCost b^N))).trans (le_of_eq (by ring))

/- The squarefree restriction leads to an ordinary Dirichlet convolution.
At a prime dividing b, a root at exponent at least two would force p² ∣ b. -/
private noncomputable def oddJac (b : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Odd n then (jacobiSym b n : ℂ) else 0, by simp⟩

private noncomputable def oddSf : ArithmeticFunction ℂ :=
  ⟨fun n => if Odd n ∧ Squarefree n then 1 else 0, by simp⟩

private theorem oddJac_apply (b : ℤ) (n : ℕ) :
    oddJac b n = if Odd n then (jacobiSym b n : ℂ) else 0 := rfl

private theorem oddSf_apply (n : ℕ) :
    oddSf n = if Odd n ∧ Squarefree n then 1 else 0 := rfl

private theorem oddJac_mult (b : ℤ) : (oddJac b).IsMultiplicative := by
  refine ⟨by simp [oddJac_apply],?_⟩
  intro m n h
  simp only [oddJac_apply,Nat.odd_mul]
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · letI : NeZero m := ⟨hm.pos.ne'⟩
      letI : NeZero n := ⟨hn.pos.ne'⟩
      simp [hm,hn,jacobiSym.mul_right]
    · simp [hn]
  · simp [hm]

private theorem oddSf_mult : oddSf.IsMultiplicative := by
  refine ⟨by simp [oddSf_apply],?_⟩
  intro m n h
  simp only [oddSf_apply,Nat.odd_mul,Nat.squarefree_mul h]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> by_cases hs : Squarefree m <;> simp [hm,hn,hs]

private theorem oddJac_norm (b : ℤ) (n : ℕ) : ‖oddJac b n‖ ≤ 1 := by
  rcases jacobiSym.trichotomy b n with h | h | h <;>
    simp only [oddJac_apply,h] <;> split <;> simp

private theorem oddJac_mod (b : ℤ) (n : ℕ) : oddJac b (n % (4*b.natAbs)) = oddJac b n := by
  have h : Odd (n % (4*b.natAbs)) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)]
  simp only [oddJac_apply,h]
  split
  · rename_i hn
    rw [←jacobiSym.mod_right b hn]
  · rfl

private theorem oddConv_pow (b : ℤ) (p r : ℕ) (hp : p.Prime) (ho : Odd p) :
    (oddSf * oddJac b) (p^(r+1)) =
      (jacobiSym b p : ℂ)^(r+1) + (jacobiSym b p : ℂ)^r := by
  have hs : Squarefree p := (Nat.prime_iff.mp hp).squarefree
  have ht (i : ℕ) (hi : i ∈ Finset.range (r+1+1)) :
      oddSf (p^i) * oddJac b (p^(r+1) / p^i) =
      (if i = 0 then (jacobiSym b p : ℂ)^(r+1) else 0) +
      (if i = 1 then (jacobiSym b p : ℂ)^r else 0) := by
    by_cases h : i = 0
    · subst i
      simp [oddSf_apply,oddJac_apply,ho.pow,jacobiSym.pow_right]
    simp only [oddSf_apply,Nat.squarefree_pow_iff hp.ne_one h]
    by_cases h' : i = 1
    · subst i
      have he : p^(r+1) / p = p^r := by
        rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
      simp [ho,hs,he,oddJac_apply,ho.pow,jacobiSym.pow_right]
    · simp [h,h']
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun i j => oddSf i * oddJac b j),Nat.sum_divisors_prime_pow hp,Finset.sum_congr rfl ht,
    Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Finset.mem_range]

private theorem rho_bad_pow (b : ℤ) (p n : ℕ) [NeZero n] (hp : p.Prime)
    (hb : (p:ℤ) ∣ b) (hn : p^2 ∣ n) (hg : Squarefree (n.gcd b.natAbs)) :
    rho n b = 0 := by
  rw [rho_sum]
  apply Finset.sum_eq_zero
  intro x _
  apply if_neg
  intro he
  have h : (n:ℤ) ∣ (x.val:ℤ)^2 - b := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
      ZMod.natCast_zmod_val,he,sub_self]
  have h₂ : (p:ℤ)^2 ∣ (x.val:ℤ)^2 - b := dvd_trans (by exact_mod_cast hn) h
  have h₁ : (p:ℤ) ∣ (x.val:ℤ)^2 :=
    (dvd_sub_left hb).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h₂)
  have hx : p ∣ x.val := hp.dvd_of_dvd_pow (show p ∣ x.val^2 by exact_mod_cast h₁)
  have hb' : (p:ℤ)^2 ∣ b := (dvd_sub_right
    (pow_dvd_pow_of_dvd (by exact_mod_cast hx : (p:ℤ) ∣ x.val) 2)).mp h₂
  have hd : p^2 ∣ n.gcd b.natAbs := Nat.dvd_gcd hn (by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast] at hb'
    exact hb')
  exact hp.ne_one (Nat.isUnit_iff.mp (hg p (by rwa [←pow_two])))

private noncomputable def restrR (b : ℤ) (n : ℕ) : ℂ :=
  if h : Odd n then
    letI : NeZero n := ⟨h.pos.ne'⟩
    if Squarefree (n.gcd b.natAbs) then rho n b else 0
  else 0

private theorem restrR_odd (b : ℤ) {n : ℕ} [NeZero n] (ho : Odd n) :
    restrR b n = if Squarefree (n.gcd b.natAbs) then rho n b else 0 := by
  simp [restrR,ho]

private theorem restrR_one (b : ℤ) : restrR b 1 = 1 := by
  rw [restrR_odd _ odd_one,rho_sum]
  have h (x : ZMod 1) : x^2 = (b : ZMod 1) := Subsingleton.elim _ _
  simp [h,ZMod.card]

private theorem restrR_mul (b : ℤ) {m n : ℕ} (hc : m.Coprime n) :
    restrR b (m*n) = restrR b m * restrR b n := by
  by_cases h : Odd m ∧ Odd n
  · letI : NeZero m := ⟨h.1.pos.ne'⟩
    letI : NeZero n := ⟨h.2.pos.ne'⟩
    have ht : (m.gcd b.natAbs).Coprime (n.gcd b.natAbs) :=
      (hc.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)
    rw [restrR_odd _ (h.1.mul h.2),restrR_odd _ h.1,restrR_odd _ h.2,
      Nat.gcd_comm (m*n),hc.gcd_mul,Nat.gcd_comm b.natAbs m,Nat.gcd_comm b.natAbs n,
      rho_mul hc]
    by_cases hm : Squarefree (m.gcd b.natAbs) <;> simp [Nat.squarefree_mul ht,hm]
  · by_cases hm : Odd m
    · have hn : ¬Odd n := fun hn => h ⟨hm,hn⟩
      simp [restrR,Nat.odd_mul,hn]
    · simp [restrR,Nat.odd_mul,hm]

private theorem restrR_pow (b : ℤ) (p r : ℕ) (hp : p.Prime) (ho : Odd p) :
    restrR b (p^(r+1)) = (oddSf * oddJac b) (p^(r+1)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp₂ : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) ho
  rw [restrR_odd _ ho.pow,oddConv_pow b p r hp ho,←jacobiSym.legendreSym.to_jacobiSym]
  by_cases hb : (p:ℤ) ∣ b
  · have hl : legendreSym p b = 0 := (legendreSym.eq_zero_iff _ _).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb)
    rw [hl,Int.cast_zero]
    cases r with
    | zero =>
      have hs : Squarefree p := (Nat.prime_iff.mp hp).squarefree
      have hd : p ∣ b.natAbs := by
        rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hb
        exact hb
      have h := squareRootCount_prime_complex p hp₂ b
      have hj : rho (p^(0+1)) b = rho p b := rho_congr (pow_one p) _
      rw [hj]
      change (if Squarefree ((p^1).gcd b.natAbs) then (squareRootCount p (b : ZMod p):ℂ) else 0) = _
      rw [h,hl]
      simp [Nat.gcd_eq_left hd,hs]
    | succ r =>
      split
      · rename_i hg
        rw [rho_bad_pow b p _ hp hb (pow_dvd_pow p (by omega)) hg]
        simp
      · simp
  · have hc : p.Coprime b.natAbs := hp.coprime_iff_not_dvd.mpr (by
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hb
      exact hb)
    have hu : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    rw [(hc.pow_left (r+1)).gcd_eq_one,if_pos squarefree_one,rho,
      squareRootCount_prime_pow _ _ hp hp₂ _ hb,squareRootCount_prime_complex _ hp₂]
    rcases legendreSym.eq_one_or_neg_one p hu with h | h
    · simp [h]
    · rw [h,Int.cast_neg,Int.cast_one,pow_succ]
      ring

private theorem restrR_eq (b : ℤ) (n : ℕ) :
    restrR b n = (oddSf * oddJac b) n := by
  have hm := oddSf_mult.mul (oddJac_mult b)
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [restrR]
  | prime_pow p r hp =>
    cases r with
    | zero => rw [pow_zero,restrR_one,hm.1]
    | succ r =>
      by_cases ho : Odd p
      · exact restrR_pow b p r hp ho
      · have hn : ¬ Odd (p^(r+1)) := fun h => ho
          (h.of_dvd_nat (dvd_pow_self _ (by omega)))
        rw [ArithmeticFunction.mul_apply,Finset.sum_eq_zero]
        · simp [restrR,hn]
        intro x hx
        have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
        by_cases h : Odd x.1
        · have h₂ : ¬Odd x.2 := fun h₂ => hn (hx' ▸ h.mul h₂)
          simp [oddJac_apply,h₂]
        · simp [oddSf_apply,h]
  | coprime m n _ _ hc ih jh =>
    rw [restrR_mul _ hc,ih,jh,hm.map_mul_of_coprime hc]

private theorem oddSf_LSeries {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => oddSf n) s = zetaOdd s / zetaOdd (2*s) := by
  have h₂ : 1 < (2*s).re := by simp; linarith
  rw [zetaOdd_sqfree hs,mul_div_cancel_left₀ _ (zetaOdd_ne h₂)]
  let f (n : PosOdd) := (n.val : ℂ)^(-s)
  let g (n : ℕ) := LSeries.term (fun n => oddSf n) s n
  have h : (∑' n : PosOdd, g n.val) = LSeries (fun n => oddSf n) s := by
    refine Eq.trans (tsum_subtype {n : ℕ | Odd n} g) ?_
    apply tsum_congr
    intro n
    by_cases hn : Odd n
    · rw [Set.indicator_of_mem (show n ∈ {n : ℕ | Odd n} from hn)]
    · rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | Odd n} from hn)]
      simp [LSeries.term,oddSf_apply,hn]
  rw [←h]
  refine Eq.trans ?_ (tsum_subtype {n : PosOdd | Squarefree n.val} f).symm
  apply tsum_congr
  intro n
  by_cases hn : Squarefree n.val
  · rw [Set.indicator_of_mem (show n ∈ {n : PosOdd | Squarefree n.val} from hn)]
    simp [g,LSeries.term,oddSf_apply,n.2,n.2.pos.ne',hn,f,Complex.cpow_neg]
  · rw [Set.indicator_of_notMem (show n ∉ {n : PosOdd | Squarefree n.val} from hn)]
    simp [g,LSeries.term,oddSf_apply,hn]

private theorem goodSeries_LSeries (s : ℂ) (b : ℤ) :
    goodSeries s b = LSeries (restrR b) s := by
  let g (n : ℕ) := LSeries.term (restrR b) s n
  have h : (∑' n : PosOdd, g n.val) = LSeries (restrR b) s := by
    refine Eq.trans (tsum_subtype {n : ℕ | Odd n} g) ?_
    apply tsum_congr
    intro n
    by_cases hn : Odd n
    · rw [Set.indicator_of_mem (show n ∈ {n : ℕ | Odd n} from hn)]
    · rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | Odd n} from hn)]
      simp [LSeries.term,restrR,hn]
  rw [←h]
  refine Eq.trans (tsum_subtype {n : PosOdd | goodOdd b n} (oddR s b)) ?_
  apply tsum_congr
  intro n
  letI : NeZero n.val := ⟨n.2.pos.ne'⟩
  by_cases hn : goodOdd b n
  · rw [Set.indicator_of_mem (show n ∈ {n : PosOdd | goodOdd b n} from hn)]
    unfold goodOdd at hn
    simp [oddR,g,LSeries.term,restrR_odd b n.2,n.2.pos.ne',hn]
  · rw [Set.indicator_of_notMem (show n ∉ {n : PosOdd | goodOdd b n} from hn)]
    unfold goodOdd at hn
    simp [g,LSeries.term,restrR_odd b n.2,hn]

private theorem goodSeries_factor {s : ℂ} (hs : 2 < s.re) (b : ℤ) :
    goodSeries s b = (zetaOdd s / zetaOdd (2*s)) * LSeries (fun n => oddJac b n) s := by
  have h₁ : LSeriesSummable (fun n => oddSf n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (by
      intro n _
      rw [oddSf_apply]
      split <;> simp) (by linarith)
  have h₂ : LSeriesSummable (fun n => oddJac b n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => oddJac_norm b n) (by linarith)
  rw [goodSeries_LSeries,←oddSf_LSeries hs,←LSeries_convolution' h₁ h₂]
  apply LSeries_congr
  intro n _
  rw [restrR_eq,ArithmeticFunction.mul_apply,LSeries.convolution_def]

/- The sum over a whole period vanishes for centered coefficients. The same
bound therefore works for every prefix, independently of its length. -/
private noncomputable def perSum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, f k

private theorem perSum_range {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (n : ℕ) :
    perSum f n = ∑ k ∈ Finset.range n, f ((1 : ZMod N) + k) := by
  induction n with
  | zero => simp [perSum]
  | succ n ih =>
    unfold perSum at *
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_range_succ,ih,Nat.cast_add,Nat.cast_one,
      add_comm (n:ZMod N)]

private theorem perSum_reduce {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∑ j, f j = 0)
    (n : ℕ) : perSum f n = perSum f (n % N) := by
  have step (a : ℕ) : perSum f (a+N) = perSum f a := by
    rw [perSum_range,perSum_range,Finset.sum_range_add,add_eq_left]
    rw [←Fin.sum_univ_eq_sum_range (fun k => f (1+((a+k:ℕ) : ZMod N)))]
    let e := (ZMod.finEquiv N).toEquiv.trans (Equiv.addLeft (1+(a:ZMod N)))
    refine Eq.trans (Fintype.sum_equiv e _ f ?_) hf
    intro i
    change f (1+((a+i.val:ℕ) : ZMod N)) = f ((1+(a:ZMod N))+ZMod.finEquiv N i)
    rw [finEquiv_eq_natCast,Nat.cast_add,add_assoc]
  have many (r k : ℕ) : perSum f (r + N*k) = perSum f r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←add_assoc,step,ih]
  exact (congrArg (perSum f) (Nat.mod_add_div n N).symm).trans (many _ _)

private theorem perSum_bound {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∑ j, f j = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ j, ‖f j‖ ≤ A) (n : ℕ) : ‖perSum f n‖ ≤ N * A := by
  rw [perSum_reduce hf,perSum_range]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hb _)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n (NeZero.pos N)).le) ha

private noncomputable def perStep {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (t : ℝ) : ℂ :=
  perSum f ⌊t⌋₊

private theorem perStep_zero {N : ℕ} [NeZero N] (f : ZMod N → ℂ) {t : ℝ} (ht : t < 1) :
    perStep f t = 0 := by
  simp [perStep,Nat.floor_eq_zero.mpr ht,perSum]

private theorem perMellin_diff {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    {C : ℝ} (hc : ∀ n, ‖perSum f n‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (perStep f)) (-s) := by
  have hm : Measurable (perStep f) :=
    (measurable_of_countable (perSum f)).comp measurable_id.nat_floor
  have hi : LocallyIntegrableOn (perStep f) (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hm.aestronglyMeasurable C
      (Eventually.of_forall fun _ => hc _)
  apply mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-s).re-1) hi _ _ _ (by linarith)
  · refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun x => ?_)
    simpa [perStep] using hc ⌊x⌋₊
  · simpa using hs
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    simp [perStep_zero f (show x < 1 from hx)]

private theorem perMellin_eq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (s : ℂ) :
    mellin (perStep f) (-s) =
      ∫ t : ℝ in Ioi 1, perSum f ⌊t⌋₊ * (t:ℂ)^(-(s+1)) := by
  rw [mellin,setIntegral_congr_set (Ioi_ae_eq_Ici (a:=(1:ℝ)))]
  let g (t : ℝ) := perSum f ⌊t⌋₊ * (t:ℂ)^(-(s+1))
  have he : (fun t : ℝ => (t:ℂ)^(-s-1) • perStep f t) = (Ici 1).indicator g := by
    funext t
    by_cases ht : t ∈ Ici (1:ℝ)
    · rw [Set.indicator_of_mem ht,smul_eq_mul,mul_comm,show -s-1 = -(s+1) by ring]
      rfl
    · rw [Set.indicator_of_notMem ht,perStep_zero _ (lt_of_not_ge ht),smul_zero]
  rw [he,setIntegral_indicator measurableSet_Ici,inter_eq_self_of_subset_right
    (show Ici (1:ℝ) ⊆ Ioi 0 from fun t h => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (show 1 ≤ t from h))]


private theorem perL_eq {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∑ j, f j = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ j, ‖f j‖ ≤ A) {s : ℂ} (hs : 0 < s.re) :
    ZMod.LFunction f s = s * mellin (perStep f) (-s) := by
  have hc := perSum_bound hf ha hb
  let U := {w : ℂ | 0 < w.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h₁ : AnalyticOnNhd ℂ (ZMod.LFunction f) U :=
    (show Differentiable ℂ (ZMod.LFunction f) from
      fun w => ZMod.differentiableAt_LFunction f w (.inr hf)).differentiableOn.analyticOnNhd hu
  have h₂ : AnalyticOnNhd ℂ (fun w => w * mellin (perStep f) (-w)) U := by
    apply DifferentiableOn.analyticOnNhd _ hu
    intro w hw
    exact (differentiableAt_id.mul
      ((perMellin_diff f hc (s:=w) hw).comp w differentiableAt_id.neg)).differentiableWithinAt
  have h₃ : ∀ᶠ w in 𝓝 (2:ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ U from by change 0 < (2:ℂ).re; norm_num) _ hs
  filter_upwards [h₃] with w hw
  rw [ZMod.LFunction_eq_LSeries f hw,perMellin_eq,
    LSeries_eq_mul_integral _ (le_refl (0:ℝ)) (zero_lt_one.trans hw)
      (LSeriesSummable_of_bounded_of_one_lt_re (fun _ _ => hb _) hw)]
  · rfl
  · refine Asymptotics.IsBigO.of_bound ((N:ℝ)*A) (Eventually.of_forall fun n => ?_)
    simpa [perSum] using hc n

private theorem perL_bound {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∑ j, f j = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ j, ‖f j‖ ≤ A) {s : ℂ} (hs : 0 < s.re) :
    ‖ZMod.LFunction f s‖ ≤ ‖s‖ * ((N:ℝ)*A*(1/s.re)) := by
  rw [perL_eq hf ha hb hs,perMellin_eq,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hlt : -(s.re+1) < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul ((N:ℝ)*A)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht',neg_re,add_re,one_re]
    exact mul_le_mul_of_nonneg_right (perSum_bound hf ha hb _) (by positivity)
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt hlt zero_lt_one,Real.one_rpow,
      show -(s.re+1)+1 = -s.re by ring,neg_div_neg_eq]

/- Split off the mean and use the regularized zeta function of modulus one
for the constant term. This defines perReg also at the pole. -/
private noncomputable def perMean {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℂ :=
  (∑ j, f j) / (N : ℂ)

private noncomputable def perCentered {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  f j - perMean f

private theorem perCentered_sum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ j, perCentered f j = 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show (∑ j, perCentered f j) = ∑ j, (f j - perMean f) from rfl,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,perMean,mul_div_cancel₀ _ hn,sub_self]

private theorem perMean_norm {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖perMean f‖ ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [perMean,norm_div,Complex.norm_natCast,div_le_iff₀ hn,one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  simp [ZMod.card]

private noncomputable def perReg {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (s : ℂ) : ℂ :=
  (s-1)*ZMod.LFunction (perCentered f) s + perMean f * DirichletCharacter.LFunctionTrivChar₁ 1 s

private theorem perReg_diff {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    Differentiable ℂ (perReg f) := by
  have h : Differentiable ℂ (ZMod.LFunction (perCentered f)) :=
    fun s => ZMod.differentiableAt_LFunction _ s (.inr (perCentered_sum f))
  exact ((differentiable_id.sub_const _).mul h).add
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).const_mul _)

private theorem perReg_right {N : ℕ} [NeZero N] (f : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    perReg f s = (s-1)*ZMod.LFunction f s := by
  have h₁ := LSeriesSummable_of_bounded_of_one_lt_re
    (f:=fun n => f n) (m:=∑ x, ‖f x‖) (fun n _ =>
      Finset.single_le_sum (f:=fun x => ‖f x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) hs
  have h₂ := LSeriesSummable_of_bounded_of_one_lt_re
    (f:=fun _ => perMean f) (m:=‖perMean f‖) (fun _ _ => le_rfl) hs
  have hh : LSeries (fun _ : ℕ => perMean f) s =
      perMean f * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs,←LSeries_smul]
    apply LSeries_congr
    intro n _
    change perMean f = perMean f * (1 : DirichletCharacter ℂ 1) (n : ZMod 1)
    rw [Subsingleton.elim (n : ZMod 1) 1,map_one,mul_one]
  have hsub : ZMod.LFunction (perCentered f) s = ZMod.LFunction f s -
      perMean f * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s := by
    rw [ZMod.LFunction_eq_LSeries _ hs,ZMod.LFunction_eq_LSeries _ hs,←hh,←LSeries_sub h₁ h₂]
    rfl
  have hn : s ≠ 1 := by intro h; simp [h] at hs
  rw [perReg,hsub,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hn]
  ring

private theorem perReg_eq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) {s : ℂ} (hs : s ≠ 1) :
    perReg f s = (s-1)*ZMod.LFunction f s := by
  let U : Set ℂ := {1}ᶜ
  have hu : IsOpen U := isOpen_compl_singleton
  have hc : IsConnected U := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)) _
  have h₁ : AnalyticOnNhd ℂ (perReg f) U := (perReg_diff f).differentiableOn.analyticOnNhd hu
  have h₂ : AnalyticOnNhd ℂ (fun w => (w-1)*ZMod.LFunction f w) U := by
    apply DifferentiableOn.analyticOnNhd _ hu
    intro w hw
    exact ((differentiableAt_id.sub_const _).mul
      (ZMod.differentiableAt_LFunction f w (.inl hw))).differentiableWithinAt
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc.isPreconnected
    (show (2:ℂ) ∈ U from by change (2:ℂ) ≠ 1; norm_num) _ hs
  have h : ∀ᶠ w in 𝓝 (2:ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact h.mono fun _ hw => perReg_right f hw

private noncomputable def perRight (s : ℂ) : ℝ :=
  ‖s-1‖ * (‖s‖ * (2*(1/s.re))) + ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖

private theorem perRight_cont {s : ℂ} (hs : 0 < s.re) : ContinuousAt perRight s := by
  have h : ContinuousAt (DirichletCharacter.LFunctionTrivChar₁ 1) s :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 s).continuousAt
  unfold perRight
  have h₀ : s.re ≠ 0 := hs.ne'
  fun_prop

private theorem perRight_bound {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ‖perReg f s‖ ≤ perRight s * (N:ℝ)^1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hμ := perMean_norm hf
  have hb (j : ZMod N) : ‖perCentered f j‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hf j])
  have hl := perL_bound (perCentered_sum f) (by norm_num : (0:ℝ) ≤ 2) hb hs
  rw [perReg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hμ.trans hn) (norm_nonneg _))).trans ?_
  exact le_of_eq (by unfold perRight; ring)

/- The double Fourier transform at zero shows that the transformed
coefficients have zero mean. The sum of N terms costs a factor N. -/
private theorem perDFT_bound {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)
    (hz : f 0 = 0) {s : ℂ} (hs : 0 < s.re) :
    ‖ZMod.LFunction (ZMod.dft f) s‖ ≤ ‖s‖ * ((N:ℝ)*N*(1/s.re)) := by
  have hsum : ∑ j, ZMod.dft f j = 0 := by
    rw [←ZMod.dft_apply_zero,ZMod.dft_dft]
    simp [hz]
  apply perL_bound hsum (Nat.cast_nonneg N) _ hs
  intro k
  rw [ZMod.dft_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [smul_eq_mul,norm_mul,stdAddChar_norm,one_mul]
  refine (Finset.sum_le_sum fun j _ => hf j).trans ?_
  simp [ZMod.card]

private theorem perGamma_ne {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(n:ℂ) := by
  intro h
  rw [h,neg_re,natCast_re] at hs
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hs

private noncomputable def perLeft (s : ℂ) : ℝ :=
  ‖1-s-1‖ * ((‖(2*(Real.pi:ℂ))^(-s)‖ * ‖Complex.Gamma s‖) *
    (‖Complex.exp ((Real.pi:ℂ)*I*s/2)‖ * (‖s‖ * (1/s.re)) +
      ‖Complex.exp (-(Real.pi:ℂ)*I*s/2)‖ * (‖s‖ * (1/s.re))))

private theorem perLeft_cont {s : ℂ} (hs : 0 < s.re) : ContinuousAt perLeft s := by
  have h := (Complex.differentiableAt_Gamma s (perGamma_ne hs)).continuousAt
  have h₀ : s.re ≠ 0 := hs.ne'
  have hp : (2:ℂ)*(Real.pi:ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold perLeft
  simp only [Complex.cpow_def_of_ne_zero hp]
  fun_prop

private theorem perLeft_bound {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)
    (hz : f 0 = 0) {s : ℂ} (hs : 0 < s.re) {M : ℕ} (hM : (s-1).re ≤ M) :
    ‖perReg f (1-s)‖ ≤ perLeft s * (N:ℝ)^(M+2) := by
  have h₀ : 1-s ≠ 1 := by
    intro h
    have he : s = 0 := by linear_combination -h
    simp [he] at hs
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hp : ‖(N:ℂ)^(s-1)‖ ≤ (N:ℝ)^M := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (N:ℝ))]
    exact (Real.rpow_le_rpow_of_exponent_le hn hM).trans (le_of_eq (Real.rpow_natCast _ _))
  have h₁ := perDFT_bound hf hz hs
  have h₂ := perDFT_bound (f:=fun j => f (-j)) (fun j => hf _) (by simp [hz]) hs
  rw [perReg_eq f h₀,ZMod.LFunction_one_sub f (perGamma_ne hs) (.inl hz)]
  rw [norm_mul,norm_mul,norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _))
    (norm_add_le _ _) (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (by positivity)) (norm_nonneg _)).trans ?_
  exact le_of_eq (by unfold perLeft; ring)

private theorem perReg_local (z : ℂ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ᶠ w in 𝓝 z, ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
        (∀ j, ‖f j‖ ≤ 1) → f 0 = 0 → ‖perReg f w‖ ≤ C * (N:ℝ)^d := by
  by_cases hz : 0 < z.re
  · have h := perRight_cont hz
    refine ⟨‖perRight z‖+1,1,by positivity,?_⟩
    have h₁ : ∀ᶠ w in 𝓝 z, 0 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    filter_upwards [h₁,h (Metric.ball_mem_nhds _ zero_lt_one)] with w hw hb N i f hf _
    refine (perRight_bound hf hw).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hb))
  · have hz' : 0 < (1-z).re := by simp; linarith
    let t (w : ℂ) := 1-w
    have ht : Continuous t := by unfold t; fun_prop
    have h : ContinuousAt (fun w => perLeft (t w)) z :=
      (perLeft_cont (s:=t z) hz').comp ht.continuousAt
    obtain ⟨M,hM⟩ := exists_nat_gt (t z - 1).re
    refine ⟨‖perLeft (t z)‖+1,M+2,by positivity,?_⟩
    have h₁ : ∀ᶠ w in 𝓝 z, 0 < (t w).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp ht)).mem_nhds hz'
    have h₂ : ∀ᶠ w in 𝓝 z, (t w - 1).re < (M:ℝ) :=
      (isOpen_lt (Complex.continuous_re.comp (ht.sub continuous_const)) continuous_const).mem_nhds hM
    filter_upwards [h₁,h₂,h (Metric.ball_mem_nhds _ zero_lt_one)] with w hw hw' hb N i f hf h0
    have he := perLeft_bound hf h0 hw hw'.le
    rw [show 1-t w = w by unfold t; ring] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hb))

/- For b ≠ 0 the period is 4|b|. Modulus 4 at zero keeps the family defined
everywhere until the separately computed zero frequency is inserted. -/
private def jacMod (b : ℤ) : ℕ := 4 * max 1 b.natAbs

private theorem jacMod_ne (b : ℤ) : NeZero (jacMod b) :=
  ⟨(mul_pos (by decide : 0 < (4:ℕ)) (lt_of_lt_of_le Nat.zero_lt_one
    (le_max_left 1 b.natAbs))).ne'⟩

private noncomputable def jacSeq (b : ℤ) (j : ZMod (jacMod b)) := oddJac b j.val

private noncomputable def jacReg (w : ℂ) (b : ℤ) : ℂ :=
  letI := jacMod_ne b
  perReg (jacSeq b) w

private theorem jacReg_tame : Tame freqCost jacReg := by
  intro z
  obtain ⟨C,d,hC,h⟩ := perReg_local z
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨0,r,C*4^d,d,jacReg,hr,by positivity,?_,fun _ => measurable_of_countable _,?_,?_⟩
  · exact Eventually.of_forall fun w b => by rw [pow_zero,one_mul]
  · intro b
    letI := jacMod_ne b
    exact (perReg_diff (jacSeq b)).differentiableOn
  · intro w hw b
    letI := jacMod_ne b
    have h₁ (j : ZMod (jacMod b)) : ‖jacSeq b j‖ ≤ 1 := oddJac_norm _ _
    have h₂ : jacSeq b 0 = 0 := by simp [jacSeq]
    have h₃ : (jacMod b : ℝ) = 4 * freqCost b := by
      simp [jacMod,freqCost,Nat.cast_max,Nat.cast_natAbs,Int.cast_abs]
    have hb := he hw _ (jacSeq b) h₁ h₂
    rw [h₃,mul_pow,←mul_assoc] at hb
    exact hb

private theorem jacReg_eq {w : ℂ} (hw : 1 < w.re) (b : ℤ) (hb : b ≠ 0) :
    jacReg w b = (w-1) * LSeries (fun n => oddJac b n) w := by
  letI := jacMod_ne b
  have hm : jacMod b = 4 * b.natAbs := by
    rw [jacMod,max_eq_right (Int.natAbs_pos.mpr hb)]
  rw [jacReg,perReg_right _ hw,ZMod.LFunction_eq_LSeries _ hw]
  congr 1
  apply LSeries_congr
  intro n _
  rw [jacSeq,ZMod.val_natCast,hm,oddJac_mod]

private theorem goodSeries_continuation :
    ∃ (R : ℝ) (B : ℂ → ℤ → ℂ), Tame freqCost B ∧
      ∀ s : ℂ, R < s.re → ∀ b : ℤ, b ≠ 0 → B s b = goodSeries s b := by
  let D (s : ℂ) := (zetaOdd s / zetaOdd (2*s)) / (s-1)
  have hD : Meromorphic D := by
    intro s
    exact ((zetaOdd_meromorphic s).div
      ((zetaOdd_meromorphic (2*s)).comp_analyticAt (g:=fun w => 2*w) (by fun_prop))).div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  refine ⟨2,_,Tame.mul freqCost_one (tame_scalar freqCost hD) jacReg_tame,?_⟩
  intro s hs b hb
  have h : s-1 ≠ 0 := sub_ne_zero.mpr (by intro he; norm_num [he] at hs)
  rw [goodSeries_factor hs,jacReg_eq (by linarith) b hb]
  unfold D
  rw [←mul_assoc,div_mul_cancel₀ _ h]

private theorem odd_nonzero_continuation :
    ∃ (R : ℝ) (B : ℂ → ℤ → ℂ), Tame freqCost B ∧
      ∀ s : ℂ, R < s.re → ∀ b : ℤ, b ≠ 0 → B s b = ∑' n : PosOdd, oddR s b n := by
  obtain ⟨R,F,hF,he⟩ := goodSeries_continuation
  refine ⟨max 2 R,_,sqCombo_tame hF,?_⟩
  intro s hs b hb
  rw [oddR_eq_sum_goodSeries ((le_max_left _ _).trans_lt hs) b hb]
  apply Finset.sum_congr rfl
  intro q hq
  have hn : sqQuot b q ≠ 0 := by
    intro hz
    have h : (q:ℤ)^2 * sqQuot b q = b := sqDiv_mul (⟨q,hq⟩ : sqDiv b)
    rw [hz,mul_zero] at h
    exact hb h.symm
  rw [he s ((le_max_right _ _).trans_lt hs) _ hn]

private theorem tame_splice_zero {F : ℂ → ℤ → ℂ} (hf : Tame freqCost F)
    {g : ℂ → ℂ} (hg : Meromorphic g) :
    Tame freqCost (fun w b => if b = 0 then g w else F w b) := by
  let δ (b : ℤ) : ℂ := if b = 0 then 1 else 0
  have hind (f : ℤ → ℂ) (hb : ∀ b, ‖f b‖ ≤ 1) :
      Tame freqCost (fun _ b => f b) := by
    intro z
    refine ⟨0,1,1,0,fun _ b => f b,one_pos,zero_le_one,Eventually.of_forall (by simp),
      fun _ => measurable_of_countable _,fun _ => (differentiable_const _).differentiableOn,?_⟩
    intro w _ b
    simpa using hb b
  have h₁ := Tame.mul freqCost_one (tame_scalar freqCost hg)
    (hind δ (by intro b; unfold δ; split <;> simp))
  have h₂ := Tame.mul freqCost_one hf
    (hind (fun b => 1-δ b) (by intro b; unfold δ; split <;> simp))
  convert Tame.add freqCost_one h₁ h₂ using 1
  funext w b
  unfold δ
  split <;> simp


private theorem odd_root_continuation :
    ∃ (R : ℝ) (B : ℂ → ℤ → ℂ), Tame freqCost B ∧
      ∀ s : ℂ, R < s.re → ∀ b : ℤ, B s b = ∑' n : PosOdd, oddR s b n := by
  obtain ⟨R,B,hB,he⟩ := odd_nonzero_continuation
  refine ⟨max 2 R,_,tame_splice_zero hB zeroOdd_meromorphic,?_⟩
  intro s hs b
  by_cases hb : b = 0
  · subst b
    simpa using zeroOdd_eq ((le_max_left _ _).trans_lt hs)
  · rw [if_neg hb,he s ((le_max_right _ _).trans_lt hs) b hb]


private theorem root_continuation :
    ∃ (R : ℝ) (B : ℂ → ℤ → ℂ), Tame freqCost B ∧
      ∀ s : ℂ, R < s.re → ∀ b : ℤ, B s b = ∑' n : ℕ+, rootTerm s b n := by
  obtain ⟨R,B,hB,he⟩ := odd_root_continuation
  refine ⟨max 2 R,_,Tame.mul freqCost_one dyCont_tame hB,?_⟩
  intro s hs b
  have h := (le_max_left _ _).trans_lt hs
  rw [dyCont_eq h,he s ((le_max_right _ _).trans_lt hs),rootTerm_factor h]


private theorem half_arithmetic_continuation :
    ∀ k : ℕ, ∃ (R : ℝ) (A : ℂ → ℤ → ℂ), Tame freqCost A ∧
      ∀ w : ℂ, R < w.re → ∀ m : ℤ, A w m =
        ∑' u : PrimitiveOddBottomRow, halfArithmeticTerm k m (2*w - ((k : ℂ)+1/2)) u.val := by
  intro k
  obtain ⟨R,B,hB,hE⟩ := root_continuation
  let c : ℂ := -((k:ℂ)+1)
  let f (m : ℤ) := if Even k then m else -m
  let s (w : ℂ) := 2*w+c
  have ht : Tame freqCost (fun w m => B (s w) (f m)) :=
    tame_affine hB 2 c (by norm_num) f (by intro b; unfold f; split <;> simp [freqCost])
  have hz : Meromorphic (fun w => phaseConst k / zetaOdd (s w)) := by
    intro w
    exact analyticAt_const.meromorphicAt.div
      ((zetaOdd_meromorphic (s w)).comp_analyticAt (g:=s) (by unfold s; fun_prop))
  refine ⟨max R 3 + (k:ℝ)+3,_,Tame.mul freqCost_one (tame_scalar freqCost hz) ht,?_⟩
  intro w hw m
  have hs : max R 3 < (s w).re := by
    simp only [s,c,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      Complex.neg_re,Complex.natCast_re,Complex.one_re]
    linarith [le_max_right R 3,Nat.cast_nonneg (α:=ℝ) k]
  let t := 2*w - ((k:ℂ)+1/2)
  have hst : s w = t-1/2 := by unfold s c t; ring
  have hw' : 3 < t.re := by
    have h : 3 < (s w).re := (le_max_right _ _).trans_lt hs
    rw [hst] at h
    simp at h
    linarith
  have hs' : 1 < (s w).re := by linarith [le_max_right R 3]
  have hc := halfArithmeticTerm_factor k m t (arithmetic_summable k m hw')
  rw [arithmetic_eq_root _ _ hw',←hst,←hE _ ((le_max_left _ _).trans_lt hs),
    show 1/2-t = -(s w) by rw [hst]; ring,←zetaOdd_tsum hs'] at hc
  change phaseConst k / zetaOdd (s w) * B (s w) (f m) = _
  rw [div_mul_eq_mul_div,div_eq_iff (zetaOdd_ne hs'),mul_comm _ (zetaOdd _)]
  exact hc


private theorem periodized_half_continuation :
    ∀ k : ℕ, ∃ (R : ℝ) (E : ℂ → ℍ → ℂ),
      (∀ w : ℂ, R < w.re → ∀ τ : ℍ, E w τ =
        2 * ((τ.im : ℂ) ^ w + ∑' u : PrimitiveOddBottomRow, ∑' j : ℤ, residueKernel k w τ u j)) ∧
      ∀ w₀ : ℂ, ∃ (m : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → ℍ → ℂ),
        0 < r ∧ 0 ≤ C ∧
        (∀ᶠ w in 𝓝[≠] w₀, ∀ τ, H w τ = (w - w₀) ^ m * E w τ) ∧
        (∀ w, Measurable (H w)) ∧
        (∀ τ, DifferentiableOn ℂ (fun w => H w τ) (Metric.ball w₀ r)) ∧
        (∀ w ∈ Metric.ball w₀ r, ∀ τ, ‖H w τ‖ ≤ C * heightCost τ ^ N) := by
  intro k
  obtain ⟨R,A,hA,he⟩ := half_arithmetic_continuation k
  refine ⟨max R ((k:ℝ)+4), halfExpansion k A, ?_, tame_halfExpansion k hA⟩
  intro w hw τ
  refine halfExpansion_eq k w τ ?_ (he w ((le_max_left _ _).trans_lt hw))
  have h := (le_max_right _ _).trans_lt hw
  simp [Complex.mul_re]
  linarith [Nat.cast_nonneg (α:=ℝ) k]


private theorem primitive_eisenstein_continuation :
    ∀ k : ℕ, ∃ (R : ℝ) (E : ℂ → ℍ → ℂ),
      (∀ w : ℂ, R < w.re → ∀ τ : ℍ, E w τ = ∑' p : PrimitiveFour, primitiveTerm k w τ p) ∧
      ∀ w₀ : ℂ, ∃ (m : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → ℍ → ℂ),
        0 < r ∧ 0 ≤ C ∧
        (∀ᶠ w in 𝓝[≠] w₀, ∀ τ, H w τ = (w - w₀) ^ m * E w τ) ∧
        (∀ w, Measurable (H w)) ∧
        (∀ τ, DifferentiableOn ℂ (fun w => H w τ) (Metric.ball w₀ r)) ∧
        (∀ w ∈ Metric.ball w₀ r, ∀ τ, ‖H w τ‖ ≤ C * heightCost τ ^ N) := by
  intro k
  obtain ⟨R,E,he,hreg⟩ := periodized_half_continuation k
  refine ⟨max R (((k : ℝ) + 1 / 2 + 2) / 2), E, ?_, hreg⟩
  intro w hw τ
  have hp := (le_max_right _ _).trans_lt hw
  rw [he w ((le_max_left _ _).trans_lt hw) τ, primitiveTerm_periodized k w τ (by linarith)]

private theorem half_eisenstein_continuation :
    ∀ (k : ℕ) (f : ℂ → ℂ), isHalfIntegralCuspForm k f →
    ∃ (R : ℝ) (E : ℂ → ℍ → ℂ),
      (∀ w : ℂ, R < w.re → ∀ τ : ℍ,
        E w τ = ∑' g : LevelFour, halfSeed f w (g • τ)) ∧
      RegularHalfFamily f E := by
  intro k f hf
  obtain ⟨R,E,hE,hreg⟩ := primitive_eisenstein_continuation k
  refine ⟨R, fun w τ => f τ * E w τ, ?_, ?_⟩
  · intro w hw τ
    dsimp only
    rw [hE w hw, halfSeed_rows hf]
  · intro w₀
    obtain ⟨m,r,C,N,H,hr,hC,he,hm,hd,hb⟩ := hreg w₀
    refine ⟨m,r,C,N,fun w τ => f τ * H w τ,hr,hC,?_,?_,?_,?_⟩
    · filter_upwards [he] with w hw τ
      rw [hw τ]
      ring
    · intro w
      have hF : Continuous (fun τ : ℍ => f τ) :=
        continuous_iff_continuousAt.mpr fun τ =>
          (hf.1 τ τ.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
      exact hF.measurable.mul (hm w)
    · intro τ
      exact (hd τ).const_mul _
    · intro w hw τ
      rw [norm_mul, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb w hw τ) (norm_nonneg _)
private theorem meromorphic_half_period {k : ℕ} {f : ℂ → ℂ} (hf : isHalfIntegralCuspForm k f)
    (ν : ℂ) (W : ℍ → ℝ) (hw : Measurable W) (hn : ∀ z, 0 ≤ W z) (hb : ∀ z, W z ≤ 1)
    (hs : ∀ z, z ∉ fourRegion → W z = 0)
    {E : ℂ → ℍ → ℂ} (hreg : RegularHalfFamily f E) :
    Meromorphic (fun w => ∫ τ, (W τ : ℂ) * zeroFactor ν τ * E w τ) := by
  intro w₀
  obtain ⟨m,r,C,N,H,hr,hC,he,hmeas,hhol,hbd⟩ := hreg w₀
  obtain ⟨D,L,hD,hz⟩ := zeroFactor_growth ν
  obtain ⟨M,hM,hm⟩ := cform_fourRegion_bound hf (L+N)
  let J (w : ℂ) (τ : ℍ) := (W τ : ℂ) * zeroFactor ν τ * H w τ
  have hj (w : ℂ) : Measurable (J w) :=
    ((Complex.continuous_ofReal.measurable.comp hw).mul (measurable_zeroFactor ν)).mul (hmeas w)
  have hd (τ : ℍ) : DifferentiableOn ℂ (fun w => J w τ) (Metric.ball w₀ r) :=
    (hhol τ).const_mul _
  have hi : Integrable (fourRegion.indicator (fun _ => D * C * M)) :=
    (integrable_indicator_iff fourRegion_measurable).mpr
      (integrableOn_const fourRegion_volume_lt_top.ne)
  refine meromorphicAt_of_dominated_holomorphic_period (H := J) (m := m) hr ?_
    (fun w _ => (hj w).aestronglyMeasurable) ?_ (Eventually.of_forall hd) ?_ hi
  · filter_upwards [he] with w hw'
    refine Eventually.of_forall fun τ => ?_
    dsimp only [J]
    rw [hw' τ]
    ring
  · intro w hw'
    exact (measurable_parameter_deriv hj (s := w) (fun τ =>
      (hd τ).differentiableAt (Metric.isOpen_ball.mem_nhds hw'))).aestronglyMeasurable
  · refine Eventually.of_forall fun τ w hw' => ?_
    by_cases ht : τ ∈ fourRegion
    · rw [indicator_of_mem ht]
      have hp := heightCost_pos τ
      dsimp only [J]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn τ)]
      calc
        _ ≤ (1 * (D * heightCost τ ^ L)) * (C * ‖f τ‖ * heightCost τ ^ N) :=
          mul_le_mul (mul_le_mul (hb τ) (hz τ) (by positivity) zero_le_one)
            (hbd w hw' τ) (by positivity) (by positivity)
        _ = D * C * (‖f τ‖ * heightCost τ ^ (L + N)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm τ ht) (by positivity)
    · simp [indicator_of_notMem ht, J, hs τ ht]

private theorem rankin_period_continuation :
    ∀ (k : ℕ) (f : ℂ → ℂ) (a : ℕ → ℂ) (ν : ℂ), isHalfIntegralCuspForm k f →
      (∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ => a (n + 1) *
        fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z)) →
      ∃ (R : ℝ) (P : ℂ → ℂ), Meromorphic P ∧
        ∀ s : ℂ, R < s.re → mellin (rankinStrip ν f) (s - ν / 2) = P s := by
  intro k f a ν hf ha
  obtain ⟨R,E,hE,hreg⟩ := half_eisenstein_continuation k f hf
  obtain ⟨S,hS⟩ := stripKernel_integrable hf ν
  obtain ⟨W,hw,hn,hb,hs,hfold⟩ := levelFour_weight
  let P (w : ℂ) := ∫ τ, (W τ : ℂ) * zeroFactor ν τ * E w τ
  have hp : Meromorphic P := meromorphic_half_period hf ν W hw hn hb hs hreg
  let c : ℂ := -(ν / 2) + 1 / 2
  refine ⟨max R S - c.re, fun s => P (s + c), ?_, ?_⟩
  · intro s
    exact (hp (s + c)).comp_analyticAt (g := fun z => z + c) (by fun_prop)
  · intro s h
    have h' : max R S < (s + c).re := by rw [Complex.add_re]; linarith
    have hi := hS (s+c) ((le_max_right _ _).trans_lt h')
    have he : P (s+c) = ∫ τ, (W τ : ℂ) * ∑' g : LevelFour, stripKernel ν f (s+c) (g • τ) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun τ => ?_
      simp only [hE (s+c) ((le_max_left _ _).trans_lt h'), stripKernel, zeroFactor_invariant,
        tsum_mul_left, mul_assoc]
    change _ = P (s + c)
    rw [he, hfold _ hi, stripKernel_integral hf a ha ν _ hi,
      show s + c - 1 / 2 = s - ν / 2 by dsimp [c]; ring]

theorem OMA.solution : type_of% @OMA.S_mo_382349.main := by
  intro k f a ν hform _ hf _
  obtain ⟨C, A, hC, hbound⟩ := cusp_coefficients_polynomial k f a hform hf
  obtain ⟨R, P, hP, hagree⟩ := rankin_period_continuation k f a ν hform hf
  refine ⟨max R (max (max 0 ν.re) (A + max 0 ν.re + 2)),
    fun s => P s / rankinFactor ν s, ?_, ?_⟩
  · intro s
    exact (hP s).div (meromorphic_rankinFactor ν s)
  · intro s hs
    have hsR := (le_max_left _ _).trans_lt hs
    have hs' := (le_max_right _ _).trans_lt hs
    have hfac := (le_max_left _ _).trans_lt hs'
    have hsummable := weighted_norm_summable ν s a hC hbound ((le_max_right _ _).trans_lt hs')
    have h := rankin_unfold ν s f a hf hfac hsummable
    rw [hagree s hsR] at h
    dsimp only
    rw [← (eq_div_iff (rankinFactor_ne_zero hfac)).mpr h.symm]
    exact (summable_norm_iff.mp hsummable).hasSum
