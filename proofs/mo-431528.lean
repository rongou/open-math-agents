import OMAStatements.S_mo_431528

/- Crux. For every w : ℂ with ‖w‖ < 1, k : ℤ and m : ℕ, putting
   a = (m : ℝ) / 2, we have
   (∫ t : ℝ in 0..2 * Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * I) /
        ((‖Complex.exp ((t : ℂ) * I) - w‖ ^ m : ℝ) : ℂ)) =
   (2 * Real.pi : ℂ) * ∑' j : ℕ,
     (coeff a (j + k.toNat) * w ^ (j + k.toNat)) *
     (coeff a (j + (-k).toNat) * conj w ^ (j + (-k).toNat)).
-/

open Complex MeasureTheory OMA.S_mo_431528
open scoped ComplexConjugate

namespace DiskFourier

noncomputable def wave (q : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((q : ℂ) * (t : ℂ) * I)

lemma norm_wave (q : ℤ) (t : ℝ) : ‖wave q t‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma integral_wave (q : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave q t) =
      if q = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hq : q = 0
  · subst q
    simp [wave, intervalIntegral.integral_const]
  rw [if_neg hq]
  have hc : (q : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hq) I_ne_zero
  have he : ∀ t : ℝ, wave q t = Complex.exp ((q : ℂ) * I * t) := by
    intro t
    unfold wave
    rw [mul_right_comm]
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  have he' : (q : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) =
      (q : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; ring
  rw [he', Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma coeff_real (a : ℝ) (n : ℕ) : conj (coeff a n) = coeff a n := by
  have h : conj ((ascPochhammer ℂ n).eval (a : ℂ)) =
      (ascPochhammer ℂ n).eval (a : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_right, ih]
  simp [coeff, h]

lemma coeff_choose (a : ℝ) (n : ℕ) :
    coeff a n = Ring.choose ((a : ℂ) + n - 1) n := by
  rw [← Ring.multichoose_eq, coeff, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n),
    mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

lemma binom_sum (a : ℝ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => coeff a j * u ^ j) (1 / (1 - u) ^ (a : ℂ)) := by
  have hu' : u ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hu
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    coeff_choose] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum hu'

lemma norm_kernel (m : ℕ) (u : ℂ) :
    (1 / (1 - u) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) *
      conj (1 / (1 - u) ^ (((m : ℝ) / 2 : ℝ) : ℂ)) =
    1 / ((‖1 - u‖ ^ m : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, norm_one,
    Complex.norm_cpow_real, div_pow, one_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  rw [show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = m by norm_num,
    Real.rpow_natCast, Complex.ofReal_div, Complex.ofReal_one]

noncomputable def amp (a : ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  (coeff a p.1 * w ^ p.1) * (coeff a p.2 * conj w ^ p.2)

def freq (k : ℤ) (p : ℕ × ℕ) : ℤ := k - p.1 + p.2

lemma amp_summable (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖amp a w p‖) := by
  have hw' : ‖conj w‖ < 1 := by simpa using hw
  simpa only [amp, norm_mul] using
    (binom_sum a hw).summable.norm.mul_of_nonneg (binom_sum a hw').summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

lemma term_factor (a : ℝ) (w : ℂ) (k : ℤ) (t : ℝ) (p : ℕ × ℕ) :
    wave k t * ((coeff a p.1 * (w * Complex.exp (-((t : ℂ) * I))) ^ p.1) *
      conj (coeff a p.2 * (w * Complex.exp (-((t : ℂ) * I))) ^ p.2)) =
    amp a w p * wave (freq k p) t := by
  simp only [map_mul, map_pow, map_natCast, coeff_real, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg, mul_pow, ← Complex.exp_nat_mul,
    wave, amp, freq, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [show ((k : ℂ) - (p.1 : ℂ) + (p.2 : ℂ)) * t * I =
       (k : ℂ) * t * I + (-((p.1 : ℂ) * (t * I)) + (p.2 : ℂ) * (t * I)) by ring,
       Complex.exp_add, Complex.exp_add]
  ac_rfl

-- Multiplying the binomial series by its conjugate gives the inverse norm power.
lemma pointwise (w : ℂ) (hw : ‖w‖ < 1) (k : ℤ) (m : ℕ) (t : ℝ) :
    wave k t / ((‖Complex.exp ((t : ℂ) * I) - w‖ ^ m : ℝ) : ℂ) =
    ∑' p : ℕ × ℕ, amp ((m : ℝ) / 2) w p * wave (freq k p) t := by
  let a : ℝ := m / 2
  let u := w * Complex.exp (-((t : ℂ) * I))
  have hu : ‖u‖ < 1 := by
    simpa [u, norm_mul, Complex.exp_neg] using hw
  have hd : ‖Complex.exp ((t : ℂ) * I) - w‖ = ‖1 - u‖ := by
    have he : Complex.exp ((t : ℂ) * I) - w = Complex.exp ((t : ℂ) * I) * (1 - u) := by
      unfold u
      rw [Complex.exp_neg, mul_sub, mul_one, mul_comm w, ← mul_assoc,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := binom_sum a hu
  have hc : HasSum (fun j : ℕ => conj (coeff a j * u ^ j))
      (conj (1 / (1 - u) ^ (a : ℂ))) := h.star
  have hs : Summable (fun p : ℕ × ℕ =>
      (coeff a p.1 * u ^ p.1) * conj (coeff a p.2 * u ^ p.2)) := by
    apply Summable.of_norm
    simpa only [norm_mul] using h.summable.norm.mul_of_nonneg hc.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [hd, div_eq_mul_one_div, ← norm_kernel]
  symm
  apply HasSum.tsum_eq
  apply ((h.mul hc hs).mul_left (wave k t)).congr_fun
  intro p
  exact (term_factor a w k t p).symm

-- Each term has constant norm, so absolute summability justifies integration term by term.
lemma integral_modes (A : ℕ × ℕ → ℂ) (h : Summable (fun p => ‖A p‖)) (k : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, ∑' p : ℕ × ℕ, A p * wave (freq k p) t) =
    ∑' p : ℕ × ℕ, A p * (if freq k p = 0 then (2 * Real.pi : ℂ) else 0) := by
  have hle : 0 ≤ 2 * Real.pi := by positivity
  let F := fun (p : ℕ × ℕ) (t : ℝ) => A p * wave (freq k p) t
  have hint : ∀ p, IntegrableOn (F p) (Set.Ioc 0 (2 * Real.pi)) := by
    intro p
    apply Continuous.integrableOn_Ioc
    unfold F wave
    fun_prop
  have hnorm (p : ℕ × ℕ) :
      (∫ t in Set.Ioc 0 (2 * Real.pi), ‖F p t‖) = 2 * Real.pi * ‖A p‖ := by
    rw [← intervalIntegral.integral_of_le hle]
    simp [F, norm_wave, intervalIntegral.integral_const]
  have hs : Summable (fun p => ∫ t in Set.Ioc 0 (2 * Real.pi), ‖F p t‖) := by
    simp_rw [hnorm]
    exact h.mul_left _
  rw [intervalIntegral.integral_of_le hle,
    ← (hasSum_integral_of_summable_integral_norm (F := F) hint hs).tsum_eq]
  apply tsum_congr
  intro p
  rw [← intervalIntegral.integral_of_le hle]
  unfold F
  rw [intervalIntegral.integral_const_mul, integral_wave]

-- These pairs parametrize all nonnegative solutions of k - i + j = 0.
def diagonal (k : ℤ) (j : ℕ) : ℕ × ℕ := (j + k.toNat, j + (-k).toNat)

lemma sum_diagonal (A : ℕ × ℕ → ℂ) (k : ℤ) :
    (∑' p : ℕ × ℕ, A p * (if freq k p = 0 then (2 * Real.pi : ℂ) else 0)) =
    (2 * Real.pi : ℂ) * ∑' j : ℕ, A (diagonal k j) := by
  have hinj : Function.Injective (diagonal k) := by
    intro i j h
    simpa [diagonal] using h
  have hdiag : ∀ j, freq k (diagonal k j) = 0 := by
    intro j
    simp only [freq, diagonal]
    omega
  rw [← hinj.tsum_eq]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [if_pos (hdiag j), mul_comm]
  · rintro ⟨i, j⟩ h
    have he : freq k (i, j) = 0 := by
      by_contra hn
      exact h (by simp [hn])
    simp only [freq] at he
    refine ⟨min i j, ?_⟩
    simp only [diagonal, Prod.mk.injEq]
    omega

theorem disk_integral (w : ℂ) (hw : ‖w‖ < 1) (k : ℤ) (m : ℕ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t /
      ((‖Complex.exp ((t : ℂ) * I) - w‖ ^ m : ℝ) : ℂ)) =
    (2 * Real.pi : ℂ) * ∑' j : ℕ, amp ((m : ℝ) / 2) w (diagonal k j) := by
  simp_rw [pointwise w hw k m]
  rw [integral_modes _ (amp_summable _ hw), sum_diagonal]

-- Splitting the rising factorial at n isolates the hypergeometric coefficient.
lemma poch_add (x : ℂ) (n j : ℕ) :
    (ascPochhammer ℂ (n + j)).eval x =
    (ascPochhammer ℂ n).eval x * (ascPochhammer ℂ j).eval (x + n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ]
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Nat.cast_add]
    ring

lemma fac_add (n j : ℕ) :
    ((n + j).factorial : ℂ) =
      (n.factorial : ℂ) * (ascPochhammer ℂ j).eval ((n : ℂ) + 1) := by
  simpa only [ascPochhammer_eval_one, add_comm (1 : ℂ)] using poch_add 1 n j

lemma coeff_product (a : ℝ) (n j : ℕ) :
    coeff a (j + n) * coeff a j =
    coeff a n * ordinaryHypergeometricCoefficient (a : ℂ) ((a : ℂ) + n) ((n : ℂ) + 1) j := by
  rw [Nat.add_comm j n]
  simp only [coeff, poch_add, fac_add, ordinaryHypergeometricCoefficient, div_eq_mul_inv,
    mul_inv_rev]
  ring

lemma coeff_shift (a : ℝ) (k : ℤ) (j : ℕ) :
    coeff a (j + k.toNat) * coeff a (j + (-k).toNat) =
    coeff a k.natAbs * ordinaryHypergeometricCoefficient (a : ℂ)
      ((a : ℂ) + k.natAbs) ((k.natAbs : ℂ) + 1) j := by
  rw [← coeff_product]
  by_cases h : 0 ≤ k
  · rw [show k.toNat = k.natAbs by omega, show (-k).toNat = 0 by omega, Nat.add_zero]
  · rw [show k.toNat = 0 by omega, show (-k).toNat = k.natAbs by omega, Nat.add_zero,
      mul_comm]

lemma diag_value (a : ℝ) (w : ℂ) (k : ℤ) :
    (∑' j : ℕ, amp a w (diagonal k j)) =
    (w ^ k.toNat * conj w ^ (-k).toNat) * coeff a k.natAbs *
      ordinaryHypergeometric (a : ℂ) ((a : ℂ) + k.natAbs) ((k.natAbs : ℂ) + 1)
        ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  unfold ordinaryHypergeometric FormalMultilinearSeries.sum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow]
  have h := coeff_shift a k j
  unfold ordinaryHypergeometricCoefficient at h
  simp only [amp, diagonal, pow_add]
  rw [show ∀ x y u v : ℂ, x * u * (y * v) = x * y * (u * v) from
    fun x y u v => by ring, h]
  ring

lemma fold_lt {z : ℂ} (hz : ‖z‖ ≠ 1) : ‖fold z‖ < 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [fold, if_pos h]
    exact h
  · rw [fold, if_neg (not_lt.mpr h.le), norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ h

-- Inversion in the unit circle scales every distance from the circle by the same factor.
lemma fold_dist {z u : ℂ} (hz : ‖z‖ ≠ 1) (hu : ‖u‖ = 1) :
    ‖u - z‖ = max 1 ‖z‖ * ‖u - fold z‖ := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [fold, if_pos h, max_eq_left h.le, one_mul]
  rw [fold, if_neg (not_lt.mpr h.le), max_eq_right h.le]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one h)
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have he : u - z = u * z * conj ((conj z)⁻¹ - u) := by
    rw [map_sub, map_inv₀, starRingEnd_self_apply, mul_sub, mul_assoc u z,
      mul_inv_cancel₀ hz0, mul_one, mul_right_comm u z, huc, one_mul]
  rw [he, norm_mul, norm_mul, hu, one_mul, Complex.norm_conj, norm_sub_rev]

lemma rescale (z : ℂ) (hz : ‖z‖ ≠ 1) (k : ℤ) (m : ℕ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t /
      ((‖Complex.exp ((t : ℂ) * I) - z‖ ^ m : ℝ) : ℂ)) =
    (∫ t : ℝ in 0..2 * Real.pi, wave k t /
      ((‖Complex.exp ((t : ℂ) * I) - fold z‖ ^ m : ℝ) : ℂ)) /
      ((max 1 ‖z‖ ^ m : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fold_dist hz (Complex.norm_exp_ofReal_mul_I t), mul_pow, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end DiskFourier

open DiskFourier

theorem OMA.solution : type_of% @OMA.S_mo_431528.main := by
  intro t₀ k m ht
  let z := Complex.exp (t₀ * I)
  have hz : ‖z‖ ≠ 1 := by
    simp [z, Complex.norm_exp, Real.exp_eq_one_iff, ht]
  change (∫ t : ℝ in 0..2 * Real.pi, wave k t /
    ((‖Complex.exp ((t : ℂ) * I) - z‖ ^ m : ℝ) : ℂ)) = _
  rw [rescale z hz, disk_integral _ (fold_lt hz), diag_value]
  dsimp only [z]
  push_cast
  ring
