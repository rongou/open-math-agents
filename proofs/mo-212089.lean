import OMAStatements.S_mo_212089
import Mathlib
-- Credit: @pankajarm

namespace OMA.X169B

open OMA.S_mo_212089


lemma X_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < a + Real.exp s := by positivity

lemma Fp_pos (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < calabiF' m a s := by
  unfold calabiF'; exact Real.rpow_pos_of_pos (X_pos ha s) _

lemma Fpp_pos (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < calabiF'' m a s := by
  unfold calabiF''
  have := Real.rpow_pos_of_pos (X_pos ha s) ((m : ℝ) / ((m : ℝ) + 1))
  positivity

lemma Fp_deriv (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (calabiF' m a) (calabiF'' m a s) s := by
  have h1 : HasDerivAt (fun x => a + Real.exp x) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add a
  have h2 := h1.rpow_const (p := (1 : ℝ) / ((m : ℝ) + 1)) (Or.inl (X_pos ha s).ne')
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  suffices hh : calabiF'' m a s = Real.exp s * ((1 : ℝ) / ((m : ℝ) + 1)) *
      (a + Real.exp s) ^ ((1 : ℝ) / ((m : ℝ) + 1) - 1) by
    rw [hh]; exact h2
  unfold calabiF''
  have e : (1 : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
    field_simp; ring
  rw [e, Real.rpow_neg (X_pos ha s).le]
  have := Real.rpow_pos_of_pos (X_pos ha s) ((m : ℝ) / ((m : ℝ) + 1))
  field_simp

lemma Fp_pow (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (calabiF' m a s) ^ m = (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
  unfold calabiF'
  rw [← Real.rpow_natCast, ← Real.rpow_mul (X_pos ha s).le]
  congr 1; ring

lemma ode (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1) := by
  rw [Fp_pow m ha, Real.exp_neg]
  unfold calabiF''
  have := Real.rpow_pos_of_pos (X_pos ha s) ((m : ℝ) / ((m : ℝ) + 1))
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have := Real.exp_pos s
  field_simp

lemma Fpp_cont (m : ℕ) {a : ℝ} (ha : 0 < a) : Continuous (calabiF'' m a) := by
  unfold calabiF''
  have hc : Continuous fun s => a + Real.exp s := continuous_const.add Real.continuous_exp
  refine Real.continuous_exp.div (continuous_const.mul
    (hc.rpow_const fun s => Or.inl (X_pos ha s).ne')) ?_
  intro s
  have := Real.rpow_pos_of_pos (X_pos ha s) ((m : ℝ) / ((m : ℝ) + 1))
  positivity

lemma Fpp_lb (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) (hs : 0 ≤ s) :
    1 / (((m : ℝ) + 1) * (a + 1)) ≤ calabiF'' m a s := by
  unfold calabiF''
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hX : 1 ≤ a + Real.exp s := by linarith
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ a + Real.exp s := by
    conv_rhs => rw [← Real.rpow_one (a + Real.exp s)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    rw [div_le_one hm]; linarith
  have hpos := Real.rpow_pos_of_pos (X_pos ha s) ((m : ℝ) / ((m : ℝ) + 1))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤
      ((m : ℝ) + 1) * (a + Real.exp s) := mul_le_mul_of_nonneg_left hpow hm.le
  have h4 : ((m : ℝ) + 1) * a * 1 ≤ ((m : ℝ) + 1) * a * Real.exp s :=
    mul_le_mul_of_nonneg_left he (mul_pos hm ha).le
  nlinarith

lemma integral_unbounded (m : ℕ) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
  set c : ℝ := 1 / (((m : ℝ) + 1) * (a + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  refine ⟨|M| / Real.sqrt c + 1, by positivity, ?_⟩
  set S := |M| / Real.sqrt c + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have hmono : ∫ s in (0 : ℝ)..S, Real.sqrt c ≤ ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
    apply intervalIntegral.integral_mono_on hS0
    · exact intervalIntegrable_const
    · exact ((Fpp_cont m ha).sqrt).intervalIntegrable _ _
    · intro x hx
      exact Real.sqrt_le_sqrt (Fpp_lb m ha x hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have : S * Real.sqrt c = |M| + Real.sqrt c := by
    rw [hS]; field_simp
  have hM := le_abs_self M
  linarith

lemma part1 : ∀ (m : ℕ) (a : ℝ), 1 ≤ m → 0 < a →
      (∀ s : ℝ, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s) ∧
      (∀ s : ℝ, HasDerivAt (calabiF' m a) (calabiF'' m a s) s) ∧
      (∀ s : ℝ, (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1)) ∧
      (∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s)) := by
  intro m a _ ha
  exact ⟨fun s => ⟨Fp_pos m ha s, Fpp_pos m ha s⟩, Fp_deriv m ha, ode m ha,
    integral_unbounded m ha⟩



noncomputable def E2 (p q r z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![3 * p * (r - star z₁ * z₁) / r ^ 2 + q * (3 * star z₁ / r) * star (3 * star z₁ / r),
     3 * p * (-(star z₁ * z₂)) / r ^ 2 + q * (3 * star z₁ / r) * star (3 * star z₂ / r),
     0 + q * (3 * star z₁ / r) * star (w⁻¹);
     3 * p * (-(star z₂ * z₁)) / r ^ 2 + q * (3 * star z₂ / r) * star (3 * star z₁ / r),
     3 * p * (r - star z₂ * z₂) / r ^ 2 + q * (3 * star z₂ / r) * star (3 * star z₂ / r),
     0 + q * (3 * star z₂ / r) * star (w⁻¹);
     0 + q * w⁻¹ * star (3 * star z₁ / r),
     0 + q * w⁻¹ * star (3 * star z₂ / r),
     0 + q * w⁻¹ * star (w⁻¹)]

lemma cp2_eq (a : ℝ) (z₁ z₂ w : ℂ) :
    localCP2Metric a z₁ z₂ w =
      E2 ((calabiF' 2 a (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 *
            Complex.normSq w)) : ℝ) : ℂ)
         ((calabiF'' 2 a (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 *
            Complex.normSq w)) : ℝ) : ℂ)
         (((1 + Complex.normSq z₁ + Complex.normSq z₂ : ℝ)) : ℂ) z₁ z₂ w := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma E2_herm (p q r z₁ z₂ w : ℂ) (hp : star p = p) (hq : star q = q) (hr : star r = r) :
    ∀ i j : Fin 3, star (E2 p q r z₁ z₂ w i j) = E2 p q r z₁ z₂ w j i := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [E2, star_div₀, star_inv₀, hp, hq, hr] <;> ring

lemma E2_quad (p q r z₁ z₂ w : ℂ) (v : Fin 3 → ℂ) (hp : star p = p) (hq : star q = q)
    (hrs : star r = r) (hr : r = 1 + star z₁ * z₁ + star z₂ * z₂) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * E2 p q r z₁ z₂ w i j * v j) =
      3 * p / r ^ 2 * (star (v 0) * v 0 + star (v 1) * v 1 +
        star (z₁ * star (v 1) - z₂ * star (v 0)) * (z₁ * star (v 1) - z₂ * star (v 0))) +
      q * star (3 * z₁ / r * v 0 + 3 * z₂ / r * v 1 + (star w)⁻¹ * v 2) *
        (3 * z₁ / r * v 0 + 3 * z₂ / r * v 1 + (star w)⁻¹ * v 2) := by
  simp only [Fin.sum_univ_three, E2]
  simp only [Complex.star_def] at *
  simp [map_div₀, map_inv₀, map_ofNat, hp, hq, hrs]
  linear_combination (3 * p / r ^ 2 * ((starRingEnd ℂ) (v 0) * v 0 +
    (starRingEnd ℂ) (v 1) * v 1)) * hr

lemma E2_det (p q r z₁ z₂ w : ℂ) (hq : star q = q) (hrs : star r = r) :
    (E2 p q r z₁ z₂ w).det =
      9 * p ^ 2 * q * (w⁻¹ * (star w)⁻¹) *
        ((r - star z₁ * z₁) * (r - star z₂ * z₂) - star z₁ * z₁ * (star z₂ * z₂)) / r ^ 4 := by
  rw [Matrix.det_fin_three]
  simp only [Complex.star_def] at *
  simp [E2, map_div₀, map_inv₀, hq, hrs]
  ring



noncomputable def E3 (p q r₁ r₂ z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2 * p / r₁ ^ 2 + q * (2 * star z₁ / r₁) * star (2 * star z₁ / r₁),
     0 + q * (2 * star z₁ / r₁) * star (2 * star z₂ / r₂),
     0 + q * (2 * star z₁ / r₁) * star (w⁻¹);
     0 + q * (2 * star z₂ / r₂) * star (2 * star z₁ / r₁),
     2 * p / r₂ ^ 2 + q * (2 * star z₂ / r₂) * star (2 * star z₂ / r₂),
     0 + q * (2 * star z₂ / r₂) * star (w⁻¹);
     0 + q * w⁻¹ * star (2 * star z₁ / r₁),
     0 + q * w⁻¹ * star (2 * star z₂ / r₂),
     0 + q * w⁻¹ * star (w⁻¹)]

lemma cp11_eq (a : ℝ) (z₁ z₂ w : ℂ) :
    localCP1CP1Metric a z₁ z₂ w =
      E3 ((calabiF' 2 a (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 *
            Complex.normSq w)) : ℝ) : ℂ)
         ((calabiF'' 2 a (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 *
            Complex.normSq w)) : ℝ) : ℂ)
         (((1 + Complex.normSq z₁ : ℝ)) : ℂ) (((1 + Complex.normSq z₂ : ℝ)) : ℂ) z₁ z₂ w := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma E3_herm (p q r₁ r₂ z₁ z₂ w : ℂ) (hp : star p = p) (hq : star q = q) (h1 : star r₁ = r₁)
    (h2 : star r₂ = r₂) :
    ∀ i j : Fin 3, star (E3 p q r₁ r₂ z₁ z₂ w i j) = E3 p q r₁ r₂ z₁ z₂ w j i := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [E3, star_div₀, star_inv₀, hp, hq, h1, h2] <;> ring

lemma E3_quad (p q r₁ r₂ z₁ z₂ w : ℂ) (v : Fin 3 → ℂ) (hp : star p = p) (hq : star q = q)
    (h1 : star r₁ = r₁) (h2 : star r₂ = r₂) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * E3 p q r₁ r₂ z₁ z₂ w i j * v j) =
      2 * p / r₁ ^ 2 * (star (v 0) * v 0) + 2 * p / r₂ ^ 2 * (star (v 1) * v 1) +
      q * star (2 * z₁ / r₁ * v 0 + 2 * z₂ / r₂ * v 1 + (star w)⁻¹ * v 2) *
        (2 * z₁ / r₁ * v 0 + 2 * z₂ / r₂ * v 1 + (star w)⁻¹ * v 2) := by
  simp only [Fin.sum_univ_three, E3]
  simp only [Complex.star_def] at *
  simp [map_div₀, map_inv₀, map_ofNat, hp, hq, h1, h2]
  ring

lemma E3_det (p q r₁ r₂ z₁ z₂ w : ℂ) (hq : star q = q) (h1 : star r₁ = r₁) (h2 : star r₂ = r₂) :
    (E3 p q r₁ r₂ z₁ z₂ w).det = 4 * p ^ 2 * q * (w⁻¹ * (star w)⁻¹) / (r₁ ^ 2 * r₂ ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [Complex.star_def] at *
  simp [E3, map_div₀, map_inv₀, map_ofNat, hq, h1, h2]
  ring


lemma star_ofReal' (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x

lemma ns_cast (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma key_rel {a : ℝ} (ha : 0 < a) (X : ℝ) (hX : 0 < X) :
    (calabiF' 2 a (Real.log X)) ^ 2 * calabiF'' 2 a (Real.log X) = X / 3 := by
  have h := ode 2 ha (Real.log X)
  rw [Real.exp_neg, Real.exp_log hX] at h
  have hX' : X ≠ 0 := hX.ne'
  field_simp at h
  norm_num at h
  linarith

lemma v_ne {v : Fin 3 → ℂ} (hv : v ≠ 0) (h0 : v 0 = 0) (h1 : v 1 = 0) : v 2 ≠ 0 := by
  intro h2; apply hv; funext i; fin_cases i <;> simp [h0, h1, h2]

lemma part2 : ∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP2Metric a z₁ z₂ w i j) = localCP2Metric a z₁ z₂ w j i) ∧
      (localCP2Metric a z₁ z₂ w).det = 3 ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j).re) := by
  intro a z₁ z₂ w ha hw
  set ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂ with hρ
  set N : ℝ := Complex.normSq w with hN
  have hN0 : 0 < N := Complex.normSq_pos.mpr hw
  have hρ0 : 0 < ρ := by
    have := Complex.normSq_nonneg z₁; have := Complex.normSq_nonneg z₂; linarith
  set s : ℝ := Real.log (ρ ^ 3 * N) with hs
  set P : ℝ := calabiF' 2 a s
  set Q : ℝ := calabiF'' 2 a s
  have hP : 0 < P := Fp_pos 2 ha s
  have hQ : 0 < Q := Fpp_pos 2 ha s
  have hr : ((ρ : ℝ) : ℂ) = 1 + star z₁ * z₁ + star z₂ * z₂ := by
    rw [ns_cast, ns_cast, hρ]; push_cast; ring
  rw [cp2_eq]
  refine ⟨E2_herm _ _ _ _ _ _ (star_ofReal' _) (star_ofReal' _) (star_ofReal' _), ?_, ?_⟩
  · rw [E2_det _ _ _ _ _ _ (star_ofReal' _) (star_ofReal' _)]
    have h1 : ((ρ : ℂ) - star z₁ * z₁) * ((ρ : ℂ) - star z₂ * z₂) -
        star z₁ * z₁ * (star z₂ * z₂) = (ρ : ℂ) := by
      rw [hr]; ring
    rw [h1]
    have hPQ : (P : ℂ) ^ 2 * Q = (ρ : ℂ) ^ 3 * N / 3 := by
      have := key_rel ha (ρ ^ 3 * N) (mul_pos (pow_pos hρ0 3) hN0)
      exact_mod_cast this
    have hwN : w * star w = (N : ℂ) := by rw [mul_comm, ns_cast]
    have e : 9 * (P : ℂ) ^ 2 * Q * (w⁻¹ * (star w)⁻¹) * (ρ : ℂ) / (ρ : ℂ) ^ 4 =
        9 * ((P : ℂ) ^ 2 * Q) * (w * star w)⁻¹ * (ρ : ℂ) / (ρ : ℂ) ^ 4 := by
      rw [mul_inv]; ring
    rw [e, hPQ, hwN]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    field_simp
    ring
  · intro v hv
    rw [E2_quad _ _ _ _ _ _ v (star_ofReal' _) (star_ofReal' _) (star_ofReal' _) hr]
    set d := z₁ * star (v 1) - z₂ * star (v 0)
    set c := 3 * z₁ / (ρ : ℂ) * v 0 + 3 * z₂ / (ρ : ℂ) * v 1 + (star w)⁻¹ * v 2 with hc
    have hexp : 3 * (P : ℂ) / (ρ : ℂ) ^ 2 * (star (v 0) * v 0 + star (v 1) * v 1 + star d * d) +
        (Q : ℂ) * star c * c =
        ((3 * P / ρ ^ 2 * (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq d) +
          Q * Complex.normSq c : ℝ) : ℂ) := by
      rw [mul_assoc (Q : ℂ), ns_cast, ns_cast, ns_cast, ns_cast]; push_cast; ring
    rw [hexp, Complex.ofReal_re]
    have hA : 0 ≤ 3 * P / ρ ^ 2 * (Complex.normSq (v 0) + Complex.normSq (v 1) +
        Complex.normSq d) :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by
        have := Complex.normSq_nonneg (v 0); have := Complex.normSq_nonneg (v 1)
        have := Complex.normSq_nonneg d; linarith)
    have hB : 0 ≤ Q * Complex.normSq c := mul_nonneg hQ.le (Complex.normSq_nonneg _)
    by_cases h01 : v 0 = 0 ∧ v 1 = 0
    · have h2 := v_ne hv h01.1 h01.2
      have hc' : c = (star w)⁻¹ * v 2 := by rw [hc, h01.1, h01.2]; ring
      have : 0 < Complex.normSq c := by
        rw [Complex.normSq_pos, hc']
        exact mul_ne_zero (inv_ne_zero (by simpa using hw)) h2
      have : 0 < Q * Complex.normSq c := mul_pos hQ this
      linarith
    · have : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
        rcases not_and_or.mp h01 with h | h
        · have := Complex.normSq_pos.mpr h; have := Complex.normSq_nonneg (v 1); linarith
        · have := Complex.normSq_pos.mpr h; have := Complex.normSq_nonneg (v 0); linarith
      have : 0 < 3 * P / ρ ^ 2 * (Complex.normSq (v 0) + Complex.normSq (v 1) +
          Complex.normSq d) := by
        have := Complex.normSq_nonneg d
        exact mul_pos (div_pos (by linarith) (pow_pos hρ0 2)) (by linarith)
      linarith

lemma part3 : ∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP1CP1Metric a z₁ z₂ w i j) = localCP1CP1Metric a z₁ z₂ w j i) ∧
      (localCP1CP1Metric a z₁ z₂ w).det = (4 / 3 : ℂ) ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3,
          star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j).re) := by
  intro a z₁ z₂ w ha hw
  set ρ₁ : ℝ := 1 + Complex.normSq z₁ with hρ₁
  set ρ₂ : ℝ := 1 + Complex.normSq z₂ with hρ₂
  set N : ℝ := Complex.normSq w with hN
  have hN0 : 0 < N := Complex.normSq_pos.mpr hw
  have hρ₁0 : 0 < ρ₁ := by have := Complex.normSq_nonneg z₁; linarith
  have hρ₂0 : 0 < ρ₂ := by have := Complex.normSq_nonneg z₂; linarith
  set s : ℝ := Real.log (ρ₁ ^ 2 * ρ₂ ^ 2 * N) with hs
  set P : ℝ := calabiF' 2 a s
  set Q : ℝ := calabiF'' 2 a s
  have hP : 0 < P := Fp_pos 2 ha s
  have hQ : 0 < Q := Fpp_pos 2 ha s
  rw [cp11_eq]
  refine ⟨E3_herm _ _ _ _ _ _ _ (star_ofReal' _) (star_ofReal' _) (star_ofReal' _)
    (star_ofReal' _), ?_, ?_⟩
  · rw [E3_det _ _ _ _ _ _ _ (star_ofReal' _) (star_ofReal' _) (star_ofReal' _)]
    have hPQ : (P : ℂ) ^ 2 * Q = (ρ₁ : ℂ) ^ 2 * (ρ₂ : ℂ) ^ 2 * N / 3 := by
      have := key_rel ha (ρ₁ ^ 2 * ρ₂ ^ 2 * N) (mul_pos (mul_pos (pow_pos hρ₁0 2) (pow_pos hρ₂0 2)) hN0)
      exact_mod_cast this
    have hwN : w * star w = (N : ℂ) := by rw [mul_comm, ns_cast]
    have e : 4 * (P : ℂ) ^ 2 * Q * (w⁻¹ * (star w)⁻¹) / ((ρ₁ : ℂ) ^ 2 * (ρ₂ : ℂ) ^ 2) =
        4 * ((P : ℂ) ^ 2 * Q) * (w * star w)⁻¹ / ((ρ₁ : ℂ) ^ 2 * (ρ₂ : ℂ) ^ 2) := by
      rw [mul_inv]; ring
    rw [e, hPQ, hwN]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁0.ne'
    have : (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast hρ₂0.ne'
    field_simp
  · intro v hv
    rw [E3_quad _ _ _ _ _ _ _ v (star_ofReal' _) (star_ofReal' _) (star_ofReal' _)
      (star_ofReal' _)]
    set c := 2 * z₁ / (ρ₁ : ℂ) * v 0 + 2 * z₂ / (ρ₂ : ℂ) * v 1 + (star w)⁻¹ * v 2 with hc
    have hexp : 2 * (P : ℂ) / (ρ₁ : ℂ) ^ 2 * (star (v 0) * v 0) +
        2 * (P : ℂ) / (ρ₂ : ℂ) ^ 2 * (star (v 1) * v 1) + (Q : ℂ) * star c * c =
        ((2 * P / ρ₁ ^ 2 * Complex.normSq (v 0) + 2 * P / ρ₂ ^ 2 * Complex.normSq (v 1) +
          Q * Complex.normSq c : ℝ) : ℂ) := by
      rw [mul_assoc (Q : ℂ), ns_cast, ns_cast, ns_cast]; push_cast; ring
    rw [hexp, Complex.ofReal_re]
    have hA : 0 ≤ 2 * P / ρ₁ ^ 2 * Complex.normSq (v 0) :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (Complex.normSq_nonneg _)
    have hA' : 0 ≤ 2 * P / ρ₂ ^ 2 * Complex.normSq (v 1) :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (Complex.normSq_nonneg _)
    have hB : 0 ≤ Q * Complex.normSq c := mul_nonneg hQ.le (Complex.normSq_nonneg _)
    by_cases h01 : v 0 = 0 ∧ v 1 = 0
    · have h2 := v_ne hv h01.1 h01.2
      have hc' : c = (star w)⁻¹ * v 2 := by rw [hc, h01.1, h01.2]; ring
      have : 0 < Complex.normSq c := by
        rw [Complex.normSq_pos, hc']
        exact mul_ne_zero (inv_ne_zero (by simpa using hw)) h2
      have : 0 < Q * Complex.normSq c := mul_pos hQ this
      linarith
    · rcases not_and_or.mp h01 with h | h
      · have : 0 < 2 * P / ρ₁ ^ 2 * Complex.normSq (v 0) :=
          mul_pos (div_pos (by linarith) (pow_pos hρ₁0 2)) (Complex.normSq_pos.mpr h)
        linarith
      · have : 0 < 2 * P / ρ₂ ^ 2 * Complex.normSq (v 1) :=
          mul_pos (div_pos (by linarith) (pow_pos hρ₂0 2)) (Complex.normSq_pos.mpr h)
        linarith

end OMA.X169B

theorem OMA.solution : type_of% @OMA.S_mo_212089.main :=
  ⟨OMA.X169B.part1, OMA.X169B.part2, OMA.X169B.part3⟩
