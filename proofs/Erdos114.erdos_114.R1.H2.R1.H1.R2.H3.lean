import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2.H3 (large and intermediate critical-value diameters).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H3_Proof

open Polynomial MeasureTheory Set

lemma log_norm_one_sub_exp_mul_integrable_and_integral_zero (v : ℂ) (hv : ‖v‖ = 1) :
    IntegrableOn (fun t : ℝ => Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖)
      (Set.Ioo 0 (2 * Real.pi)) ∧
    ∫ t in Set.Ioo 0 (2 * Real.pi),
      Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ = 0 := by
  have hv0 : v ≠ 0 := by aesop
  have hvinv : ‖v⁻¹‖ = 1 := by simp [hv]
  have hfun : (fun t : ℝ => Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖) =
      (fun t : ℝ => Real.log ‖circleMap 0 1 t - v⁻¹‖) := by
    funext t
    congr 1
    have hcm : circleMap 0 1 t = Complex.exp ((t : ℂ) * Complex.I) := by
      simp [circleMap]
    rw [hcm]
    calc
      ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖
        = ‖-(v * (Complex.exp ((t : ℂ) * Complex.I) - v⁻¹))‖ := by grind
      _ = ‖v‖ * ‖Complex.exp ((t : ℂ) * Complex.I) - v⁻¹‖ := by simp
      _ = ‖Complex.exp ((t : ℂ) * Complex.I) - v⁻¹‖ := by rw [hv, one_mul]
  rw [hfun]
  have hci : CircleIntegrable (fun z : ℂ => Real.log ‖z - v⁻¹‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  have hii : IntervalIntegrable (fun t : ℝ => Real.log ‖circleMap 0 1 t - v⁻¹‖) volume 0
      (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap] using hci
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint : IntegrableOn (fun t : ℝ => Real.log ‖circleMap 0 1 t - v⁻¹‖)
      (Set.Ioo 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).mp hii
  have havg : Real.circleAverage (fun z : ℂ => Real.log ‖z - v⁻¹‖) 0 1 = 0 :=
    circleAverage_log_norm_sub_const₁ hvinv
  have hival : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 t - v⁻¹‖ = 0 := by grind [Real.circleAverage, smul_eq_mul, mul_eq_zero, inv_eq_zero, Real.pi_ne_zero]
  have hset : ∫ t in Set.Ioo 0 (2 * Real.pi), Real.log ‖circleMap 0 1 t - v⁻¹‖ = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hpi]
    exact hival
  exact ⟨hint, hset⟩

lemma deriv_ne_zero_of_monic {G : ℂ[X]} {n : ℕ} (hG : G.Monic) (hdG : G.natDegree = n)
    (hn : 2 ≤ n) : G.derivative ≠ 0 := by
  intro h0
  have hc := congr_arg (fun P : ℂ[X] => P.coeff (n - 1)) h0
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rw [hsub, ← hdG, hG.coeff_natDegree, one_mul] at hc
  rw [hdG] at hc
  have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by aesop
  rw [hcast] at hc
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hn0 hc

lemma exists_max_crit_dist {G : ℂ[X]} {n : ℕ} (hG : G.Monic) (hdG : G.natDegree = n)
    (hn : 2 ≤ n) (u₁ u₂ : ℂ) (hu₁ : G.derivative.IsRoot u₁) (hu₂ : G.derivative.IsRoot u₂) :
    ∃ M : ℝ,
      (∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧ ‖G.eval x - G.eval y‖ = M) ∧
      (∀ x y : ℂ, G.derivative.IsRoot x → G.derivative.IsRoot y → ‖G.eval x - G.eval y‖ ≤ M) := by
  let S : Finset ℂ := G.derivative.roots.toFinset
  have hmem : ∀ z : ℂ, z ∈ S ↔ G.derivative.IsRoot z := by aesop
  have hne : (S ×ˢ S).Nonempty :=
    ⟨(u₁, u₂), Finset.mem_product.mpr ⟨(hmem u₁).mpr hu₁, (hmem u₂).mpr hu₂⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun p : ℂ × ℂ => ‖G.eval p.1 - G.eval p.2‖) hne
  refine ⟨‖G.eval x₀ - G.eval y₀‖, ?_, ?_⟩
  · grind
  · aesop

lemma linear_pow_coeff_top (a b : ℂ) :
    ∀ k : ℕ, ((C a * X + C b) ^ k).coeff k = a ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc,
      Polynomial.coeff_mul_C, mul_comm ((C a * X + C b) ^ k),
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
    have hdeg : ((C a * X + C b) ^ k).natDegree ≤ k := by
      calc
        ((C a * X + C b) ^ k).natDegree
          ≤ k * (C a * X + C b).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := by
            gcongr
            rw [Polynomial.natDegree_add_C]
            exact le_trans Polynomial.natDegree_mul_le (by simp)
        _ = k := mul_one k
    have hzero : ((C a * X + C b) ^ k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [ih, hzero, zero_mul, add_zero, pow_succ, mul_comm]

lemma linear_pow_coeff_sub_one (a b : ℂ) :
    ∀ k : ℕ, 1 ≤ k → ((C a * X + C b) ^ k).coeff (k - 1) = (k : ℂ) * a ^ (k - 1) * b := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      change ((C a * X + C b) ^ (m + 2)).coeff (m + 1) = ((m + 2 : ℕ) : ℂ) * a ^ (m + 1) * b
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        mul_comm ((C a * X + C b) ^ (m + 1)) (C a * X), mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hih
      rw [hih, linear_pow_coeff_top]
      push_cast
      ring

lemma rescale_center_poly {G : ℂ[X]} {n : ℕ} (hG : G.Monic) (hdG : G.natDegree = n)
    (hn : 2 ≤ n) {M : ℝ} (hM : 0 < M)
    (hmax1 : ∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧ ‖G.eval x - G.eval y‖ = M)
    (hmax2 : ∀ x y : ℂ, G.derivative.IsRoot x → G.derivative.IsRoot y → ‖G.eval x - G.eval y‖ ≤ M) :
    let r : ℝ := (M / 2) ^ (1 / (n : ℝ))
    let c : ℂ := -G.coeff (n - 1) / (n : ℂ)
    let H : ℂ[X] := C (((r : ℂ)⁻¹) ^ n) * G.comp (C (r : ℂ) * X + C c)
    0 < r ∧
    r ^ n = M / 2 ∧
    H.Monic ∧
    H.natDegree = n ∧
    H.coeff (n - 1) = 0 ∧
    (∃ x y : ℂ, H.derivative.IsRoot x ∧ H.derivative.IsRoot y ∧ ‖H.eval x - H.eval y‖ = 2) ∧
    (∀ x y : ℂ, H.derivative.IsRoot x → H.derivative.IsRoot y → ‖H.eval x - H.eval y‖ ≤ 2) ∧
    (∀ z : ℂ, H.eval z = ((2 / M : ℝ) : ℂ) * G.eval ((r : ℂ) * z + c)) := by
  intro r c H
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn : r ^ n = M / 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hcoeff_pow : ((r : ℂ)⁻¹) ^ n = ((2 / M : ℝ) : ℂ) := by
    have : ((r : ℂ) ^ n) = ((M / 2 : ℝ) : ℂ) := by
      exact_mod_cast hrn
    rw [inv_pow, this]
    push_cast
    field_simp [hM.ne']
  have heval : ∀ z : ℂ, H.eval z = ((2 / M : ℝ) : ℂ) * G.eval ((r : ℂ) * z + c) := by aesop
  let L : ℂ[X] := C (r : ℂ) * X + C c
  have hLdeg : L.natDegree = 1 := by grind
  have hLlc : L.leadingCoeff = (r : ℂ) := by aesop
  have hcomp_deg : (G.comp L).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdG, hLdeg, mul_one]
  have hcomp_lc : (G.comp L).leadingCoeff = (r : ℂ) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hLdeg]; omega), hG.leadingCoeff, one_mul, hLlc, hdG]
  have hsc0 : ((r : ℂ)⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hrC)
  have hHdeg : H.natDegree = n := by
    dsimp only [H]
    rw [Polynomial.natDegree_C_mul hsc0, hcomp_deg]
  have hHmonic : H.Monic := by
    dsimp only [H, Polynomial.Monic]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hrC)]
  have hHcoeff : H.coeff (n - 1) = 0 := by
    dsimp only [H]
    rw [Polynomial.coeff_C_mul]
    suffices h0 : (G.comp L).coeff (n - 1) = 0 by rw [h0, mul_zero]
    have hGsum : G = ∑ i ∈ Finset.range (n + 1), C (G.coeff i) * X ^ i := by
      rw [← hdG]
      exact G.as_sum_range_C_mul_X_pow
    conv_lhs => rw [hGsum]
    rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    have hsplit : Finset.range (n + 1) =
        insert n (insert (n - 1) (Finset.range (n - 1))) := by
      have h1 : n + 1 = (n - 1 + 1) + 1 := by omega
      rw [h1, Finset.range_add_one, Finset.range_add_one]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2]
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hrest : ∑ i ∈ Finset.range (n - 1), G.coeff i * (L ^ i).coeff (n - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hLi : (L ^ i).natDegree ≤ i := by
          calc
            (L ^ i).natDegree ≤ i * L.natDegree := Polynomial.natDegree_pow_le
            _ = i := by rw [hLdeg, mul_one]
        have h0 : (L ^ i).coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, mul_zero]
      rw [hrest, add_zero]
      have hGn : G.coeff n = 1 := by
        rw [← hdG]
        exact hG.coeff_natDegree
      rw [hGn, one_mul, linear_pow_coeff_sub_one (r : ℂ) c n (by omega),
        linear_pow_coeff_top (r : ℂ) c (n - 1)]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [c]
      field_simp [hnC]
      ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_range]
      omega
  have hderiv_iff : ∀ z : ℂ, H.derivative.IsRoot z ↔ G.derivative.IsRoot ((r : ℂ) * z + c) := by
    intro z
    have hH' : H.derivative = C (((r : ℂ)⁻¹) ^ n) * (G.derivative.comp L * C (r : ℂ)) := by
      dsimp only [H]
      have hL' : L.derivative = C (r : ℂ) := by simp [L]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_comp, hL', mul_comm (C (r : ℂ))]
    simp only [Polynomial.IsRoot, hH', Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, L, Polynomial.eval_add, Polynomial.eval_X, mul_eq_zero]
    constructor
    · intro h
      rcases h with h1 | h2 | h3
      · exact absurd h1 hsc0
      · exact h2
      · exact absurd h3 hrC
    · intro h
      exact Or.inr (Or.inl h)
  have hHmax1 : ∃ x y : ℂ, H.derivative.IsRoot x ∧ H.derivative.IsRoot y ∧
      ‖H.eval x - H.eval y‖ = 2 := by
    obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hmax1
    refine ⟨(x₀ - c) / (r : ℂ), (y₀ - c) / (r : ℂ), ?_, ?_, ?_⟩
    · rw [hderiv_iff]
      have : (r : ℂ) * ((x₀ - c) / (r : ℂ)) + c = x₀ := by grind
      rwa [this]
    · rw [hderiv_iff]
      have : (r : ℂ) * ((y₀ - c) / (r : ℂ)) + c = y₀ := by grind
      rwa [this]
    · rw [heval, heval]
      have hx' : (r : ℂ) * ((x₀ - c) / (r : ℂ)) + c = x₀ := by grind
      have hy' : (r : ℂ) * ((y₀ - c) / (r : ℂ)) + c = y₀ := by grind
      rw [hx', hy', ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        hxy₀]
      field_simp [hM.ne']
  have hHmax2 : ∀ x y : ℂ, H.derivative.IsRoot x → H.derivative.IsRoot y →
      ‖H.eval x - H.eval y‖ ≤ 2 := by
    intro x y hx hy
    rw [heval, heval, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle := hmax2 _ _ ((hderiv_iff x).mp hx) ((hderiv_iff y).mp hy)
    calc
      2 / M * ‖G.eval ((r : ℂ) * x + c) - G.eval ((r : ℂ) * y + c)‖
        ≤ 2 / M * M := by gcongr
      _ = 2 := by field_simp [hM.ne']
  exact ⟨hr, hrn, hHmonic, hHdeg, hHcoeff, hHmax1, hHmax2, heval⟩

lemma D_gt_four_fifths_mul_r {n : ℕ} {G H : ℂ[X]} {t M r : ℝ} {c : ℂ}
    (hr : 0 < r) (hM : 0 < M)
    (heval : ∀ z : ℂ, H.eval z = ((2 / M : ℝ) : ℂ) * G.eval ((r : ℂ) * z + c))
    (hdefH : ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (H.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) :
    (4 / 5 : ℝ) * r <
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) := by
  let ψ : ℝ := -t - Real.pi / 2
  let w₀ : ℂ := -((1 / M : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)
  have hexp_psi : Complex.exp (-(ψ : ℂ) * Complex.I) =
      Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
    have h1 : -(ψ : ℂ) * Complex.I = (t : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
      dsimp only [ψ]
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_comm]
  have him_iff : ∀ z' : ℂ,
      (Complex.exp (-(ψ : ℂ) * Complex.I) * (H.eval z' - w₀)).im = 0 ↔
      (Complex.exp ((t : ℂ) * Complex.I) * G.eval ((r : ℂ) * z' + c)).re = -1 / 2 := by
    intro z'
    have h1 : Complex.exp (-(ψ : ℂ) * Complex.I) * (H.eval z' - w₀) =
        ((2 / M : ℝ) : ℂ) * (Complex.I *
          (Complex.exp ((t : ℂ) * Complex.I) * G.eval ((r : ℂ) * z' + c) + 1 / 2)) := by
      rw [hexp_psi, heval z']
      dsimp only [w₀]
      have hexp_cancel : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        simp
      push_cast
      linear_combination ((1 / (M : ℂ)) * Complex.I) * hexp_cancel
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h2M : (2 / M : ℝ) ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right h2M, Complex.I_mul_im, Complex.add_re]
    have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    constructor <;> intro h <;> linarith
  have hinner : ∀ θ : ℝ,
      (∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) =
      r * (∫ h' : ℝ, ((n : ℝ) -
        (({x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (H.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x' : ℂ) + (h' : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) := by
    intro θ
    let a : ℝ := (c * Complex.exp (-(θ : ℂ) * Complex.I)).re
    let b : ℝ := (c * Complex.exp (-(θ : ℂ) * Complex.I)).im
    have hab : (a : ℂ) + (b : ℂ) * Complex.I = c * Complex.exp (-(θ : ℂ) * Complex.I) :=
      Complex.re_add_im _
    have hncard : ∀ h : ℝ,
        ({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard =
        ({x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (H.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x' : ℂ) + (((h - b) / r : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0}).ncard := by
      intro h
      let S₁ : Set ℝ := {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval (Complex.exp ((θ : ℂ) *
        Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}
      let S₂ : Set ℝ := {x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
        (H.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x' : ℂ) + (((h - b) / r : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0}
      have hcoord : ∀ x' : ℝ,
          (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x' : ℂ) + (((h - b) / r : ℝ) : ℂ) * Complex.I)) + c =
          Complex.exp ((θ : ℂ) * Complex.I) * (((r * x' + a : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        intro x'
        have hexp_th : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]
          simp
        have hc_eq : c = Complex.exp ((θ : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) := by grind
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        rw [hc_eq]
        push_cast
        field_simp [hrC]
        ring
      have himg : (fun x' : ℝ => r * x' + a) '' S₂ = S₁ := by
        ext x
        constructor
        · grind
        · intro hx
          refine ⟨(x - a) / r, ?_, by field_simp [hr.ne']; ring⟩
          change (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (H.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((((x - a) / r : ℝ) : ℂ) + (((h - b) / r : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0
          rw [him_iff, hcoord]
          have hrx : r * ((x - a) / r) + a = x := by field_simp [hr.ne']; ring
          rw [hrx]
          exact hx
      have hinj : Function.Injective (fun x' : ℝ => r * x' + a) := by
        intro u v huv
        have : r * u = r * v := by linarith
        exact mul_left_cancel₀ hr.ne' this
      change S₁.ncard = S₂.ncard
      rw [← himg, Set.ncard_image_of_injective _ hinj]
    simp_rw [hncard]
    let Φ : ℝ → ℝ := fun h' => (n : ℝ) -
      (({x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
        (H.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x' : ℂ) + (h' : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ)
    change (∫ h : ℝ, Φ ((h - b) / r)) = r * ∫ h' : ℝ, Φ h'
    rw [MeasureTheory.integral_sub_right_eq_self (fun u => Φ (u / r)) b,
      MeasureTheory.Measure.integral_comp_div Φ r, smul_eq_mul, abs_of_pos hr]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have hlt := hdefH w₀ ψ
  have hmul := mul_lt_mul_of_pos_right hlt hr
  linarith

lemma bad_t_measure_zero {q : ℂ[X]} {n : ℕ} (hq : q.Monic) (hdq : q.natDegree = n)
    (hn : 2 ≤ n) :
    volume {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      ¬ ∀ x : ℂ, q.derivative.IsRoot x → Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1} = 0 := by
  let S : Finset ℂ := q.derivative.roots.toFinset
  have hsub :
      {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        ¬ ∀ x : ℂ, q.derivative.IsRoot x → Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1} ⊆
      ⋃ x ∈ (S : Set ℂ), {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        Complex.exp ((t : ℂ) * Complex.I) * q.eval x = 1} := by
    intro t ht
    rcases ht with ⟨htI, hnot⟩
    push Not at hnot
    obtain ⟨x, hx, hxeq⟩ := hnot
    have hxS : x ∈ (S : Set ℂ) := by aesop
    exact Set.mem_iUnion₂.mpr ⟨x, hxS, htI, hxeq⟩
  have hfin : (⋃ x ∈ (S : Set ℂ), {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      Complex.exp ((t : ℂ) * Complex.I) * q.eval x = 1}).Finite := by
    apply Set.Finite.biUnion S.finite_toSet
    intro x _
    apply Set.Subsingleton.finite
    intro t₁ ht₁ t₂ ht₂
    have hqx0 : q.eval x ≠ 0 := by grind
    have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
      mul_right_cancel₀ hqx0 (ht₁.2.trans ht₂.2.symm)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hre : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
      have hki : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by simp
      have him2 := congr_arg Complex.im hk
      rw [Complex.add_im, hki] at him2
      simpa using him2
    have hlt1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by grind
    have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by grind
    have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk2 : (k : ℝ) < (1 : ℝ) := by nlinarith
    have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
    have hk2' : k < (1 : ℤ) := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    rw [hk0] at hre
    simpa using hre
  exact measure_mono_null hsub (hfin.measure_zero volume)

lemma left_endpoint_bound (n : ℕ) (hn : 28 ≤ n) :
    128 * (n : ℝ) ^ 2 * (13 / 20 : ℝ) ^ n < 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 * (13 / 20 : ℝ) ≤ (k : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc
      128 * ((k + 1 : ℕ) : ℝ) ^ 2 * (13 / 20 : ℝ) ^ (k + 1)
        = 128 * (((k + 1 : ℕ) : ℝ) ^ 2 * (13 / 20 : ℝ)) * (13 / 20 : ℝ) ^ k := by ring
      _ ≤ 128 * (k : ℝ) ^ 2 * (13 / 20 : ℝ) ^ k := by gcongr
      _ < 1 := ih

lemma right_endpoint_bound (n : ℕ) (hn : 28 ≤ n) :
    (n : ℝ) * (739 / 800 : ℝ) ^ (2 * n) < 1 / 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) : ℝ) * (739 / 800 : ℝ) ^ 2 ≤ (k : ℝ) := by grind
    calc
      ((k + 1 : ℕ) : ℝ) * (739 / 800 : ℝ) ^ (2 * (k + 1))
        = (((k + 1 : ℕ) : ℝ) * (739 / 800 : ℝ) ^ 2) * (739 / 800 : ℝ) ^ (2 * k) := by ring
      _ ≤ (k : ℝ) * (739 / 800 : ℝ) ^ (2 * k) := by gcongr
      _ < 1 / 3 := ih

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H3_Proof

open Polynomial MeasureTheory Set OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H3_Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2.H3 := by
  intro n hn hdef q hq hdq hunit hM F D E hD hE hF hint hlt hEd
  have hn2 : 2 ≤ n := by omega
  have hnR : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨x_init, y_init, hx_init, hy_init, hxy_init⟩ := hM
  obtain ⟨d, ⟨x₁, y₁, hx₁, hy₁, hxy₁⟩, hdmax⟩ :=
    exists_max_crit_dist hq hdq hn2 x_init y_init hx_init hy_init
  have hd_gt : 1 / (64 * (n : ℝ) ^ 2) < d :=
    lt_of_lt_of_le hxy_init (hdmax x_init y_init hx_init hy_init)
  let δ : ℝ := d / 2
  let τ₀ : ℝ := 1 / (128 * (n : ℝ) ^ 2)
  let q₀ : ℝ := 739 / 800
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hδ_gt : τ₀ < δ := by
    dsimp only [δ, τ₀]
    have h2 : (1 : ℝ) / (128 * (n : ℝ) ^ 2) = (1 / (64 * (n : ℝ) ^ 2)) / 2 := by ring
    linarith
  have hδ_pos : 0 < δ := lt_trans hτ₀_pos hδ_gt
  let v : ℂ := q.eval x₁
  let v' : ℂ := q.eval y₁
  have hv_norm : ‖v‖ = 1 := hunit x₁ hx₁
  have hv'_norm : ‖v'‖ = 1 := hunit y₁ hy₁
  have hvv' : ‖v - v'‖ = 2 * δ := by grind
  have hlog_v := log_norm_one_sub_exp_mul_integrable_and_integral_zero v hv_norm
  have hlog_v' := log_norm_one_sub_exp_mul_integrable_and_integral_zero v' hv'_norm
  have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 (2 * Real.pi)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hlv_int : IntegrableOn
      (fun t : ℝ => (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖)
      (Set.Ioo 0 (2 * Real.pi)) :=
    hlog_v.1.const_mul (1 / (n : ℝ))
  have hlv'_int : IntegrableOn
      (fun t : ℝ => (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)
      (Set.Ioo 0 (2 * Real.pi)) :=
    hlog_v'.1.const_mul (1 / (n : ℝ))
  have hsub1_int : IntegrableOn
      (fun t : ℝ => 1 - (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖)
      (Set.Ioo 0 (2 * Real.pi)) :=
    h1_int.sub hlv_int
  let Lfun : ℝ → ℝ := fun t =>
    (4 / 5 : ℝ) * δ ^ (1 / (n : ℝ)) *
      (1 - (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
        (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)
  have hL_int : IntegrableOn Lfun (Set.Ioo 0 (2 * Real.pi)) :=
    (hsub1_int.sub hlv'_int).const_mul _
  have hL_le_D : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))), Lfun t ≤ D t := by
    have hbad := bad_t_measure_zero hq hdq hn2
    have hae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
        ∀ x : ℂ, q.derivative.IsRoot x → Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
      have heq : {t : ℝ | ¬ (t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) →
          ∀ x : ℂ, q.derivative.IsRoot x → Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1)} =
        {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
          ¬ ∀ x : ℂ, q.derivative.IsRoot x → Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1} := by
        ext t
        exact Classical.not_imp
      rw [heq]
      exact hbad
    filter_upwards [hae] with t hgood
    obtain ⟨hG_monic, hG_deg, hG_crit⟩ := hF t hgood
    obtain ⟨u₁, hu₁, hGu₁⟩ := hG_crit x₁ hx₁
    obtain ⟨u₂, hu₂, hGu₂⟩ := hG_crit y₁ hy₁
    obtain ⟨M, hMmax1, hMmax2⟩ := exists_max_crit_dist hG_monic hG_deg hn2 u₁ u₂ hu₁ hu₂
    have h1v : 1 - Complex.exp ((t : ℂ) * Complex.I) * v ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hgood x₁ hx₁))
    have h1v' : 1 - Complex.exp ((t : ℂ) * Complex.I) * v' ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hgood y₁ hy₁))
    have hnorm1v : 0 < ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ := norm_pos_iff.mpr h1v
    have hnorm1v' : 0 < ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖ := norm_pos_iff.mpr h1v'
    have hdiff : (F t).eval u₁ - (F t).eval u₂ =
        (v - v') / ((1 - Complex.exp ((t : ℂ) * Complex.I) * v) *
          (1 - Complex.exp ((t : ℂ) * Complex.I) * v')) := by
      rw [hGu₁, hGu₂]
      change v / (1 - Complex.exp ((t : ℂ) * Complex.I) * v) -
        v' / (1 - Complex.exp ((t : ℂ) * Complex.I) * v') = _
      rw [div_sub_div v v' h1v h1v']
      congr 1
      ring
    have hM_ge : 2 * δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
        ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖) ≤ M := by
      have h1 := hMmax2 u₁ u₂ hu₁ hu₂
      rw [hdiff, norm_div, norm_mul, hvv'] at h1
      exact h1
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
    obtain ⟨hr, _, hH_monic, hH_deg, hH_coeff, hH_max1, hH_max2, hH_eval⟩ :=
      rescale_center_poly hG_monic hG_deg hn2 hM_pos hMmax1 hMmax2
    have hDt_gt := D_gt_four_fifths_mul_r (t := t) hr hM_pos hH_eval
      (hdef _ hH_monic hH_deg hH_coeff hH_max1 hH_max2)
    rw [← hD t] at hDt_gt
    have hhalf_ge : δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
        ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖) ≤ M / 2 := by
      have h2 : 2 * δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
          ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖) =
          2 * (δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
          ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)) := by ring
      linarith only [hM_ge, h2]
    have hden_eq : (δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
        ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)) ^ (1 / (n : ℝ)) =
        δ ^ (1 / (n : ℝ)) * Real.exp (-(1 / (n : ℝ)) *
          Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
          (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖) := by
      rw [Real.div_rpow hδ_pos.le (by positivity),
        Real.mul_rpow hnorm1v.le hnorm1v'.le,
        Real.rpow_def_of_pos hnorm1v, Real.rpow_def_of_pos hnorm1v',
        div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      congr 2
      ring
    have hexp_ge : 1 - (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
        (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖ ≤
        Real.exp (-(1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
          (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖) := by
      have := Real.add_one_le_exp (-(1 / (n : ℝ)) *
        Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
        (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)
      linarith
    have hL_le_r : Lfun t ≤ (4 / 5 : ℝ) * (M / 2) ^ (1 / (n : ℝ)) := by
      dsimp only [Lfun]
      calc
        (4 / 5 : ℝ) * δ ^ (1 / (n : ℝ)) *
            (1 - (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
              (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)
          ≤ (4 / 5 : ℝ) * (δ ^ (1 / (n : ℝ)) * Real.exp (-(1 / (n : ℝ)) *
              Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ -
              (1 / (n : ℝ)) * Real.log ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)) := by
              rw [mul_assoc]
              gcongr
        _ = (4 / 5 : ℝ) * (δ / (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v‖ *
              ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v'‖)) ^ (1 / (n : ℝ)) := by
              rw [← hden_eq]
        _ ≤ (4 / 5 : ℝ) * (M / 2) ^ (1 / (n : ℝ)) := by gcongr
    exact le_trans hL_le_r hDt_gt.le
  have hmean_ge : (4 / 5 : ℝ) * δ ^ (1 / (n : ℝ)) ≤
      (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t := by
    have hmono := MeasureTheory.integral_mono_ae hL_int hint hL_le_D
    have hLint_val : ∫ t in Set.Ioo 0 (2 * Real.pi), Lfun t =
        (2 * Real.pi) * ((4 / 5 : ℝ) * δ ^ (1 / (n : ℝ))) := by
      dsimp only [Lfun]
      have hvol : (volume (Set.Ioo (0 : ℝ) (2 * Real.pi))).toReal = 2 * Real.pi := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub hsub1_int hlv'_int,
        MeasureTheory.integral_sub h1_int hlv_int,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hlog_v.2, hlog_v'.2, mul_zero, sub_zero, sub_zero,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hvol]
      ring
    rw [hLint_val] at hmono
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc
      (4 / 5 : ℝ) * δ ^ (1 / (n : ℝ))
        = (1 / (2 * Real.pi)) * ((2 * Real.pi) * ((4 / 5 : ℝ) * δ ^ (1 / (n : ℝ)))) := by grind
      _ ≤ (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t := by gcongr
  by_cases hbig : q₀ ^ n ≤ δ
  · have hrpow_ge : q₀ ≤ δ ^ (1 / (n : ℝ)) := by
      have h1 : (q₀ ^ n) ^ (1 / (n : ℝ)) ≤ δ ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbig (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
      exact h1
    have hmean_big : (739 / 1000 : ℝ) ≤ (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t := by
      have : (4 / 5 : ℝ) * q₀ = 739 / 1000 := by grind
      linarith [mul_le_mul_of_nonneg_left hrpow_ge (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
    linarith only [hE, hlt, hmean_big]
  · push Not at hbig
    have hq0_lt : q₀ ^ n < 1 / 9 := by
      have hpow_le : q₀ ^ n ≤ q₀ ^ 28 :=
        pow_le_pow_of_le_one (by dsimp only [q₀]; norm_num) (by dsimp only [q₀]; norm_num) hn
      have h28 : q₀ ^ 28 < 1 / 9 := by grind
      exact lt_of_le_of_lt hpow_le h28
    have hd_lt : d < 2 / 9 := by
      have : δ < 1 / 9 := lt_trans hbig hq0_lt
      dsimp only [δ] at this
      linarith
    have hE_ge : (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt ((n : ℝ) / Real.pi) * δ) - 1 / 16) ≤ E :=
      hEd d ⟨x₁, y₁, hx₁, hy₁, hxy₁⟩ hdmax hd_lt
    let g : ℝ → ℝ := fun t =>
      (4 / 5 : ℝ) * t ^ (1 / (n : ℝ)) +
        (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt ((n : ℝ) / Real.pi) * t) - 1 / 16)
    have hg_lt : g δ < 739 / 1000 := by
      dsimp only [g]
      linarith only [hE_ge, hmean_ge, hlt]
    have hg_left : (739 / 1000 : ℝ) < g τ₀ := by
      have hτ_rpow : (13 / 20 : ℝ) < τ₀ ^ (1 / (n : ℝ)) := by
        have h1 := left_endpoint_bound n hn
        have h2 : (13 / 20 : ℝ) ^ n < τ₀ := by
          dsimp only [τ₀]
          rw [lt_div_iff₀ (by positivity)]
          linarith only [h1]
        have h3 : ((13 / 20 : ℝ) ^ n) ^ (1 / (n : ℝ)) < τ₀ ^ (1 / (n : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) h2 (by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h3
        exact h3
      have hsqrt_left : Real.sqrt ((n : ℝ) / Real.pi) * τ₀ < 1 / 120 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsq : (Real.sqrt ((n : ℝ) / Real.pi) * τ₀) ^ 2 < (1 / 120 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          dsimp only [τ₀]
          have h1 : (n : ℝ) / Real.pi * (1 / (128 * (n : ℝ) ^ 2)) ^ 2 =
              1 / (Real.pi * 16384 * (n : ℝ) ^ 3) := by
            field_simp [Real.pi_ne_zero, hn_pos.ne']
            ring
          rw [h1]
          have hden : (14400 : ℝ) < Real.pi * 16384 * (n : ℝ) ^ 3 := by
            have hn3 : (28 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
            nlinarith only [hpi3, hn3]
          rw [div_lt_iff₀ (by positivity)]
          linarith only [hden]
        nlinarith only [hsq, Real.sqrt_nonneg ((n : ℝ) / Real.pi), hτ₀_pos]
      dsimp only [g]
      linarith only [hτ_rpow, hsqrt_left]
    have hg_right : (739 / 1000 : ℝ) < g (q₀ ^ n) := by
      have hq_rpow : (q₀ ^ n) ^ (1 / (n : ℝ)) = q₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      have hsqrt_right : Real.sqrt ((n : ℝ) / Real.pi) * q₀ ^ n < 1 / 3 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hrb := right_endpoint_bound n hn
        have hsq : (Real.sqrt ((n : ℝ) / Real.pi) * q₀ ^ n) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2]
          have hdiv : (n : ℝ) / Real.pi * q₀ ^ (2 * n) < (n : ℝ) / 3 * q₀ ^ (2 * n) := by
            gcongr
          calc
            (n : ℝ) / Real.pi * q₀ ^ (2 * n)
              < (n : ℝ) / 3 * q₀ ^ (2 * n) := hdiv
            _ = (1 / 3 : ℝ) * ((n : ℝ) * q₀ ^ (2 * n)) := by ring
            _ < (1 / 3 : ℝ) * (1 / 3 : ℝ) := by gcongr
            _ = (1 / 3 : ℝ) ^ 2 := by ring
        nlinarith only [hsq, Real.sqrt_nonneg ((n : ℝ) / Real.pi), show (0 : ℝ) < q₀ ^ n by positivity]
      dsimp only [g]
      rw [hq_rpow]
      dsimp only [q₀]
      linarith only [hsqrt_right]
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (1 / (n : ℝ))) :=
      Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ (by linarith only [hnR]) (by positivity))
    let w : ℝ := (δ - τ₀) / (q₀ ^ n - τ₀)
    have hden_pos : 0 < q₀ ^ n - τ₀ := by grind
    have hw0 : 0 ≤ w := div_nonneg (by linarith only [hδ_gt]) hden_pos.le
    have hw1 : 0 ≤ 1 - w := by
      dsimp only [w]
      rw [sub_nonneg, div_le_one hden_pos]
      linarith only [hbig]
    have hcomb : (1 - w) * τ₀ + w * q₀ ^ n = δ := by
      dsimp only [w]
      field_simp [hden_pos.ne']
      ring
    have hqn_nonneg : (0 : ℝ) ≤ q₀ ^ n := by positivity
    have hrpow_conc : (1 - w) * τ₀ ^ (1 / (n : ℝ)) + w * (q₀ ^ n) ^ (1 / (n : ℝ)) ≤
        δ ^ (1 / (n : ℝ)) := by
      have h := hconc.2 (Set.mem_Ici.mpr hτ₀_pos.le) (Set.mem_Ici.mpr hqn_nonneg) hw1 hw0 (by ring)
      simpa [smul_eq_mul, hcomb] using h
    have hg_comb : (1 - w) * g τ₀ + w * g (q₀ ^ n) ≤ g δ := by
      dsimp only [g]
      have hlin : (1 - w) * ((4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt ((n : ℝ) / Real.pi) * τ₀) - 1 / 16)) +
          w * ((4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt ((n : ℝ) / Real.pi) * q₀ ^ n) - 1 / 16)) =
          (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt ((n : ℝ) / Real.pi) * δ) - 1 / 16) := by
        linear_combination -(2 / 3 : ℝ) * Real.sqrt ((n : ℝ) / Real.pi) * hcomb
      linarith only [hlin, mul_le_mul_of_nonneg_left hrpow_conc (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
    have hcomb_gt : (739 / 1000 : ℝ) < (1 - w) * g τ₀ + w * g (q₀ ^ n) := by
      have hmin1 := mul_le_mul_of_nonneg_left (min_le_left (g τ₀) (g (q₀ ^ n))) hw1
      have hmin2 := mul_le_mul_of_nonneg_left (min_le_right (g τ₀) (g (q₀ ^ n))) hw0
      have hmin_gt : (739 / 1000 : ℝ) < min (g τ₀) (g (q₀ ^ n)) := lt_min hg_left hg_right
      linarith only [hmin1, hmin2, hmin_gt]
    exact lt_irrefl _ (lt_of_lt_of_le hcomb_gt (le_trans hg_comb hg_lt.le))
