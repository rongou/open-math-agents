import OMAReductions.R_aist_complex_grothendieck_constant_R2

/-!
Credit: @bigdegenenergy

Proof of `OMA.R_aist_complex_grothendieck_constant_R2.H1`:
Every `2 × n` complex matrix satisfies the complex Grothendieck inequality
with constant `6 / 5` across all Hilbert dimensions `d`.
-/

open scoped BigOperators

namespace OMA.P_aist_complex_grothendieck_constant_R2_H1

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma norm_inner_le_one {d : ℕ} (x y : Fin d → ℂ)
    (hx : ∑ k, ‖x k‖ ^ 2 = 1) (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 1 := by
  have h2 : 2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 2 := by
    calc
      2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖
          ≤ 2 * ∑ k, ‖starRingEnd ℂ (x k) * y k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ = ∑ k, (2 * (‖x k‖ * ‖y k‖)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_conj]
      _ ≤ ∑ k, (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
      _ = (∑ k, ‖x k‖ ^ 2) + ∑ k, ‖y k‖ ^ 2 := Finset.sum_add_distrib
      _ = 2 := by rw [hx, hy]; norm_num
  linarith

private lemma norm_inner_le_sqrt_sq_norm {d : ℕ} (v y : Fin d → ℂ)
    (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    ‖∑ k, starRingEnd ℂ (v k) * y k‖ ≤ Real.sqrt (∑ k, ‖v k‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖∑ k, starRingEnd ℂ (v k) * y k‖ ≤ ∑ k, ‖v k‖ * ‖y k‖ := by
    calc
      ‖∑ k, starRingEnd ℂ (v k) * y k‖
          ≤ ∑ k, ‖starRingEnd ℂ (v k) * y k‖ := norm_sum_le _ _
      _ = ∑ k, ‖v k‖ * ‖y k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_conj]
  have hsq : ‖∑ k, starRingEnd ℂ (v k) * y k‖ ^ 2 ≤ (∑ k, ‖v k‖ * ‖y k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun k => ‖v k‖) (fun k => ‖y k‖)
  rw [hy, mul_one] at hcs
  exact hsq.trans hcs

private lemma exists_unimodular_eq_sum_norm {n : ℕ} (c : Fin n → ℂ) :
    ∃ t : Fin n → ℂ, (∀ j, ‖t j‖ = 1) ∧
      ∑ j, ‖c j‖ = ‖∑ j, c j * t j‖ := by
  let t : Fin n → ℂ := fun j =>
    if c j = 0 then 1 else starRingEnd ℂ (c j) / ((‖c j‖ : ℝ) : ℂ)
  refine ⟨t, ?_, ?_⟩
  · intro j
    dsimp only [t]
    split_ifs with h
    · simp
    · have hne : ‖c j‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self hne]
  · have hct : ∀ j, c j * t j = ((‖c j‖ : ℝ) : ℂ) := by
      intro j
      dsimp only [t]
      split_ifs with h
      · simp [h]
      · have hne : ((‖c j‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
        have hmul : c j * starRingEnd ℂ (c j) = ((‖c j‖ : ℝ) : ℂ) * ((‖c j‖ : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
        rw [mul_div_assoc', hmul, mul_div_cancel_right₀ _ hne]
    simp_rw [hct]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

private lemma pointwise_four_point_bound (A B : ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * r * (A * starRingEnd ℂ B).re) ≤
      (6 / 5 : ℝ) * (((1 + r) / 4) * ‖A + B‖ + (1 / 4) * ‖A + Complex.I * B‖ +
        ((1 - r) / 4) * ‖A - B‖ + (1 / 4) * ‖A - Complex.I * B‖) := by
  let p : ℝ := ‖A + B‖
  let q : ℝ := ‖A - B‖
  let u : ℝ := ‖A + Complex.I * B‖
  let v : ℝ := ‖A - Complex.I * B‖
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hp2 : p ^ 2 = (A.re + B.re) ^ 2 + (A.im + B.im) ^ 2 := by
    dsimp only [p]
    rw [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im]
  have hq2 : q ^ 2 = (A.re - B.re) ^ 2 + (A.im - B.im) ^ 2 := by
    dsimp only [q]
    rw [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im]
  have hu2 : u ^ 2 = (A.re - B.im) ^ 2 + (A.im + B.re) ^ 2 := by
    dsimp only [u]
    rw [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hv2 : v ^ 2 = (A.re + B.im) ^ 2 + (A.im - B.re) ^ 2 := by
    dsimp only [v]
    rw [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hA2 : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := norm_sq_eq_re_sq_add_im_sq A
  have hB2 : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := norm_sq_eq_re_sq_add_im_sq B
  have hAB : (A * starRingEnd ℂ B).re = A.re * B.re + A.im * B.im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hrad : ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * r * (A * starRingEnd ℂ B).re =
      ((1 + r) / 2) * p ^ 2 + ((1 - r) / 2) * q ^ 2 := by
    rw [hA2, hB2, hAB, hp2, hq2]
    ring
  have huv_sum : u ^ 2 + v ^ 2 = p ^ 2 + q ^ 2 := by
    rw [hu2, hv2, hp2, hq2]
    ring
  have huv_prod : (2 * u * v) ^ 2 - (p ^ 2 - q ^ 2) ^ 2 =
      4 * (A.re ^ 2 + A.im ^ 2 - B.re ^ 2 - B.im ^ 2) ^ 2 := by
    have h4 : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [h4, hu2, hv2, hp2, hq2]
    ring
  have huv_ge_pq : p ^ 2 - q ^ 2 ≤ 2 * u * v := by
    have hsq : 0 ≤ 4 * (A.re ^ 2 + A.im ^ 2 - B.re ^ 2 - B.im ^ 2) ^ 2 := by positivity
    have h1 : (p ^ 2 - q ^ 2) ^ 2 ≤ (2 * u * v) ^ 2 := by linarith only [huv_prod, hsq]
    have huv0 : 0 ≤ 2 * u * v := by positivity
    nlinarith only [h1, huv0]
  have huv_ge_qp : q ^ 2 - p ^ 2 ≤ 2 * u * v := by
    have hsq : 0 ≤ 4 * (A.re ^ 2 + A.im ^ 2 - B.re ^ 2 - B.im ^ 2) ^ 2 := by positivity
    have h1 : (q ^ 2 - p ^ 2) ^ 2 ≤ (2 * u * v) ^ 2 := by
      have heq : (q ^ 2 - p ^ 2) ^ 2 = (p ^ 2 - q ^ 2) ^ 2 := by ring
      linarith only [heq, huv_prod, hsq]
    have huv0 : 0 ≤ 2 * u * v := by positivity
    nlinarith only [h1, huv0]
  have huv_ge_p : (7 / 5 : ℝ) * p ≤ u + v := by
    have h2p : 2 * p ^ 2 ≤ (u + v) ^ 2 := by
      have hexp : (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by ring
      linarith only [hexp, huv_sum, huv_ge_pq]
    have hsq : ((7 / 5 : ℝ) * p) ^ 2 ≤ (u + v) ^ 2 := by
      have h49 : ((7 / 5 : ℝ) * p) ^ 2 = (49 / 25 : ℝ) * p ^ 2 := by ring
      have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
      linarith only [h2p, h49, hp2_nn]
    nlinarith only [hsq, hp0, hu0, hv0]
  have huv_ge_q : (7 / 5 : ℝ) * q ≤ u + v := by
    have h2q : 2 * q ^ 2 ≤ (u + v) ^ 2 := by
      have hexp : (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by ring
      linarith only [hexp, huv_sum, huv_ge_qp]
    have hsq : ((7 / 5 : ℝ) * q) ^ 2 ≤ (u + v) ^ 2 := by
      have h49 : ((7 / 5 : ℝ) * q) ^ 2 = (49 / 25 : ℝ) * q ^ 2 := by ring
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      linarith only [h2q, h49, hq2_nn]
    nlinarith only [hsq, hq0, hu0, hv0]
  rw [hrad]
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · have h1r : 0 ≤ (1 + r) / 4 := by linarith only [hr0]
    have h2r : 0 ≤ (1 - r) / 4 := by linarith only [hr1]
    positivity
  · rcases le_total q p with hqp | hpq
    · have h_rhs_ge :
          (6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * p) ≤
            (6 / 5 : ℝ) * (((1 + r) / 4) * p + (1 / 4) * u + ((1 - r) / 4) * q + (1 / 4) * v) := by
        linarith only [huv_ge_p]
      have h_sq_le :
          ((1 + r) / 2) * p ^ 2 + ((1 - r) / 2) * q ^ 2 ≤
            ((6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * p)) ^ 2 := by
        let d : ℝ := p - q
        have hd0 : 0 ≤ d := sub_nonneg.mpr hqp
        have hp_eq : p = q + d := by dsimp only [d]; ring
        have hc_dd : 0 ≤ 450 * r ^ 2 - 340 * r + 92 := by
          have h9 : 9 * (450 * r ^ 2 - 340 * r + 92) = 2 * (45 * r - 17) ^ 2 + 250 := by ring
          have hs : 0 ≤ (45 * r - 17) ^ 2 := sq_nonneg _
          linarith only [h9, hs]
        have hc_dq : 0 ≤ 2344 - 1940 * r := by linarith only [hr1]
        have hpoly : 0 ≤ (450 * r ^ 2 - 340 * r + 92) * d ^ 2 +
            (2344 - 1940 * r) * d * q + 202 * q ^ 2 := by
          have h1 : 0 ≤ (450 * r ^ 2 - 340 * r + 92) * d ^ 2 := mul_nonneg hc_dd (sq_nonneg d)
          have h2 : 0 ≤ (2344 - 1940 * r) * d * q := mul_nonneg (mul_nonneg hc_dq hd0) hq0
          have h3 : 0 ≤ 202 * q ^ 2 := by positivity
          linarith only [h1, h2, h3]
        have hid :
            5000 * (((6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * p)) ^ 2 -
              (((1 + r) / 2) * p ^ 2 + ((1 - r) / 2) * q ^ 2)) =
              (450 * r ^ 2 - 340 * r + 92) * d ^ 2 + (2344 - 1940 * r) * d * q + 202 * q ^ 2 := by
          rw [hp_eq]
          ring
        linarith only [hpoly, hid]
      have h_nonneg : 0 ≤ (6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * p) := by
        have h1r : 0 ≤ (1 + r) / 4 := by linarith only [hr0]
        have h2r : 0 ≤ (1 - r) / 4 := by linarith only [hr1]
        positivity
      exact h_sq_le.trans (pow_le_pow_left₀ h_nonneg h_rhs_ge 2)
    · have h_rhs_ge :
          (6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * q) ≤
            (6 / 5 : ℝ) * (((1 + r) / 4) * p + (1 / 4) * u + ((1 - r) / 4) * q + (1 / 4) * v) := by
        linarith only [huv_ge_q]
      have h_sq_le :
          ((1 + r) / 2) * p ^ 2 + ((1 - r) / 2) * q ^ 2 ≤
            ((6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * q)) ^ 2 := by
        let d : ℝ := q - p
        let t : ℝ := 1 - r
        have hd0 : 0 ≤ d := sub_nonneg.mpr hpq
        have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hr0]
        have hq_eq : q = p + d := by dsimp only [d]; ring
        have hr_eq : r = 1 - t := by dsimp only [t]; ring
        have hc_dd : 0 ≤ 450 * t ^ 2 - 1240 * t + 882 := by
          have h9 : 9 * (450 * t ^ 2 - 1240 * t + 882) = 2 * (45 * t - 62) ^ 2 + 250 := by ring
          have hs : 0 ≤ (45 * t - 62) ^ 2 := sq_nonneg _
          linarith only [h9, hs]
        have hc_dp : 0 ≤ 4284 - 1940 * t := by linarith only [ht1]
        have hpoly : 0 ≤ (450 * t ^ 2 - 1240 * t + 882) * d ^ 2 +
            (4284 - 1940 * t) * d * p + 202 * p ^ 2 := by
          have h1 : 0 ≤ (450 * t ^ 2 - 1240 * t + 882) * d ^ 2 := mul_nonneg hc_dd (sq_nonneg d)
          have h2 : 0 ≤ (4284 - 1940 * t) * d * p := mul_nonneg (mul_nonneg hc_dp hd0) hp0
          have h3 : 0 ≤ 202 * p ^ 2 := by positivity
          linarith only [h1, h2, h3]
        have hid :
            5000 * (((6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * q)) ^ 2 -
              (((1 + r) / 2) * p ^ 2 + ((1 - r) / 2) * q ^ 2)) =
              (450 * t ^ 2 - 1240 * t + 882) * d ^ 2 + (4284 - 1940 * t) * d * p + 202 * p ^ 2 := by
          rw [hq_eq, hr_eq]
          ring
        linarith only [hpoly, hid]
      have h_nonneg : 0 ≤ (6 / 5 : ℝ) * (((1 + r) / 4) * p + ((1 - r) / 4) * q + (7 / 20) * q) := by
        have h1r : 0 ≤ (1 + r) / 4 := by linarith only [hr0]
        have h2r : 0 ≤ (1 - r) / 4 := by linarith only [hr1]
        positivity
      exact h_sq_le.trans (pow_le_pow_left₀ h_nonneg h_rhs_ge 2)

private lemma weighted_sum_le_four {w₀ w₁ w₂ w₃ S₀ S₁ S₂ S₃ : ℝ}
    (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw3 : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃ ≤ S₀ ∨
      w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃ ≤ S₁ ∨
      w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃ ≤ S₂ ∨
      w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃ ≤ S₃ := by
  let M : ℝ := max (max S₀ S₁) (max S₂ S₃)
  have hM : w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃ ≤ M := by
    have h0 : S₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 : S₁ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : S₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : S₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    calc
      w₀ * S₀ + w₁ * S₁ + w₂ * S₂ + w₃ * S₃
          ≤ w₀ * M + w₁ * M + w₂ * M + w₃ * M := by
            have m0 := mul_le_mul_of_nonneg_left h0 hw0
            have m1 := mul_le_mul_of_nonneg_left h1 hw1
            have m2 := mul_le_mul_of_nonneg_left h2 hw2
            have m3 := mul_le_mul_of_nonneg_left h3 hw3
            linarith
      _ = (w₀ + w₁ + w₂ + w₃) * M := by ring
      _ = M := by rw [hsum, one_mul]
  rcases le_total S₀ S₁ with h01 | h01 <;> rcases le_total S₂ S₃ with h23 | h23
  · rcases le_total S₁ S₃ with h13 | h13
    · right; right; right
      simpa [M, max_eq_right h01, max_eq_right h23, max_eq_right h13] using hM
    · right; left
      simpa [M, max_eq_right h01, max_eq_right h23, max_eq_left h13] using hM
  · rcases le_total S₁ S₂ with h12 | h12
    · right; right; left
      simpa [M, max_eq_right h01, max_eq_left h23, max_eq_right h12] using hM
    · right; left
      simpa [M, max_eq_right h01, max_eq_left h23, max_eq_left h12] using hM
  · rcases le_total S₀ S₃ with h03 | h03
    · right; right; right
      simpa [M, max_eq_left h01, max_eq_right h23, max_eq_right h03] using hM
    · left
      simpa [M, max_eq_left h01, max_eq_right h23, max_eq_left h03] using hM
  · rcases le_total S₀ S₂ with h02 | h02
    · right; right; left
      simpa [M, max_eq_left h01, max_eq_left h23, max_eq_right h02] using hM
    · left
      simpa [M, max_eq_left h01, max_eq_left h23, max_eq_left h02] using hM

end OMA.P_aist_complex_grothendieck_constant_R2_H1

theorem OMA.solution : OMA.R_aist_complex_grothendieck_constant_R2.H1 := by
  intro n d a x y hx hy
  let z : ℂ := ∑ k, starRingEnd ℂ (x 0 k) * x 1 k
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := OMA.P_aist_complex_grothendieck_constant_R2_H1.norm_inner_le_one
    (x 0) (x 1) (hx 0) (hx 1)
  let u : ℂ := if z = 0 then 1 else z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with hz
    · simp
    · have hrne : r ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0, div_self hrne]
  have hru : (r : ℂ) * u = z := by
    dsimp only [u]
    split_ifs with hz
    · simp [r, hz]
    · have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      exact mul_div_cancel₀ z hrne
  let A : Fin n → ℂ := fun j => a 0 j
  let B : Fin n → ℂ := fun j => a 1 j * starRingEnd ℂ u
  have hB_norm : ∀ j, ‖B j‖ = ‖a 1 j‖ := by
    intro j
    dsimp only [B]
    rw [norm_mul, Complex.norm_conj, hu_norm, mul_one]
  have h_term_le : ∀ j : Fin n,
      ‖∑ i : Fin 2, a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k‖ ≤
        Real.sqrt (‖A j‖ ^ 2 + ‖B j‖ ^ 2 + 2 * r * (A j * starRingEnd ℂ (B j)).re) := by
    intro j
    let v : Fin d → ℂ := fun k =>
      starRingEnd ℂ (a 0 j) * x 0 k + starRingEnd ℂ (a 1 j) * x 1 k
    have h_eq :
        (∑ i : Fin 2, a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k) =
          ∑ k : Fin d, starRingEnd ℂ (v k) * y j k := by
      rw [Fin.sum_univ_two]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v]
      rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
      ring
    have hv_sq :
        (∑ k : Fin d, ‖v k‖ ^ 2) =
          ‖A j‖ ^ 2 + ‖B j‖ ^ 2 + 2 * r * (A j * starRingEnd ℂ (B j)).re := by
      have h_each : ∀ k : Fin d,
          ‖v k‖ ^ 2 =
            ‖a 0 j‖ ^ 2 * ‖x 0 k‖ ^ 2 + ‖a 1 j‖ ^ 2 * ‖x 1 k‖ ^ 2 +
              2 * (a 0 j * starRingEnd ℂ (a 1 j) * (starRingEnd ℂ (x 0 k) * x 1 k)).re := by
        intro k
        dsimp only [v]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
        have h1 : Complex.normSq (starRingEnd ℂ (a 0 j) * x 0 k) = ‖a 0 j‖ ^ 2 * ‖x 0 k‖ ^ 2 := by
          rw [map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have h2 : Complex.normSq (starRingEnd ℂ (a 1 j) * x 1 k) = ‖a 1 j‖ ^ 2 * ‖x 1 k‖ ^ 2 := by
          rw [map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have h3 :
            (starRingEnd ℂ (a 0 j) * x 0 k * starRingEnd ℂ (starRingEnd ℂ (a 1 j) * x 1 k)).re =
              (a 0 j * starRingEnd ℂ (a 1 j) * (starRingEnd ℂ (x 0 k) * x 1 k)).re := by
          rw [← Complex.conj_re]
          congr 1
          rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
          ring
        rw [h1, h2, h3]
      simp_rw [h_each, Finset.sum_add_distrib, ← Finset.mul_sum, hx 0, hx 1, mul_one,
        ← Complex.re_sum, ← Finset.mul_sum]
      have hz_eq : a 0 j * starRingEnd ℂ (a 1 j) * z =
          (r : ℂ) * (A j * starRingEnd ℂ (B j)) := by
        rw [← hru]
        dsimp only [A, B]
        rw [map_mul, Complex.conj_conj]
        ring
      have hre_eq :
          (a 0 j * starRingEnd ℂ (a 1 j) * ∑ k, starRingEnd ℂ (x 0 k) * x 1 k).re =
            r * (A j * starRingEnd ℂ (B j)).re := by
        change (a 0 j * starRingEnd ℂ (a 1 j) * z).re = _
        rw [hz_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre_eq, hB_norm j]
      dsimp only [A]
      ring
    rw [h_eq, ← hv_sq]
    exact OMA.P_aist_complex_grothendieck_constant_R2_H1.norm_inner_le_sqrt_sq_norm v (y j) (hy j)
  have h_lhs_le :
      ‖∑ i : Fin 2, ∑ j : Fin n, a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k‖ ≤
        (6 / 5 : ℝ) * (((1 + r) / 4) * (∑ j, ‖A j + B j‖) +
          (1 / 4) * (∑ j, ‖A j + Complex.I * B j‖) +
          ((1 - r) / 4) * (∑ j, ‖A j - B j‖) +
          (1 / 4) * (∑ j, ‖A j - Complex.I * B j‖)) := by
    rw [Finset.sum_comm]
    calc
      ‖∑ j : Fin n, ∑ i : Fin 2, a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k‖
          ≤ ∑ j : Fin n, ‖∑ i : Fin 2, a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin n,
            Real.sqrt (‖A j‖ ^ 2 + ‖B j‖ ^ 2 + 2 * r * (A j * starRingEnd ℂ (B j)).re) :=
            Finset.sum_le_sum fun j _ => h_term_le j
      _ ≤ ∑ j : Fin n,
            ((6 / 5 : ℝ) * (((1 + r) / 4) * ‖A j + B j‖ + (1 / 4) * ‖A j + Complex.I * B j‖ +
              ((1 - r) / 4) * ‖A j - B j‖ + (1 / 4) * ‖A j - Complex.I * B j‖)) :=
            Finset.sum_le_sum fun j _ =>
              OMA.P_aist_complex_grothendieck_constant_R2_H1.pointwise_four_point_bound
                (A j) (B j) r hr0 hr1
      _ = (6 / 5 : ℝ) * (((1 + r) / 4) * (∑ j, ‖A j + B j‖) +
            (1 / 4) * (∑ j, ‖A j + Complex.I * B j‖) +
            ((1 - r) / 4) * (∑ j, ‖A j - B j‖) +
            (1 / 4) * (∑ j, ‖A j - Complex.I * B j‖)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hchoose := OMA.P_aist_complex_grothendieck_constant_R2_H1.weighted_sum_le_four
    (w₀ := (1 + r) / 4) (w₁ := 1 / 4) (w₂ := (1 - r) / 4) (w₃ := 1 / 4)
    (S₀ := ∑ j, ‖A j + B j‖) (S₁ := ∑ j, ‖A j + Complex.I * B j‖)
    (S₂ := ∑ j, ‖A j - B j‖) (S₃ := ∑ j, ‖A j - Complex.I * B j‖)
    (by linarith) (by norm_num) (by linarith) (by norm_num) (by ring)
  have finish : ∀ w : ℂ, ‖w‖ = 1 →
      (∑ j : Fin n, ‖A j + w * B j‖) ≥
        ((1 + r) / 4) * (∑ j, ‖A j + B j‖) +
          (1 / 4) * (∑ j, ‖A j + Complex.I * B j‖) +
          ((1 - r) / 4) * (∑ j, ‖A j - B j‖) +
          (1 / 4) * (∑ j, ‖A j - Complex.I * B j‖) →
      ∃ s : Fin 2 → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
          (6 / 5 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
    intro w hw hge
    let s : Fin 2 → ℂ := fun i => if (i : ℕ) = 0 then 1 else starRingEnd ℂ u * w
    have hs : ∀ i, ‖s i‖ = 1 := by
      intro i
      fin_cases i
      · simp [s]
      · simp [s, hu_norm, hw]
    let c : Fin n → ℂ := fun j => A j + w * B j
    rcases OMA.P_aist_complex_grothendieck_constant_R2_H1.exists_unimodular_eq_sum_norm c with
      ⟨t, ht, hsum⟩
    refine ⟨s, t, hs, ht, ?_⟩
    have hrhs : (∑ i : Fin 2, ∑ j : Fin n, a i j * s i * t j) = ∑ j : Fin n, c j * t j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two]
      dsimp only [s, c, A, B]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      ring
    rw [hrhs, ← hsum]
    exact h_lhs_le.trans (mul_le_mul_of_nonneg_left hge (by norm_num))
  rcases hchoose with h0 | h1 | h2 | h3
  · refine finish 1 (by simp) ?_
    simpa [one_mul] using h0
  · refine finish Complex.I (by simp) h1
  · refine finish (-1) (by simp) ?_
    simpa [neg_one_mul, sub_eq_add_neg] using h2
  · refine finish (-Complex.I) (by simp) ?_
    simpa [neg_mul, sub_eq_add_neg] using h3
