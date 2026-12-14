import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1.H1:
elementary unit-circle short-arc geometry via Cayley transform and rigid-motion invariance
of lemniscateLength.
-/

namespace Erdos114ShortArcH1

open Polynomial MeasureTheory Set

private lemma exists_nth_root {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℂ, w ^ n = z ∧ w ≠ 0 := by
  refine ⟨Complex.exp (Complex.log z / (n : ℂ)), ?_, Complex.exp_ne_zero _⟩
  rw [← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_cancel₀ _ hn']
  exact Complex.exp_log hz

private lemma exists_unit_nth_root {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ u : ℂ, u ^ n = z ∧ ‖u‖ = 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  obtain ⟨u, hun, _⟩ := exists_nth_root hz0 hn
  refine ⟨u, hun, ?_⟩
  have h1 : ‖u‖ ^ n = (1 : ℝ) ^ n := by
    rw [← norm_pow, hun, hz, one_pow]
  exact (pow_left_inj₀ (norm_nonneg u) zero_le_one hn).mp h1

private lemma re_sq_add_im_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w.re ^ 2 + w.im ^ 2 = 1 := by
  have hsq := Complex.normSq_eq_norm_sq w
  rw [hw, one_pow, Complex.normSq_apply] at hsq
  nlinarith

private lemma cayley_unit_circle {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 < 1 + w.re)
    {τ : ℝ} (hτ : 0 < τ) :
    let r : ℝ := (w.im / (1 + w.re)) / τ
    (w - 1) / (2 * Complex.I * (τ : ℂ)) = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
  intro r
  have h2Iτ : (2 : ℂ) * Complex.I * (τ : ℂ) ≠ 0 := by
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτc
  have hden : (1 : ℂ) - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := by
    intro h
    have h0 := congr_arg Complex.re h
    simp at h0
  rw [div_eq_div_iff h2Iτ hden]
  have hnorm : w.re ^ 2 + w.im ^ 2 = 1 := re_sq_add_im_sq_of_norm_eq_one hw
  have hτr : τ * r = w.im / (1 + w.re) := by
    dsimp [r]
    exact mul_div_cancel₀ _ (ne_of_gt hτ)
  have hre_ne : (1 : ℝ) + w.re ≠ 0 := ne_of_gt hre
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.mul_im,
      Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    have hmul : w.im * (τ * r) = 1 - w.re := by
      rw [hτr]
      field_simp [hre_ne]
      nlinarith
    nlinarith
  · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    have hmul : (1 + w.re) * (τ * r) = w.im := by
      rw [hτr]
      exact mul_div_cancel₀ _ hre_ne
    nlinarith

private lemma short_arc_bounds {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb_small : b ≤ 1 / 100)
    (hab : a ^ 2 + b ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (h1 : (x - a) ^ 2 + (y - b) ^ 2 ≤ (2 * b) ^ 2)
    (h2 : (x - a) ^ 2 + (y + b) ^ 2 ≤ (2 * b) ^ 2) :
    a ≤ x ∧ |y| ≤ b := by
  have hc1 : a ^ 2 - b ^ 2 ≤ a * x + b * y := by nlinarith
  have hc2 : a ^ 2 - b ^ 2 ≤ a * x - b * y := by nlinarith
  have hc_abs : a ^ 2 - b ^ 2 ≤ a * x - b * |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact hc2
    · rw [abs_of_nonpos hy]; linarith
  have hpos_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hx_pos : 0 < x := by
    have : 0 < a * x := by nlinarith [abs_nonneg y]
    nlinarith
  have hax : a ≤ x := by
    by_contra hlt
    push Not at hlt
    have hsq : b ^ 2 < |y| ^ 2 := by
      rw [sq_abs]
      nlinarith
    have hby : b < |y| := by
      nlinarith [abs_nonneg y]
    nlinarith
  have hyb : |y| ≤ b := by
    have hsq : |y| ^ 2 ≤ b ^ 2 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg y]
  exact ⟨hax, hyb⟩

private lemma cayley_from_short_arc {a b τ : ℝ} {w wp wm : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hb_small : b ≤ 1 / 100)
    (hab : a ^ 2 + b ^ 2 = 1) (hτ_def : τ = b / (1 + a))
    (hw : ‖w‖ = 1)
    (hwp_re : wp.re = a) (hwp_im : wp.im = b)
    (hwm_re : wm.re = a) (hwm_im : wm.im = -b)
    (h1 : ‖w - wp‖ ≤ 2 * b) (h2 : ‖w - wm‖ ≤ 2 * b) :
    ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      (w - 1) / (2 * Complex.I * (τ : ℂ)) = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
  have hxy : w.re ^ 2 + w.im ^ 2 = 1 := re_sq_add_im_sq_of_norm_eq_one hw
  have h1_sq : (w.re - a) ^ 2 + (w.im - b) ^ 2 ≤ (2 * b) ^ 2 := by
    have hsq := Complex.normSq_eq_norm_sq (w - wp)
    rw [Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hwp_re, hwp_im] at hsq
    nlinarith [norm_nonneg (w - wp)]
  have h2_sq : (w.re - a) ^ 2 + (w.im + b) ^ 2 ≤ (2 * b) ^ 2 := by
    have hsq := Complex.normSq_eq_norm_sq (w - wm)
    rw [Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hwm_re, hwm_im, sub_neg_eq_add] at hsq
    nlinarith [norm_nonneg (w - wm)]
  obtain ⟨hax, hyb⟩ := short_arc_bounds ha hb hb_small hab hxy h1_sq h2_sq
  have hre_pos : 0 < 1 + w.re := by linarith
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hb (by linarith)
  refine ⟨(w.im / (1 + w.re)) / τ, ?_, cayley_unit_circle hw hre_pos hτ_pos⟩
  have habs : |(w.im / (1 + w.re)) / τ| ≤ 1 := by
    rw [abs_div, abs_of_pos hτ_pos, div_le_one hτ_pos]
    rw [abs_div, abs_of_pos hre_pos, hτ_def]
    rw [div_le_div_iff₀ hre_pos (by linarith)]
    nlinarith
  exact abs_le.mp habs

private lemma linear_natDegree {a c : ℂ} (ha : a ≠ 0) :
    (C a * X + C c).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := by
    rw [natDegree_C_mul ha, natDegree_X]
  have h2 : (C c).natDegree < (C a * X).natDegree := by
    rw [natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma linear_leadingCoeff {a c : ℂ} (ha : a ≠ 0) :
    (C a * X + C c).leadingCoeff = a := by
  have h1 : (C a * X).natDegree = 1 := by
    rw [natDegree_C_mul ha, natDegree_X]
  have h2 : (C c).natDegree < (C a * X).natDegree := by
    rw [natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree h2)]
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

private lemma linear_pow_natDegree {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).natDegree = m := by
  rw [natDegree_pow, linear_natDegree ha, mul_one]

private lemma linear_pow_leadingCoeff {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).leadingCoeff = a ^ m := by
  rw [leadingCoeff_pow, linear_leadingCoeff ha]

private lemma linear_pow_coeff_top {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).coeff m = a ^ m := by
  have h := linear_pow_leadingCoeff (c := c) ha m
  rw [leadingCoeff, linear_pow_natDegree ha m] at h
  exact h

private lemma linear_pow_coeff_pred {a c : ℂ} (ha : a ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → ((C a * X + C c) ^ m).coeff (m - 1) = (m : ℂ) * a ^ (m - 1) * c := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ j =>
      have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have ih' := ih hk
      simp only [Nat.add_sub_cancel] at ih'
      change ((C a * X + C c) ^ (j + 2)).coeff (j + 1) =
        ((j + 2 : ℕ) : ℂ) * a ^ (j + 1) * c
      rw [pow_succ, mul_add, coeff_add]
      have hmulX : ((C a * X + C c) ^ (j + 1) * (C a * X)).coeff (j + 1) =
          a * ((C a * X + C c) ^ (j + 1)).coeff j := by
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm]
      have hmulC : ((C a * X + C c) ^ (j + 1) * C c).coeff (j + 1) =
          c * ((C a * X + C c) ^ (j + 1)).coeff (j + 1) := by
        rw [coeff_mul_C, mul_comm]
      rw [hmulX, hmulC, ih', linear_pow_coeff_top ha (j + 1)]
      push_cast
      ring

private lemma comp_linear_coeff_pred {q : ℂ[X]} {n : ℕ} (hn : 2 ≤ n)
    (hq : q.Monic) (hdq : q.natDegree = n) {a c : ℂ} (ha : a ≠ 0) :
    (q.comp (C a * X + C c)).coeff (n - 1) =
      (q.coeff (n - 1) + (n : ℂ) * c) * a ^ (n - 1) := by
  set L : ℂ[X] := C a * X + C c
  have hqsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    rw [← hdq]
    exact q.as_sum_range_C_mul_X_pow
  have hcomp : q.comp L = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * L ^ k := by
    conv_lhs => rw [hqsum]
    simp [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  rw [hcomp, finsetSum_coeff]
  have hn1 : n = (n - 1) + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range (n + 1), (C (q.coeff k) * L ^ k).coeff (n - 1) =
      (∑ k ∈ Finset.range (n - 1), (C (q.coeff k) * L ^ k).coeff (n - 1)) +
      (C (q.coeff (n - 1)) * L ^ (n - 1)).coeff (n - 1) +
      (C (q.coeff n) * L ^ n).coeff (n - 1) := by
    rw [Finset.sum_range_succ]
    conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
  rw [hsplit]
  have hlow : ∑ k ∈ Finset.range (n - 1), (C (q.coeff k) * L ^ k).coeff (n - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul]
    have hdeg : (L ^ k).natDegree < n - 1 := by
      rw [linear_pow_natDegree ha k]
      exact hk
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [hlow, zero_add]
  rw [coeff_C_mul, coeff_C_mul]
  rw [linear_pow_coeff_top ha (n - 1)]
  rw [linear_pow_coeff_pred ha n (by omega)]
  have hqn : q.coeff n = 1 := by
    rw [← hdq]
    exact hq.leadingCoeff
  rw [hqn]
  ring

private lemma lemniscateLength_affine_eq {q : ℂ[X]} {ω u c : ℂ}
    (hω : ‖ω‖ = 1) (hu : ‖u‖ = 1) :
    Erdos114.lemniscateLength q =
      Erdos114.lemniscateLength (C ω * q.comp (C u * X + C c)) := by
  set p : ℂ[X] := C ω * q.comp (C u * X + C c)
  set f : ℂ → ℂ := fun z => u * z + c
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [f, Complex.dist_eq]
    have hsub : u * x + c - (u * y + c) = u * (x - y) := by ring
    rw [hsub, norm_mul, hu, one_mul]
  have hf_img : f '' Erdos114.lemniscate p = Erdos114.lemniscate q := by
    ext w
    simp only [Set.mem_image, Erdos114.lemniscate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hev : p.eval z = ω * q.eval (f z) := by
        simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
      rw [hev, norm_mul, hω, one_mul] at hz
      exact hz
    · intro hw
      refine ⟨u⁻¹ * (w - c), ?_, ?_⟩
      · have hfz : f (u⁻¹ * (w - c)) = w := by
          simp only [f]
          field_simp [hu0]
          ring
        have hev : p.eval (u⁻¹ * (w - c)) = ω * q.eval w := by
          have : p.eval (u⁻¹ * (w - c)) = ω * q.eval (f (u⁻¹ * (w - c))) := by
            simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
          rw [this, hfz]
        rw [hev, norm_mul, hω, one_mul]
        exact hw
      · simp only [f]
        field_simp [hu0]
        ring
  unfold Erdos114.lemniscateLength
  rw [← hf_img, hf_iso.hausdorffMeasure_image (Or.inl zero_le_one)]

private lemma exists_short_arc_rotation {n : ℕ} (hn : 10 ≤ n) (hn15 : n ≤ 15) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n)
    (hunit : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y)
    (hsmall : ∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609 else 1 / (128 * (n : ℝ) ^ 2))) :
    ∃ (ω : ℂ) (τ a b : ℝ) (xp xm : ℂ),
      ‖ω‖ = 1 ∧ 0 < τ ∧ τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) ∧
      0 < a ∧ 0 < b ∧ b ≤ 1 / 100 ∧ a ^ 2 + b ^ 2 = 1 ∧ τ = b / (1 + a) ∧
      q.derivative.IsRoot xp ∧ q.derivative.IsRoot xm ∧
      (ω * q.eval xp).re = a ∧ (ω * q.eval xp).im = b ∧
      (ω * q.eval xm).re = a ∧ (ω * q.eval xm).im = -b ∧
      (∀ x : ℂ, q.derivative.IsRoot x →
        ‖ω * q.eval x - ω * q.eval xp‖ ≤ 2 * b ∧ ‖ω * q.eval x - ω * q.eval xm‖ ≤ 2 * b) := by
  have hn0 : n ≠ 0 := by omega
  have hqderiv_ne : q.derivative ≠ 0 := by
    intro h0
    have hcoeff : q.derivative.coeff (n - 1) = (n : ℂ) * q.coeff n := by
      rw [coeff_derivative]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast h1
      rw [h1, ← h2]
      ring
    rw [h0, coeff_zero] at hcoeff
    have hqn : q.coeff n = 1 := by
      rw [← hdq]
      exact hq.leadingCoeff
    rw [hqn, mul_one] at hcoeff
    exact Nat.cast_ne_zero.mpr hn0 hcoeff.symm
  set S : Finset ℂ := q.derivative.roots.toFinset
  have hmemS : ∀ x : ℂ, x ∈ S ↔ q.derivative.IsRoot x := by
    intro x
    simp [S, mem_roots hqderiv_ne]
  obtain ⟨x0, y0, hx0, hy0, hxy0⟩ := hmulti
  have hSne : (S ×ˢ S).Nonempty :=
    ⟨(x0, y0), Finset.mem_product.mpr ⟨(hmemS x0).mpr hx0, (hmemS y0).mpr hy0⟩⟩
  obtain ⟨⟨x1, x2⟩, hpair_mem, hpair_max⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun p => ‖q.eval p.1 - q.eval p.2‖) hSne
  have hx1_root : q.derivative.IsRoot x1 := (hmemS x1).mp (Finset.mem_product.mp hpair_mem).1
  have hx2_root : q.derivative.IsRoot x2 := (hmemS x2).mp (Finset.mem_product.mp hpair_mem).2
  set v1 : ℂ := q.eval x1
  set v2 : ℂ := q.eval x2
  set d : ℝ := ‖v1 - v2‖
  have hv1_norm : ‖v1‖ = 1 := hunit x1 hx1_root
  have hv2_norm : ‖v2‖ = 1 := hunit x2 hx2_root
  have hd_pos : 0 < d := by
    have hle := hpair_max (x0, y0)
      (Finset.mem_product.mpr ⟨(hmemS x0).mpr hx0, (hmemS y0).mpr hy0⟩)
    have hpos0 : 0 < ‖q.eval x0 - q.eval y0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
    exact lt_of_lt_of_le hpos0 hle
  have hd_le : d ≤ 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609 else 1 / (128 * (n : ℝ) ^ 2)) := hsmall x1 x2 hx1_root hx2_root
  have hd_small : d ≤ 1 / 2000 := by
    have hh : 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609 else 1 / (128 * (n : ℝ) ^ 2)) ≤ (1 / 2000 : ℝ) := by
      interval_cases n <;> norm_num
    exact hd_le.trans hh
  have hd_max : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x - v1‖ ≤ d ∧ ‖q.eval x - v2‖ ≤ d := by
    intro x hx
    exact ⟨hpair_max (x, x1) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS x1).mpr hx1_root⟩),
      hpair_max (x, x2) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS x2).mpr hx2_root⟩)⟩
  have hsum_norm_pos : 0 < ‖v1 + v2‖ := by
    have htri : ‖(2 : ℂ) * v1‖ ≤ ‖v1 + v2‖ + ‖v1 - v2‖ := by
      have : (2 : ℂ) * v1 = (v1 + v2) + (v1 - v2) := by ring
      rw [this]
      exact norm_add_le _ _
    have h2v1 : ‖(2 : ℂ) * v1‖ = 2 := by
      rw [norm_mul, hv1_norm, mul_one]
      norm_num
    linarith
  have hsum_ne : v1 + v2 ≠ 0 := norm_pos_iff.mp hsum_norm_pos
  set ω : ℂ := ((‖v1 + v2‖ : ℝ) : ℂ) / (v1 + v2)
  have hω_norm : ‖ω‖ = 1 := by
    simp only [ω, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (ne_of_gt hsum_norm_pos)
  have hsum_rot : ω * v1 + ω * v2 = ((‖v1 + v2‖ : ℝ) : ℂ) := by
    rw [← mul_add]
    simp only [ω]
    exact div_mul_cancel₀ _ hsum_ne
  have hre_sum_v : (ω * v1).re + (ω * v2).re = ‖v1 + v2‖ := by
    have := congr_arg Complex.re hsum_rot
    simpa using this
  have him_neg : (ω * v2).im = -(ω * v1).im := by
    have := congr_arg Complex.im hsum_rot
    simp only [Complex.add_im, Complex.ofReal_im] at this
    linarith
  have hre_eq : (ω * v1).re = (ω * v2).re := by
    have h1 := re_sq_add_im_sq_of_norm_eq_one (w := ω * v1) (by rw [norm_mul, hω_norm, hv1_norm, mul_one])
    have h2 := re_sq_add_im_sq_of_norm_eq_one (w := ω * v2) (by rw [norm_mul, hω_norm, hv2_norm, mul_one])
    have hprod : ((ω * v1).re - (ω * v2).re) * ((ω * v1).re + (ω * v2).re) = 0 := by
      rw [him_neg] at h2
      nlinarith
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · linarith
    · linarith
  have him_abs : 2 * |(ω * v1).im| = d := by
    have hdiff_norm : ‖ω * v1 - ω * v2‖ = d := by
      rw [← mul_sub, norm_mul, hω_norm, one_mul]
    have hsq := Complex.normSq_eq_norm_sq (ω * v1 - ω * v2)
    rw [hdiff_norm, Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hre_eq, sub_self, him_neg, sub_neg_eq_add] at hsq
    have habs_sq : |(ω * v1).im| ^ 2 = (ω * v1).im ^ 2 := sq_abs _
    nlinarith [abs_nonneg (ω * v1).im]
  obtain ⟨xp, xm, hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, hmax_pm⟩ :
      ∃ xp xm : ℂ, q.derivative.IsRoot xp ∧ q.derivative.IsRoot xm ∧
        (ω * q.eval xp).re = ‖v1 + v2‖ / 2 ∧
        (ω * q.eval xp).im = d / 2 ∧
        (ω * q.eval xm).re = ‖v1 + v2‖ / 2 ∧
        (ω * q.eval xm).im = -(d / 2) ∧
        (∀ x : ℂ, q.derivative.IsRoot x →
          ‖ω * q.eval x - ω * q.eval xp‖ ≤ d ∧ ‖ω * q.eval x - ω * q.eval xm‖ ≤ d) := by
    rcases le_total 0 (ω * v1).im with hpos | hneg
    · rw [abs_of_nonneg hpos] at him_abs
      refine ⟨x1, x2, hx1_root, hx2_root, by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro x hx
      obtain ⟨h1, h2⟩ := hd_max x hx
      exact ⟨by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h1,
        by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h2⟩
    · rw [abs_of_nonpos hneg] at him_abs
      refine ⟨x2, x1, hx2_root, hx1_root, by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro x hx
      obtain ⟨h1, h2⟩ := hd_max x hx
      exact ⟨by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h2,
        by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h1⟩
  set a : ℝ := ‖v1 + v2‖ / 2
  set b : ℝ := d / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_small : b ≤ 1 / 100 := by dsimp [b]; linarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h1 := re_sq_add_im_sq_of_norm_eq_one (w := ω * q.eval xp)
      (by rw [norm_mul, hω_norm, hunit xp hxp_root, mul_one])
    rw [hwp_re, hwp_im] at h1
    exact h1
  set τ : ℝ := b / (1 + a)
  have hτ_pos : 0 < τ := div_pos hb_pos (by linarith)
  have hτ_le : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) := by
    have ha99 : (99 / 100 : ℝ) ≤ a := by
      by_contra! h
      have hs : a ^ 2 ≤ (99 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ha_pos.le h.le 2
      have hb' : b ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hb_pos.le hb_small 2
      nlinarith
    have hτb : τ ≤ b := div_le_self hb_pos.le (by linarith)
    have hbD : b ≤ (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609 else 1 / (128 * (n : ℝ) ^ 2)) := by dsimp [b]; linarith
    by_cases h10 : n = 10
    · rw [if_pos h10] at hbD ⊢
      norm_num at hbD ⊢
      have ha999 : (9999 / 10000 : ℝ) ≤ a := by
        by_contra! h
        have hs : a ^ 2 ≤ (9999 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ ha_pos.le h.le 2
        have hb' : b ^ 2 ≤ (1 / 4401 : ℝ) ^ 2 := pow_le_pow_left₀ hb_pos.le hbD 2
        nlinarith
      dsimp [τ]
      apply (div_le_iff₀ (by linarith : 0 < 1 + a)).2
      linarith
    · by_cases h11 : n = 11
      · rw [if_neg h10, if_pos h11] at hbD
        rw [if_neg h10, h11] 
        norm_num at hbD ⊢
        dsimp [τ]
        apply (div_le_iff₀ (by linarith : 0 < 1 + a)).2
        linarith
      · simp only [if_neg h10, if_neg h11] at hbD ⊢
        exact hτb.trans hbD
  refine ⟨ω, τ, a, b, xp, xm, hω_norm, hτ_pos, hτ_le, ha_pos, hb_pos, hb_small, hab, rfl,
    hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, ?_⟩
  intro x hx
  have h2b : 2 * b = d := by dsimp [b]; ring
  rw [h2b]
  exact hmax_pm x hx

theorem prove_H1 : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hn15 q hq hdq hunit hmulti hsmall
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨ω, τ, a, b, xp, xm, hω_norm, hτ_pos, hτ_le, ha_pos, hb_pos, hb_small, hab, hτ_def,
    hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, hmax_pm⟩ :=
    exists_short_arc_rotation hn hn15 hq hdq hunit hmulti hsmall
  have hω_ne : ω ≠ 0 := by
    intro h
    rw [h, norm_zero] at hω_norm
    norm_num at hω_norm
  set α : ℂ := 2 * Complex.I * (τ : ℂ)
  have hα_ne : α ≠ 0 := by
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ_pos)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτc
  obtain ⟨σ, hσ_pow, hσ_ne⟩ := exists_nth_root hα_ne hn0
  have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  obtain ⟨u, hu_pow, hu_norm⟩ := exists_unit_nth_root hω_inv_norm hn0
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have huσ_ne : u * σ ≠ 0 := mul_ne_zero hu_ne hσ_ne
  set c : ℂ := -q.coeff (n - 1) / (n : ℂ)
  set L : ℂ[X] := C (u * σ) * X + C c
  set G : ℂ[X] := C α⁻¹ * (C ω * q.comp L - 1)
  have hqL_deg : (q.comp L).natDegree = n := by
    rw [natDegree_comp, hdq, linear_natDegree huσ_ne, mul_one]
  have hqL_lc : (q.comp L).leadingCoeff = ω⁻¹ * α := by
    rw [leadingCoeff_comp (by rw [linear_natDegree huσ_ne]; exact Nat.one_ne_zero)]
    rw [hq.leadingCoeff, one_mul, linear_leadingCoeff huσ_ne, hdq, mul_pow, hu_pow, hσ_pow]
  have hωqL_deg : (C ω * q.comp L).natDegree = n := by
    rw [natDegree_C_mul hω_ne, hqL_deg]
  have hωqL_lc : (C ω * q.comp L).leadingCoeff = α := by
    rw [leadingCoeff_mul, leadingCoeff_C, hqL_lc, ← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
  have hsub_deg : (C ω * q.comp L - 1).natDegree = n := by
    have hlt : (1 : ℂ[X]).natDegree < (C ω * q.comp L).natDegree := by
      rw [natDegree_one, hωqL_deg]
      omega
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt),
      hωqL_deg]
  have hsub_lc : (C ω * q.comp L - 1).leadingCoeff = α := by
    have hlt : (1 : ℂ[X]).natDegree < (C ω * q.comp L).natDegree := by
      rw [natDegree_one, hωqL_deg]
      omega
    rw [sub_eq_add_neg, add_comm,
      leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [natDegree_neg]; exact hlt)),
      hωqL_lc]
  have hG_deg : G.natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hα_ne), hsub_deg]
  have hG_monic : G.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hsub_lc, inv_mul_cancel₀ hα_ne]
  have hG_coeff : G.coeff (n - 1) = 0 := by
    simp only [G, coeff_C_mul, coeff_sub]
    have h1coeff : (1 : ℂ[X]).coeff (n - 1) = 0 := by
      rw [coeff_one]
      have : n - 1 ≠ 0 := by omega
      simp [this]
    rw [h1coeff, sub_zero, comp_linear_coeff_pred hn2 hq hdq huσ_ne]
    have hzero : q.coeff (n - 1) + (n : ℂ) * c = 0 := by
      dsimp [c]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hnC]
      ring
    rw [hzero, zero_mul, mul_zero, mul_zero]
  have hG_deriv : ∀ z : ℂ, G.derivative.IsRoot z ↔ q.derivative.IsRoot (u * σ * z + c) := by
    intro z
    have hdG : G.derivative = C α⁻¹ * (C ω * (C (u * σ) * q.derivative.comp L)) := by
      simp only [G, L]
      rw [derivative_C_mul, derivative_sub, derivative_one, sub_zero,
        derivative_C_mul, derivative_comp, derivative_add, derivative_C_mul,
        derivative_X, mul_one, derivative_C, add_zero]
    simp only [IsRoot, hdG, eval_mul, eval_C, eval_comp, L, eval_add, eval_X]
    constructor
    · intro h
      have h1 : (u * σ) * q.derivative.eval (u * σ * z + c) = 0 := by
        rcases mul_eq_zero.mp h with hα0 | h2
        · exact absurd hα0 (inv_ne_zero hα_ne)
        · rcases mul_eq_zero.mp h2 with hω0 | h3
          · exact absurd hω0 hω_ne
          · exact h3
      rcases mul_eq_zero.mp h1 with huσ0 | hq0
      · exact absurd huσ0 huσ_ne
      · exact hq0
    · intro h
      rw [h, mul_zero, mul_zero, mul_zero]
  have hG_eval : ∀ z : ℂ, G.eval z = (ω * q.eval (u * σ * z + c) - 1) / α := by
    intro z
    simp only [G, L, eval_mul, eval_C, eval_sub, eval_one, eval_comp, eval_add, eval_X]
    rw [div_eq_inv_mul]
  have hG_cv : ∀ z : ℂ, G.derivative.IsRoot z → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      G.eval z = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
    intro z hz
    have hx_root : q.derivative.IsRoot (u * σ * z + c) := (hG_deriv z).mp hz
    have hw_norm : ‖ω * q.eval (u * σ * z + c)‖ = 1 := by
      rw [norm_mul, hω_norm, hunit _ hx_root, mul_one]
    obtain ⟨h1, h2⟩ := hmax_pm (u * σ * z + c) hx_root
    rw [hG_eval z]
    exact cayley_from_short_arc ha_pos hb_pos hb_small hab hτ_def hw_norm
      hwp_re hwp_im hwm_re hwm_im h1 h2
  have hG_pos : ∃ z : ℂ, G.derivative.IsRoot z ∧ G.eval z = 1 / (1 - Complex.I * (τ : ℂ)) := by
    refine ⟨(xp - c) / (u * σ), ?_, ?_⟩
    · rw [hG_deriv, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      exact hxp_root
    · rw [hG_eval, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      have hwp_norm : ‖ω * q.eval xp‖ = 1 := by
        rw [norm_mul, hω_norm, hunit xp hxp_root, mul_one]
      have hkey := cayley_unit_circle hwp_norm (by rw [hwp_re]; linarith) hτ_pos
      have hr1 : ((ω * q.eval xp).im / (1 + (ω * q.eval xp).re)) / τ = 1 := by
        rw [hwp_re, hwp_im, ← hτ_def]
        exact div_self (ne_of_gt hτ_pos)
      rw [hr1] at hkey
      simpa using hkey
  have hG_neg : ∃ z : ℂ, G.derivative.IsRoot z ∧ G.eval z = -1 / (1 + Complex.I * (τ : ℂ)) := by
    refine ⟨(xm - c) / (u * σ), ?_, ?_⟩
    · rw [hG_deriv, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      exact hxm_root
    · rw [hG_eval, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      have hwm_norm : ‖ω * q.eval xm‖ = 1 := by
        rw [norm_mul, hω_norm, hunit xm hxm_root, mul_one]
      have hkey := cayley_unit_circle hwm_norm (by rw [hwm_re]; linarith) hτ_pos
      have hrn1 : ((ω * q.eval xm).im / (1 + (ω * q.eval xm).re)) / τ = -1 := by
        rw [hwm_re, hwm_im, neg_div, neg_div, ← hτ_def, div_self (ne_of_gt hτ_pos)]
      rw [hrn1] at hkey
      push_cast at hkey
      simpa [sub_neg_eq_add] using hkey
  have hcomp_id : 1 + C α * G.comp (C σ⁻¹ * X) = C ω * q.comp (C u * X + C c) := by
    have hL_comp : L.comp (C σ⁻¹ * X) = C u * X + C c := by
      simp only [L, add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul]
      have : u * σ * σ⁻¹ = u := by
        rw [mul_assoc, mul_inv_cancel₀ hσ_ne, mul_one]
      rw [this]
    have hG_comp : G.comp (C σ⁻¹ * X) = C α⁻¹ * (C ω * q.comp (C u * X + C c) - 1) := by
      simp only [G, mul_comp, sub_comp, C_comp, one_comp, comp_assoc, hL_comp]
    rw [hG_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα_ne, C_1, one_mul, add_sub_cancel]
  have hlen : Erdos114.lemniscateLength q =
      Erdos114.lemniscateLength (1 + C α * G.comp (C σ⁻¹ * X)) := by
    rw [hcomp_id]
    exact lemniscateLength_affine_eq hω_norm hu_norm
  exact ⟨τ, G, σ, hτ_pos, hτ_le, hG_monic, hG_deg, hG_coeff, hG_cv, hG_pos, hG_neg, hσ_pow, hlen⟩

end Erdos114ShortArcH1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1.H1 :=
  Erdos114ShortArcH1.prove_H1
