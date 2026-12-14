import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
(`lem:circle-line-limit` clipped circle-to-line convergence + uniform tail bound).

For `r ∈ (0, 1)`, set `τ = 1 - r^2`, `T = τ⁻¹`, `δ = τ^(1/n)`, and define the monic degree-`n`
polynomial
  `H r = C (cexp (t * I)) * (F r).comp (C (cexp (-t * I / n)) * X) + C ((1 + r)⁻¹ : ℝ)`
with limit
  `H_t = C (cexp (t * I)) * F_t.comp (C (cexp (-t * I / n)) * X) + C (1 / 2 : ℝ)`.
Under the similarity `z = δ * e^{-it/n} * w`, the lemniscate `{|P_r(z)| = 1}` corresponds to the
preimage of the circle `C(T) = {u : ℂ | ‖u - T‖ = T}` under `H r`, while `{|z^n - 1| = 1}`
corresponds under `z = δ * w` to the preimage of the exact same circle `C(T)` under `X^n`, and
the limit line `{Re(e^{it} F_t(w)) = -1/2, |Im(e^{it} F_t(w))| ≤ R}` corresponds under rotation
`e^{-it/n}` to `{(H_t w).re = 0, |(H_t w).im| ≤ R}`.

Splitting `C(T)` at `‖u‖ ≤ R` (near part) vs `R < ‖u‖` (far part) reduces the target to two
self-contained, independent analytical leaves:
- `H1` (near-part clipped circle-to-line convergence): for every monic degree-`n` family
  `H r → H_t` and every `R > 0`, the 1D Hausdorff measure of the preimage of `C(T) ∩ {‖u‖ ≤ R}`
  under `H r` is eventually finite and converges to the 1D Hausdorff measure of
  `{(H_t w).re = 0 ∧ |(H_t w).im| ≤ R}`.
- `H2` (far-part uniform tail bound): for every monic degree-`n` family `H r → H_t` and every
  `ε > 0`, there is `R₀ > 0` such that for all `R ≥ R₀`, eventually as `r → 1⁻` the tail
  preimages of `C(T) ∩ {R < ‖u‖}` under `X^n` and `H r` are both finite and differ by at most `ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real ENNReal

private lemma hausdorffMeasure_one_image_mul {c : ℂ} (hc : c ≠ 0) (s : Set ℂ) :
    (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) =
      ENNReal.ofReal ‖c‖ * (μH[1] : Measure ℂ) s := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcoe1 : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖c‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg c)]
    rfl
  have hlip1 : LipschitzWith ‖c‖₊ (fun w : ℂ => c * w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_eq_norm, ← mul_sub]
  have hle1 : (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) ≤
      ENNReal.ofReal ‖c‖ * (μH[1] : Measure ℂ) s := by
    have h := hlip1.hausdorffMeasure_image_le zero_le_one (s := s)
    rw [ENNReal.rpow_one, hcoe1] at h
    exact h
  have hlip2 : LipschitzWith ‖c⁻¹‖₊ (fun w : ℂ => c⁻¹ * w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_eq_norm, ← mul_sub]
  have himg : (fun w : ℂ => c⁻¹ * w) '' ((fun w : ℂ => c * w) '' s) = s := by
    ext w
    simp [hc]
  have hle2 : (μH[1] : Measure ℂ) s ≤
      (ENNReal.ofReal ‖c‖)⁻¹ * (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) := by
    have h := hlip2.hausdorffMeasure_image_le zero_le_one (s := (fun w : ℂ => c * w) '' s)
    have hcoe2 : (‖c⁻¹‖₊ : ℝ≥0∞) = (ENNReal.ofReal ‖c‖)⁻¹ := by
      rw [nnnorm_inv, ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hc), hcoe1]
    rw [himg, ENNReal.rpow_one, hcoe2] at h
    exact h
  have hne0 : ENNReal.ofReal ‖c‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hge : ENNReal.ofReal ‖c‖ * (μH[1] : Measure ℂ) s ≤
      (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) := by
    calc ENNReal.ofReal ‖c‖ * (μH[1] : Measure ℂ) s
        ≤ ENNReal.ofReal ‖c‖ * ((ENNReal.ofReal ‖c‖)⁻¹ *
            (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s)) := by gcongr
      _ = (ENNReal.ofReal ‖c‖ * (ENNReal.ofReal ‖c‖)⁻¹) *
            (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) := by rw [mul_assoc]
      _ = (μH[1] : Measure ℂ) ((fun w : ℂ => c * w) '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
  exact le_antisymm hle1 hge

private lemma hausdorffMeasure_one_image_unit_ray {ζ : ℂ} (hζ : ‖ζ‖ = 1) {L : ℝ} (hL : 0 ≤ L) :
    (μH[1] : Measure ℂ) ((fun s : ℝ => (s : ℂ) * ζ) '' Icc 0 L) = ENNReal.ofReal L := by
  let f : ℝ → ℂ := fun s => (s : ℂ) * ζ
  let g : ℂ → ℝ := fun z => (z * starRingEnd ℂ ζ).re
  have hlip_f : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [f, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, hζ]
  have hlip_g : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : |((x - y) * starRingEnd ℂ ζ).re| ≤ ‖(x - y) * starRingEnd ℂ ζ‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_conj, hζ, mul_one] at h1
    have h2 : g x - g y = ((x - y) * starRingEnd ℂ ζ).re := by
      dsimp [g]
      rw [sub_mul, Complex.sub_re]
    rw [Real.dist_eq, dist_eq_norm, h2]
    simpa using h1
  have hgf : ∀ s : ℝ, g (f s) = s := by
    intro s
    have hzz : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
      norm_num
    dsimp [f, g]
    rw [mul_assoc, hzz, mul_one, Complex.ofReal_re]
  have hle1 : (μH[1] : Measure ℂ) (f '' Icc 0 L) ≤ volume (Icc 0 L) := by
    have h := hlip_f.hausdorffMeasure_image_le zero_le_one (s := Icc 0 L)
    simpa [ENNReal.rpow_one, hausdorffMeasure_real] using h
  have hle2 : volume (Icc 0 L) ≤ (μH[1] : Measure ℂ) (f '' Icc 0 L) := by
    have h := hlip_g.hausdorffMeasure_image_le zero_le_one (s := f '' Icc 0 L)
    have himg : g '' (f '' Icc 0 L) = Icc 0 L := by
      ext s
      simp [hgf]
    rw [himg, ENNReal.rpow_one, hausdorffMeasure_real] at h
    simpa using h
  rw [le_antisymm hle1 hle2, Real.volume_Icc, sub_zero]

private lemma hausdorffMeasure_one_X_pow_imag_segment {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    (μH[1] : Measure ℂ) {w : ℂ | (w ^ n).re = 0 ∧ |(w ^ n).im| ≤ R} =
      ENNReal.ofReal (2 * (n : ℝ) * R ^ (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set L : ℝ := R ^ (1 / (n : ℝ))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hR _
  have hLn : L ^ n = R := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, one_div_mul_cancel hn_ne, Real.rpow_one]
  let ζ : Fin (2 * n) → ℂ := fun k =>
    cexp ((((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * I)
  have hζ_norm : ∀ k, ‖ζ k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hζ_pow_re : ∀ k, ((ζ k) ^ n).re = 0 := by
    intro k
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * I) =
        ((((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * I) := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hnC]
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
    have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
      simpa using Real.sin_nat_mul_pi k.1
    simp [hsin]
  have hζ_pow_im : ∀ k, |((ζ k) ^ n).im| = 1 := by
    intro k
    have hnorm : ‖(ζ k) ^ n‖ = 1 := by simp [hζ_norm k]
    have hre : ((ζ k) ^ n).re = 0 := hζ_pow_re k
    have hsq : ((ζ k) ^ n).re ^ 2 + ((ζ k) ^ n).im ^ 2 = 1 := by
      have := Complex.sq_norm ((ζ k) ^ n)
      rw [Complex.normSq_apply, hnorm] at this
      linarith
    rw [hre] at hsq
    have him2 : ((ζ k) ^ n).im ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.mp (by rw [sq_abs]; exact him2) |>.resolve_right (by linarith [abs_nonneg ((ζ k) ^ n).im])
  let A : Fin (2 * n) → Set ℂ := fun k => (fun s : ℝ => (s : ℂ) * ζ k) '' Ioc 0 L
  have hdecomp : {w : ℂ | (w ^ n).re = 0 ∧ |(w ^ n).im| ≤ R} =
      {0} ∪ ⋃ k : Fin (2 * n), A k := by
    ext w
    constructor
    · rintro ⟨hre, him⟩
      by_cases hw : w = 0
      · exact Or.inl hw
      · right
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hwn_norm : ‖w ^ n‖ = |(w ^ n).im| := by
          have h1 : ‖w ^ n‖ ^ 2 = (w ^ n).re ^ 2 + (w ^ n).im ^ 2 := by
            have := Complex.sq_norm (w ^ n)
            rw [Complex.normSq_apply] at this
            linarith
          rw [hre] at h1
          have h2 : ‖w ^ n‖ ^ 2 = |(w ^ n).im| ^ 2 := by
            rw [sq_abs]; linarith
          nlinarith [norm_nonneg (w ^ n), abs_nonneg (w ^ n).im]
        have hw_le_L : ‖w‖ ≤ L := by
          have hpow : ‖w‖ ^ n ≤ L ^ n := by
            rw [hLn, ← norm_pow, hwn_norm]
            exact him
          exact le_of_pow_le_pow_left₀ (by omega) hL_pos.le hpow
        have hpolar : w = (‖w‖ : ℂ) * cexp ((w.arg : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I w).symm
        have hcos0 : Real.cos ((n : ℝ) * w.arg) = 0 := by
          have hpow : w ^ n = ((‖w‖ ^ n : ℝ) : ℂ) * cexp ((((n : ℝ) * w.arg : ℝ) : ℂ) * I) := by
            conv_lhs => rw [hpolar]
            rw [mul_pow, ← Complex.exp_nat_mul]
            push_cast
            ring_nf
          have hre' : (w ^ n).re = ‖w‖ ^ n * Real.cos ((n : ℝ) * w.arg) := by
            rw [hpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
          rw [hre] at hre'
          exact (mul_eq_zero.mp hre'.symm).resolve_left (pow_pos hw_pos n).ne'
        rw [Real.cos_eq_zero_iff] at hcos0
        obtain ⟨m, hm⟩ := hcos0
        let k_int : ℤ := m % (2 * (n : ℤ))
        have hk_nonneg : 0 ≤ k_int := Int.emod_nonneg m (by omega)
        have hk_lt : k_int < 2 * (n : ℤ) := Int.emod_lt_of_pos m (by omega)
        let k : Fin (2 * n) := ⟨k_int.toNat, by omega⟩
        have hk_cast : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
        obtain ⟨q, hq⟩ : ∃ q : ℤ, m = k_int + q * (2 * (n : ℤ)) :=
          ⟨m / (2 * (n : ℤ)), by linarith [Int.emod_add_mul_ediv m (2 * (n : ℤ))]⟩
        have hexp_eq : cexp ((w.arg : ℂ) * I) = ζ k := by
          dsimp [ζ]
          rw [Complex.exp_eq_exp_iff_exists_int]
          refine ⟨q, ?_⟩
          have harg_eq : w.arg = (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
            have hm' : (m : ℝ) = (k : ℝ) + (q : ℝ) * (2 * (n : ℝ)) := by
              have : (m : ℝ) = (k_int : ℝ) + (q : ℝ) * (2 * (n : ℝ)) := by exact_mod_cast hq
              rwa [← hk_cast] at this
            have h1 : (n : ℝ) * w.arg = (2 * (m : ℝ) + 1) * Real.pi / 2 := by
              linarith
            rw [hm'] at h1
            field_simp [hn_ne] at h1 ⊢
            linarith
          rw [harg_eq]
          push_cast
          ring
        refine mem_iUnion.mpr ⟨k, ‖w‖, ⟨hw_pos, hw_le_L⟩, ?_⟩
        dsimp only
        rw [← hexp_eq, ← hpolar]
    · rintro (rfl | hw)
      · simp [zero_pow (by omega : n ≠ 0), hR.le]
      · obtain ⟨k, s, ⟨hs0, hsL⟩, rfl⟩ := mem_iUnion.mp hw
        have hpow : ((s : ℂ) * ζ k) ^ n = ((s ^ n : ℝ) : ℂ) * (ζ k) ^ n := by
          rw [mul_pow]; norm_cast
        change (((s : ℂ) * ζ k) ^ n).re = 0 ∧ |(((s : ℂ) * ζ k) ^ n).im| ≤ R
        rw [hpow, Complex.re_ofReal_mul, hζ_pow_re k, mul_zero,
          Complex.im_ofReal_mul, abs_mul, hζ_pow_im k, mul_one,
          abs_of_pos (pow_pos hs0 n)]
        refine ⟨rfl, ?_⟩
        calc s ^ n ≤ L ^ n := pow_le_pow_left₀ hs0.le hsL n
          _ = R := hLn
  have hdisj : Pairwise (fun i j : Fin (2 * n) => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨s₁, ⟨hs₁, _⟩, rfl⟩ ⟨s₂, ⟨hs₂, _⟩, heq⟩
    have hs_eq : s₁ = s₂ := by
      have h1 : ‖(s₁ : ℂ) * ζ i‖ = s₁ := by
        rw [norm_mul, hζ_norm i, mul_one, Complex.norm_real, Real.norm_of_nonneg hs₁.le]
      have h2 : ‖(s₂ : ℂ) * ζ j‖ = s₂ := by
        rw [norm_mul, hζ_norm j, mul_one, Complex.norm_real, Real.norm_of_nonneg hs₂.le]
      linarith [congrArg norm heq]
    subst hs_eq
    have hζ_eq : ζ i = ζ j := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs₁.ne') heq.symm
    dsimp [ζ] at hζ_eq
    rw [Complex.exp_eq_exp_iff_exists_int] at hζ_eq
    obtain ⟨q, hq⟩ := hζ_eq
    have hq_re : ((2 * (i : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) =
        ((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) + (q : ℝ) * (2 * Real.pi) := by
      have hq' : ((((2 * (i : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * I).im =
          ((((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * I +
            (q : ℂ) * (2 * (Real.pi : ℂ) * I)).im := congrArg Complex.im hq
      have hq_cast : (q : ℂ) * (2 * (Real.pi : ℂ) * I) = (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hq_cast] at hq'
      simpa only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] using hq'
    have hdiff : ((i : ℝ) - (j : ℝ)) = (q : ℝ) * (2 * (n : ℝ)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hn_ne] at hq_re
      nlinarith
    have hdiff_int : ((i : ℤ) - (j : ℤ)) = q * (2 * (n : ℤ)) := by exact_mod_cast hdiff
    have hi : (i : ℤ) < 2 * (n : ℤ) := by omega
    have hj : (j : ℤ) < 2 * (n : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, zero_mul] at hdiff_int
    have hij_val : (i : ℕ) = (j : ℕ) := by omega
    exact hij (Fin.ext hij_val)
  have hmeas_A : ∀ k : Fin (2 * n), MeasurableSet (A k) := by
    intro k
    have hA_eq : A k = ((fun s : ℝ => (s : ℂ) * ζ k) '' Icc 0 L) \ {0} := by
      ext w
      constructor
      · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
        refine ⟨⟨s, ⟨hs0.le, hsL⟩, rfl⟩, ?_⟩
        intro h0
        have h0' : (s : ℂ) * ζ k = 0 := by simpa using h0
        have : ‖(s : ℂ) * ζ k‖ = 0 := by rw [h0', norm_zero]
        rw [norm_mul, hζ_norm k, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le] at this
        linarith
      · rintro ⟨⟨s, ⟨hs0, hsL⟩, rfl⟩, hne⟩
        refine ⟨s, ⟨lt_of_le_of_ne hs0 ?_, hsL⟩, rfl⟩
        rintro rfl
        exact hne (by simp)
    rw [hA_eq]
    have hclosed : IsClosed ((fun s : ℝ => (s : ℂ) * ζ k) '' Icc 0 L) :=
      (isCompact_Icc.image (by fun_prop)).isClosed
    exact hclosed.measurableSet.diff (measurableSet_singleton 0)
  have hzero : (μH[1] : Measure ℂ) ({0} : Set ℂ) = 0 := by
    have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
    exact measure_singleton 0
  have hmeas_val : ∀ k : Fin (2 * n), (μH[1] : Measure ℂ) (A k) = ENNReal.ofReal L := by
    intro k
    have hA_union : (fun s : ℝ => (s : ℂ) * ζ k) '' Icc 0 L = {0} ∪ A k := by
      ext w
      constructor
      · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · exact Or.inl (by simp)
        · exact Or.inr ⟨s, ⟨hs_pos, hsL⟩, rfl⟩
      · rintro (rfl | ⟨s, ⟨hs0, hsL⟩, rfl⟩)
        · exact ⟨0, ⟨le_rfl, hL_pos.le⟩, by simp⟩
        · exact ⟨s, ⟨hs0.le, hsL⟩, rfl⟩
    have hdisj0 : Disjoint ({0} : Set ℂ) (A k) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨s, ⟨hs0, _⟩, h0⟩
      have : ‖(s : ℂ) * ζ k‖ = 0 := by dsimp only at h0; rw [h0, norm_zero]
      rw [norm_mul, hζ_norm k, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le] at this
      linarith
    have h1 := hausdorffMeasure_one_image_unit_ray (hζ_norm k) hL_pos.le
    rw [hA_union, measure_union hdisj0 (hmeas_A k), hzero, zero_add] at h1
    exact h1
  have hdisj_top : Disjoint ({0} : Set ℂ) (⋃ k : Fin (2 * n), A k) := by
    rw [Set.disjoint_singleton_left, mem_iUnion]
    rintro ⟨k, s, ⟨hs0, _⟩, h0⟩
    have : ‖(s : ℂ) * ζ k‖ = 0 := by dsimp only at h0; rw [h0, norm_zero]
    rw [norm_mul, hζ_norm k, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le] at this
    linarith
  rw [hdecomp, measure_union hdisj_top (MeasurableSet.iUnion hmeas_A), hzero, zero_add,
    measure_iUnion hdisj hmeas_A]
  simp_rw [hmeas_val]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  push_cast
  ring_nf

private lemma poly_scale_rotate_monic_deg {n : ℕ} (hn : 2 ≤ n) (Q : ℂ[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (α β c : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hlead : α * β ^ n = 1) :
    (C α * Q.comp (C β * X) + C c).Monic ∧ (C α * Q.comp (C β * X) + C c).natDegree = n := by
  have hcomp_deg : (Q.comp (C β * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hQd, Polynomial.natDegree_C_mul_X _ hβ, mul_one]
  have hcomp_lc : (Q.comp (C β * X)).leadingCoeff = β ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X _ hβ]; omega),
      hQm.leadingCoeff, one_mul, hQd, Polynomial.leadingCoeff_C_mul_X]
  have hmul_deg : (C α * Q.comp (C β * X)).natDegree = n := by
    rw [Polynomial.natDegree_C_mul hα, hcomp_deg]
  have hmul_lc : (C α * Q.comp (C β * X)).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, hlead]
  have hlt : (C c : ℂ[X]).natDegree < (C α * Q.comp (C β * X)).natDegree := by
    rw [Polynomial.natDegree_C, hmul_deg]; omega
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (Polynomial.degree_lt_degree hlt), hmul_lc]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmul_deg]

/-- Near-part clipped circle-to-line convergence: for any monic degree-`n` family `H r`
converging coefficientwise to `H_t` as `r → 1⁻`, and any clipping radius `R > 0`, the
1D Hausdorff measure of the preimage of the clipped circle
`{u : ℂ | ‖u - (1 - r^2)⁻¹‖ = (1 - r^2)⁻¹ ∧ ‖u‖ ≤ R}` under `H r` is eventually finite
and its `.toReal` converges to the 1D Hausdorff measure of
`{w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (H_t : ℂ[X]) (H : ℝ → ℂ[X]),
    H_t.Monic → H_t.natDegree = n →
    (∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n) →
    (∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k))) →
    ∀ R : ℝ, 0 < R →
      (∀ᶠ r in nhdsWithin 1 (Iio 1),
        μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          ‖(H r).eval w‖ ≤ R} ≠ ⊤) ∧
      Tendsto (fun r : ℝ =>
        (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          ‖(H r).eval w‖ ≤ R}).toReal)
        (nhdsWithin 1 (Iio 1))
        (nhds (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal)

/-- Far-part uniform tail bound: for any monic degree-`n` family `H r` converging
coefficientwise to `H_t` as `r → 1⁻`, and any `ε > 0`, there exists `R₀ > 0` such that
for every `R ≥ R₀`, eventually as `r → 1⁻` the tail preimages of the circle
`{u : ℂ | ‖u - (1 - r^2)⁻¹‖ = (1 - r^2)⁻¹ ∧ R < ‖u‖}` under `X^n` and `H r` both have
finite 1D Hausdorff measure and their lengths differ by at most `ε`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (H_t : ℂ[X]) (H : ℝ → ℂ[X]),
    H_t.Monic → H_t.natDegree = n →
    (∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n) →
    (∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k))) →
    ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖} ≠ ⊤ ∧
      μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        R < ‖(H r).eval w‖} ≠ ⊤ ∧
      |(μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖}).toReal -
        (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          R < ‖(H r).eval w‖}).toReal| ≤ ε

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn t F_t P hFm hFd hP hconv ε hε
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let rot : ℂ := cexp (-(t : ℂ) * I / (n : ℂ))
  have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp [rot]
    have : -(t : ℂ) * I / (n : ℂ) = (((-t / (n : ℝ) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hrot_pow : cexp (t * I) * rot ^ n = 1 := by
    dsimp [rot]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (t : ℂ) * I + (n : ℂ) * (-(t : ℂ) * I / (n : ℂ)) = 0 := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnC]
      ring
    rw [h0, Complex.exp_zero]
  let F : ℝ → ℂ[X] := fun r =>
    C ((1 - r ^ 2 : ℂ)⁻¹) *
      ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) + C (r * cexp (-t * I)))
  let H : ℝ → ℂ[X] := fun r =>
    C (cexp (t * I)) * (F r).comp (C rot * X) + C (((1 + r)⁻¹ : ℝ) : ℂ)
  let H_t : ℂ[X] :=
    C (cexp (t * I)) * F_t.comp (C rot * X) + C ((1 / 2 : ℝ) : ℂ)
  have hH_t_md : H_t.Monic ∧ H_t.natDegree = n :=
    poly_scale_rotate_monic_deg hn2 F_t hFm hFd (cexp (t * I)) rot ((1 / 2 : ℝ) : ℂ)
      (Complex.exp_ne_zero _) hrot_ne hrot_pow
  have hH_md : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n := by
    intro r hr
    have hτ : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hδ : 0 < (1 - r ^ 2) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hτ _
    have hδn : ((1 - r ^ 2) ^ (1 / (n : ℝ))) ^ n = 1 - r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    have hFr_eq : F r = C ((1 - r ^ 2 : ℂ)⁻¹) *
        (P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
        C ((1 - r ^ 2 : ℂ)⁻¹ * (r * cexp (-t * I))) := by
      dsimp [F]
      rw [mul_add, ← C_mul]
    have hτC : (1 - (r : ℂ) ^ 2) ≠ 0 := by
      have : (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.ofReal_ne_zero.mpr hτ.ne'
    have hlead_F : (1 - (r : ℂ) ^ 2)⁻¹ * ((((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) ^ n = 1 := by
      have h1 : ((((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) ^ n = (1 - (r : ℂ) ^ 2) := by
        rw [← Complex.ofReal_pow, hδn]
        push_cast; ring
      rw [h1, inv_mul_cancel₀ hτC]
    have hF_md : (F r).Monic ∧ (F r).natDegree = n := by
      rw [hFr_eq]
      exact poly_scale_rotate_monic_deg hn2 (P r) (hP r hr).1 (hP r hr).2.1
        (1 - (r : ℂ) ^ 2)⁻¹ (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) _
        (inv_ne_zero hτC) (Complex.ofReal_ne_zero.mpr hδ.ne') hlead_F
    exact poly_scale_rotate_monic_deg hn2 (F r) hF_md.1 hF_md.2
      (cexp (t * I)) rot (((1 + r)⁻¹ : ℝ) : ℂ) (Complex.exp_ne_zero _) hrot_ne hrot_pow
  have hH_conv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k)
      (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)) := by
    intro k
    have hcomp_coeff : ∀ (Q : ℂ[X]), (Q.comp (C rot * X)).coeff k = Q.coeff k * rot ^ k := by
      intro Q
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hk : k ∈ Q.support
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have h0 : Q.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
        simp [h0]
    have hcoeff_H : ∀ r : ℝ, (H r).coeff k =
        cexp (t * I) * rot ^ k * (F r).coeff k + if k = 0 then (((1 + r)⁻¹ : ℝ) : ℂ) else 0 := by
      intro r
      dsimp [H]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hcomp_coeff, Polynomial.coeff_C]
      ring
    have hcoeff_Ht : H_t.coeff k =
        cexp (t * I) * rot ^ k * F_t.coeff k + if k = 0 then ((1 / 2 : ℝ) : ℂ) else 0 := by
      dsimp [H_t]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hcomp_coeff, Polynomial.coeff_C]
      ring
    simp_rw [hcoeff_H]
    rw [hcoeff_Ht]
    have hterm1 : Tendsto (fun r : ℝ => cexp (t * I) * rot ^ k * (F r).coeff k)
        (nhdsWithin 1 (Iio 1)) (nhds (cexp (t * I) * rot ^ k * F_t.coeff k)) :=
      (hconv k).const_mul _
    refine hterm1.add ?_
    split_ifs
    · have hreal : Tendsto (fun r : ℝ => (1 + r)⁻¹) (nhdsWithin 1 (Iio 1)) (nhds (1 / 2 : ℝ)) := by
        have h0 : Tendsto (fun r : ℝ => (1 + r)⁻¹) (nhds (1 : ℝ)) (nhds ((1 + (1 : ℝ))⁻¹)) :=
          ((continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num)).tendsto
        have h1 : Tendsto (fun r : ℝ => (1 + r)⁻¹) (nhds (1 : ℝ)) (nhds (1 / 2 : ℝ)) := by
          have h2 : (1 + (1 : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
          rwa [h2] at h0
        exact h1.mono_left nhdsWithin_le_nhds
      exact (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hreal
    · exact tendsto_const_nhds
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := h2 n hn2 H_t H hH_t_md.1 hH_t_md.2 hH_md hH_conv (ε / 3) (by linarith)
  refine ⟨R₀, hR₀_pos, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
  have hnear_H := h1 n hn2 H_t H hH_t_md.1 hH_t_md.2 hH_md hH_conv R hR_pos
  have hXn_monic : (X ^ n : ℂ[X]).Monic := Polynomial.monic_X_pow n
  have hXn_deg : (X ^ n : ℂ[X]).natDegree = n := Polynomial.natDegree_X_pow n
  have hnear_X := h1 n hn2 (X ^ n) (fun _ => X ^ n) hXn_monic hXn_deg
    (fun _ _ => ⟨hXn_monic, hXn_deg⟩) (fun _ => tendsto_const_nhds) R hR_pos
  have hIoo : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    have hgt : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), (0 : ℝ) < r :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num))
    filter_upwards [hgt, self_mem_nhdsWithin] with r hr0 hr1
    exact ⟨hr0, hr1⟩
  have hlim_H : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      |(μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R}).toReal -
      (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal| < ε / 3 := by
    have := (Metric.tendsto_nhds.mp hnear_H.2) (ε / 3) (by linarith)
    simpa [Real.dist_eq] using this
  have hlim_X : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      |(μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖w ^ n‖ ≤ R}).toReal -
      (μH[1] {w : ℂ | (w ^ n).re = 0 ∧ |(w ^ n).im| ≤ R}).toReal| < ε / 3 := by
    have := (Metric.tendsto_nhds.mp hnear_X.2) (ε / 3) (by linarith)
    simpa [Real.dist_eq, Polynomial.eval_pow, Polynomial.eval_X] using this
  have hfin_X_near : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖w ^ n‖ ≤ R} ≠ ⊤ := by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hnear_X.1
  have hline_X : (μH[1] {w : ℂ | (w ^ n).re = 0 ∧ |(w ^ n).im| ≤ R}).toReal =
      2 * (n : ℝ) * R ^ (1 / (n : ℝ)) := by
    rw [hausdorffMeasure_one_X_pow_imag_segment hn2 hR_pos, ENNReal.toReal_ofReal (by positivity)]
  have hline_Ht : (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal =
      (μH[1] {w : ℂ | (cexp (t * I) * F_t.eval w).re = -1 / 2 ∧
        |(cexp (t * I) * F_t.eval w).im| ≤ R}).toReal := by
    have hset : {w : ℂ | (cexp (t * I) * F_t.eval w).re = -1 / 2 ∧
        |(cexp (t * I) * F_t.eval w).im| ≤ R} =
        (fun w : ℂ => rot * w) '' {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} := by
      ext z
      constructor
      · rintro ⟨hre, him⟩
        refine ⟨rot⁻¹ * z, ?_, by simp [hrot_ne]⟩
        have heval : H_t.eval (rot⁻¹ * z) = cexp (t * I) * F_t.eval z + (1 / 2 : ℝ) := by
          dsimp [H_t]
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, Polynomial.eval_X, hrot_ne]
        change (H_t.eval (rot⁻¹ * z)).re = 0 ∧ |(H_t.eval (rot⁻¹ * z)).im| ≤ R
        rw [heval]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        exact ⟨by linarith, him⟩
      · rintro ⟨w, ⟨hre, him⟩, rfl⟩
        have heval : H_t.eval w = cexp (t * I) * F_t.eval (rot * w) + (1 / 2 : ℝ) := by
          dsimp [H_t]
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, Polynomial.eval_X]
        rw [heval] at hre him
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at hre him
        exact ⟨by linarith, him⟩
    rw [hset, hausdorffMeasure_one_image_mul hrot_ne, hrot_norm, ENNReal.ofReal_one, one_mul]
  filter_upwards [hIoo, hR₀ R hR, hnear_H.1, hfin_X_near, hlim_H, hlim_X] with
    r hr htail hfin_H_near hfin_X_near_r hlim_H_r hlim_X_r
  have hτ_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hT_pos : 0 < (1 - r ^ 2)⁻¹ := inv_pos.mpr hτ_pos
  set δ : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hτ_pos _
  have hδ_inv : (1 - r ^ 2) ^ (-(1 / (n : ℝ))) = δ⁻¹ := by
    dsimp [δ]
    rw [Real.rpow_neg hτ_pos.le]
  have hδn : δ ^ n = 1 - r ^ 2 := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one]
  -- Scaling for X^n - 1
  have hlem_X : (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (X ^ n - 1)).toReal =
      (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹}).toReal := by
    have hset : lemniscate (X ^ n - 1) =
        (fun w : ℂ => (δ : ℂ) * w) ''
          {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹} := by
      ext z
      constructor
      · intro hz
        refine ⟨(δ : ℂ)⁻¹ * z, ?_, by simp [Complex.ofReal_ne_zero.mpr hδ_pos.ne']⟩
        simp only [lemniscate, mem_setOf_eq, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one] at hz
        simp only [mem_setOf_eq]
        have h1 : ((δ : ℂ)⁻¹ * z) ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) =
            ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) * (z ^ n - 1) := by
          rw [mul_pow, inv_pow, ← Complex.ofReal_pow, hδn]
          ring
        rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, hz, mul_one]
      · rintro ⟨w, hw, rfl⟩
        simp only [lemniscate, mem_setOf_eq, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        simp only [mem_setOf_eq] at hw
        have h1 : ((δ : ℂ) * w) ^ n - 1 = ((1 - r ^ 2 : ℝ) : ℂ) * (w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)) := by
          rw [mul_pow, ← Complex.ofReal_pow, hδn, mul_sub]
          have hne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
          rw [mul_inv_cancel₀ hne]
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, hw,
          mul_inv_cancel₀ hτ_pos.ne']
    rw [hδ_inv, lemniscateLength, hset,
      hausdorffMeasure_one_image_mul (Complex.ofReal_ne_zero.mpr hδ_pos.ne'),
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← mul_assoc,
      inv_mul_cancel₀ hδ_pos.ne', one_mul]
  -- Scaling for P r
  have hlem_P : (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (P r)).toReal =
      (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹}).toReal := by
    have hc_ne : ((δ : ℂ) * rot) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hrot_ne
    have hc_norm : ‖(δ : ℂ) * rot‖ = δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, hrot_norm, mul_one]
    have hHeval : ∀ w : ℂ, (H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) =
        cexp (t * I) * ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) * (P r).eval ((δ : ℂ) * rot * w) := by
      intro w
      dsimp [H, F]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X]
      have h1 : ((1 - (r : ℂ) ^ 2)⁻¹) = ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) := by push_cast; ring
      rw [h1]
      have h2 : cexp (t * I) * cexp (-t * I) = 1 := by
        rw [← Complex.exp_add]
        have : (t : ℂ) * I + -(t : ℂ) * I = 0 := by ring
        rw [this, Complex.exp_zero]
      have h3 : ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) * (r : ℂ) + (((1 + r)⁻¹ : ℝ) : ℂ) -
          ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) = 0 := by
        have hreal : (1 - r ^ 2)⁻¹ * r + (1 + r)⁻¹ - (1 - r ^ 2)⁻¹ = 0 := by
          have h1r : 1 + r ≠ 0 := by linarith [hr.1]
          field_simp [hτ_pos.ne', h1r]
          ring
        exact_mod_cast hreal
      have h4 : cexp (t * I) * (((1 - r ^ 2 : ℝ)⁻¹ : ℂ) *
          ((P r).eval ((δ : ℂ) * (rot * w)) + (r : ℂ) * cexp (-t * I))) +
          (((1 + r)⁻¹ : ℝ) : ℂ) - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) =
          cexp (t * I) * ((1 - r ^ 2 : ℝ)⁻¹ : ℂ) * (P r).eval ((δ : ℂ) * rot * w) +
          (((1 - r ^ 2 : ℝ)⁻¹ : ℂ) * (r : ℂ) * (cexp (t * I) * cexp (-t * I)) +
            (((1 + r)⁻¹ : ℝ) : ℂ) - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)) := by
        rw [mul_assoc (δ : ℂ) rot w]
        ring
      rw [h4, h2, mul_one, h3, add_zero]
    have hnorm_T : ‖((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
    have hset : lemniscate (P r) =
        (fun w : ℂ => ((δ : ℂ) * rot) * w) ''
          {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹} := by
      ext z
      constructor
      · intro hz
        refine ⟨((δ : ℂ) * rot)⁻¹ * z, ?_, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]⟩
        simp only [lemniscate, mem_setOf_eq] at hz
        simp only [mem_setOf_eq]
        rw [hHeval, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul,
          norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          hnorm_T, hz, mul_one]
      · rintro ⟨w, hw, rfl⟩
        simp only [lemniscate, mem_setOf_eq]
        simp only [mem_setOf_eq] at hw
        rw [hHeval, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          hnorm_T] at hw
        exact mul_left_cancel₀ hT_pos.ne' (by linarith)
    rw [hδ_inv, lemniscateLength, hset, hausdorffMeasure_one_image_mul hc_ne, hc_norm,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← mul_assoc,
      inv_mul_cancel₀ hδ_pos.ne', one_mul]
  -- Split X^n circle into near and far
  have hsplit_X :
      (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹}).toReal =
      (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖w ^ n‖ ≤ R}).toReal +
      (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖}).toReal := by
    have hunion : {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹} =
        {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖w ^ n‖ ≤ R} ∪
        {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖} := by
      ext w
      simp only [mem_union, mem_setOf_eq]
      constructor
      · intro h; rcases le_or_gt ‖w ^ n‖ R with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint
        {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖w ^ n‖ ≤ R}
        {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖} := by
      rw [Set.disjoint_left]
      rintro w ⟨_, hle⟩ ⟨_, hgt⟩
      linarith
    have hmeas_far : MeasurableSet
        {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖} :=
      (isClosed_eq (f := fun w : ℂ => ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖)
        (((continuous_pow n).sub continuous_const).norm) continuous_const).measurableSet.inter
        (isOpen_lt (g := fun w : ℂ => ‖w ^ n‖)
          continuous_const ((continuous_pow n).norm)).measurableSet
    rw [hunion, measure_union hdisj hmeas_far, ENNReal.toReal_add hfin_X_near_r htail.1]
  -- Split H r circle into near and far
  have hsplit_H :
      (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹}).toReal =
      (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R}).toReal +
      (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        R < ‖(H r).eval w‖}).toReal := by
    have hunion : {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹} =
        {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖(H r).eval w‖ ≤ R} ∪
        {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖(H r).eval w‖} := by
      ext w
      simp only [mem_union, mem_setOf_eq]
      constructor
      · intro h; rcases le_or_gt ‖(H r).eval w‖ R with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint
        {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖(H r).eval w‖ ≤ R}
        {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖(H r).eval w‖} := by
      rw [Set.disjoint_left]
      rintro w ⟨_, hle⟩ ⟨_, hgt⟩
      linarith
    have hmeas_far : MeasurableSet
        {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖(H r).eval w‖} :=
      (isClosed_eq (f := fun w : ℂ => ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖)
        ((((H r).continuous).sub continuous_const).norm) continuous_const).measurableSet.inter
        (isOpen_lt (g := fun w : ℂ => ‖(H r).eval w‖)
          continuous_const (((H r).continuous).norm)).measurableSet
    rw [hunion, measure_union hdisj hmeas_far, ENNReal.toReal_add hfin_H_near htail.2.1]
  -- Combine via triangle inequality
  rw [mul_sub, hlem_X, hlem_P, hsplit_X, hsplit_H, ← hline_X, ← hline_Ht]
  set xN := (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ ‖w ^ n‖ ≤ R}).toReal
  set xF := (μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖}).toReal
  set xL := (μH[1] {w : ℂ | (w ^ n).re = 0 ∧ |(w ^ n).im| ≤ R}).toReal
  set hN := (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
    ‖(H r).eval w‖ ≤ R}).toReal
  set hF := (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
    R < ‖(H r).eval w‖}).toReal
  set hL := (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal
  have heq : (xN + xF - (hN + hF)) - (xL - hL) = (xN - xL) + (hL - hN) + (xF - hF) := by ring
  rw [heq]
  have h1' : |xN - xL| < ε / 3 := hlim_X_r
  have h2' : |hL - hN| < ε / 3 := by rw [abs_sub_comm]; exact hlim_H_r
  have h3' : |xF - hF| ≤ ε / 3 := htail.2.2
  calc |(xN - xL) + (hL - hN) + (xF - hF)|
      ≤ |(xN - xL) + (hL - hN)| + |xF - hF| := abs_add_le _ _
    _ ≤ |xN - xL| + |hL - hN| + |xF - hF| := by linarith [abs_add_le (xN - xL) (hL - hN)]
    _ ≤ ε := by linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
