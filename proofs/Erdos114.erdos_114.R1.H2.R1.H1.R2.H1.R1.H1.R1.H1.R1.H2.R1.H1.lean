import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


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


namespace OMAOuterCase1


namespace Erdos114NearPart

open Polynomial MeasureTheory Set Metric Topology Real Filter Complex
open scoped ENNReal NNReal

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private noncomputable def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t


/-! Section 2: 1D Area Formula and 1D Crofton Formula -/

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma lintegral_abs_im_exp_neg_mul (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ENNReal.ofReal (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
    intro θ
    rw [im_exp_neg_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub, mul_comm]

private lemma det_smulRight_real (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

private lemma area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| =
          ∫⁻ x in s ∩ D n, ENNReal.ofReal |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, ENNReal.ofReal ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul]
  have h2 : ∀ r : ℝ, ENNReal.ofReal (2 * ‖γ' r‖) = 2 * ENNReal.ofReal ‖γ' r‖ := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

/-! Section 3: Polynomial root branches on regular real open intervals -/

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


private lemma local_branches_at_reg_curve {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    {α : ℝ → ℂ} (hα_cont : ContinuousOn α (Ioo a b))
    (hreg : ∀ z : ℂ, Q.eval z = α r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = α r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = α r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, α r₀ ∈ Uj j := fun j => by
    have ht : α r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (α r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : α r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (α r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) (‖α r₀‖ + 1) (by positivity)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - α r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - α r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - α r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  have hα_at : ContinuousAt α r₀ := hα_cont.continuousAt (Ioo_mem_nhds hr₀.1 hr₀.2)
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hα_at (min (min δ₁ δ₂) 1) (by positivity)
  let δ := min (min (r₀ - a) (b - r₀)) δ_c
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  have hδ_sub : Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b := by
    intro r hr
    have h1 : δ ≤ r₀ - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα_close : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ‖α r - α r₀‖ < min (min δ₁ δ₂) 1 := by
    intro r hr
    have h1 : dist r r₀ < δ_c := by
      rw [Real.dist_eq]
      have : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact lt_of_lt_of_le this (min_le_right _ _)
    simpa [Complex.dist_eq] using hδ_c h1
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (α r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), α r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    exact lt_of_lt_of_le (hα_close r hr) ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨δ, ψ, hδ_pos, hδ_sub, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmap : MapsTo α (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp (hα_cont.mono hδ_sub) hmap
  · intro j r hr
    exact he_symm_apply j (α r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - α r₀‖ < δ₂ := by
      rw [hw]
      exact lt_of_lt_of_le (hα_close r hr) ((min_le_left _ _).trans (min_le_right _ _))
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply hR_bound w
      rw [hw]
      have h1 : ‖α r - α r₀‖ < 1 := lt_of_lt_of_le (hα_close r hr) (min_le_right _ _)
      have h2 : ‖α r‖ ≤ ‖α r - α r₀‖ + ‖α r₀‖ := by
        simpa using norm_add_le (α r - α r₀) (α r₀)
      linarith
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_curve {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b) {α : ℝ → ℂ}
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = α r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = α r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ}
    (hα_deriv : ∀ r ∈ Ioo a b, HasStrictDerivAt α (α' r) r)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = α r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (α' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => α' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → ∃ j, γ j r = z) := by
  have hα_cont : ContinuousOn α (Ioo a b) :=
    fun r hr => (hα_deriv r hr).hasDerivAt.continuousAt.continuousWithinAt
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = α r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = α r) ∧
        (∀ z : ℂ, Q.eval z = α c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_curve hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_curve (by omega) hQm hQd hc hα_cont (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_curve (by omega) hQm hQd hc hα_cont (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = α r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_curve hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = α r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (α' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (hα_deriv r hr).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (α' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (α' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (α t))
        (α' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (α t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = α t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => α' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact hα'_cont.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_curve hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩

-- Section 4: Crofton identity for lemniscates of monic polynomials



-- ============================================================================
-- Section 3: Circle/line parameterization, branch length, and Crofton ball bound
-- ============================================================================

private noncomputable def arcX (τ y : ℝ) : ℝ :=
  τ⁻¹ - Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)

private noncomputable def arcγ (τ y : ℝ) : ℂ :=
  (arcX τ y : ℂ) + (y : ℂ) * I

private noncomputable def arcγ' (τ y : ℝ) : ℂ :=
  ((y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) : ℝ) : ℂ) + I

private noncomputable def arcR (τ R : ℝ) : ℝ :=
  R * Real.sqrt (1 - τ ^ 2 * R ^ 2 / 4)

private lemma arcγ_re (τ y : ℝ) : (arcγ τ y).re = arcX τ y := by
  simp [arcγ]

private lemma arcγ_im (τ y : ℝ) : (arcγ τ y).im = y := by
  simp [arcγ]

private lemma arcγ_injective (τ : ℝ) : Function.Injective (arcγ τ) := by
  intro y₁ y₂ h
  have := congr_arg Complex.im h
  simpa [arcγ_im] using this

private lemma arcR_pos_le {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hτR : τ * R < 1) :
    0 < arcR τ R ∧ arcR τ R ≤ R := by
  have h1 : τ ^ 2 * R ^ 2 < 1 := by nlinarith [mul_pos hτ hR]
  have hrad_pos : 0 < 1 - τ ^ 2 * R ^ 2 / 4 := by linarith
  have hrad_le : 1 - τ ^ 2 * R ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg (τ * R)]
  refine ⟨mul_pos hR (Real.sqrt_pos.mpr hrad_pos), ?_⟩
  calc arcR τ R = R * Real.sqrt (1 - τ ^ 2 * R ^ 2 / 4) := rfl
    _ ≤ R * Real.sqrt 1 := by gcongr
    _ = R := by simp

private lemma arc_rad_pos {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    0 < τ⁻¹ ^ 2 - y ^ 2 := by
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg y) hy
  have hyR : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR_nn] using hy)
  have h1 : R < τ⁻¹ := by
    have hmul : τ⁻¹ * (τ * R) < τ⁻¹ * 1 := mul_lt_mul_of_pos_left hτR (inv_pos.mpr hτ)
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, mul_one] at hmul
    exact hmul
  nlinarith [sq_nonneg y, sq_nonneg R]

private lemma arcX_bounds {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    0 ≤ arcX τ y ∧ arcX τ y ≤ τ * y ^ 2 := by
  have hrad := arc_rad_pos hτ hτR hy
  have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≤ τ⁻¹ := by
    rw [Real.sqrt_le_left (inv_nonneg.mpr hτ.le)]
    nlinarith [sq_nonneg y]
  have hnn : 0 ≤ arcX τ y := sub_nonneg.mpr hsq
  have hsum_ge : τ⁻¹ ≤ τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (τ⁻¹ ^ 2 - y ^ 2)]
  have hprod : arcX τ y * (τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) = y ^ 2 := by
    dsimp [arcX]
    have hsq2 : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
    nlinarith
  have hle : arcX τ y ≤ τ * y ^ 2 := by
    have hmul : arcX τ y * τ⁻¹ ≤ arcX τ y * (τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_ge hnn
    rw [hprod] at hmul
    have := mul_le_mul_of_nonneg_left hmul hτ.le
    have hcancel : τ * (arcX τ y * τ⁻¹) = arcX τ y := by field_simp [hτ.ne']
    linarith
  exact ⟨hnn, hle⟩

private lemma hasStrictDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasStrictDerivAt f f' x) :
    HasStrictDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf

private lemma hasStrictDerivAt_ofReal_mul_I (y : ℝ) :
    HasStrictDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
  have hid : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
    hasStrictDerivAt_ofReal_comp (hasStrictDerivAt_id y)
  simpa using hid.mul_const I

private lemma arcγ_hasStrictDerivAt {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    HasStrictDerivAt (arcγ τ) (arcγ' τ y) y := by
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR hy
  have h1 : HasStrictDerivAt (fun t : ℝ => τ⁻¹ ^ 2 - t ^ 2) (0 - (2 : ℕ) * y ^ (2 - 1)) y :=
    (hasStrictDerivAt_const y (τ⁻¹ ^ 2)).sub (hasStrictDerivAt_pow 2 y)
  have h2 := (Real.hasStrictDerivAt_sqrt hrad.ne').comp y h1
  have h3_raw := (hasStrictDerivAt_const y τ⁻¹).sub h2
  have h3_eq : (0 - 1 / (2 * Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) * (0 - (2 : ℕ) * y ^ (2 - 1))) =
      y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
    have hne : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hne]
    ring
  have h3 : HasStrictDerivAt (arcX τ) (y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) y := by
    rw [h3_eq] at h3_raw
    exact h3_raw
  exact (hasStrictDerivAt_ofReal_comp h3).add (hasStrictDerivAt_ofReal_mul_I y)

private lemma arcγ'_continuousOn {τ R : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) :
    ContinuousOn (arcγ' τ) (Icc (-R) R) := by
  intro y hy
  have habs : |y| ≤ R := abs_le.mpr hy
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR habs
  have hne : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hc1 : ContinuousAt (fun t : ℝ => t / Real.sqrt (τ⁻¹ ^ 2 - t ^ 2)) y := by
    refine continuousAt_id.div ?_ hne
    exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))
  exact ((Complex.continuous_ofReal.continuousAt.comp hc1).add continuousAt_const).continuousWithinAt

private lemma arcγ'_norm {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    ‖arcγ' τ y‖ = (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹ := by
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR hy
  have h1 : 0 < 1 - τ ^ 2 * y ^ 2 := by
    have : τ ^ 2 * (τ⁻¹ ^ 2 - y ^ 2) = 1 - τ ^ 2 * y ^ 2 := by field_simp [hτ.ne']
    nlinarith [sq_pos_of_pos hτ]
  have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
  have hne : τ⁻¹ ^ 2 - y ^ 2 ≠ 0 := hrad.ne'
  have hnorm_sq : ‖arcγ' τ y‖ ^ 2 = (1 - τ ^ 2 * y ^ 2)⁻¹ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [arcγ', Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    rw [← sq, div_pow, hsq]
    have h1' : 1 - τ ^ 2 * y ^ 2 ≠ 0 := h1.ne'
    have h1'' : 1 - y ^ 2 * τ ^ 2 ≠ 0 := by linarith
    field_simp [hne, hτ.ne', h1', h1'']
    ring
  have hrhs_nn : 0 ≤ (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrhs_sq : ((Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹) ^ 2 = (1 - τ ^ 2 * y ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h1.le]
  nlinarith [norm_nonneg (arcγ' τ y), hrhs_nn, sq_nonneg (‖arcγ' τ y‖ - (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹)]

private lemma mem_clipped_circle_iff {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hτR : τ * R < 1)
    (u : ℂ) :
    (‖u - ((τ⁻¹ : ℝ) : ℂ)‖ = τ⁻¹ ∧ ‖u‖ ≤ R) ↔ u ∈ arcγ τ '' Icc (-arcR τ R) (arcR τ R) := by
  have hT_pos : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h1 : τ ^ 2 * R ^ 2 < 1 := by nlinarith [mul_pos hτ hR]
  have hrad_pos : 0 < 1 - τ ^ 2 * R ^ 2 / 4 := by linarith
  have hR_sq : arcR τ R ^ 2 = R ^ 2 * (1 - τ ^ 2 * R ^ 2 / 4) := by
    dsimp [arcR]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  have hsub_pos : 0 < τ⁻¹ - τ * R ^ 2 / 2 := by
    have : τ * (τ⁻¹ - τ * R ^ 2 / 2) = 1 - τ ^ 2 * R ^ 2 / 2 := by field_simp [hτ.ne']
    nlinarith
  have hT_id : τ⁻¹ ^ 2 - (τ⁻¹ - τ * R ^ 2 / 2) ^ 2 = arcR τ R ^ 2 := by
    rw [hR_sq]
    field_simp [hτ.ne']
    ring
  constructor
  · rintro ⟨hcirc, hleR⟩
    have hcirc_sq : (u.re - τ⁻¹) ^ 2 + u.im ^ 2 = τ⁻¹ ^ 2 := by
      have hsq : ‖u - ((τ⁻¹ : ℝ) : ℂ)‖ ^ 2 = τ⁻¹ ^ 2 := by rw [hcirc]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hsq
      linarith [sq (u.re - τ⁻¹), sq u.im]
    have hnorm_sq : u.re ^ 2 + u.im ^ 2 = 2 * τ⁻¹ * u.re := by linarith only [hcirc_sq]
    have hu_sq : u.re ^ 2 + u.im ^ 2 ≤ R ^ 2 := by
      have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith only [hleR, norm_nonneg u]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith [sq u.re, sq u.im]
    have hre_le : u.re ≤ τ * R ^ 2 / 2 := by
      have : 2 * τ⁻¹ * u.re ≤ R ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hτ.le
      have : τ * (2 * τ⁻¹ * u.re) = 2 * u.re := by field_simp [hτ.ne']
      linarith
    have hT_sub_re : 0 ≤ τ⁻¹ - u.re := by linarith
    have hsqrt_eq : Real.sqrt (τ⁻¹ ^ 2 - u.im ^ 2) = τ⁻¹ - u.re := by
      have : τ⁻¹ ^ 2 - u.im ^ 2 = (τ⁻¹ - u.re) ^ 2 := by linarith
      rw [this, Real.sqrt_sq hT_sub_re]
    have hre_eq : u.re = arcX τ u.im := by
      dsimp [arcX]; linarith
    have him_sq : u.im ^ 2 ≤ arcR τ R ^ 2 := by
      have hge : τ⁻¹ - τ * R ^ 2 / 2 ≤ τ⁻¹ - u.re := by linarith
      have hsq_ge : (τ⁻¹ - τ * R ^ 2 / 2) ^ 2 ≤ (τ⁻¹ - u.re) ^ 2 := by nlinarith
      linarith
    have hR_pos : 0 < arcR τ R := (arcR_pos_le hτ hR hτR).1
    have him_mem : u.im ∈ Icc (-arcR τ R) (arcR τ R) := by
      have habs : |u.im| ≤ arcR τ R := by
        rw [← abs_of_pos hR_pos]
        exact sq_le_sq.mp him_sq
      exact abs_le.mp habs
    refine ⟨u.im, him_mem, ?_⟩
    apply Complex.ext
    · rw [arcγ_re, ← hre_eq]
    · rw [arcγ_im]
  · rintro ⟨y, hy, rfl⟩
    have hR_le : arcR τ R ≤ R := (arcR_pos_le hτ hR hτR).2
    have habs : |y| ≤ R := le_trans (abs_le.mpr hy) hR_le
    have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR habs
    have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
    have hcirc_sq : ‖arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)‖ ^ 2 = τ⁻¹ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, arcγ_re, Complex.ofReal_re, Complex.sub_im, arcγ_im,
        Complex.ofReal_im, sub_zero, arcX]
      nlinarith only [hsq]
    have hcirc : ‖arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)‖ = τ⁻¹ := by
      nlinarith only [hcirc_sq, norm_nonneg (arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)), hT_pos]
    have hy_sq : y ^ 2 ≤ arcR τ R ^ 2 := by
      have hR_pos : 0 < arcR τ R := (arcR_pos_le hτ hR hτR).1
      exact sq_le_sq.mpr (by simpa [abs_of_pos hR_pos] using abs_le.mpr hy)
    have hsqrt_ge : τ⁻¹ - τ * R ^ 2 / 2 ≤ Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
      rw [Real.le_sqrt hsub_pos.le hrad.le]
      linarith only [hy_sq, hT_id]
    have hre_le : arcX τ y ≤ τ * R ^ 2 / 2 := by dsimp [arcX]; linarith only [hsqrt_ge]
    have hnorm_sq : ‖arcγ τ y‖ ^ 2 ≤ R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [arcγ_re, arcγ_im]
      have h2 : arcX τ y ^ 2 + y ^ 2 = 2 * τ⁻¹ * arcX τ y := by
        dsimp [arcX]; nlinarith only [hsq]
      have h3 : 2 * τ⁻¹ * arcX τ y ≤ R ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hre_le (by positivity : 0 ≤ 2 * τ⁻¹)
        have hcancel : 2 * τ⁻¹ * (τ * R ^ 2 / 2) = R ^ 2 := by field_simp [hτ.ne']
        linarith only [hmul, hcancel]
      linarith only [h2, h3, sq (arcX τ y), sq y]
    have hnorm_le : ‖arcγ τ y‖ ≤ R := by
      nlinarith only [hnorm_sq, norm_nonneg (arcγ τ y), hR]
    exact ⟨hcirc, hnorm_le⟩

private lemma mem_clipped_line_iff {R : ℝ} (u : ℂ) :
    (u.re = 0 ∧ |u.im| ≤ R) ↔ u ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R := by
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨u.im, abs_le.mp him, ?_⟩
    apply Complex.ext <;> simp [hre]
  · rintro ⟨y, hy, rfl⟩
    simp [abs_le.mpr hy]

private noncomputable def S_sum (Q : ℂ[X]) (u : ℂ) : ℝ :=
  ∑ w ∈ (Q - C u).roots.toFinset, ‖Q.derivative.eval w‖⁻¹

private lemma S_sum_eq_sum_branches {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQd : Q.natDegree = n)
    {u : ℂ} (z : Fin n → ℂ) (hz_inj : Function.Injective z)
    (hz_eval : ∀ j, Q.eval (z j) = u) (hz_surj : ∀ w, Q.eval w = u → ∃ j, z j = w) :
    S_sum Q u = ∑ j : Fin n, ‖Q.derivative.eval (z j)‖⁻¹ := by
  have hQne : Q - C u ≠ 0 := by
    intro h0
    have hdeg : (Q - C u).natDegree = n := by
      rw [sub_eq_add_neg, ← C_neg, Polynomial.natDegree_add_C, hQd]
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hset : (Q - C u).roots.toFinset = Finset.univ.image z := by
    ext w
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · exact hz_surj w
    · rintro ⟨j, rfl⟩; exact hz_eval j
  dsimp [S_sum]
  rw [hset, Finset.sum_image (fun a _ b _ h => hz_inj h)]

private lemma coe_finset_sum_enat {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : Set.Pairwise (t : Set ι) (fun i j => Disjoint (f i) (f j))) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.mono (by simp))]

private lemma hausdorffMeasure_and_crofton_Ioo_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ} (hα_inj : Set.InjOn α (Ioo a b))
    (hα_deriv : ∀ r ∈ Ioo a b, HasStrictDerivAt α (α' r) r)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0) :
    (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum Q (α y) * ‖α' y‖) ∧
    (∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) ∧
    2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
  obtain ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩ :=
    exists_branches_on_Ioo_curve hn hQm hQd hab hα_deriv hα'_cont hreg
  have hγ_injOn : ∀ j : Fin n, Set.InjOn (γ j) (Ioo a b) := by
    intro j x hx y hy hxy
    have h1 : α x = α y := by rw [← hγQ j x hx, ← hγQ j y hy, hxy]
    exact hα_inj hx hy h1
  have hset_eq : {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), γ j '' Ioo a b := by
    ext w
    simp only [mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨y, hy, hw⟩
      obtain ⟨j, hj⟩ := hγ_surj y hy w hw.symm
      exact ⟨j, y, hy, hj⟩
    · rintro ⟨j, y, hy, rfl⟩
      exact ⟨y, hy, (hγQ j y hy).symm⟩
  have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i j => Disjoint (γ i '' Ioo a b) (γ j '' Ioo a b)) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy_eq : x = y := hα_inj hx hy (by rw [← hγQ i x hx, ← hγQ j y hy, hxy])
    subst hxy_eq
    exact hij (hγ_inj x hx hxy.symm)
  have hmeas_img : ∀ j : Fin n, MeasurableSet (γ j '' Ioo a b) := by
    intro j
    have hcont : ContinuousOn (γ j) (Ioo a b) :=
      fun r hr => (hγ_deriv j r hr).hasDerivAt.continuousAt.continuousWithinAt
    exact measurableSet_Ioo.image_of_continuousOn_injOn hcont (hγ_injOn j)
  have hμ_sum : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∑ j : Fin n, ∫⁻ y in Ioo a b, ENNReal.ofReal ‖α' y / Q.derivative.eval (γ j y)‖ := by
    rw [hset_eq, measure_biUnion_finset hdisj (fun j _ => hmeas_img j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hausdorffMeasure_one_image_Ioo_eq hab (hγ_injOn j) (fun r hr => (hγ_deriv j r hr).hasDerivAt) (hγ'_cont j)).2
  have hpart1 : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum Q (α y) * ‖α' y‖) := by
    rw [hμ_sum, ← lintegral_finsetSum' _ (fun j _ => by
      have hc : ContinuousOn (fun y => ENNReal.ofReal ‖α' y / Q.derivative.eval (γ j y)‖) (Ioo a b) :=
        ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont j).norm
      exact hc.aemeasurable measurableSet_Ioo)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
    have hS : S_sum Q (α y) = ∑ j : Fin n, ‖Q.derivative.eval (γ j y)‖⁻¹ :=
      S_sum_eq_sum_branches (by omega) hQd (fun j => γ j y) (hγ_inj y hy)
        (fun j => hγQ j y hy) (hγ_surj y hy)
    rw [hS, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_div, div_eq_inv_mul, mul_comm]
  have hcount : ∀ (θ h : ℝ),
      (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h}).encard : ℝ≥0∞) := by
    intro θ h
    have hsplit : {w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          γ j '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left, mem_image]
      constructor
      · rintro ⟨⟨y, hy, hwy⟩, him⟩
        obtain ⟨j, hj⟩ := hγ_surj y hy w hwy.symm
        exact ⟨j, y, ⟨hy, by rw [hj]; exact him⟩, hj⟩
      · rintro ⟨j, y, ⟨hy, him⟩, rfl⟩
        exact ⟨⟨y, hy, (hγQ j y hy).symm⟩, him⟩
    have hdisj' : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n)) (fun i j =>
        Disjoint (γ i '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ i y).im = h})
          (γ j '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h})) := by
      intro i hi j hj hij
      exact (hdisj hi hj hij).mono (image_mono (fun y hy => hy.1)) (image_mono (fun y hy => hy.1))
    have hnat : ({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard =
        ∑ j : Fin n, ({y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h}).encard := by
      rw [hsplit, encard_biUnion_finset _ _ hdisj']
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ((hγ_injOn j).mono (fun y hy => hy.1)).encard_image
    rw [hnat, coe_finset_sum_enat]
  have hmeas_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume := by
    intro θ
    simp_rw [hcount θ]
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).1
  have hinner : ∀ θ : ℝ,
      ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) =
      ∑ j : Fin n, ∫⁻ y in Ioo a b,
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (α' y / Q.derivative.eval (γ j y))).im| := by
    intro θ
    simp_rw [hcount θ]
    rw [lintegral_finsetSum' _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).1]
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).2
  have hmeas_j : ∀ j : Fin n, AEMeasurable (fun θ : ℝ => ∫⁻ y in Ioo a b,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (α' y / Q.derivative.eval (γ j y))).im|)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro j
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * (α' p.2 / Q.derivative.eval (γ j p.2))).im|)
        ((Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont j).comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hrest : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)).prod ((volume : Measure ℝ).restrict (Ioo a b)) =
        volume.restrict ((Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact ((hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
      (by rw [hrest])).lintegral_prod_right'
  have hmeas_θ : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) := by
    simp_rw [hinner]
    exact Finset.aemeasurable_fun_sum _ fun j _ => hmeas_j j
  have hpart2 : 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
    simp_rw [hinner]
    rw [lintegral_finsetSum' _ fun j _ => hmeas_j j, hμ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := crofton_1d_curve measurableSet_Ioo (hγ_deriv j) (hγ'_cont j)
    simp_rw [(lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) _).2] at hc
    exact hc.symm
  exact ⟨hpart1, hmeas_h, hmeas_θ, hpart2⟩

-- Decomposition of Icc a b by finitely many critical imaginary parts
private lemma finite_decomp_Icc_im {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α : ℝ → ℂ} (hα_im : ∀ y, (α y).im = y) :
    ∃ (m : ℕ) (c d : Fin m → ℝ) (S : Finset ℝ),
      (∀ j, c j < d j) ∧
      (∀ j, Ioo (c j) (d j) ⊆ Ioo a b) ∧
      Pairwise (fun i j => Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j))) ∧
      (∀ j, Disjoint (Ioo (c j) (d j)) (S : Set ℝ)) ∧
      Icc a b = (⋃ j : Fin m, Ioo (c j) (d j)) ∪ (S : Set ℝ) ∧
      (∀ j, ∀ y ∈ Ioo (c j) (d j), ∀ z : ℂ, Q.eval z = α y → Q.derivative.eval z ≠ 0) := by
  let critIm : Finset ℝ :=
    (Q.derivative.roots.toFinset.image (fun z => (Q.eval z).im)).filter (fun y => a < y ∧ y < b)
  let S : Finset ℝ := insert a (insert b critIm)
  let l : List ℝ := S.sort (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
  have hlen : l.length = S.card := S.length_sort (· ≤ ·)
  have hS_sub : ∀ x ∈ S, x ∈ Icc a b := by
    intro x hx
    simp only [S, Finset.mem_insert, critIm, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have ha_S : a ∈ S := Finset.mem_insert_self _ _
  have hb_S : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [ha_S, hb_S]
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab.ne
    exact h2 ▸ Finset.card_le_card hsub
  have hlen_ge2 : 2 ≤ l.length := by omega
  have hget_le : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) _ _ hi hj hlt
  have hget_lt : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun hi hj hij => lt_of_le_of_ne (hget_le hi hj hij.le)
      (List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) _ _ hi hj hij)
  have hl0 : l[0]'(by omega) = a := by
    have h1 : a ≤ l[0]'(by omega) := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l a).mpr ha_S)
    have h2 : l[0]'(by omega) ≤ l[k] := hget_le (by omega) hk (Nat.zero_le k)
    linarith
  have hllast : l[l.length - 1]'(by omega) = b := by
    have h1 : l[l.length - 1]'(by omega) ≤ b := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l b).mpr hb_S)
    have h2 : l[k] ≤ l[l.length - 1]'(by omega) := hget_le hk (by omega) (by omega)
    linarith
  let m := l.length - 1
  let c : Fin m → ℝ := fun j => l[j.1]'(by omega)
  let d : Fin m → ℝ := fun j => l[j.1 + 1]'(by omega)
  refine ⟨m, c, d, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hget_lt (by omega) (by omega) (Nat.lt_succ_self j.1)
  · intro j y hy
    have hc : a ≤ c j := by
      rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
    have hd : d j ≤ b := by
      rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : d i ≤ c j := hget_le (by omega) (by omega) (by omega)
      linarith [hyi.2, hyj.1]
    · have : d j ≤ c i := hget_le (by omega) (by omega) (by omega)
      linarith [hyj.2, hyi.1]
  · intro j
    rw [Set.disjoint_left]
    intro y hy hyS
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt k j.1 with hle | hgt
    · have : l[k] ≤ c j := hget_le hk (by omega) hle
      linarith [hy.1]
    · have : d j ≤ l[k] := hget_le (by omega) hk (by omega)
      linarith [hy.2]
  · ext y
    simp only [mem_union, mem_iUnion, Finset.mem_coe]
    constructor
    · intro hy
      by_cases hyS : y ∈ S
      · exact Or.inr hyS
      · left
        have hlt_b : y < l[l.length - 1]'(by omega) := by
          rw [hllast]; exact lt_of_le_of_ne hy.2 (fun h => hyS (h ▸ hb_S))
        have hgt_a : l[0]'(by omega) < y := by
          rw [hl0]; exact lt_of_le_of_ne hy.1 (fun h => hyS (h ▸ ha_S))
        have hex : ∃ k : ℕ, ∃ hk : k < l.length, y < l[k]'hk := ⟨l.length - 1, by omega, hlt_b⟩
        classical
        let k := Nat.find hex
        have hk_spec : ∃ hk : k < l.length, y < l[k]'hk := Nat.find_spec hex
        obtain ⟨hk_lt, hy_lt⟩ := hk_spec
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have heq0 : l[k]'hk_lt = l[0]'(by omega) := by congr 1
          linarith
        have hk_pred : l[k - 1]'(by omega) ≤ y := by
          by_contra hgt
          push Not at hgt
          have := Nat.find_min hex (m := k - 1) (by omega)
          exact this ⟨by omega, hgt⟩
        have hk_pred_lt : l[k - 1]'(by omega) < y := by
          refine lt_of_le_of_ne hk_pred (fun heq => hyS ?_)
          rw [← heq]
          exact (hmem_l _).mp (List.getElem_mem _)
        refine ⟨⟨k - 1, by omega⟩, hk_pred_lt, ?_⟩
        dsimp [d]
        have heq_lk : l[k - 1 + 1]'(by omega) = l[k]'hk_lt := by congr 1; omega
        linarith
    · rintro (⟨j, hy⟩ | hyS)
      · have hc : a ≤ c j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
        have hd : d j ≤ b := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · exact hS_sub y hyS
  · intro j y hy z hz hdz
    have hQ'ne : Q.derivative ≠ 0 := poly_derivative_ne_zero hn hQm hQd
    have hyab : y ∈ Ioo a b := by
      have hc : a ≤ c j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
      have hd : d j ≤ b := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyS : y ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      simp only [critIm, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
        Polynomial.mem_roots hQ'ne, Polynomial.IsRoot]
      refine ⟨⟨z, hdz, ?_⟩, hyab⟩
      rw [hz, hα_im]
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt k j.1 with hle | hgt
    · have : l[k] ≤ c j := hget_le hk (by omega) hle
      linarith [hy.1]
    · have : d j ≤ l[k] := hget_le (by omega) hk (by omega)
      linarith [hy.2]

-- Real and imaginary part polynomials of a complex polynomial
private noncomputable def rePoly (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k).re * Polynomial.X ^ k

private noncomputable def imPoly (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k).im * Polynomial.X ^ k

private lemma rePoly_eval (P : ℂ[X]) (x : ℝ) : (rePoly P).eval x = (P.eval (x : ℂ)).re := by
  dsimp [rePoly]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma imPoly_eval (P : ℂ[X]) (x : ℝ) : (imPoly P).eval x = (P.eval (x : ℂ)).im := by
  dsimp [imPoly]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma rePoly_coeff (P : ℂ[X]) (k : ℕ) : (rePoly P).coeff k = (P.coeff k).re := by
  dsimp [rePoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]

private lemma imPoly_coeff (P : ℂ[X]) (k : ℕ) : (imPoly P).coeff k = (P.coeff k).im := by
  dsimp [imPoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]

private lemma rePoly_natDegree_le (P : ℂ[X]) : (rePoly P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]

private lemma imPoly_natDegree_le (P : ℂ[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [imPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_im]

-- Fiber cardinality along a rotated line for circle preimage (ALL θ, h!)
private lemma poly_line_circle_roots_card_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {T : ℝ} (θ h : ℝ) :
    ({w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X +
    Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L - Polynomial.C (T : ℂ)
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [L]
    have hlt : (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))).natDegree <
        (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
      exact zero_lt_one
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X]
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C,
      Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_coeff_n : P.coeff n = Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    have hcomp_lc : (Q.comp L).leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
      rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul,
        hQd, hL_lc]
    have hcomp_deg : (Q.comp L).natDegree = n := by
      rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
    have hCn : (Polynomial.C (T : ℂ)).coeff n = 0 := by
      rw [Polynomial.coeff_C]; simp [show n ≠ 0 by omega]
    dsimp [P]
    rw [Polynomial.coeff_sub, hCn, sub_zero]
    have hlc : (Q.comp L).coeff n = (Q.comp L).leadingCoeff := by
      rw [← hcomp_deg, Polynomial.coeff_natDegree]
    rw [hlc, hcomp_lc, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  let q : ℝ[X] := (rePoly P) ^ 2 + (imPoly P) ^ 2 - Polynomial.C (T ^ 2)
  have hq_deg : q.natDegree ≤ 2 * n := by
    have h1 : ((rePoly P) ^ 2).natDegree ≤ 2 * n := by
      calc ((rePoly P) ^ 2).natDegree ≤ 2 * (rePoly P).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * P.natDegree := Nat.mul_le_mul_left 2 (rePoly_natDegree_le P)
        _ = 2 * n := by rw [hP_deg]
    have h2 : ((imPoly P) ^ 2).natDegree ≤ 2 * n := by
      calc ((imPoly P) ^ 2).natDegree ≤ 2 * (imPoly P).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * P.natDegree := Nat.mul_le_mul_left 2 (imPoly_natDegree_le P)
        _ = 2 * n := by rw [hP_deg]
    dsimp [q]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2))
        (by rw [Polynomial.natDegree_C]; omega))
  have hq_coeff : q.coeff (2 * n) = 1 := by
    have hmul_coeff : ∀ f : ℝ[X], f.natDegree ≤ n → (f ^ 2).coeff (2 * n) = (f.coeff n) ^ 2 := by
      intro f hf
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single n]
      · rw [show 2 * n - n = n by omega]; simp [sq]
      · intro k hk hkn
        by_cases hlt : n < k
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hlt), zero_mul]
        · have h2 : n < 2 * n - k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h2), mul_zero]
      · intro hn_mem; exfalso; exact hn_mem (Finset.mem_range.mpr (by omega))
    dsimp [q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add,
      hmul_coeff (rePoly P) (hP_deg ▸ rePoly_natDegree_le P),
      hmul_coeff (imPoly P) (hP_deg ▸ imPoly_natDegree_le P),
      Polynomial.coeff_C, if_neg (by omega), sub_zero,
      rePoly_coeff, imPoly_coeff, hP_coeff_n, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hq_coeff; norm_num at hq_coeff
  let φ : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
  have hsub : {w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} ⊆
      φ '' (q.roots.toFinset : Set ℝ) := by
    intro w ⟨hcirc, him⟩
    let t : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * w).re
    have hw_eq : φ t = w := by
      dsimp [φ, t]
      have hreim : ((Complex.exp (-(θ : ℂ) * Complex.I) * w).re : ℂ) +
          ((Complex.exp (-(θ : ℂ) * Complex.I) * w).im : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) * w := Complex.re_add_im _
      rw [← him, hreim, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    refine ⟨t, ?_, hw_eq⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    have hL_eval : L.eval (t : ℂ) = w := by
      dsimp [L]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_add]
      exact hw_eq
    have hP_eval : P.eval (t : ℂ) = Q.eval w - (T : ℂ) := by
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_C, hL_eval]
    dsimp [q]
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_C, rePoly_eval, imPoly_eval, hP_eval]
    have hsq : (Q.eval w - (T : ℂ)).re ^ 2 + (Q.eval w - (T : ℂ)).im ^ 2 = T ^ 2 := by
      have h1 : ‖Q.eval w - (T : ℂ)‖ ^ 2 = T ^ 2 := by rw [hcirc]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    linarith
  calc ({w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard
      ≤ (φ '' (q.roots.toFinset : Set ℝ)).encard := Set.encard_le_encard hsub
    _ ≤ (q.roots.toFinset : Set ℝ).encard := Set.encard_image_le _ _
    _ = (q.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (q.roots.card : ℕ∞) := by exact_mod_cast Multiset.toFinset_card_le q.roots
    _ ≤ (q.natDegree : ℕ∞) := by exact_mod_cast Polynomial.card_roots' q
    _ ≤ (2 * n : ℕ) := by exact_mod_cast hq_deg

-- Fiber cardinality along a rotated line for vertical line Re(Q(w)) = 0 (when cos(nθ) ≠ 0)
private lemma poly_line_re_roots_card_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {θ : ℝ} (hcos : Real.cos ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    ({w : ℂ | (Q.eval w).re = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X +
    Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [L]
    have hlt : (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))).natDegree <
        (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
      exact zero_lt_one
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X]
  have hP_deg : P.natDegree = n := by
    dsimp [P]; rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_coeff_n : P.coeff n = Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    have hcomp_lc : P.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
      dsimp [P]
      rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul,
        hQd, hL_lc]
    have hlc : P.coeff n = P.leadingCoeff := by
      rw [← hP_deg, Polynomial.coeff_natDegree]
    rw [hlc, hcomp_lc, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  let q : ℝ[X] := rePoly P
  have hq_deg : q.natDegree ≤ n := hP_deg ▸ rePoly_natDegree_le P
  have hq_coeff : q.coeff n = Real.cos ((n : ℝ) * θ) := by
    dsimp [q]; rw [rePoly_coeff, hP_coeff_n, Complex.exp_ofReal_mul_I_re]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hq_coeff; exact hcos hq_coeff.symm
  let φ : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
  have hsub : {w : ℂ | (Q.eval w).re = 0 ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} ⊆
      φ '' (q.roots.toFinset : Set ℝ) := by
    intro w ⟨hre, him⟩
    let t : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * w).re
    have hw_eq : φ t = w := by
      dsimp [φ, t]
      have hreim : ((Complex.exp (-(θ : ℂ) * Complex.I) * w).re : ℂ) +
          ((Complex.exp (-(θ : ℂ) * Complex.I) * w).im : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) * w := Complex.re_add_im _
      rw [← him, hreim, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    refine ⟨t, ?_, hw_eq⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    have hL_eval : L.eval (t : ℂ) = w := by
      dsimp [L]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_add]
      exact hw_eq
    dsimp [q, P]
    rw [rePoly_eval, Polynomial.eval_comp, hL_eval, hre]
  calc ({w : ℂ | (Q.eval w).re = 0 ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard
      ≤ (φ '' (q.roots.toFinset : Set ℝ)).encard := Set.encard_le_encard hsub
    _ ≤ (q.roots.toFinset : Set ℝ).encard := Set.encard_image_le _ _
    _ = (q.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (q.roots.card : ℕ∞) := by exact_mod_cast Multiset.toFinset_card_le q.roots
    _ ≤ (q.natDegree : ℕ∞) := by exact_mod_cast Polynomial.card_roots' q
    _ ≤ (n : ℕ) := by exact_mod_cast hq_deg
    _ ≤ (2 * n : ℕ) := by exact_mod_cast (show n ≤ 2 * n by omega)

private lemma cos_mul_ne_zero_ae {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)), Real.cos ((n : ℝ) * θ) ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {θ : ℝ | Real.cos ((n : ℝ) * θ) = 0} ⊆
      ⋃ k : ℤ, {((k : ℝ) * Real.pi + Real.pi / 2) / (n : ℝ)} := by
    intro θ hθ
    rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hθ
    obtain ⟨k, hk⟩ := hθ
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Set.mem_singleton_iff]
    field_simp [hn_pos.ne']
    linarith
  have hzero : volume {θ : ℝ | Real.cos ((n : ℝ) * θ) = 0} = 0 := by
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun k => by simp
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with θ hθ _
  exact hθ

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_lt_of_lt {s : Multiset ℂ} (hs : s ≠ 0) {c : ℝ} (hc : 0 < c)
    {f : ℂ → ℝ} (hf : ∀ z ∈ s, c < f z) :
    c ^ s.card < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha : c < f a := hf a (Multiset.mem_cons_self a t)
    rcases eq_or_ne t 0 with rfl | ht_ne
    · simp [ha]
    · have ht_lt := ih ht_ne (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
      have hc_pow : 0 < c ^ t.card := pow_pos hc _
      nlinarith

-- Root-product covering lemma: Q⁻¹(closedBall v δ) ⊆ ⋃ z ∈ (Q - C v).roots, closedBall z (δ^(1/n))
private lemma exists_root_close_of_eval_sub_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {w : ℂ} (hw : ‖Q.eval w - v‖ ≤ δ) :
    ∃ z ∈ (Q - Polynomial.C v).roots.toFinset, ‖w - z‖ ≤ δ ^ (1 / (n : ℝ)) := by
  have hPm : (Q - Polynomial.C v).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    have hlt : (Polynomial.C (-v)).natDegree < Q.natDegree := by
      rw [Polynomial.natDegree_C, hQd]; omega
    rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      hQm.leadingCoeff]
  have hPd : (Q - Polynomial.C v).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
  have hsplit : (Q - Polynomial.C v).Splits := IsAlgClosed.splits _
  have hcard : (Q - Polynomial.C v).roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hPd]
  have hprod_poly : ((Q - Polynomial.C v).roots.map
      (fun z => Polynomial.X - Polynomial.C z)).prod = Q - Polynomial.C v :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm (by rw [hcard, hPd])
  have hprod_eval : ‖Q.eval w - v‖ = ((Q - Polynomial.C v).roots.map (fun z => ‖w - z‖)).prod := by
    have hev := congr_arg (Polynomial.eval w) hprod_poly.symm
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hev
    rw [hev, norm_multiset_prod_complex, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl
    intro z _; simp [Function.comp]
  by_contra hnone
  push Not at hnone
  have hgt : ∀ z ∈ (Q - Polynomial.C v).roots, δ ^ (1 / (n : ℝ)) < ‖w - z‖ := fun z hz =>
    hnone z (Multiset.mem_toFinset.mpr hz)
  have hne : (Q - Polynomial.C v).roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hprod_gt := multiset_prod_lt_of_lt hne (Real.rpow_pos_of_pos hδ _) hgt
  rw [hcard, ← hprod_eval] at hprod_gt
  have hpow_eq : (δ ^ (1 / (n : ℝ))) ^ n = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one]
  linarith

-- Uniform Cauchy-Crofton ball bound for BOTH circle and vertical line!
private lemma crofton_preimage_ball_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ} (hα_im : ∀ y, (α y).im = y)
    (hα_deriv : ∀ y ∈ Ioo a b, HasStrictDerivAt α (α' y) y)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ y ∈ Icc a b, ‖α y - v‖ ≤ δ)
    (hcurve : (∃ T : ℝ, ∀ y ∈ Icc a b, ‖α y - (T : ℂ)‖ = T) ∨
      (∀ y ∈ Icc a b, (α y).re = 0)) :
    (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * δ ^ (1 / (n : ℝ))) := by
  have hα_inj : Function.Injective α := fun y₁ y₂ h => by
    have := congr_arg Complex.im h; simpa [hα_im] using this
  obtain ⟨m, c, d, S, hcd, hsub_ab, hdisj_Ioo, hdisj_S, hdecomp, hreg⟩ :=
    finite_decomp_Icc_im hn hQm hQd hab hα_im
  have hS_pre_fin : {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)}.Finite := by
    have hQne : ∀ u : ℂ, Q - Polynomial.C u ≠ 0 := fun u h0 => by
      have : (Q - Polynomial.C u).natDegree = n := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
      rw [h0, Polynomial.natDegree_zero] at this; omega
    have hsub_fin : {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} ⊆
        ⋃ y ∈ S, ((Q - Polynomial.C (α y)).roots.toFinset : Set ℂ) := by
      rintro w ⟨y, hyS, hwy⟩
      refine Set.mem_iUnion₂.mpr ⟨y, hyS, ?_⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQne (α y)),
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hwy, sub_self]
    exact (S.finite_toSet.biUnion fun y _ => Finset.finite_toSet _).subset hsub_fin
  have hS_zero : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} = 0 :=
    hausdorffMeasure_one_finite_eq_zero hS_pre_fin
  have hpre_eq : {w : ℂ | Q.eval w ∈ α '' Icc a b} =
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) ∪
      {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} := by
    ext w
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_univ, exists_true_left, mem_image]
    constructor
    · rintro ⟨y, hy, hwy⟩
      rw [hdecomp] at hy
      rcases hy with hyI | hyS
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyI
        exact Or.inl ⟨j, y, hj, hwy⟩
      · exact Or.inr ⟨y, hyS, hwy⟩
    · rintro (⟨j, y, hj, hwy⟩ | ⟨y, hyS, hwy⟩)
      · exact ⟨y, by rw [hdecomp]; exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩), hwy⟩
      · exact ⟨y, by rw [hdecomp]; exact Or.inr hyS, hwy⟩
  have hle_sum : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
    rw [hpre_eq]
    calc (μH[1] : Measure ℂ) ((⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) ∪ {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)})
        ≤ (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) +
          (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} := measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) := by rw [hS_zero, add_zero]
      _ ≤ ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} :=
          measure_biUnion_finset_le _ _
  have hcr_all : ∀ j : Fin m,
      (∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume) ∧
      AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) ∧
      2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := fun j =>
    let h := hausdorffMeasure_and_crofton_Ioo_curve hn hQm hQd (hcd j) hα_inj.injOn
      (fun y hy => hα_deriv y (hsub_ab j hy)) (hα'_cont.mono (hsub_ab j)) (hreg j)
    ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  let ρ : ℝ := δ ^ (1 / (n : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hδ _
  let U : ℝ → Set ℝ := fun θ =>
    ⋃ z ∈ (Q - Polynomial.C v).roots.toFinset,
      Icc ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im - ρ)
          ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im + ρ)
  have hU_meas : ∀ θ : ℝ, MeasurableSet (U θ) := fun θ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hU_vol : ∀ θ : ℝ, (volume : Measure ℝ) (U θ) ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
    intro θ
    calc (volume : Measure ℝ) (U θ)
        ≤ ∑ z ∈ (Q - Polynomial.C v).roots.toFinset,
            (volume : Measure ℝ) (Icc ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im - ρ)
              ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im + ρ)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _z ∈ (Q - Polynomial.C v).roots.toFinset, ENNReal.ofReal (2 * ρ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ((Q - Polynomial.C v).roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
          gcongr
          have hcard : (Q - Polynomial.C v).roots.toFinset.card ≤ n := by
            calc (Q - Polynomial.C v).roots.toFinset.card
                ≤ (Q - Polynomial.C v).roots.card := Multiset.toFinset_card_le _
              _ ≤ (Q - Polynomial.C v).natDegree := Polynomial.card_roots' _
              _ = n := by rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
          exact_mod_cast hcard
  have hfiber_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)),
      ∀ h : ℝ,
        (∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) ≤
        (U θ).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h := by
    have hcard_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)),
        ∀ h : ℝ, ({w : ℂ | Q.eval w ∈ α '' Icc a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
      rcases hcurve with ⟨T, hT⟩ | hre0
      · filter_upwards with θ h
        refine le_trans (Set.encard_le_encard ?_) (poly_line_circle_roots_card_le hn hQm hQd (T := T) θ h)
        rintro w ⟨⟨y, hy, hwy⟩, him⟩
        exact ⟨by rw [← hwy]; exact hT y hy, him⟩
      · filter_upwards [cos_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hcos h
        refine le_trans (Set.encard_le_encard ?_) (poly_line_re_roots_card_le hn hQm hQd hcos h)
        rintro w ⟨⟨y, hy, hwy⟩, him⟩
        exact ⟨by rw [← hwy]; exact hre0 y hy, him⟩
    filter_upwards [hcard_ae] with θ hcard h
    have hdisj_w : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i j =>
        Disjoint
          {w : ℂ | Q.eval w ∈ α '' Ioo (c i) (d i) ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro w ⟨⟨y₁, hy₁, h₁⟩, _⟩ ⟨⟨y₂, hy₂, h₂⟩, _⟩
      have heq : y₁ = y₂ := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp (hdisj_Ioo hij) hy₁ hy₂
    rw [← coe_finset_sum_enat, ← encard_biUnion_finset _ _ hdisj_w]
    by_cases hh : h ∈ U θ
    · rw [Set.indicator_of_mem hh]
      have hle_nat : (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
        refine le_trans (Set.encard_le_encard ?_) (hcard h)
        intro w hw
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_image] at hw ⊢
        obtain ⟨j, ⟨y, hy, hwy⟩, him⟩ := hw
        exact ⟨⟨y, Ioo_subset_Icc_self (hsub_ab j hy), hwy⟩, him⟩
      exact_mod_cast hle_nat
    · rw [Set.indicator_of_notMem hh]
      suffices hemp : (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}) = ∅ by
        rw [hemp, Set.encard_empty]; simp
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_image] at hw
      obtain ⟨j, ⟨y, hy, hwy⟩, him⟩ := hw
      have hyIcc : y ∈ Icc a b := Ioo_subset_Icc_self (hsub_ab j hy)
      have hclose : ‖Q.eval w - v‖ ≤ δ := by rw [← hwy]; exact hball y hyIcc
      obtain ⟨z, hz, hwz⟩ := exists_root_close_of_eval_sub_le (by omega) hQm hQd v hδ hclose
      apply hh
      refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      have hdiff : |h - (Complex.exp (-(θ : ℂ) * Complex.I) * z).im| ≤ ρ := by
        rw [← him, ← Complex.sub_im, ← mul_sub]
        calc |(Complex.exp (-(θ : ℂ) * Complex.I) * (w - z)).im|
            ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (w - z)‖ := Complex.abs_im_le_norm _
          _ = ‖w - z‖ := by
              rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ ρ := hwz
      exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
  have h2le : 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
    calc 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b}
        ≤ 2 * ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
          gcongr
      _ = ∑ j : Fin m, 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
          rw [Finset.mul_sum]
      _ = ∑ j : Fin m, ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          exact Finset.sum_congr rfl fun j _ => (hcr_all j).2.2
      _ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∑ j : Fin m, ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          rw [← lintegral_finsetSum' _ fun j _ => (hcr_all j).2.1]
      _ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∫⁻ h : ℝ, ∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
          rw [← lintegral_finsetSum' _ fun j _ => (hcr_all j).1 θ]
      _ ≤ ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            (((2 * n : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfiber_ae] with θ hθ
          calc ∫⁻ h : ℝ, ∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
                (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)
              ≤ ∫⁻ h : ℝ, (U θ).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h :=
                lintegral_mono hθ
            _ = ((2 * n : ℕ) : ℝ≥0∞) * (volume : Measure ℝ) (U θ) := by
                rw [lintegral_indicator (hU_meas θ), setLIntegral_const]
            _ ≤ ((2 * n : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ)) := by
                gcongr; exact hU_vol θ
      _ = ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
          have h1 : ((2 * n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          have h2 : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
          rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hhalf : ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) =
      2 * ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [hhalf] at h2le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h2le

-- ============================================================================
-- Section 4: Convergence on a compact regular interval [a, b]
-- ============================================================================

private lemma poly_eval_uniform_converge {n : ℕ} (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (∀ z : ℂ, ‖z‖ ≤ M → ‖(H r).eval z - H_t.eval z‖ ≤ ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ M → ‖(H r).derivative.eval z - H_t.derivative.eval z‖ ≤ ε) := by
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hsum1 : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (n + 1),
      ‖(H r).coeff k - H_t.coeff k‖ * M ^ k) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range (n + 1), (0 : ℝ) * M ^ k := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hk : Tendsto (fun r => ‖(H r).coeff k - H_t.coeff k‖) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using ((hconv k).sub (tendsto_const_nhds (x := H_t.coeff k))).norm
    exact hk.mul tendsto_const_nhds
  have hsum2 : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (0 : ℝ) * M ^ k := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hk : Tendsto (fun r => ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using ((hconv (k + 1)).sub (tendsto_const_nhds (x := H_t.coeff (k + 1)))).norm
    exact (tendsto_const_nhds.mul hk).mul tendsto_const_nhds
  have hev1 : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∑ k ∈ Finset.range (n + 1), ‖(H r).coeff k - H_t.coeff k‖ * M ^ k ≤ ε :=
    (hsum1.eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
  have hev2 : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k ≤ ε :=
    (hsum2.eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
  filter_upwards [hmem_Ioo, hev1, hev2] with r hr h1 h2
  constructor
  · intro z hz
    have heq : (H r).eval z - H_t.eval z =
        ∑ k ∈ Finset.range (n + 1), ((H r).coeff k - H_t.coeff k) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, (hH r hr).2, hHd,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    calc ‖∑ k ∈ Finset.range (n + 1), ((H r).coeff k - H_t.coeff k) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖((H r).coeff k - H_t.coeff k) * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(H r).coeff k - H_t.coeff k‖ * M ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
      _ ≤ ε := h1
  · intro z hz
    have hev_der : ∀ (Q : ℂ[X]), Q.natDegree = n →
        Q.derivative.eval z = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
      intro Q hQd
      by_cases hn0 : n = 0
      · subst hn0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQd, Polynomial.derivative_C]
        simp
      · rw [Polynomial.eval_eq_sum_range' (n := n)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_derivative]; push_cast; ring
        · calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
            _ = n - 1 := by rw [hQd]
            _ < n := by omega
    have heq : (H r).derivative.eval z - H_t.derivative.eval z =
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k := by
      rw [hev_der (H r) (hH r hr).2, hev_der H_t hHd, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    calc ‖∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ := by positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) hnn
      _ ≤ ε := h2

private lemma poly_uniform_norm_bound {n : ℕ} (hn : 1 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ M > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1), ∀ z : ℂ, ‖(H r).eval z‖ ≤ B → ‖z‖ ≤ M := by
  let C : ℝ := (∑ k ∈ Finset.range n, ‖H_t.coeff k‖) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖H_t.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨max 1 (B + C + 1), by positivity, ?_⟩
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hsum : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range n, ‖(H r).coeff k‖)
      (nhdsWithin 1 (Iio 1)) (nhds (∑ k ∈ Finset.range n, ‖H_t.coeff k‖)) :=
    tendsto_finsetSum _ fun k _ => (hconv k).norm
  have hsum_le : ∀ᶠ r in nhdsWithin 1 (Iio 1), ∑ k ∈ Finset.range n, ‖(H r).coeff k‖ ≤ C :=
    (hsum.eventually (gt_mem_nhds (show ∑ k ∈ Finset.range n, ‖H_t.coeff k‖ < C by linarith))).mono
      fun _ h => h.le
  filter_upwards [hmem_Ioo, hsum_le] with r hr hC z hz
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hgt.le
  have hzBC : B + C + 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hgt
  have heval : (H r).eval z = z ^ n + ∑ k ∈ Finset.range n, (H r).coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, (hH r hr).2, Finset.sum_range_succ, add_comm]
    have hlc : (H r).coeff n = 1 := by
      rw [← (hH r hr).2, Polynomial.coeff_natDegree, (hH r hr).1.leadingCoeff]
    rw [hlc, one_mul]
  have hsum_bd : ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖ ≤ C * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖(H r).coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖(H r).coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk' : k ≤ n - 1 := by rw [Finset.mem_range] at hk; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk') (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖(H r).coeff k‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖z‖ ^ (n - 1) := mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg z) _)
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hpow1 : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have htri : ‖z‖ ^ n - ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖ ≤ ‖(H r).eval z‖ := by
    rw [heval, ← norm_pow]
    have := norm_sub_norm_le (z ^ n) (-(∑ k ∈ Finset.range n, (H r).coeff k * z ^ k))
    simpa [sub_neg_eq_add, norm_neg] using this
  nlinarith

-- Uniform lower bound on ‖(H r)'(w)‖ along arcγ (1 - r^2) '' Icc a b
private lemma uniform_deriv_lower_bound {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHm : H_t.Monic) (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (hsub : Icc a b ⊆ Ioo (-R) R)
    (hreg : ∀ y ∈ Icc a b, ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    ∃ c₀ > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∀ y ∈ Icc a b, ∀ w : ℂ, (H r).eval w = arcγ (1 - r ^ 2) y →
        c₀ ≤ ‖(H r).derivative.eval w‖ := by
  let Lset : Set ℂ := (fun y : ℝ => (y : ℂ) * I) '' Icc a b
  have hL_comp : IsCompact Lset :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hL_closed : IsClosed Lset := hL_comp.isClosed
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := poly_norm_bound_of_eval_le hHm (by omega) R hR.le
  let K₀ : Set ℂ := {w : ℂ | H_t.eval w ∈ Lset}
  have hK₀_closed : IsClosed K₀ := hL_closed.preimage H_t.continuous
  have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : ℂ) M₀ := by
    rintro w ⟨y, hy, hwy⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply hM₀ w
    rw [← hwy, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    exact (abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℂ) M₀).of_isClosed_subset hK₀_closed hK₀_sub
  have hK₀_ne : K₀.Nonempty := by
    have hdeg : (H_t - Polynomial.C ((a : ℂ) * I)).degree ≠ 0 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.degree_eq_natDegree (by
        intro h0; have : (H_t + Polynomial.C (-((a : ℂ) * I))).natDegree = n := by
          rw [Polynomial.natDegree_add_C, hHd]
        rw [h0, Polynomial.natDegree_zero] at this; omega)]
      rw [Polynomial.natDegree_add_C, hHd]
      exact_mod_cast (show n ≠ 0 by omega)
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root (H_t - Polynomial.C ((a : ℂ) * I)) hdeg
    refine ⟨w₀, a, left_mem_Icc.mpr hab.le, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hw₀
    exact hw₀.symm
  obtain ⟨w₁, hw₁K, hw₁min⟩ := hK₀_comp.exists_isMinOn hK₀_ne
    (H_t.derivative.continuous.norm.continuousOn)
  set c₁ : ℝ := ‖H_t.derivative.eval w₁‖
  have hc₁_pos : 0 < c₁ := by
    rcases hw₁K with ⟨y, hy, hwy⟩
    exact norm_pos_iff.mpr (hreg y hy w₁ hwy.symm)
  obtain ⟨M, hM_pos, hM_ev⟩ := poly_uniform_norm_bound (by omega : 1 ≤ n) H_t H hH hconv
    (show (0 : ℝ) ≤ R + 1 by linarith)
  let K_bad : Set ℂ := Metric.closedBall (0 : ℂ) M ∩ {w : ℂ | ‖H_t.derivative.eval w‖ ≤ 3 * c₁ / 4}
  have hK_bad_comp : IsCompact K_bad :=
    (isCompact_closedBall (0 : ℂ) M).inter_right
      (isClosed_le H_t.derivative.continuous.norm continuous_const)
  have hδ₀_exists : ∃ δ₀ > 0, ∀ w ∈ K_bad, ∀ y ∈ Icc a b, δ₀ ≤ ‖H_t.eval w - (y : ℂ) * I‖ := by
    by_cases hne : K_bad.Nonempty
    · have hcont : ContinuousOn (fun w : ℂ => Metric.infDist (H_t.eval w) Lset) K_bad :=
        ((Metric.continuous_infDist_pt Lset).comp H_t.continuous).continuousOn
      obtain ⟨w₂, hw₂, hw₂min⟩ := hK_bad_comp.exists_isMinOn hne hcont
      have hpos : 0 < Metric.infDist (H_t.eval w₂) Lset := by
        have hL_ne : Lset.Nonempty := ⟨(a : ℂ) * I, a, left_mem_Icc.mpr hab.le, rfl⟩
        rw [← hL_closed.notMem_iff_infDist_pos hL_ne]
        intro hmem
        have : c₁ ≤ ‖H_t.derivative.eval w₂‖ := hw₁min hmem
        have : ‖H_t.derivative.eval w₂‖ ≤ 3 * c₁ / 4 := hw₂.2
        linarith
      refine ⟨Metric.infDist (H_t.eval w₂) Lset, hpos, fun w hw y hy => ?_⟩
      calc Metric.infDist (H_t.eval w₂) Lset ≤ Metric.infDist (H_t.eval w) Lset := hw₂min hw
        _ ≤ dist (H_t.eval w) ((y : ℂ) * I) := Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
        _ = ‖H_t.eval w - (y : ℂ) * I‖ := Complex.dist_eq _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hne] at hw; exact hw.elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ₀_exists
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτ_pos : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio (1 : ℝ)), 0 < 1 - r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    nlinarith [Set.mem_Iio.mp hr1, Set.mem_Ioi.mp hr0]
  have hτR_small : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (1 - r ^ 2) * R < 1 ∧ (1 - r ^ 2) * R ^ 2 < min (δ₀ / 2) 1 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    exact (h1.eventually (gt_mem_nhds zero_lt_one)).and
      (h2.eventually (gt_mem_nhds (lt_min (half_pos hδ₀_pos) zero_lt_one)))
  have hunif := poly_eval_uniform_converge H_t H hHd hH hconv hM_pos.le
    (lt_min (half_pos hδ₀_pos) (show 0 < c₁ / 4 by linarith))
  refine ⟨c₁ / 2, half_pos hc₁_pos, ?_⟩
  filter_upwards [hM_ev, hτ_pos, hτR_small, hunif] with r hMr hτp hτs ⟨hu1, hu2⟩ y hy w hw
  have habs : |y| ≤ R := abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩
  have hax := arcX_bounds hτp hτs.1 habs
  have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using habs)
  have hax_lt : arcX (1 - r ^ 2) y < min (δ₀ / 2) 1 := by
    calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
      _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
      _ < min (δ₀ / 2) 1 := hτs.2
  have hw_norm : ‖w‖ ≤ M := by
    apply hMr w
    rw [hw]
    have hnorm : ‖arcγ (1 - r ^ 2) y‖ ≤ ‖(arcX (1 - r ^ 2) y : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hax.1, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs] at hnorm
    have : arcX (1 - r ^ 2) y < 1 := lt_of_lt_of_le hax_lt (min_le_right _ _)
    linarith
  by_contra hlt
  push Not at hlt
  have hHt'_le : ‖H_t.derivative.eval w‖ ≤ 3 * c₁ / 4 := by
    have hdiff : ‖H_t.derivative.eval w - (H r).derivative.eval w‖ ≤ c₁ / 4 := by
      rw [norm_sub_rev]
      exact le_trans (hu2 w hw_norm) (min_le_right _ _)
    have htri' : ‖H_t.derivative.eval w‖ ≤ ‖H_t.derivative.eval w - (H r).derivative.eval w‖ +
        ‖(H r).derivative.eval w‖ := by
      simpa using norm_add_le (H_t.derivative.eval w - (H r).derivative.eval w) ((H r).derivative.eval w)
    linarith
  have hw_bad : w ∈ K_bad := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_norm, hHt'_le⟩
  have hge := hδ₀ w hw_bad y hy
  have hdiff1 : ‖H_t.eval w - (H r).eval w‖ ≤ δ₀ / 2 := by
    rw [norm_sub_rev]
    exact le_trans (hu1 w hw_norm) (min_le_left _ _)
  have hdiff2 : ‖(H r).eval w - (y : ℂ) * I‖ < δ₀ / 2 := by
    rw [hw, arcγ, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hax.1]
    exact lt_of_lt_of_le hax_lt (min_le_left _ _)
  have htri : ‖H_t.eval w - (y : ℂ) * I‖ ≤ ‖H_t.eval w - (H r).eval w‖ + ‖(H r).eval w - (y : ℂ) * I‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (H_t.eval w - (H r).eval w) ((H r).eval w - (y : ℂ) * I)
  linarith

-- Pointwise convergence of S_sum (H r) (arcγ (1 - r^2) y) → S_sum H_t (y * I) via Banach fixed point!
private lemma S_sum_tendsto_at_reg {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ R)
    (hreg : ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    Tendsto (fun r : ℝ => S_sum (H r) (arcγ (1 - r ^ 2) y))
      (nhdsWithin 1 (Iio 1)) (nhds (S_sum H_t ((y : ℂ) * I))) := by
  obtain ⟨z, hz_inj, hz_eval, hz_surj, hz_der⟩ := poly_regular_roots_equiv (by omega) hHd hreg
  have hz_der_ne : ∀ j : Fin n, H_t.derivative.eval (z j) ≠ 0 := fun j => hreg (z j) (hz_eval j)
  have hS_t : S_sum H_t ((y : ℂ) * I) = ∑ j : Fin n, ‖H_t.derivative.eval (z j)‖⁻¹ :=
    S_sum_eq_sum_branches (by omega) hHd z hz_inj hz_eval hz_surj
  have htrack : ∀ η > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∃ w : Fin n → ℂ, (∀ j, ‖w j - z j‖ ≤ η) ∧
        Function.Injective w ∧
        (∀ j, (H r).eval (w j) = arcγ (1 - r ^ 2) y) ∧
        (∀ u, (H r).eval u = arcγ (1 - r ^ 2) y → ∃ j, w j = u) := by
    intro η hη
    have hsep : ∃ d > 0, ∀ i j : Fin n, i ≠ j → 2 * d < ‖z i - z j‖ := by
      have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → 2 * d < ‖z i - z j‖ := by
        intro i j
        by_cases h : i = j
        · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
        · refine ⟨‖z i - z j‖ / 3, by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne h))],
            fun _ => by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne h))]⟩
      choose d hd_pos hd_lt using hpair
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne (fun p : Fin n × Fin n => d p.1 p.2), ?_, ?_⟩
      · show 0 < Finset.univ.inf' hne (fun p : Fin n × Fin n => d p.1 p.2)
        rw [Finset.lt_inf'_iff]; intro p _; exact hd_pos p.1 p.2
      · intro i j hij
        have hle := Finset.inf'_le (f := fun p : Fin n × Fin n => d p.1 p.2) (Finset.mem_univ (i, j))
        linarith [hd_lt i j hij]
    obtain ⟨d, hd_pos, hd_sep⟩ := hsep
    have hcont_j : ∀ j : Fin n, ∃ εj > 0, ∀ w ∈ Metric.closedBall (z j) εj,
        ‖H_t.derivative.eval w - H_t.derivative.eval (z j)‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
      intro j
      have hc := Metric.continuousAt_iff.mp (H_t.derivative.continuous.continuousAt (x := z j))
        (‖H_t.derivative.eval (z j)‖ / 4) (by positivity [norm_pos_iff.mpr (hz_der_ne j)])
      obtain ⟨δ, hδ_pos, hδ⟩ := hc
      refine ⟨δ / 2, half_pos hδ_pos, fun w hw => ?_⟩
      have hw' : dist w (z j) < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith)
      exact (by simpa [Complex.dist_eq] using (hδ hw').le)
    choose εj hεj_pos hεj_le using hcont_j
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ε₁ : ℝ := min (min η d) (Finset.univ.inf' hne_fin εj)
    have hε₁_pos : 0 < ε₁ := by
      refine lt_min (lt_min hη hd_pos) ?_
      rw [Finset.lt_inf'_iff]; intro j _; exact hεj_pos j
    have hε₁_le_η : ε₁ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have hε₁_le_d : ε₁ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    have hε₁_le_j : ∀ j : Fin n, ε₁ ≤ εj j := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le (f := εj) (Finset.mem_univ j))
    let c_min : ℝ := Finset.univ.inf' hne_fin (fun j => ‖H_t.derivative.eval (z j)‖)
    have hc_min_pos : 0 < c_min := by
      rw [Finset.lt_inf'_iff]; intro j _; exact norm_pos_iff.mpr (hz_der_ne j)
    let M : ℝ := (Finset.univ.sup' hne_fin (fun j => ‖z j‖)) + ε₁
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
        le_trans (norm_nonneg (z ⟨0, by omega⟩)) (Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ _))
      linarith
    have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
      exact ⟨hr0, hr1⟩
    have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_pow 2)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    have hτ_small : ∀ᶠ r in nhdsWithin 1 (Iio 1),
        0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 ∧ (1 - r ^ 2) * R ^ 2 < c_min * ε₁ / 4 := by
      have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa using hτ_tend.mul tendsto_const_nhds
      have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa using hτ_tend.mul tendsto_const_nhds
      filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds zero_lt_one),
        h2.eventually (gt_mem_nhds (by positivity : 0 < c_min * ε₁ / 4))] with r hr h1' h2'
      exact ⟨by nlinarith [hr.1, hr.2], h1', h2'⟩
    have hunif := poly_eval_uniform_converge H_t H hHd hH hconv hM_nn
      (lt_min (show 0 < c_min / 4 by positivity) (show 0 < c_min * ε₁ / 4 by positivity))
    filter_upwards [hmem_Ioo, hτ_small, hunif] with r hr ⟨hτp, hτR, hτR2⟩ ⟨hu1, hu2⟩
    have hex_j : ∀ j : Fin n, ∃ wj ∈ Metric.closedBall (z j) ε₁,
        (H r).eval wj = arcγ (1 - r ^ 2) y := by
      intro j
      let a_inv : ℂ := (H_t.derivative.eval (z j))⁻¹
      let T : ℂ → ℂ := fun w => w - a_inv * ((H r).eval w - arcγ (1 - r ^ 2) y)
      have hcj : c_min ≤ ‖H_t.derivative.eval (z j)‖ :=
        Finset.inf'_le (f := fun j => ‖H_t.derivative.eval (z j)‖) (Finset.mem_univ j)
      have hnorm_a : ‖a_inv‖ = ‖H_t.derivative.eval (z j)‖⁻¹ := norm_inv _
      have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - a_inv * (H r).derivative.eval w) w := fun w =>
        (hasDerivAt_id w).sub (((poly_hasStrictDerivAt (H r) w).hasDerivAt.sub_const _).const_mul a_inv)
      have hT_deriv_bd : ∀ w ∈ Metric.closedBall (z j) ε₁, ‖deriv T w‖ ≤ (1 / 2 : ℝ) := by
        intro w hw
        rw [(hT_deriv w).deriv]
        have hwM : ‖w‖ ≤ M := by
          have h1 : ‖w - z j‖ ≤ ε₁ := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
          have h2 : ‖z j‖ ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
            Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          have h3 : ‖w‖ ≤ ‖w - z j‖ + ‖z j‖ := by simpa using norm_add_le (w - z j) (z j)
          linarith
        have hfac : 1 - a_inv * (H r).derivative.eval w =
            a_inv * (H_t.derivative.eval (z j) - (H r).derivative.eval w) := by
          dsimp [a_inv]; field_simp [hz_der_ne j]
        rw [hfac, norm_mul, hnorm_a]
        have hd1 : ‖H_t.derivative.eval (z j) - H_t.derivative.eval w‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
          rw [norm_sub_rev]
          exact hεj_le j w (Metric.closedBall_subset_closedBall (hε₁_le_j j) hw)
        have hd2 : ‖H_t.derivative.eval w - (H r).derivative.eval w‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
          rw [norm_sub_rev]
          exact le_trans (hu2 w hwM) (le_trans (min_le_left _ _) (by linarith))
        have hdtri : ‖H_t.derivative.eval (z j) - (H r).derivative.eval w‖ ≤
            ‖H_t.derivative.eval (z j)‖ / 2 := by
          have htri := norm_add_le (H_t.derivative.eval (z j) - H_t.derivative.eval w)
            (H_t.derivative.eval w - (H r).derivative.eval w)
          rw [sub_add_sub_cancel] at htri
          linarith
        have hpos_j : 0 < ‖H_t.derivative.eval (z j)‖ := norm_pos_iff.mpr (hz_der_ne j)
        calc ‖H_t.derivative.eval (z j)‖⁻¹ * ‖H_t.derivative.eval (z j) - (H r).derivative.eval w‖
            ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (‖H_t.derivative.eval (z j)‖ / 2) := by gcongr
          _ = 1 / 2 := by field_simp [hpos_j.ne']
      have hT_lip : ∀ w₁ ∈ Metric.closedBall (z j) ε₁, ∀ w₂ ∈ Metric.closedBall (z j) ε₁,
          ‖T w₁ - T w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
        intro w₁ hw₁ w₂ hw₂
        exact Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w _ => (hT_deriv w).differentiableAt) hT_deriv_bd
          (convex_closedBall (z j) ε₁) hw₂ hw₁
      have hT_z0 : ‖T (z j) - z j‖ ≤ ε₁ / 2 := by
        have hsub_eq : T (z j) - z j = -(a_inv * ((H r).eval (z j) - arcγ (1 - r ^ 2) y)) := by
          dsimp [T]; ring
        rw [hsub_eq, norm_neg, norm_mul, hnorm_a]
        have hzM : ‖z j‖ ≤ M := by
          have := Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          linarith
        have hd1 : ‖(H r).eval (z j) - H_t.eval (z j)‖ ≤ c_min * ε₁ / 4 :=
          le_trans (hu1 (z j) hzM) (min_le_right _ _)
        have hd2 : ‖H_t.eval (z j) - arcγ (1 - r ^ 2) y‖ ≤ c_min * ε₁ / 4 := by
          rw [hz_eval j, arcγ, show (y : ℂ) * I - ((arcX (1 - r ^ 2) y : ℂ) + (y : ℂ) * I) =
            -(arcX (1 - r ^ 2) y : ℂ) by ring, norm_neg, Complex.norm_real]
          have hax := arcX_bounds hτp hτR hy
          rw [Real.norm_of_nonneg hax.1]
          have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using hy)
          calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
            _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
            _ ≤ c_min * ε₁ / 4 := hτR2.le
        have hdtri : ‖(H r).eval (z j) - arcγ (1 - r ^ 2) y‖ ≤ c_min * ε₁ / 2 := by
          have htri := norm_add_le ((H r).eval (z j) - H_t.eval (z j))
            (H_t.eval (z j) - arcγ (1 - r ^ 2) y)
          rw [sub_add_sub_cancel] at htri
          linarith
        have hpos_j : 0 < ‖H_t.derivative.eval (z j)‖ := norm_pos_iff.mpr (hz_der_ne j)
        calc ‖H_t.derivative.eval (z j)‖⁻¹ * ‖(H r).eval (z j) - arcγ (1 - r ^ 2) y‖
            ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (c_min * ε₁ / 2) := by gcongr
          _ ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (‖H_t.derivative.eval (z j)‖ * ε₁ / 2) := by gcongr
          _ = ε₁ / 2 := by field_simp [hpos_j.ne']
      have hmaps : MapsTo T (Metric.closedBall (z j) ε₁) (Metric.closedBall (z j) ε₁) := by
        intro w hw
        have hw' : ‖w - z j‖ ≤ ε₁ := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have h1 := hT_lip w hw (z j) (Metric.mem_closedBall_self hε₁_pos.le)
        have htri : ‖T w - z j‖ ≤ ‖T w - T (z j)‖ + ‖T (z j) - z j‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (T w - T (z j)) (T (z j) - z j)
        linarith
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
        refine ⟨by norm_num, ?_⟩
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simpa [Subtype.dist_eq, Complex.dist_eq] using hT_lip x.1 x.2 y.1 y.2
      obtain ⟨wj, hwj_mem, hwj_fix, -, -⟩ := hcontr.exists_fixedPoint'
        (Metric.isClosed_closedBall.isComplete) hmaps
        (Metric.mem_closedBall_self hε₁_pos.le) (edist_ne_top _ _)
      refine ⟨wj, hwj_mem, ?_⟩
      have hfix : wj - a_inv * ((H r).eval wj - arcγ (1 - r ^ 2) y) = wj := hwj_fix
      have h0 : a_inv * ((H r).eval wj - arcγ (1 - r ^ 2) y) = 0 := by
        linear_combination -hfix
      have ha_ne : a_inv ≠ 0 := inv_ne_zero (hz_der_ne j)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha_ne)
    choose w hw_mem hw_eval using hex_j
    have hw_inj : Function.Injective w := by
      intro i j hij
      by_contra hne
      have hi : ‖w i - z i‖ ≤ d := le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem i)) hε₁_le_d
      have hj : ‖w j - z j‖ ≤ d := le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem j)) hε₁_le_d
      have hsep_ij := hd_sep i j hne
      have htri : ‖z i - z j‖ ≤ ‖z i - w i‖ + ‖w j - z j‖ := by
        rw [← hij]
        simpa [sub_add_sub_cancel] using norm_add_le (z i - w i) (w i - z j)
      rw [norm_sub_rev (z i) (w i)] at htri
      linarith
    have hw_surj : ∀ u : ℂ, (H r).eval u = arcγ (1 - r ^ 2) y → ∃ j, w j = u := by
      intro u hu
      have hPne : H r - Polynomial.C (arcγ (1 - r ^ 2) y) ≠ 0 := by
        intro h0
        have : (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).natDegree = n := by
          rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, (hH r hr).2]
        rw [h0, Polynomial.natDegree_zero] at this; omega
      have hsub_fin : Finset.univ.image w ⊆ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨j, _, rfl⟩ := hv
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_C, hw_eval j, sub_self]
      have hcard_le : (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset.card ≤ n := by
        calc (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset.card
            ≤ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).natDegree := Polynomial.card_roots' _
          _ = n := by rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, (hH r hr).2]
      have hcard_img : (Finset.univ.image w).card = n := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
      have heq_fin : Finset.univ.image w = (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      have hu_mem : u ∈ Finset.univ.image w := by
        rw [heq_fin, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_C, hu, sub_self]
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu_mem
      exact ⟨j, hj⟩
    refine ⟨w, fun j => le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem j)) hε₁_le_η,
      hw_inj, hw_eval, hw_surj⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hδ_j : ∀ j : Fin n, ∃ δj > 0, ∀ w : ℂ, ‖w - z j‖ ≤ δj →
      ∀ v : ℂ, ‖v - H_t.derivative.eval w‖ ≤ δj →
        |‖v‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹| < ε / (n : ℝ) := by
    intro j
    have hcont : ContinuousAt (fun v : ℂ => ‖v‖⁻¹) (H_t.derivative.eval (z j)) :=
      (continuous_norm.continuousAt.inv₀ (norm_pos_iff.mpr (hz_der_ne j)).ne')
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (ε / (n : ℝ)) (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
      (H_t.derivative.continuous.continuousAt (x := z j)) (ρ / 2) (half_pos hρ_pos)
    refine ⟨min (δ₁ / 2) (ρ / 3), by positivity, fun w hw v hv => ?_⟩
    have hw' : dist w (z j) < δ₁ := by
      rw [Complex.dist_eq]; exact lt_of_le_of_lt (le_trans hw (min_le_left _ _)) (by linarith)
    have h1 : ‖H_t.derivative.eval w - H_t.derivative.eval (z j)‖ < ρ / 2 := by
      simpa [Complex.dist_eq] using hδ₁ hw'
    have h2 : ‖v - H_t.derivative.eval w‖ ≤ ρ / 3 := le_trans hv (min_le_right _ _)
    have hv_close : dist v (H_t.derivative.eval (z j)) < ρ := by
      rw [Complex.dist_eq]
      have htri := norm_add_le (v - H_t.derivative.eval w)
        (H_t.derivative.eval w - H_t.derivative.eval (z j))
      rw [sub_add_sub_cancel] at htri
      linarith
    simpa [Real.dist_eq] using hρ hv_close
  choose δj hδj_pos hδj using hδ_j
  let δ : ℝ := Finset.univ.inf' hne_fin δj
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hδj_pos j
  let M : ℝ := (Finset.univ.sup' hne_fin (fun j => ‖z j‖)) + δ
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
      le_trans (norm_nonneg (z ⟨0, by omega⟩)) (Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ _))
    linarith
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  filter_upwards [hmem_Ioo, htrack δ hδ_pos, poly_eval_uniform_converge H_t H hHd hH hconv hM_nn hδ_pos]
    with r hr ⟨w, hw_close, hw_inj, hw_eval, hw_surj⟩ ⟨_, hu2⟩
  have hSr : S_sum (H r) (arcγ (1 - r ^ 2) y) = ∑ j : Fin n, ‖(H r).derivative.eval (w j)‖⁻¹ :=
    S_sum_eq_sum_branches (by omega) (hH r hr).2 w hw_inj hw_eval hw_surj
  rw [Real.dist_eq, hSr, hS_t, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin n, (‖(H r).derivative.eval (w j)‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹)|
      ≤ ∑ j : Fin n, |‖(H r).derivative.eval (w j)‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _j : Fin n, (ε / (n : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty hne_fin fun j _ => ?_
        have hδle : δ ≤ δj j := Finset.inf'_le (f := δj) (Finset.mem_univ j)
        have hwM : ‖w j‖ ≤ M := by
          have h1 : ‖z j‖ ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
            Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          have h2 : ‖w j‖ ≤ ‖w j - z j‖ + ‖z j‖ := by simpa using norm_add_le (w j - z j) (z j)
          linarith [hw_close j]
        exact hδj j (w j) (le_trans (hw_close j) hδle) ((H r).derivative.eval (w j))
          (le_trans (hu2 (w j) hwM) hδle)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [show (n : ℝ) ≠ 0 by positivity]

-- Convergence of μH[1] on a single regular open interval Ioo a b (with Icc a b ⊆ Ioo (-R) R)
private lemma tendsto_regular_Ioo {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHm : H_t.Monic) (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (hsub : Icc a b ⊆ Ioo (-R) R)
    (hreg : ∀ y ∈ Icc a b, ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    Tendsto (fun r : ℝ =>
        ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal)
      (nhdsWithin 1 (Iio 1))
      (nhds ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b}).toReal) := by
  obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ :=
    uniform_deriv_lower_bound hn H_t H hHm hHd hH hconv hR hab hsub hreg
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτR_half : ∀ᶠ r in nhdsWithin 1 (Iio 1), 0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 / 2 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr h1'
    exact ⟨by nlinarith [hr.1, hr.2], h1'⟩
  have hline_deriv : ∀ y ∈ Ioo a b, HasStrictDerivAt (fun t : ℝ => (t : ℂ) * I) I y := fun y _ =>
    hasStrictDerivAt_ofReal_mul_I y
  have hline_inj : Set.InjOn (fun t : ℝ => (t : ℂ) * I) (Ioo a b) := fun y₁ _ y₂ _ h => by
    have := congr_arg Complex.im h; simpa using this
  have hHt_eq := (hausdorffMeasure_and_crofton_Ioo_curve hn hHm hHd hab hline_inj hline_deriv
    continuousOn_const (fun y hy => hreg y (Ioo_subset_Icc_self hy))).1
  have hHt_int : ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b}).toReal =
      ∫ y in a..b, S_sum H_t ((y : ℂ) * I) := by
    rw [hHt_eq]
    simp only [Complex.norm_I, mul_one]
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hnn : ∀ y ∈ Ioo a b, 0 ≤ S_sum H_t ((y : ℂ) * I) := fun y _ =>
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    obtain ⟨γt, hγtQ, hγt_d, hγt'_c, hγt_inj, hγt_surj⟩ :=
      exists_branches_on_Ioo_curve hn hHm hHd hab hline_deriv continuousOn_const
        (fun y hy => hreg y (Ioo_subset_Icc_self hy))
    have hSt_eq_on : Set.EqOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I))
        (fun y : ℝ => ∑ j : Fin n, ‖I / H_t.derivative.eval (γt j y)‖) (Ioo a b) := by
      intro y hy
      dsimp only
      rw [S_sum_eq_sum_branches (by omega) hHd (fun j => γt j y) (hγt_inj y hy)
        (fun j => hγtQ j y hy) (hγt_surj y hy)]
      refine Finset.sum_congr rfl fun j _ => by simp [norm_div]
    have hSt_cont : ContinuousOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I)) (Ioo a b) :=
      (continuousOn_finsetSum _ fun j _ => (hγt'_c j).norm).congr hSt_eq_on
    have hSt_fin : ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum H_t ((y : ℂ) * I)) ≠ ⊤ := by
      have hHt_eq1 : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b} =
          ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum H_t ((y : ℂ) * I)) := by
        simpa [Complex.norm_I] using hHt_eq
      rw [← hHt_eq1]
      have hsub_Icc : {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b} ⊆
          {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc a b} :=
        fun w ⟨y, hy, hw⟩ => ⟨y, Ioo_subset_Icc_self hy, hw⟩
      have hbd := crofton_preimage_ball_le hn hHm hHd hab (fun y => by simp) hline_deriv
        continuousOn_const 0 hR (fun y hy => by
          rw [sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          exact abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩) (Or.inr fun y _ => by simp)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub_Icc).trans hbd)
    have hint : IntegrableOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I)) (Ioo a b) volume := by
      refine ⟨hSt_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hSt_fin.lt_top
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with y hy
      rw [Real.enorm_eq_ofReal (hnn y hy)]
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))
      hint.aestronglyMeasurable]
  let F : ℝ → ℝ → ℝ := fun r y => S_sum (H r) (arcγ (1 - r ^ 2) y) * ‖arcγ' (1 - r ^ 2) y‖
  have hHr_int : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal =
        ∫ y in a..b, F r y ∧
      AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) ∧
      (∀ y ∈ Ioo a b, ‖F r y‖ ≤ (n : ℝ) * c₀⁻¹ * 2) := by
    filter_upwards [hmem_Ioo, hτR_half, hc₀_ev] with r hr ⟨hτp, hτR_h⟩ hc₀_r
    have hτR : (1 - r ^ 2) * R < 1 := by linarith
    have hreg_r : ∀ y ∈ Ioo a b, ∀ w : ℂ, (H r).eval w = arcγ (1 - r ^ 2) y →
        (H r).derivative.eval w ≠ 0 := by
      intro y hy w hw
      have hge := hc₀_r y (Ioo_subset_Icc_self hy) w hw
      exact norm_pos_iff.mp (lt_of_lt_of_le hc₀_pos hge)
    have hderiv_r : ∀ y ∈ Ioo a b, HasStrictDerivAt (arcγ (1 - r ^ 2)) (arcγ' (1 - r ^ 2) y) y :=
      fun y hy => arcγ_hasStrictDerivAt hτp hτR
        (abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩)
    have hcont'_r : ContinuousOn (arcγ' (1 - r ^ 2)) (Ioo a b) :=
      (arcγ'_continuousOn hτp hτR).mono (fun y hy =>
        ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩)
    have hμ_r := (hausdorffMeasure_and_crofton_Ioo_curve hn (hH r hr).1 (hH r hr).2 hab
      (arcγ_injective (1 - r ^ 2)).injOn hderiv_r hcont'_r hreg_r).1
    obtain ⟨γr, hγrQ, hγr_d, hγr'_c, hγr_inj, hγr_surj⟩ :=
      exists_branches_on_Ioo_curve hn (hH r hr).1 (hH r hr).2 hab hderiv_r hcont'_r hreg_r
    have hFr_eq_on : Set.EqOn (F r)
        (fun y => ∑ j : Fin n, ‖arcγ' (1 - r ^ 2) y / (H r).derivative.eval (γr j y)‖) (Ioo a b) := by
      intro y hy
      dsimp [F]
      rw [S_sum_eq_sum_branches (by omega) (hH r hr).2 (fun j => γr j y) (hγr_inj y hy)
        (fun j => hγrQ j y hy) (hγr_surj y hy), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [norm_div, div_eq_inv_mul, mul_comm]
    have hFr_cont : ContinuousOn (F r) (Ioo a b) :=
      (continuousOn_finsetSum _ fun j _ => (hγr'_c j).norm).congr hFr_eq_on
    have hFr_nn : ∀ y ∈ Ioo a b, 0 ≤ F r y := fun y _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    have hFr_bd : ∀ y ∈ Ioo a b, ‖F r y‖ ≤ (n : ℝ) * c₀⁻¹ * 2 := by
      intro y hy
      rw [Real.norm_of_nonneg (hFr_nn y hy)]
      have habs : |y| ≤ R := abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩
      have hS_bd : S_sum (H r) (arcγ (1 - r ^ 2) y) ≤ (n : ℝ) * c₀⁻¹ := by
        rw [S_sum_eq_sum_branches (by omega) (hH r hr).2 (fun j => γr j y) (hγr_inj y hy)
          (fun j => hγrQ j y hy) (hγr_surj y hy)]
        calc ∑ j : Fin n, ‖(H r).derivative.eval (γr j y)‖⁻¹
            ≤ ∑ _j : Fin n, c₀⁻¹ := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact inv_anti₀ hc₀_pos (hc₀_r y (Ioo_subset_Icc_self hy) (γr j y) (hγrQ j y hy))
          _ = (n : ℝ) * c₀⁻¹ := by simp
      have hγ'_bd : ‖arcγ' (1 - r ^ 2) y‖ ≤ 2 := by
        rw [arcγ'_norm hτp hτR habs]
        have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using habs)
        have h1 : (1 - r ^ 2) ^ 2 * y ^ 2 ≤ 1 / 4 := by
          have : (1 - r ^ 2) ^ 2 * R ^ 2 < 1 / 4 := by nlinarith [mul_pos hτp hR]
          nlinarith [sq_nonneg (1 - r ^ 2)]
        have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith
        calc (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hsq_ge
          _ = 2 := by norm_num
      dsimp [F]
      exact mul_le_mul hS_bd hγ'_bd (norm_nonneg _) (by positivity)
    have hFr_meas_Ioo : AEStronglyMeasurable (F r) (volume.restrict (Ioo a b)) :=
      hFr_cont.aestronglyMeasurable measurableSet_Ioo
    have hFr_meas_uIoc : AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) := by
      rw [Set.uIoc_of_le hab.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact hFr_meas_Ioo
    have hEq_int : ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal =
        ∫ y in a..b, F r y := by
      rw [hμ_r, intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hFr_nn)) hFr_meas_Ioo]
    exact ⟨hEq_int, hFr_meas_uIoc, hFr_bd⟩
  have hpt : ∀ y ∈ Ioo a b, Tendsto (fun r => F r y) (nhdsWithin 1 (Iio 1)) (nhds (S_sum H_t ((y : ℂ) * I))) := by
    intro y hy
    have habs : |y| ≤ R := abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩
    have hS_lim := S_sum_tendsto_at_reg hn H_t H hHd hH hconv hR habs (hreg y (Ioo_subset_Icc_self hy))
    have hγ'_lim : Tendsto (fun r : ℝ => ‖arcγ' (1 - r ^ 2) y‖) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have hev : (fun r : ℝ => ‖arcγ' (1 - r ^ 2) y‖) =ᶠ[nhdsWithin 1 (Iio 1)]
          (fun r : ℝ => (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹) := by
        filter_upwards [hτR_half] with r ⟨hτp, hτR_h⟩
        exact arcγ'_norm hτp (by linarith) habs
      refine Tendsto.congr' hev.symm ?_
      have hc : Tendsto (fun r : ℝ => (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹)
          (nhds 1) (nhds ((Real.sqrt (1 - (1 - (1 : ℝ) ^ 2) ^ 2 * y ^ 2))⁻¹)) := by
        refine ((ContinuousAt.sqrt ?_).inv₀ ?_)
        · exact continuousAt_const.sub (((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2).mul continuousAt_const)
        · norm_num
      simpa using hc.mono_left nhdsWithin_le_nhds
    simpa [F] using hS_lim.mul hγ'_lim
  have hdct : Tendsto (fun r => ∫ y in a..b, F r y) (nhdsWithin 1 (Iio 1))
      (nhds (∫ y in a..b, S_sum H_t ((y : ℂ) * I))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (n : ℝ) * c₀⁻¹ * 2) ?_ ?_ intervalIntegrable_const ?_
    · exact hHr_int.mono fun r hr => hr.2.1
    · filter_upwards [hHr_int] with r hr
      have hne_b : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne_b] with y hyb hyI
      rw [Set.uIoc_of_le hab.le] at hyI
      exact hr.2.2 y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyb⟩
    · have hne_b : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne_b] with y hyb hyI
      rw [Set.uIoc_of_le hab.le] at hyI
      exact hpt y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyb⟩
  rw [hHt_int]
  exact hdct.congr' (hHr_int.mono fun r hr => hr.1.symm)

-- ============================================================================
-- Section 5: Assemble main_H1
-- ============================================================================

theorem main_H1 :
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
          (nhds (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal) := by
  intro n hn H_t H hHm hHd hH hconv R hR
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτR_lt : ∀ᶠ r in nhdsWithin 1 (Iio 1), 0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds zero_lt_one)] with r hr h1'
    exact ⟨by nlinarith [hr.1, hr.2], h1'⟩
  have hfin_Er : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (μH[1] : Measure ℂ) {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R} ≠ ⊤ := by
    filter_upwards [hmem_Ioo, hτR_lt] with r hr ⟨hτp, hτR⟩
    have hR_pos := (arcR_pos_le hτp hR hτR).1
    have hR_le := (arcR_pos_le hτp hR hτR).2
    have hset : {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          ‖(H r).eval w‖ ≤ R} =
        {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
      ext w
      have hiff := mem_clipped_circle_iff hτp hR hτR ((H r).eval w)
      simpa [Complex.ofReal_inv] using hiff
    rw [hset]
    have hbd := crofton_preimage_ball_le hn (hH r hr).1 (hH r hr).2 (by linarith : -arcR (1 - r ^ 2) R < arcR (1 - r ^ 2) R)
      (arcγ_im (1 - r ^ 2))
      (fun y hy => arcγ_hasStrictDerivAt hτp hτR (le_trans (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) hR_le))
      ((arcγ'_continuousOn hτp hτR).mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      0 hR
      (fun y hy => by
        rw [sub_zero]
        exact ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hy, rfl⟩).2)
      (Or.inl ⟨(1 - r ^ 2)⁻¹, fun y hy => by
        simpa [Complex.ofReal_inv] using
          ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hy, rfl⟩).1⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
  refine ⟨hfin_Er, ?_⟩
  let critIm : Finset ℝ :=
    (H_t.derivative.roots.toFinset.image (fun z => (H_t.eval z).im)).filter (fun y => -R < y ∧ y < R)
  let S_bad : Finset ℝ := insert (-R) (insert R critIm)
  let l : List ℝ := S_bad.sort (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ S_bad := fun x => S_bad.mem_sort (· ≤ ·)
  have hS_sub : ∀ x ∈ S_bad, x ∈ Icc (-R) R := by
    intro x hx
    simp only [S_bad, Finset.mem_insert, critIm, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hnegR_S : -R ∈ S_bad := Finset.mem_insert_self _ _
  have hR_S : R ∈ S_bad := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hlen_ge2 : 2 ≤ l.length := by
    rw [S_bad.length_sort (· ≤ ·)]
    have hsub : ({-R, R} : Finset ℝ) ⊆ S_bad := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hnegR_S, hR_S]
    have h2 : ({-R, R} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    exact h2 ▸ Finset.card_le_card hsub
  have hget_le : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (S_bad.pairwise_sort (· ≤ ·)) _ _ hi hj hlt
  have hget_lt : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun hi hj hij => lt_of_le_of_ne (hget_le hi hj hij.le)
      (List.pairwise_iff_getElem.mp (S_bad.sort_nodup (· ≤ ·)) _ _ hi hj hij)
  have hl0 : l[0]'(by omega) = -R := by
    have h1 : -R ≤ l[0]'(by omega) := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l (-R)).mpr hnegR_S)
    have h2 : l[0]'(by omega) ≤ l[k] := hget_le (by omega) hk (Nat.zero_le k)
    linarith
  have hllast : l[l.length - 1]'(by omega) = R := by
    have h1 : l[l.length - 1]'(by omega) ≤ R := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l R).mpr hR_S)
    have h2 : l[k] ≤ l[l.length - 1]'(by omega) := hget_le hk (by omega) (by omega)
    linarith
  let m : ℕ := l.length - 1
  have hm_pos : 0 < m := by omega
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let gap : ℝ := Finset.univ.inf' hne_m (fun k : Fin m => l[k.1 + 1]'(by omega) - l[k.1]'(by omega))
  have hgap_pos : 0 < gap := by
    rw [Finset.lt_inf'_iff]; intro k _
    exact sub_pos.mpr (hget_lt (by omega) (by omega) (Nat.lt_succ_self k.1))
  have hgap_le : ∀ k : Fin m, gap ≤ l[k.1 + 1]'(by omega) - l[k.1]'(by omega) := fun k =>
    Finset.inf'_le (f := fun k : Fin m => l[k.1 + 1]'(by omega) - l[k.1]'(by omega)) (Finset.mem_univ k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_err : ℝ := (l.length : ℝ) * (2 * Real.pi * (n : ℝ) ^ 2)
  have hC_pos : 0 < C_err := by positivity
  let η : ℝ := min (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)
  have hη_pos : 0 < η := by positivity
  have hη_gap : 3 * η ≤ gap := by linarith [min_le_left (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)]
  have hη_err : C_err * (3 * η) ^ (1 / (n : ℝ)) ≤ ε / 8 := by
    have h1 : 3 * η ≤ (ε / (8 * C_err)) ^ n := by
      linarith [min_le_right (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)]
    have h2 : (3 * η) ^ (1 / (n : ℝ)) ≤ ((ε / (8 * C_err)) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : ((ε / (8 * C_err)) ^ n) ^ (1 / (n : ℝ)) = ε / (8 * C_err) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [h3] at h2
    calc C_err * (3 * η) ^ (1 / (n : ℝ)) ≤ C_err * (ε / (8 * C_err)) :=
          mul_le_mul_of_nonneg_left h2 hC_pos.le
      _ = ε / 8 := by field_simp [hC_pos.ne']
  let aG : Fin m → ℝ := fun k => l[k.1]'(by omega) + η
  let bG : Fin m → ℝ := fun k => l[k.1 + 1]'(by omega) - η
  have hG_lt : ∀ k : Fin m, aG k < bG k := fun k => by
    dsimp [aG, bG]; linarith [hgap_le k]
  have hG_sub : ∀ k : Fin m, Icc (aG k) (bG k) ⊆ Ioo (-R) R := by
    intro k y hy
    have h1 : -R ≤ l[k.1]'(by omega) := by
      calc -R = l[0]'(by omega) := hl0.symm
        _ ≤ l[k.1]'(by omega) := hget_le (by omega) (by omega) (Nat.zero_le _)
    have h2 : l[k.1 + 1]'(by omega) ≤ R := by
      calc l[k.1 + 1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
        _ = R := hllast
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hG_reg : ∀ k : Fin m, ∀ y ∈ Icc (aG k) (bG k), ∀ z : ℂ,
      H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0 := by
    intro k y hy z hz hdz
    have hHt'ne : H_t.derivative ≠ 0 := poly_derivative_ne_zero hn hHm hHd
    have hyS : y ∈ S_bad := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      simp only [critIm, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
        Polynomial.mem_roots hHt'ne, Polynomial.IsRoot]
      refine ⟨⟨z, hdz, ?_⟩, hG_sub k hy⟩
      rw [hz]; simp
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt j k.1 with hle | hgt
    · have : l[j] ≤ l[k.1]'(by omega) := hget_le hj (by omega) hle
      linarith [hy.1]
    · have : l[k.1 + 1]'(by omega) ≤ l[j] := hget_le (by omega) hj (by omega)
      linarith [hy.2]
  have hG_disj : Pairwise (fun i j : Fin m => Disjoint (Ioo (aG i) (bG i)) (Ioo (aG j) (bG j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : l[i.1 + 1]'(by omega) ≤ l[j.1]'(by omega) := hget_le (by omega) (by omega) (by omega)
      linarith [hyi.2, hyj.1]
    · have : l[j.1 + 1]'(by omega) ≤ l[i.1]'(by omega) := hget_le (by omega) (by omega) (by omega)
      linarith [hyj.2, hyi.1]
  have hη_le_R : 3 * η ≤ 2 * R := by
    have h01 := hgap_le ⟨0, hm_pos⟩
    have hl1_le : l[1]'(by omega) ≤ R := by
      calc l[1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
        _ = R := hllast
    linarith [hη_gap, hl0]
  have hpart_L : ∀ L : ℝ, R - η < L → L ≤ R →
      let BL : Fin l.length → Set ℝ := fun j =>
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))
      (∀ j : Fin l.length, max (-L) (l[j.1]'j.2 - η) < min L (l[j.1]'j.2 + η)) ∧
      Icc (-L) L = (⋃ k : Fin m, Ioo (aG k) (bG k)) ∪ (⋃ j : Fin l.length, BL j) ∧
      Disjoint (⋃ k : Fin m, Ioo (aG k) (bG k)) (⋃ j : Fin l.length, BL j) := by
    intro L hL_gt hL_le
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hlj_lo : -R ≤ l[j.1]'j.2 := by
        calc -R = l[0]'(by omega) := hl0.symm
          _ ≤ l[j.1]'j.2 := hget_le (by omega) j.2 (Nat.zero_le _)
      have hlj_hi : l[j.1]'j.2 ≤ R := by
        calc l[j.1]'j.2 ≤ l[l.length - 1]'(by omega) := hget_le j.2 (by omega) (by omega)
          _ = R := hllast
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · ext y
      simp only [mem_union, mem_iUnion]
      constructor
      · intro hy
        by_cases hex : ∃ j : Fin l.length, |y - l[j.1]'j.2| ≤ η
        · obtain ⟨j, hj⟩ := hex
          right; refine ⟨j, ?_, ?_⟩
          · exact max_le hy.1 (by linarith [(abs_le.mp hj).1])
          · exact le_min hy.2 (by linarith [(abs_le.mp hj).2])
        · push Not at hex
          left
          have hy_lt : y < l[l.length - 1]'(by omega) := by
            rw [hllast]
            have hlast := hex ⟨l.length - 1, by omega⟩
            rw [hllast] at hlast
            rcases lt_or_ge y R with h | h
            · exact h
            · have hyR : y = R := by linarith [hy.2]
              rw [hyR, sub_self, abs_zero] at hlast
              linarith
          have hhex : ∃ k : ℕ, ∃ hk : k < l.length, y < l[k]'hk := ⟨l.length - 1, by omega, hy_lt⟩
          classical
          let k := Nat.find hhex
          obtain ⟨hk_lt, hy_lt_k⟩ := Nat.find_spec hhex
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have h0' := hex ⟨0, by omega⟩
            have heq0 : l[k]'hk_lt = l[0]'(by omega) := by congr 1
            rw [heq0, hl0] at hy_lt_k
            rw [hl0] at h0'
            have : |y - (-R)| ≤ η := by
              rw [abs_le]; constructor <;> linarith [hy.1]
            linarith
          have hk_pred : l[k - 1]'(by omega) ≤ y := by
            by_contra hgt; push Not at hgt
            exact Nat.find_min hhex (m := k - 1) (by omega) ⟨by omega, hgt⟩
          have h1 := hex ⟨k - 1, by omega⟩
          have h2 := hex ⟨k, hk_lt⟩
          refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
          · dsimp [aG]
            have : η < y - l[k - 1]'(by omega) := by
              rwa [abs_of_nonneg (sub_nonneg.mpr hk_pred)] at h1
            linarith
          · dsimp [bG]
            have h2' : η < l[k]'hk_lt - y := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy_lt_k)] at h2
              exact h2
            have heq_lk : l[k - 1 + 1]'(by omega) = l[k]'hk_lt := by congr 1; omega
            linarith
      · rintro (⟨k, hy⟩ | ⟨j, hy⟩)
        · have h1 : -R ≤ l[k.1]'(by omega) := by
            calc -R = l[0]'(by omega) := hl0.symm
              _ ≤ l[k.1]'(by omega) := hget_le (by omega) (by omega) (Nat.zero_le _)
          have h2 : l[k.1 + 1]'(by omega) ≤ R := by
            calc l[k.1 + 1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
              _ = R := hllast
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · exact ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
    · rw [Set.disjoint_left]
      intro y hyG hyB
      obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hyG
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyB
      have hyj1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hyj.1
      have hyj2 : y ≤ l[j.1]'j.2 + η := le_trans hyj.2 (min_le_right _ _)
      rcases le_or_gt j.1 k.1 with hle | hgt
      · have : l[j.1]'j.2 ≤ l[k.1]'(by omega) := hget_le j.2 (by omega) hle
        linarith [hyk.1]
      · have : l[k.1 + 1]'(by omega) ≤ l[j.1]'j.2 := hget_le (by omega) j.2 (by omega)
        linarith [hyk.2]
  have hsplit_meas : ∀ (Q : ℂ[X]) (α : ℝ → ℂ) (hα_cont : ContinuousOn α (Icc (-R) R))
      (hα_inj : Function.Injective α) (L : ℝ) (hL_gt : R - η < L) (hL_le : L ≤ R),
      let BL : Fin l.length → Set ℝ := fun j =>
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))
      (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc (-L) L} =
        (∑ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)}) +
        (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, BL j)} := by
    intro Q α hα_cont hα_inj L hL_gt hL_le
    dsimp only
    obtain ⟨_, hunion, hdisj⟩ := hpart_L L hL_gt hL_le
    have hpre_eq : {w : ℂ | Q.eval w ∈ α '' Icc (-L) L} =
        {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))} ∪
        {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      ext w; simp only [mem_ofPred_eq, mem_union, mem_image, hunion, Set.image_union]
    have hpre_disj : Disjoint
        {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))}
        {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      rw [Set.disjoint_left]
      rintro w ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      have heq := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp hdisj hy₁ hy₂
    have hB_meas : MeasurableSet {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length,
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      have hcomp : IsCompact (α '' (⋃ j : Fin l.length,
          Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))) := by
        have hsub_R : (⋃ j : Fin l.length,
            Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))) ⊆ Icc (-R) R := by
          intro y hy
          obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
          exact ⟨by linarith [le_trans (le_max_left _ _) hyj.1],
            by linarith [le_trans hyj.2 (min_le_left _ _)]⟩
        exact (isCompact_iUnion fun j => isCompact_Icc).image_of_continuousOn (hα_cont.mono hsub_R)
      exact (hcomp.isClosed.preimage Q.continuous).measurableSet
    have hG_pre_eq : {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))} =
        ⋃ k ∈ (Finset.univ : Finset (Fin m)), {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)} := by
      ext w; simp only [mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨y, ⟨k, hy⟩, hwy⟩; exact ⟨k, y, hy, hwy⟩
      · rintro ⟨k, y, hy, hwy⟩; exact ⟨y, ⟨k, hy⟩, hwy⟩
    have hG_pre_disj : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i j =>
        Disjoint {w : ℂ | Q.eval w ∈ α '' Ioo (aG i) (bG i)}
          {w : ℂ | Q.eval w ∈ α '' Ioo (aG j) (bG j)}) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro w ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      have heq := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp (hG_disj hij) hy₁ hy₂
    have hG_meas : ∀ k : Fin m, MeasurableSet {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)} := by
      intro k
      have hsub_R : Icc (aG k) (bG k) ⊆ Icc (-R) R :=
        (hG_sub k).trans Ioo_subset_Icc_self
      have hIoo_eq : α '' Ioo (aG k) (bG k) = (α '' Icc (aG k) (bG k)) \ {α (aG k), α (bG k)} := by
        ext u; simp only [mem_image, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨y, Ioo_subset_Icc_self hy, rfl⟩, ?_⟩
          rintro (h | h)
          · linarith [hα_inj h, hy.1]
          · linarith [hα_inj h, hy.2]
        · rintro ⟨⟨y, hy, rfl⟩, hne⟩
          refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => hne (Or.inl (by rw [h]))),
            lt_of_le_of_ne hy.2 (fun h => hne (Or.inr (by rw [h])))⟩, rfl⟩
      have hmeas_img : MeasurableSet (α '' Ioo (aG k) (bG k)) := by
        rw [hIoo_eq]
        exact (isCompact_Icc.image_of_continuousOn (hα_cont.mono hsub_R)).isClosed.measurableSet.diff
          ((isClosed_singleton.union isClosed_singleton).measurableSet)
      exact hmeas_img.preimage Q.continuous.measurable
    rw [hpre_eq, measure_union hpre_disj hB_meas, hG_pre_eq,
      measure_biUnion_finset hG_pre_disj (fun k _ => hG_meas k)]
  have hBt_le : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))} ≤
      ENNReal.ofReal (ε / 8) := by
    have hsub_u : {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
          (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin l.length)),
          {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
            Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η))} := by
      rintro w ⟨y, hy, hwy⟩
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ⟨y, hyj, hwy⟩⟩
    have hlt_j := (hpart_L R (by linarith) le_rfl).1
    calc (μH[1] : Measure ℂ) _
        ≤ ∑ j : Fin l.length, (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
            Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η))} :=
          (measure_mono hsub_u).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j : Fin l.length, ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * (3 * η) ^ (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine crofton_preimage_ball_le hn hHm hHd (hlt_j j) (fun y => by simp)
            (fun y _ => hasStrictDerivAt_ofReal_mul_I y)
            continuousOn_const ((l[j.1]'j.2 : ℂ) * I) (by positivity)
            (fun y hy => by
              rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs]
              have h1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hy.1
              have h2 : y ≤ l[j.1]'j.2 + η := le_trans hy.2 (min_le_right _ _)
              rw [abs_le]; constructor <;> linarith)
            (Or.inr fun y _ => by simp)
      _ = ENNReal.ofReal (C_err * (3 * η) ^ (1 / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [C_err]; ring
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hη_err
  have hfin_Et : (μH[1] : Measure ℂ) {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} ≠ ⊤ := by
    have hset : {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} =
        {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
      ext w; exact mem_clipped_line_iff (H_t.eval w)
    rw [hset]
    have hbd := crofton_preimage_ball_le hn hHm hHd (by linarith : -R < R)
      (fun y => by simp [Complex.mul_im])
      (fun y _ => hasStrictDerivAt_ofReal_mul_I y)
      continuousOn_const 0 hR
      (fun y hy => by
        rw [sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact abs_le.mpr hy)
      (Or.inr fun y _ => by simp)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
  have hG_conv : ∀ᶠ r in nhdsWithin 1 (Iio 1), ∀ k : Fin m,
      |((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
        ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal| <
      ε / (2 * (m : ℝ)) := by
    rw [Filter.eventually_all]
    intro k
    have ht := tendsto_regular_Ioo hn H_t H hHm hHd hH hconv hR (hG_lt k) (hG_sub k) (hG_reg k)
    exact (Metric.tendsto_nhds.mp ht (ε / (2 * (m : ℝ))) (by positivity)).mono
      fun r hr => by simpa [Real.dist_eq] using hr
  have harcR_close : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      R - η < arcR (1 - r ^ 2) R ∧ (1 - r ^ 2) * R ^ 2 < η := by
    have h1 : Tendsto (fun r : ℝ => arcR (1 - r ^ 2) R) (nhdsWithin 1 (Iio 1)) (nhds R) := by
      have hc : Tendsto (fun r : ℝ => R * Real.sqrt (1 - (1 - r ^ 2) ^ 2 * R ^ 2 / 4))
          (nhds 1) (nhds (R * Real.sqrt (1 - (1 - (1 : ℝ) ^ 2) ^ 2 * R ^ 2 / 4))) := by
        refine continuousAt_const.mul (ContinuousAt.sqrt ?_)
        exact continuousAt_const.sub ((((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2).mul continuousAt_const).div_const 4)
      simpa [arcR] using hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    exact (h1.eventually (lt_mem_nhds (by linarith : R - η < R))).and
      (h2.eventually (gt_mem_nhds hη_pos))
  filter_upwards [hmem_Ioo, hτR_lt, hfin_Er, hG_conv, harcR_close]
    with r hr ⟨hτp, hτR⟩ hfin_r hGk ⟨hLr_gt, hτR2⟩
  have hLr_le : arcR (1 - r ^ 2) R ≤ R := (arcR_pos_le hτp hR hτR).2
  have hset_r : {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R} =
      {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
    ext w
    simpa [Complex.ofReal_inv] using mem_clipped_circle_iff hτp hR hτR ((H r).eval w)
  have hset_t : {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} =
      {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
    ext w; exact mem_clipped_line_iff (H_t.eval w)
  have harc_cont : ContinuousOn (arcγ (1 - r ^ 2)) (Icc (-R) R) := fun y hy =>
    (arcγ_hasStrictDerivAt hτp hτR (abs_le.mpr hy)).hasDerivAt.continuousAt.continuousWithinAt
  have hline_cont : ContinuousOn (fun y : ℝ => (y : ℂ) * I) (Icc (-R) R) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hline_inj : Function.Injective (fun y : ℝ => (y : ℂ) * I) := fun y₁ y₂ h => by
    have := congr_arg Complex.im h; simpa using this
  have hsp_r := hsplit_meas (H r) (arcγ (1 - r ^ 2)) harc_cont (arcγ_injective (1 - r ^ 2))
    (arcR (1 - r ^ 2) R) hLr_gt hLr_le
  have hsp_t := hsplit_meas H_t (fun y : ℝ => (y : ℂ) * I) hline_cont hline_inj R (by linarith) le_rfl
  have hBr_le : (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))} ≤ ENNReal.ofReal (ε / 8) := by
    have hsub_u : {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
          (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
            (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin l.length)),
          {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
            Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η))} := by
      rintro w ⟨y, hy, hwy⟩
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ⟨y, hyj, hwy⟩⟩
    have hlt_j := (hpart_L (arcR (1 - r ^ 2) R) hLr_gt hLr_le).1
    calc (μH[1] : Measure ℂ) _
        ≤ ∑ j : Fin l.length, (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
            Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η))} :=
          (measure_mono hsub_u).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j : Fin l.length, ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * (3 * η) ^ (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub_j : Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)) ⊆
              Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R) :=
            fun y hy => ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
          have hsub_jR : ∀ y ∈ Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)), |y| ≤ R :=
            fun y hy => le_trans (abs_le.mpr (hsub_j hy)) hLr_le
          refine crofton_preimage_ball_le hn (hH r hr).1 (hH r hr).2 (hlt_j j) (arcγ_im (1 - r ^ 2))
            (fun y hy => arcγ_hasStrictDerivAt hτp hτR (hsub_jR y (Ioo_subset_Icc_self hy)))
            ((arcγ'_continuousOn hτp hτR).mono (fun y hy => abs_le.mp (hsub_jR y (Ioo_subset_Icc_self hy))))
            ((l[j.1]'j.2 : ℂ) * I) (by positivity)
            (fun y hy => by
              have hax := arcX_bounds hτp hτR (hsub_jR y hy)
              have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using hsub_jR y hy)
              have hax_lt : arcX (1 - r ^ 2) y < η := by
                calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
                  _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
                  _ < η := hτR2
              have hdiff : arcγ (1 - r ^ 2) y - (l[j.1]'j.2 : ℂ) * I =
                  (arcX (1 - r ^ 2) y : ℂ) + (((y - l[j.1]'j.2 : ℝ) : ℂ) * I) := by
                dsimp [arcγ]; push_cast; ring
              rw [hdiff]
              have htri := norm_add_le (arcX (1 - r ^ 2) y : ℂ) (((y - l[j.1]'j.2 : ℝ) : ℂ) * I)
              rw [Complex.norm_real, Real.norm_of_nonneg hax.1, norm_mul, Complex.norm_real,
                Complex.norm_I, mul_one, Real.norm_eq_abs] at htri
              have h1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hy.1
              have h2 : y ≤ l[j.1]'j.2 + η := le_trans hy.2 (min_le_right _ _)
              have habs_y : |y - l[j.1]'j.2| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith)
            (Or.inl ⟨(1 - r ^ 2)⁻¹, fun y hy => by
              simpa [Complex.ofReal_inv] using
                ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hsub_j hy, rfl⟩).1⟩)
      _ = ENNReal.ofReal (C_err * (3 * η) ^ (1 / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [C_err]; ring
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hη_err
  rw [Real.dist_eq, hset_r, hset_t]
  rw [hset_r] at hfin_r
  rw [hset_t] at hfin_Et
  have hGr_fin : ∀ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)} ≠ ⊤ := by
    intro k
    have hle : (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)} ≤
        (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
      rw [hsp_r]
      exact le_trans (Finset.single_le_sum
        (f := fun k : Fin m => (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)})
        (fun _ _ => bot_le) (Finset.mem_univ k)) le_self_add
    exact ne_top_of_le_ne_top hfin_r hle
  have hGt_fin : ∀ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)} ≠ ⊤ := by
    intro k
    have hle : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)} ≤
        (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
      rw [hsp_t]
      exact le_trans (Finset.single_le_sum
        (f := fun k : Fin m => (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)})
        (fun _ _ => bot_le) (Finset.mem_univ k)) le_self_add
    exact ne_top_of_le_ne_top hfin_Et hle
  have hBr_fin : _ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBr_le
  have hBt_fin : _ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBt_le
  rw [hsp_r, hsp_t,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => hGr_fin k) hBr_fin,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => hGt_fin k) hBt_fin,
    ENNReal.toReal_sum (fun k _ => hGr_fin k),
    ENNReal.toReal_sum (fun k _ => hGt_fin k)]
  have hBr_real : ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))}).toReal ≤ ε / 8 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBr_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hBt_real : ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))}).toReal ≤ ε / 8 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBt_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set bR := ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))}).toReal
  set bT := ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))}).toReal
  have hdiff_sum : |∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
      ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal)| < ε / 2 := by
    calc |∑ k : Fin m, _|
        ≤ ∑ k : Fin m, |((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
            ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k : Fin m, (ε / (2 * (m : ℝ))) := Finset.sum_lt_sum_of_nonempty hne_m fun k _ => hGk k
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [show (m : ℝ) ≠ 0 by positivity]
  have hrew : (∑ k : Fin m, ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal + bR) -
      (∑ k : Fin m, ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal + bT) =
      (∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
        ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal)) + (bR - bT) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have htri := abs_add_le
    (∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
      ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal))
    (bR - bT)
  have hbR_nn : 0 ≤ bR := ENNReal.toReal_nonneg
  have hbT_nn : 0 ≤ bT := ENNReal.toReal_nonneg
  have hb_abs : |bR - bT| ≤ ε / 4 := by
    rw [abs_le]; constructor <;> linarith
  linarith

end Erdos114NearPart

theorem omp1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  Erdos114NearPart.main_H1

end OMAOuterCase1


namespace OMAOuterCase2


/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2:
Far-part uniform tail bound on `R < ‖(H r).eval w‖` vs `R < ‖w ^ n‖`.
-/

namespace OMA.Erdos114FarPartTailBound

open Polynomial MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t

-- Section 2: 1D Crofton formula for C1 curves

private def R0 (n : ℕ) (Q : ℂ[X]) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1

private def qNorm (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.eval z / z ^ n

private def qDerivNorm (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))

private def psi (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  z * (qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ))

private lemma two_le_R0 {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    2 ≤ R0 n Q := by
  unfold R0
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  have h0 : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma R0_sub_two_eq {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    R0 n Q - 2 = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
  unfold R0
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  ring

private lemma qNorm_sub_one_le {n : ℕ} (_hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
  have heval : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, ← hdQ,
      hQ.coeff_natDegree, one_mul, add_comm]
  have hsub : qNorm n Q z - 1 = ∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n) := by
    unfold qNorm
    rw [heval, add_div, div_self hzn0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, R0_sub_two_eq hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n)‖
      ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * (z ^ k / z ^ n)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_div, norm_pow, norm_pow]
        have hpow : ‖z‖ ^ k / ‖z‖ ^ n ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) n) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz (by omega)
        calc ‖Q.coeff k‖ * (‖z‖ ^ k / ‖z‖ ^ n)
            ≤ ‖Q.coeff k‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖Q.coeff k‖ / ‖z‖ := by ring

private lemma qDerivNorm_sub_one_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hz0)
  have hdeg_d : Q.derivative.natDegree ≤ n - 1 := by
    calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ = n - 1 := by rw [hdQ]
  have heval : Q.derivative.eval z =
      (n : ℂ) * z ^ (n - 1) + ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_d),
      Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdQ,
        hQ.coeff_natDegree, one_mul]
      have hcast : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree)
      rw [hcast]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  have hsub : qDerivNorm n Q z - 1 =
      ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1))) := by
    unfold qDerivNorm
    rw [heval, add_div, div_self hden0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, R0_sub_two_eq hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range (n - 1),
          Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖
      ≤ ∑ k ∈ Finset.range (n - 1),
          ‖Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
          norm_pow, norm_pow]
        have hfrac : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          exact Nat.cast_le.mpr (by omega)
        have hpow : ‖z‖ ^ k / ‖z‖ ^ (n - 1) ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) _) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ (n - 1) := pow_le_pow_right₀ hz (by omega)
        have hprod : ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)) ≤ 1 / ‖z‖ := by
          calc ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1))
              ≤ 1 * (1 / ‖z‖) := mul_le_mul hfrac hpow (by positivity) (by positivity)
            _ = 1 / ‖z‖ := one_mul _
        calc ‖Q.coeff (k + 1)‖ * (((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)))
            ≤ ‖Q.coeff (k + 1)‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖Q.coeff (k + 1)‖ / ‖z‖ := by ring
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        have hsum : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ =
            (∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖) + ‖Q.coeff 0‖ / ‖z‖ := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        rw [hsum]
        have h0 : 0 ≤ ‖Q.coeff 0‖ / ‖z‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
  have h1 : (w - 1).re = w.re - 1 := by simp
  rw [h1] at hre
  linarith [(abs_lt.mp (lt_of_le_of_lt hre hw)).1]

private lemma qNorm_mem_slitPlane {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    qNorm n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply mem_slitPlane_of_norm_sub_one_lt_one
  calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma qDerivNorm_mem_slitPlane {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    qDerivNorm n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply mem_slitPlane_of_norm_sub_one_lt_one
  calc ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qDerivNorm_sub_one_le hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma psi_pow_n {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    (psi n Q z) ^ n = Q.eval z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_ne : qNorm n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (qNorm_mem_slitPlane hn hQ hdQ hz)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold psi
  rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (Complex.log (qNorm n Q z) * ((1 : ℂ) / (n : ℂ))) =
      Complex.log (qNorm n Q z) := by
    field_simp [hn0]
  rw [hmul, Complex.exp_log hq_ne]
  unfold qNorm
  exact mul_div_cancel₀ _ (pow_ne_zero n hz0)

private lemma differentiableAt_qNorm {n : ℕ} {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (qNorm n Q) z := by
  unfold qNorm
  exact Q.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz)

private lemma differentiableAt_qDerivNorm {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (qDerivNorm n Q) z := by
  unfold qDerivNorm
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Q.derivative.differentiableAt.div
    ((differentiableAt_const _).mul (differentiableAt_id.pow (n - 1)))
    (mul_ne_zero hn0 (pow_ne_zero _ hz))

private lemma differentiableAt_psi {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    DifferentiableAt ℂ (psi n Q) z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_diff : DifferentiableAt ℂ (qNorm n Q) z := differentiableAt_qNorm hz0
  have hcpow : DifferentiableAt ℂ (fun u => (qNorm n Q u) ^ ((1 : ℂ) / (n : ℂ))) z :=
    (hq_diff.hasDerivAt.cpow_const (qNorm_mem_slitPlane hn hQ hdQ hz)).differentiableAt
  exact differentiableAt_id.mul hcpow

private lemma hasDerivAt_psi {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    HasDerivAt (psi n Q)
      (qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))) z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : qNorm n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (qNorm_mem_slitPlane (by omega) hQ hdQ hz)
  have hpsi_diff : DifferentiableAt ℂ (psi n Q) z := differentiableAt_psi (by omega) hQ hdQ hz
  have hpow_eq : (fun u => (psi n Q u) ^ n) =ᶠ[𝓝 z] (fun u => Q.eval u) := by
    have hopen : IsOpen {u : ℂ | R0 n Q - 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact psi_pow_n (by omega) hQ hdQ hu
  have hd1 : HasDerivAt (fun u => (psi n Q u) ^ n)
      ((n : ℂ) * (psi n Q z) ^ (n - 1) * deriv (psi n Q) z) z :=
    ((hasDerivAt_pow n (psi n Q z)).comp z hpsi_diff.hasDerivAt).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u => (psi n Q u) ^ n) (Q.derivative.eval z) z :=
    (Q.hasDerivAt z).congr_of_eventuallyEq hpow_eq
  have heq : (n : ℂ) * (psi n Q z) ^ (n - 1) * deriv (psi n Q) z = Q.derivative.eval z :=
    hd1.unique hd2
  have hpsi_pow : (psi n Q z) ^ (n - 1) =
      z ^ (n - 1) * (qNorm n Q z) ^ ((1 : ℂ) - 1 / (n : ℂ)) := by
    unfold psi
    rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.exp_nat_mul]
    congr 2
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    field_simp [hn0]
  have hpsi_ne : (n : ℂ) * (psi n Q z) ^ (n - 1) ≠ 0 := by
    rw [hpsi_pow]
    refine mul_ne_zero hn0 (mul_ne_zero (pow_ne_zero _ hz0) ?_)
    rw [Complex.cpow_def_of_ne_zero hq_ne]
    exact Complex.exp_ne_zero _
  have hderiv_eq : deriv (psi n Q) z =
      qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) := by
    have h1 : deriv (psi n Q) z = Q.derivative.eval z / ((n : ℂ) * (psi n Q z) ^ (n - 1)) :=
      eq_div_of_mul_eq hpsi_ne (by linear_combination heq)
    rw [h1, hpsi_pow]
    unfold qDerivNorm
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      show Complex.log (qNorm n Q z) * -((1 : ℂ) - 1 / (n : ℂ)) =
        -(Complex.log (qNorm n Q z) * ((1 : ℂ) - 1 / (n : ℂ))) by ring,
      Complex.exp_neg]
    ring
  rw [← hderiv_eq]
  exact hpsi_diff.hasDerivAt

private lemma psi_sub_id_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 2 * R0 n Q ≤ ‖z‖) :
    ‖psi n Q z - z‖ ≤ 4 * (R0 n Q - 2) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hu_le : ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ hz1
  have hu_half : ‖qNorm n Q z - 1‖ ≤ 1 / 2 := by
    calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := hu_le
      _ ≤ (R0 n Q - 2) / (2 * R0 n Q) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hz
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
  have hlip : ‖(qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖ ≤ 4 * ‖qNorm n Q z - 1‖ := by
    let f : ℂ → ℂ := fun w => w ^ ((1 : ℂ) / (n : ℂ))
    have hf1 : f 1 = 1 := Complex.one_cpow _
    have hdiff : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ f w := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
      exact ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).differentiableAt
    have hderiv_le : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), ‖deriv f w‖ ≤ 4 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hw_lo : 1 / 2 ≤ ‖w‖ := by
        have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
        rw [norm_sub_rev] at h1
        linarith
      have hw_hi : ‖w‖ ≤ 3 / 2 := by
        have := norm_add_le (w - 1) 1
        simp only [sub_add_cancel, norm_one] at this
        linarith
      have hd : HasDerivAt f (((1 : ℂ) / (n : ℂ)) * w ^ (((1 : ℂ) / (n : ℂ)) - 1)) w :=
        ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv, norm_mul, Complex.cpow_sub _ _ hw0, Complex.cpow_one, norm_div (w ^ ((1 : ℂ) / (n : ℂ))) w]
      have hpow_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ ≤ 2 := by
        rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp]
        have hre : (Complex.log w * ((1 : ℂ) / (n : ℂ))).re = Real.log ‖w‖ / (n : ℝ) := by
          have h1 : ((1 : ℂ) / (n : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
          ring
        rw [hre]
        have hlog_le : Real.log ‖w‖ / (n : ℝ) ≤ Real.log 2 := by
          by_cases h1 : 1 ≤ ‖w‖
          · have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg h1
            calc Real.log ‖w‖ / (n : ℝ) ≤ Real.log ‖w‖ / 1 :=
                  div_le_div_of_nonneg_left hlog_nn zero_lt_one (Nat.one_le_cast.mpr (by omega))
              _ = Real.log ‖w‖ := div_one _
              _ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
          · have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (by linarith) (le_of_not_ge h1)
            calc Real.log ‖w‖ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_np (Nat.cast_nonneg n)
              _ ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc Real.exp (Real.log ‖w‖ / (n : ℝ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_le
          _ = 2 := Real.exp_log (by norm_num)
      have hcoeff : ‖(1 : ℂ) / (n : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.one_le_cast.mpr (by omega)
      have hdiv_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖ ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ‖(1 : ℂ) / (n : ℂ)‖ * (‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖)
          ≤ 1 * 4 := mul_le_mul hcoeff hdiv_le (by positivity) (by norm_num)
        _ = 4 := one_mul 4
    have hconv := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv_le (mem_closedBall_self (by norm_num))
      (by rw [mem_closedBall, dist_eq_norm]; exact hu_half)
    simpa [f, hf1] using hconv
  have hfactor : psi n Q z - z = z * ((qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1) := by
    unfold psi; ring
  rw [hfactor, norm_mul]
  calc ‖z‖ * ‖(qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖
      ≤ ‖z‖ * (4 * ‖qNorm n Q z - 1‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ ≤ ‖z‖ * (4 * ((R0 n Q - 2) / ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by norm_num)) (norm_nonneg _)
    _ = 4 * (R0 n Q - 2) := by field_simp [hzpos.ne']

private lemma tendsto_deriv_psi {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) :
    Tendsto (fun z => deriv (psi n Q) z) (comap norm atTop) (𝓝 1) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hq_tend : Tendsto (qNorm n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((R0 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (R0 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (R0 n Q - 2) / ε < ‖z‖ by linarith)]
  have hqd_tend : Tendsto (qDerivNorm n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((R0 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (R0 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qDerivNorm_sub_one_le hn hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (R0 n Q - 2) / ε < ‖z‖ by linarith)]
  have hpow_cont : ContinuousAt (fun w : ℂ => w ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const (c := -((1 : ℂ) - 1 / (n : ℂ)))
      (mem_slitPlane_of_norm_sub_one_lt_one (by norm_num))).continuousAt
  have hprod : Tendsto
      (fun z => qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))))
      (comap norm atTop) (𝓝 1) := by
    have hmul := hqd_tend.mul (hpow_cont.tendsto.comp hq_tend)
    simpa only [Function.comp_def, Complex.one_cpow, mul_one] using hmul
  refine hprod.congr' ?_
  change ∀ᶠ z in comap norm atTop, _
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_gt_atTop (R0 n Q - 1)] with r hr z hzr
  rw [← hzr] at hr
  exact (hasDerivAt_psi hn hQ hdQ hr).deriv.symm

private lemma exists_R1 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    ∃ R1 : ℝ, 2 * R0 n Q ≤ R1 ∧ 8 * (4 * (R0 n Q - 2) + 1) ≤ R1 ∧
      ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (psi n Q) z - 1‖ ≤ 1 / 2 := by
  have hev := (Metric.tendsto_nhds.mp (tendsto_deriv_psi hn hQ hdQ)) (1 / 2) (by norm_num)
  rw [Filter.eventually_comap] at hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max (2 * R0 n Q) (8 * (4 * (R0 n Q - 2) + 1))) M,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro z hz
  have hlt := hM ‖z‖ (le_trans (le_max_right _ _) hz) z rfl
  rw [dist_eq_norm] at hlt
  exact hlt.le

private lemma exists_unique_psi_eq {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {R1 : ℝ}
    (_hR1_a : 2 * R0 n Q ≤ R1) (hR1_b : 8 * (4 * (R0 n Q - 2) + 1) ≤ R1)
    (hR1_d : ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (psi n Q) z - 1‖ ≤ 1 / 2)
    {w : ℂ} (hw : 2 * R1 ≤ ‖w‖) :
    ∃! z : ℂ, z ∈ closedBall w (R1 / 2) ∧ psi n Q z = w := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hR1_pos : 0 < R1 := by linarith
  let B : Set ℂ := closedBall w (R1 / 2)
  let T : ℂ → ℂ := fun z => z - psi n Q z + w
  have hB_ge : ∀ z ∈ B, R1 ≤ ‖z‖ := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1
    linarith
  have hT_lip : ∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall w (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (f := T) (C := 1 / 2)
      (fun z hz => by
        have hzR : R0 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        exact (differentiableAt_id.sub (differentiableAt_psi (by omega) hQ hdQ hzR)).add
          (differentiableAt_const w))
      (fun z hz => by
        have hzR : R0 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        have hd : HasDerivAt T (1 - deriv (psi n Q) z) z :=
          ((hasDerivAt_id z).sub (differentiableAt_psi (by omega) hQ hdQ hzR).hasDerivAt).add_const w
        rw [hd.deriv, norm_sub_rev]
        exact hR1_d z (hB_ge z hz))
      hy hx
  have hTw : ‖T w - w‖ ≤ R1 / 8 := by
    have h1 : T w - w = -(psi n Q w - w) := by simp [T]
    rw [h1, norm_neg]
    calc ‖psi n Q w - w‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ (by linarith)
      _ ≤ R1 / 8 := by linarith
  have hT_maps : ∀ z ∈ B, T z ∈ B := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    rw [show T z ∈ B ↔ ‖T z - w‖ ≤ R1 / 2 by simp [B, mem_closedBall, dist_eq_norm]]
    calc ‖T z - w‖ = ‖(T z - T w) + (T w - w)‖ := by ring_nf
      _ ≤ ‖T z - T w‖ + ‖T w - w‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - w‖ + R1 / 8 := add_le_add (hT_lip z hz w (mem_closedBall_self (by linarith))) hTw
      _ ≤ (1 / 2) * (R1 / 2) + R1 / 8 := by linarith
      _ ≤ R1 / 2 := by linarith
  let f : B → B := fun z => ⟨T z.1, hT_maps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [f, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let x₀ : B := ⟨w, mem_closedBall_self (by linarith)⟩
  have : Nonempty B := ⟨x₀⟩
  obtain ⟨z, hz_fix, _, _⟩ := hcontr.exists_fixedPoint x₀ (by simp)
  refine ⟨z.1, ⟨z.2, ?_⟩, ?_⟩
  · have hfix : T z.1 = z.1 := congrArg Subtype.val hz_fix
    simp only [T] at hfix
    linear_combination -hfix
  · intro y ⟨hyB, hypsi⟩
    have hfix_y : f ⟨y, hyB⟩ = ⟨y, hyB⟩ := by ext; simp [f, T, hypsi]
    exact congrArg Subtype.val ((hcontr.fixedPoint_unique hfix_y).trans (hcontr.fixedPoint_unique hz_fix).symm)

private lemma hasDerivAt_of_Q_comp_eq_pow {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    {f : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hcont : ContinuousAt f w₀)
    (heq : ∀ᶠ w in 𝓝 w₀, Q.eval (f w) = w ^ n)
    (hQ' : Q.derivative.eval (f w₀) ≠ 0) :
    HasDerivAt f ((n : ℂ) * w₀ ^ (n - 1) / Q.derivative.eval (f w₀)) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpow_d : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * w₀ ^ (n - 1)) w₀ :=
    hasDerivAt_pow n w₀
  have hpow_slope := hasDerivAt_iff_tendsto_slope.mp hpow_d
  have hQ_slope := hasDerivAt_iff_tendsto_slope.mp (Q.hasDerivAt (f w₀))
  have hpow_ne : (n : ℂ) * w₀ ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw₀)
  have hslope_ne : ∀ᶠ w in 𝓝[≠] w₀, slope (fun u : ℂ => u ^ n) w₀ w ≠ 0 :=
    hpow_slope.eventually_ne hpow_ne
  have hf_ne : ∀ᶠ w in 𝓝[≠] w₀, f w ≠ f w₀ := by
    have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
    have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
    filter_upwards [hslope_ne, h2, self_mem_nhdsWithin] with w hsw hQw hwne
    intro hfw
    apply hsw
    rw [slope_def_field, ← hQw, hfw, h0, sub_self, zero_div]
  have hf_tend_punct : Tendsto f (𝓝[≠] w₀) (𝓝[≠] (f w₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.tendsto.mono_left nhdsWithin_le_nhds) hf_ne
  have hden_tend : Tendsto (fun w => slope Q.eval (f w₀) (f w)) (𝓝[≠] w₀)
      (𝓝 (Q.derivative.eval (f w₀))) :=
    hQ_slope.comp hf_tend_punct
  have hquot_tend := hpow_slope.div hden_tend hQ'
  refine hquot_tend.congr' ?_
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
  have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
  filter_upwards [hslope_ne, hf_ne, h2, self_mem_nhdsWithin] with w hsw hfw hQw hwne
  have hsub_ne : f w - f w₀ ≠ 0 := sub_ne_zero.mpr hfw
  have hwsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hwne
  have hpow_sub_ne : w ^ n - w₀ ^ n ≠ 0 := by
    intro h0'; apply hsw; rw [slope_def_field, h0', zero_div]
  simp only [Pi.div_apply, slope_def_field, hQw, h0]
  field_simp [hsub_ne, hwsub_ne, hpow_sub_ne]

/- ### Section 2: Inductive radial continuation to Φ on {r₀ < ‖w‖}, injectivity, and square-root g -/


/- ### Section 2b & 3: Uniform exterior conformal map Φ_∞ and O(‖w‖⁻²) derivative bound -/

private lemma hasDerivAt_comp_complex_real {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' (g θ)) (hg : HasDerivAt g g' θ) :
    HasDerivAt (fun t : ℝ => f (g t)) (f' * g') θ := by
  have h : HasDerivAt (f ∘ g) (g' * f') θ := by
    have h1 := ((hf.hasFDerivAt.restrictScalars ℝ).comp θ hg.hasFDerivAt).hasDerivAt
    have h2 : ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ f') ∘SL
        ContinuousLinearMap.toSpanSingleton ℝ g') 1) = g' * f' := by
      simp
    rwa [h2] at h1
  rw [mul_comm]
  exact h

private lemma exists_uniform_R1 {n : ℕ} (hn : 2 ≤ n) (M₀ : ℝ) (hM₀ : 2 ≤ M₀) :
    ∃ R1 : ℝ, 2 * M₀ ≤ R1 ∧ 8 * (4 * (M₀ - 2) + 1) ≤ R1 ∧
      2 * (4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * R1 ∧
      ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → R0 n Q ≤ M₀ →
        (∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (psi n Q) z - 1‖ ≤ 1 / 2) ∧
        (∀ z : ℂ, R1 ≤ ‖z‖ → ‖qDerivNorm n Q z - 1‖ ≤ 1 / 2) := by
  have hpow_cont : ContinuousAt (fun w : ℂ => w ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const (c := -((1 : ℂ) - 1 / (n : ℂ)))
      (mem_slitPlane_of_norm_sub_one_lt_one (by norm_num))).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hpow_cont (1 / 4) (by norm_num)
  set η : ℝ := min δ (1 / 8)
  have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
  set R1 : ℝ := max (max (2 * M₀) (8 * (4 * (M₀ - 2) + 1)))
    (max ((4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n) ((M₀ - 2) / η + 2))
  refine ⟨R1,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    by have h := le_trans (le_max_left _ _) (le_max_right (max (2 * M₀) (8 * (4 * (M₀ - 2) + 1)))
        (max ((4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n) ((M₀ - 2) / η + 2))); linarith,
    ?_⟩
  intro Q hQ hdQ hRQ
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hR1_ge_2M : 2 * M₀ ≤ R1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR1_ge_eta : (M₀ - 2) / η + 2 ≤ R1 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hsub_lt : ∀ z : ℂ, R1 ≤ ‖z‖ → (R0 n Q - 2) / ‖z‖ < η := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hlt : (M₀ - 2) / η < ‖z‖ := by linarith
    have hmul : M₀ - 2 < η * ‖z‖ := by
      have := (div_lt_iff₀ hη_pos).mp hlt
      linarith
    have h1 : (R0 n Q - 2) / ‖z‖ ≤ (M₀ - 2) / ‖z‖ :=
      div_le_div_of_nonneg_right (by linarith) hz_pos.le
    have h2 : (M₀ - 2) / ‖z‖ < η := (div_lt_iff₀ hz_pos).mpr (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hzR0 : R0 n Q - 1 < ‖z‖ := by linarith
    have hq_lt : ‖qNorm n Q z - 1‖ < η :=
      lt_of_le_of_lt (qNorm_sub_one_le (by omega) hQ hdQ hz1) (hsub_lt z hz)
    have hqd_lt : ‖qDerivNorm n Q z - 1‖ < η :=
      lt_of_le_of_lt (qDerivNorm_sub_one_le hn hQ hdQ hz1) (hsub_lt z hz)
    have hf_lt : ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ < 1 / 4 := by
      have h := hδ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hq_lt (min_le_left _ _))
      simpa [dist_eq_norm, Complex.one_cpow] using h
    have hf_norm : ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ ≤ 5 / 4 := by
      have htri := norm_sub_norm_le ((qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1
      rw [norm_one] at htri
      linarith
    have hqd_le : ‖qDerivNorm n Q z - 1‖ ≤ 1 / 8 := (lt_of_lt_of_le hqd_lt (min_le_right _ _)).le
    rw [(hasDerivAt_psi hn hQ hdQ hzR0).deriv]
    have hsplit : qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1 =
        (qDerivNorm n Q z - 1) * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) +
        ((qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1) := by ring
    rw [hsplit]
    calc ‖(qDerivNorm n Q z - 1) * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) +
            ((qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1)‖
        ≤ ‖(qDerivNorm n Q z - 1) * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ +
          ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ := norm_add_le _ _
      _ = ‖qDerivNorm n Q z - 1‖ * ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ +
          ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ := by rw [norm_mul]
      _ ≤ (1 / 8) * (5 / 4) + 1 / 4 := by
          have hmul : ‖qDerivNorm n Q z - 1‖ * ‖(qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ ≤
              (1 / 8) * (5 / 4) :=
            mul_le_mul hqd_le hf_norm (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 1 / 2 := by norm_num
  · intro z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hqd_lt : ‖qDerivNorm n Q z - 1‖ < η :=
      lt_of_le_of_lt (qDerivNorm_sub_one_le hn hQ hdQ hz1) (hsub_lt z hz)
    exact le_trans (lt_of_lt_of_le hqd_lt (min_le_right _ _)).le (by norm_num)

private lemma norm_pow_sub_pow_le {z w : ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hzw : ‖z - w‖ ≤ C₀) (hz : ‖z‖ ≤ 2 * ‖w‖) :
    ∀ m : ℕ, ‖z ^ m - w ^ m‖ ≤ C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have hsplit : z ^ (m + 1) - w ^ (m + 1) = (z - w) * z ^ m + w * (z ^ m - w ^ m) := by ring
    rw [hsplit]
    calc ‖(z - w) * z ^ m + w * (z ^ m - w ^ m)‖
        ≤ ‖(z - w) * z ^ m‖ + ‖w * (z ^ m - w ^ m)‖ := norm_add_le _ _
      _ = ‖z - w‖ * ‖z‖ ^ m + ‖w‖ * ‖z ^ m - w ^ m‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ C₀ * (2 * ‖w‖) ^ m + (2 * ‖w‖) * (C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1)) := by
          have h1 : ‖z - w‖ * ‖z‖ ^ m ≤ C₀ * (2 * ‖w‖) ^ m :=
            mul_le_mul hzw (pow_le_pow_left₀ (norm_nonneg _) hz m) (pow_nonneg (norm_nonneg _) _) hC₀
          have h2 : ‖w‖ * ‖z ^ m - w ^ m‖ ≤ (2 * ‖w‖) * (C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1)) :=
            mul_le_mul (by linarith) ih (norm_nonneg _) (by positivity)
          linarith
      _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ m := by
          cases m with
          | zero => simp
          | succ k =>
            have hpow : (2 * ‖w‖) * (2 * ‖w‖) ^ k = (2 * ‖w‖) ^ (k + 1) := by rw [pow_succ']
            have hrew : (2 * ‖w‖) * (C₀ * ((k + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ k) =
                C₀ * ((k + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ (k + 1) := by
              rw [← hpow]; ring
            rw [Nat.add_sub_cancel, hrew]
            push_cast
            linarith

private lemma poly_deriv_phi_sub_one_le {n : ℕ} (hn : 2 ≤ n) {M₀ : ℝ} (hM₀ : 2 ≤ M₀)
    {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) (hRQ : R0 n Q ≤ M₀)
    {z w : ℂ} (hQeq : Q.eval z = w ^ n)
    (hzw : ‖z - w‖ ≤ 4 * (M₀ - 2)) (hw1 : 1 ≤ ‖w‖)
    (hz_le : ‖z‖ ≤ 2 * ‖w‖) (hz_ge : ‖w‖ / 2 ≤ ‖z‖)
    (hw_big : 2 * (4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n ≤ ‖w‖)
    (hqd : ‖qDerivNorm n Q z - 1‖ ≤ 1 / 2) :
    ‖(n : ℂ) * w ^ (n - 1) / Q.derivative.eval z - 1‖ ≤
      (((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
        M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
        (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
  set C₀ : ℝ := 4 * (M₀ - 2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < ‖w‖ := by linarith
  have h2w_ge1 : 1 ≤ 2 * ‖w‖ := by linarith
  have hcoeff_le : ∀ k < n, ‖Q.coeff k‖ ≤ M₀ := by
    intro k hk
    have hmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
    have hle : ‖Q.coeff k‖ ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (Q.coeff j)) hmem
    rw [← R0_sub_two_eq hQ hdQ] at hle
    linarith
  -- Step 1: Lower bound on ‖S_n‖ where S_m = ∑ j ∈ range m, z^j * w^(m-1-j)
  set Sn : ℂ := ∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)
  have hSn_mul : Sn * (z - w) = z ^ n - w ^ n := geom_sum₂_mul z w n
  have hSn_sub_w : ‖Sn - (n : ℂ) * w ^ (n - 1)‖ ≤ (n : ℝ) / 2 * ‖w‖ ^ (n - 1) := by
    have heq : Sn - (n : ℂ) * w ^ (n - 1) =
        ∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j) := by
      dsimp [Sn]
      have hcard : (n : ℂ) * w ^ (n - 1) = ∑ j ∈ Finset.range n, w ^ j * w ^ (n - 1 - j) := by
        have hterm : ∀ j ∈ Finset.range n, w ^ j * w ^ (n - 1 - j) = w ^ (n - 1) := by
          intro j hj; rw [← pow_add]; congr 1
          have := Finset.mem_range.mp hj; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hsum : ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖ ≤
        (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
      calc ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖
          ≤ ∑ j ∈ Finset.range n, ‖(z ^ j - w ^ j) * w ^ (n - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow]
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · simp only [pow_zero, sub_self, norm_zero, zero_mul]; positivity
            · have h1 := norm_pow_sub_pow_le hC₀ hzw hz_le j
              have h2 : ‖w‖ ^ (n - 1 - j) ≤ (2 * ‖w‖) ^ (n - 1 - j) :=
                pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
              have h3 : (j : ℝ) ≤ n := by exact_mod_cast hj_lt.le
              have h4 : (2 * ‖w‖) ^ (j - 1) * (2 * ‖w‖) ^ (n - 1 - j) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add]; congr 1; omega
              calc ‖z ^ j - w ^ j‖ * ‖w‖ ^ (n - 1 - j)
                  ≤ (C₀ * (j : ℝ) * (2 * ‖w‖) ^ (j - 1)) * (2 * ‖w‖) ^ (n - 1 - j) :=
                    mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = C₀ * (j : ℝ) * ((2 * ‖w‖) ^ (j - 1) * (2 * ‖w‖) ^ (n - 1 - j)) := by ring
                _ = C₀ * (j : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2pow : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
      rw [← pow_succ]; congr 1; omega
    calc ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖
        ≤ (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := hsum
      _ = (C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2)) * (n : ℝ) * ‖w‖ ^ (n - 2) := by
          rw [mul_pow]; ring
      _ ≤ (‖w‖ / 2) * (n : ℝ) * ‖w‖ ^ (n - 2) := by
          have hle1 : C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2) ≤ ‖w‖ / 2 := by
            have : C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2) ≤ C₀ * (n : ℝ) * (2 : ℝ) ^ n := by gcongr
            linarith
          have hle2 : 0 ≤ (n : ℝ) * ‖w‖ ^ (n - 2) := by positivity
          nlinarith
      _ = (n : ℝ) / 2 * ‖w‖ ^ (n - 1) := by rw [hpow_split]; ring
  have hSn_ge : (n : ℝ) / 2 * ‖w‖ ^ (n - 1) ≤ ‖Sn‖ := by
    have htri := norm_sub_norm_le ((n : ℂ) * w ^ (n - 1)) Sn
    rw [norm_sub_rev, norm_mul, Complex.norm_natCast, norm_pow] at htri
    linarith
  -- Step 2: Bound ‖z - w + Q.coeff (n-1) / n‖ ≤ C1 / ‖w‖
  set C1 : ℝ := (2 / (n : ℝ)) * (M₀ * C₀ * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hzw_a : ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤ C1 / ‖w‖ := by
    have heval : Q.eval z = z ^ n + Q.coeff (n - 1) * z ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, ← hdQ,
        hQ.coeff_natDegree, one_mul, hdQ, show n = (n - 1) + 1 by omega,
        Finset.sum_range_succ, Nat.add_sub_cancel]
      ring
    have hzn_sub : z ^ n - w ^ n = -Q.coeff (n - 1) * z ^ (n - 1) -
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      linear_combination heval.symm.trans hQeq
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSn_alg : Sn * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
        (Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1)) -
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      have h1 : Sn * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
          Sn * (z - w) + (Q.coeff (n - 1) / (n : ℂ)) * Sn := by ring
      rw [h1, hSn_mul, hzn_sub]
      field_simp [hnC]
      ring
    have hSn_sub_z : ‖Sn - (n : ℂ) * z ^ (n - 1)‖ ≤
        (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
      have heq : Sn - (n : ℂ) * z ^ (n - 1) =
          ∑ j ∈ Finset.range n, z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j)) := by
        dsimp [Sn]
        have hcard : (n : ℂ) * z ^ (n - 1) = ∑ j ∈ Finset.range n, z ^ j * z ^ (n - 1 - j) := by
          have hterm : ∀ j ∈ Finset.range n, z ^ j * z ^ (n - 1 - j) = z ^ (n - 1) := by
            intro j hj; rw [← pow_add]; congr 1
            have := Finset.mem_range.mp hj; omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hcard, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc ‖∑ j ∈ Finset.range n, z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j))‖
          ≤ ∑ j ∈ Finset.range n, ‖z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow, norm_sub_rev]
            rcases Nat.eq_zero_or_pos (n - 1 - j) with h0 | hpos
            · rw [h0, pow_zero, pow_zero, sub_self, norm_zero, mul_zero]; positivity
            · have h1 := norm_pow_sub_pow_le hC₀ hzw hz_le (n - 1 - j)
              have h2 : ‖z‖ ^ j ≤ (2 * ‖w‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz_le j
              have h3 : ((n - 1 - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 1 - j ≤ n by omega)
              have h4 : (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 1 - j - 1) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add]; congr 1; omega
              calc ‖z‖ ^ j * ‖z ^ (n - 1 - j) - w ^ (n - 1 - j)‖
                  ≤ (2 * ‖w‖) ^ j * (C₀ * ((n - 1 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 1 - j - 1)) :=
                    mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
                _ = C₀ * ((n - 1 - j : ℕ) : ℝ) * ((2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 1 - j - 1)) := by ring
                _ = C₀ * ((n - 1 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrem : ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖ ≤ M₀ * (2 * ‖w‖) ^ (n - 2) := by
      calc ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖ * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < n - 1 := Finset.mem_range.mp hk
            rw [norm_mul, norm_pow]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖z‖ ^ k ≤ (2 * ‖w‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hz_le k
              _ ≤ (2 * ‖w‖) ^ (n - 2) := pow_le_pow_right₀ h2w_ge1 (by omega)
        _ = (∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * (2 * ‖w‖) ^ (n - 2) := by
            rw [Finset.sum_mul]
        _ ≤ M₀ * (2 * ‖w‖) ^ (n - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Finset.range (n - 1) ⊆ Finset.range n := Finset.range_mono (by omega)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => norm_nonneg (Q.coeff k))
            rw [← R0_sub_two_eq hQ hdQ] at hle
            linarith
    have hprod_le : ‖Sn‖ * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤
        (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
      rw [← norm_mul, hSn_alg]
      calc ‖(Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1)) -
              ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖
          ≤ ‖(Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1))‖ +
            ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖ := norm_sub_le _ _
        _ ≤ (M₀ / (n : ℝ)) * ((n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2))) +
            M₀ * (2 * ‖w‖) ^ (n - 2) := by
            rw [norm_mul, norm_div, Complex.norm_natCast]
            have h1 : ‖Q.coeff (n - 1)‖ / (n : ℝ) ≤ M₀ / (n : ℝ) :=
              div_le_div_of_nonneg_right (hcoeff_le (n - 1) (by omega)) hn_pos.le
            have h2 := mul_le_mul h1 hSn_sub_z (norm_nonneg _) (by positivity)
            linarith
        _ = (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
            field_simp [hn_pos.ne']
    have hmul_le : ((n : ℝ) / 2 * ‖w‖ ^ (n - 1)) * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤
        (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) :=
      le_trans (mul_le_mul_of_nonneg_right hSn_ge (norm_nonneg _)) hprod_le
    rw [le_div_iff₀ hw_pos]
    have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
      rw [← pow_succ]; congr 1; omega
    have hden_pos : 0 < (n : ℝ) / 2 * ‖w‖ ^ (n - 2) := by positivity
    rw [hpow_split] at hmul_le
    have hmul_le' : ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * (‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ * ‖w‖) ≤
        ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * C1 := by
      have hrhs : ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * C1 =
          (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
        dsimp [C1]; rw [mul_pow]; field_simp [hn_pos.ne']
      rw [hrhs]
      linarith
    exact le_of_mul_le_mul_left hmul_le' hden_pos
  -- Step 3: Bound ‖Q'(z) - n * w^(n-1)‖ * ‖w‖ ≤ C2 * ‖w‖^(n-2)
  set S' : ℂ := ∑ j ∈ Finset.range (n - 1), z ^ j * w ^ (n - 2 - j)
  have hS'_mul : S' * (z - w) = z ^ (n - 1) - w ^ (n - 1) := by
    have h := geom_sum₂_mul z w (n - 1)
    have hS'_eq : S' = ∑ i ∈ Finset.range (n - 1), z ^ i * w ^ (n - 1 - 1 - i) := by
      dsimp [S']
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
    rw [hS'_eq]
    exact h
  have hS'_norm : ‖S'‖ ≤ (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
    calc ‖S'‖ ≤ ∑ j ∈ Finset.range (n - 1), ‖z ^ j * w ^ (n - 2 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n - 1), (2 * ‖w‖) ^ (n - 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < n - 1 := Finset.mem_range.mp hj
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖z‖ ^ j * ‖w‖ ^ (n - 2 - j)
              ≤ (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le j)
                  (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (pow_nonneg (norm_nonneg _) _)
                  (by positivity)
            _ = (2 * ‖w‖) ^ (n - 2) := by rw [← pow_add]; congr 1; omega
      _ = ((n - 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          gcongr
  have hQ'_expand : Q.derivative.eval z - (n : ℂ) * w ^ (n - 1) =
      (n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) +
      Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S') +
      ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
    have hdeg_d : Q.derivative.natDegree ≤ n - 1 := by
      calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
        _ = n - 1 := by rw [hdQ]
    have h1 : Q.derivative.eval z =
        (n : ℂ) * z ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_d),
        Finset.sum_range_succ, add_comm]
      congr 1
      · rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdQ,
          hQ.coeff_natDegree, one_mul]
        have hcast : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree)
        rw [hcast]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    have h2 : ∑ k ∈ Finset.range (n - 1), Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k =
        ((n - 1 : ℕ) : ℂ) * Q.coeff (n - 1) * z ^ (n - 2) +
        ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
      rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ, add_comm]
      congr 1
      · rw [show n - 2 + 1 = n - 1 by omega]; ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1, h2]
    have h3 : (n : ℂ) * z ^ (n - 1) - (n : ℂ) * w ^ (n - 1) = (n : ℂ) * (S' * (z - w)) := by
      rw [hS'_mul]; ring
    have h4 : (n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
        (n : ℂ) * (S' * (z - w)) + Q.coeff (n - 1) * S' := by
      field_simp [hnC]
    linear_combination h3 + h4.symm
  have hpiece1 : ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ))‖ * ‖w‖ ≤
      (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖S'‖ * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ * ‖w‖
        ≤ (n : ℝ) * ((n : ℝ) * (2 * ‖w‖) ^ (n - 2)) * (C1 / ‖w‖) * ‖w‖ := by
          have h1 := mul_le_mul_of_nonneg_left hS'_norm hn_pos.le
          have h2 := mul_le_mul h1 hzw_a (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 hw_pos.le
      _ = (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) := by
          field_simp [hw_pos.ne']
  have hpiece2 : ‖Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S')‖ * ‖w‖ ≤
      M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by
    have hdiff : ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S' =
        ∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j)) := by
      dsimp [S']
      have hcard : ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) =
          ∑ j ∈ Finset.range (n - 1), z ^ j * z ^ (n - 2 - j) := by
        have hterm : ∀ j ∈ Finset.range (n - 1), z ^ j * z ^ (n - 2 - j) = z ^ (n - 2) := by
          intro j hj; rw [← pow_add]; congr 1
          have := Finset.mem_range.mp hj; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [norm_mul, hdiff]
    have hsum : ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖ ≤
        C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by
      calc ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖
          ≤ (∑ j ∈ Finset.range (n - 1), ‖z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw_pos.le
        _ = ∑ j ∈ Finset.range (n - 1), ‖z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖ := by
            rw [Finset.sum_mul]
        _ ≤ ∑ _j ∈ Finset.range (n - 1), C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n - 1 := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow]
            rcases Nat.eq_zero_or_pos (n - 2 - j) with h0 | hpos
            · rw [h0, pow_zero, pow_zero, sub_self, norm_zero, mul_zero, zero_mul]; positivity
            · have h1 := norm_pow_sub_pow_le hC₀ hzw hz_le (n - 2 - j)
              have h2 : ‖z‖ ^ j ≤ (2 * ‖w‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz_le j
              have h3 : ((n - 2 - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 2 - j ≤ n by omega)
              have h4 : (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j - 1) * (2 * ‖w‖) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
              calc ‖z‖ ^ j * ‖z ^ (n - 2 - j) - w ^ (n - 2 - j)‖ * ‖w‖
                  ≤ (2 * ‖w‖) ^ j * (C₀ * ((n - 2 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2 - j - 1)) * (2 * ‖w‖) := by
                    have hm1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
                    exact mul_le_mul hm1 (by linarith) hw_pos.le (by positivity)
                _ = C₀ * ((n - 2 - j : ℕ) : ℝ) * ((2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j - 1) * (2 * ‖w‖)) := by ring
                _ = C₀ * ((n - 2 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = ((n - 1 : ℕ) : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            gcongr
        _ = C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by ring
    calc ‖Q.coeff (n - 1)‖ *
          ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖
        = ‖Q.coeff (n - 1)‖ *
          (‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖) := by ring
      _ ≤ M₀ * (C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2)) :=
          mul_le_mul (hcoeff_le (n - 1) (by omega)) hsum (by positivity) (by linarith)
      _ = M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by ring
  have hpiece3 : ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖ ≤
      (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by
    calc ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖
        ≤ (∑ k ∈ Finset.range (n - 2), ‖((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw_pos.le
      _ = ∑ k ∈ Finset.range (n - 2), ‖((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖ := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _k ∈ Finset.range (n - 2), (n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < n - 2 := Finset.mem_range.mp hk
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
          have h2 : ‖Q.coeff (k + 1)‖ ≤ M₀ := hcoeff_le (k + 1) (by omega)
          have h3 : ‖z‖ ^ k * ‖w‖ ≤ (2 * ‖w‖) ^ (n - 2) := by
            calc ‖z‖ ^ k * ‖w‖ ≤ (2 * ‖w‖) ^ k * (2 * ‖w‖) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le k) (by linarith) hw_pos.le (by positivity)
              _ = (2 * ‖w‖) ^ (k + 1) := by rw [pow_succ]
              _ ≤ (2 * ‖w‖) ^ (n - 2) := pow_le_pow_right₀ h2w_ge1 (by omega)
          have hm1 : ((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖ ≤ (n : ℝ) * M₀ :=
            mul_le_mul h1 h2 (norm_nonneg _) hn_pos.le
          calc ((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖ * ‖z‖ ^ k * ‖w‖
              = (((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖) * (‖z‖ ^ k * ‖w‖) := by ring
            _ ≤ ((n : ℝ) * M₀) * (2 * ‖w‖) ^ (n - 2) :=
                mul_le_mul hm1 h3 (by positivity) (by positivity)
            _ = (n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2) := by ring
      _ = ((n - 2 : ℕ) : ℝ) * ((n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2)) := by
          have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
          gcongr
      _ = (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by ring
  set C2 : ℝ := ((n : ℝ) ^ 2 * C1 + M₀ * C₀ * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2)
  have hQ'_diff : ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ * ‖w‖ ≤ C2 * ‖w‖ ^ (n - 2) := by
    rw [hQ'_expand]
    have htri : ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) +
          Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S') +
          ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ ≤
        ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ))‖ +
        ‖Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S')‖ +
        ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_right htri hw_pos.le
    have hrhs : C2 * ‖w‖ ^ (n - 2) =
        (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) +
        M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) +
        (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by
      dsimp [C2]; rw [mul_pow]; ring
    rw [hrhs]
    linarith
  -- Step 4: Lower bound on ‖Q'(z)‖ and conclude
  have hQ'_ge : (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) ≤ ‖Q.derivative.eval z‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖qDerivNorm n Q z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (qDerivNorm n Q z)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    unfold qDerivNorm at h1
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow] at h1
    have hden_pos : 0 < (n : ℝ) * ‖z‖ ^ (n - 1) := by
      have hz_pos : 0 < ‖z‖ := by linarith
      positivity
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) * ‖z‖ ^ (n - 1)) ≤ ‖Q.derivative.eval z‖ :=
      (le_div_iff₀ hden_pos).mp h1
    have h3 : (‖w‖ / 2) ^ (n - 1) ≤ ‖z‖ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hz_ge (n - 1)
    have h4 : (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) = (1 / 2 : ℝ) * ((n : ℝ) * (‖w‖ / 2) ^ (n - 1)) := by
      rw [div_pow, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by rw [← pow_succ']; congr 1; omega]
      ring
    rw [h4]
    nlinarith
  have hQ'_ne : Q.derivative.eval z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQ'_ge
    have : 0 < (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) := by positivity
    linarith
  have hratio : (n : ℂ) * w ^ (n - 1) / Q.derivative.eval z - 1 =
      -(Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)) / Q.derivative.eval z := by
    field_simp [hQ'_ne]; ring
  rw [hratio, norm_div, norm_neg]
  have hnum_le : ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ ≤ C2 * ‖w‖ ^ (n - 2) / ‖w‖ :=
    (le_div_iff₀ hw_pos).mpr hQ'_diff
  have hden_pos : 0 < (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) := by positivity
  calc ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ / ‖Q.derivative.eval z‖
      ≤ (C2 * ‖w‖ ^ (n - 2) / ‖w‖) / ((n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hQ'_ge
    _ = (C2 * (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
        have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow_split]
        field_simp [hn_pos.ne', hw_pos.ne', (pow_pos hw_pos (n - 2)).ne',
          (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
    _ = (((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
          M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
          (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
        dsimp [C2, C1, C₀]

private lemma exists_uniform_Phi_inf {n : ℕ} (hn : 2 ≤ n) (M₀ : ℝ) (hM₀ : 2 ≤ M₀) :
    ∃ (R1 C_der : ℝ), 2 * M₀ ≤ R1 ∧ 0 ≤ C_der ∧
      ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → R0 n Q ≤ M₀ →
        ∃ Φ : ℂ → ℂ,
          (∀ w : ℂ, 2 * R1 ≤ ‖w‖ → Q.eval (Φ w) = w ^ n) ∧
          (∀ w : ℂ, 2 * R1 ≤ ‖w‖ → psi n Q (Φ w) = w) ∧
          (∀ z : ℂ, 3 * R1 ≤ ‖z‖ → Φ (psi n Q z) = z) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ →
            HasDerivAt Φ ((n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)) w) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ → Q.derivative.eval (Φ w) ≠ 0) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ →
            ‖(n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w) - 1‖ ≤ C_der / ‖w‖ ^ 2) := by
  obtain ⟨R1, hR1_a, hR1_b, hR1_c, hR1_all⟩ := exists_uniform_R1 hn M₀ hM₀
  set C_der : ℝ :=
    ((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
      M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
      (2 : ℝ) ^ n / (n : ℝ)
  have hC_der : 0 ≤ C_der := by
    dsimp [C_der]
    have hM2 : 0 ≤ M₀ - 2 := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨R1, C_der, hR1_a, hC_der, ?_⟩
  intro Q hQ hdQ hRQ
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  obtain ⟨hR1_d, hR1_qd⟩ := hR1_all Q hQ hdQ hRQ
  let Φ : ℂ → ℂ := fun w =>
    if hw : 2 * R1 ≤ ‖w‖ then
      (exists_unique_psi_eq hn hQ hdQ (by linarith) (by linarith) hR1_d hw).choose
    else 0
  have hΦ_spec : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ →
      Φ w ∈ closedBall w (R1 / 2) ∧ psi n Q (Φ w) = w := by
    intro w hw; simp only [Φ, dif_pos hw]
    exact (exists_unique_psi_eq hn hQ hdQ (by linarith) (by linarith) hR1_d hw).choose_spec.1
  have hΦ_tight : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → ‖Φ w - w‖ ≤ 4 * (M₀ - 2) := by
    intro w hw
    have hspec := hΦ_spec w hw
    have hge : 2 * R0 n Q ≤ ‖Φ w‖ := by
      have h1 := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at h1
      have h2 : ‖Φ w - w‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hspec.1
      linarith
    have h3 : ‖psi n Q (Φ w) - Φ w‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ hge
    rw [hspec.2, norm_sub_rev] at h3
    linarith
  have hΦ_ge_R1 : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → R1 ≤ ‖Φ w‖ := by
    intro w hw
    have h1 := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at h1
    have h2 : ‖Φ w - w‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using (hΦ_spec w hw).1
    linarith
  have hΦ_Q : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → Q.eval (Φ w) = w ^ n := by
    intro w hw
    have hge : R0 n Q - 1 < ‖Φ w‖ := by linarith [hΦ_ge_R1 w hw]
    rw [← psi_pow_n (by omega) hQ hdQ hge, (hΦ_spec w hw).2]
  have hΦ_left : ∀ z : ℂ, 3 * R1 ≤ ‖z‖ → Φ (psi n Q z) = z := by
    intro z hz
    have hpsi_diff : ‖psi n Q z - z‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ (by linarith)
    have hpsi_ge : 2 * R1 ≤ ‖psi n Q z‖ := by
      have h1 := norm_sub_norm_le z (psi n Q z); rw [norm_sub_rev] at h1
      linarith
    have hz_in : z ∈ closedBall (psi n Q z) (R1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
    have huniq := (exists_unique_psi_eq hn hQ hdQ (by linarith) (by linarith) hR1_d hpsi_ge).choose_spec.2
    exact (huniq (Φ (psi n Q z)) (hΦ_spec (psi n Q z) hpsi_ge)).trans (huniq z ⟨hz_in, rfl⟩).symm
  have hQ'_ne : ∀ w : ℂ, 2 * R1 < ‖w‖ → Q.derivative.eval (Φ w) ≠ 0 := by
    intro w hw
    have hqd := hR1_qd (Φ w) (hΦ_ge_R1 w hw.le)
    intro h0
    have hqn0 : qDerivNorm n Q (Φ w) = 0 := by unfold qDerivNorm; rw [h0, zero_div]
    rw [hqn0, zero_sub, norm_neg, norm_one] at hqd
    linarith
  have hΦ_deriv : ∀ w : ℂ, 2 * R1 < ‖w‖ →
      HasDerivAt Φ ((n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)) w := by
    intro w₀ hw₀
    have hcont : ContinuousAt Φ w₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (min (‖w₀‖ - 2 * R1) (R1 / 4)) (ε / 2),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith), ?_⟩
      intro w hw
      rw [dist_eq_norm] at hw ⊢
      have hw_ge : 2 * R1 ≤ ‖w‖ := by
        have h1 := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at h1
        have h2 : ‖w - w₀‖ < ‖w₀‖ - 2 * R1 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
        linarith
      have hz_in : Φ w ∈ closedBall w₀ (R1 / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hΦ_tight w hw_ge
        have h2 : ‖w - w₀‖ < R1 / 4 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
        calc ‖Φ w - w₀‖ = ‖(Φ w - w) + (w - w₀)‖ := by ring_nf
          _ ≤ ‖Φ w - w‖ + ‖w - w₀‖ := norm_add_le _ _
          _ ≤ R1 / 4 + R1 / 4 := by linarith
          _ = R1 / 2 := by ring
      have hlip : ‖(Φ w - psi n Q (Φ w)) - (Φ w₀ - psi n Q (Φ w₀))‖ ≤
          (1 / 2 : ℝ) * ‖Φ w - Φ w₀‖ := by
        exact (convex_closedBall w₀ (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
          (f := fun z => z - psi n Q z) (C := 1 / 2)
          (fun z hz => by
            have hz_ge : R1 ≤ ‖z‖ := by
              have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
              have h2 : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
              linarith
            exact differentiableAt_id.sub (differentiableAt_psi (by omega) hQ hdQ (by linarith)))
          (fun z hz => by
            have hz_ge : R1 ≤ ‖z‖ := by
              have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
              have h2 : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
              linarith
            have hd : HasDerivAt (fun z => z - psi n Q z) (1 - deriv (psi n Q) z) z :=
              (hasDerivAt_id z).sub (differentiableAt_psi (by omega) hQ hdQ (by linarith)).hasDerivAt
            rw [hd.deriv, norm_sub_rev]
            exact hR1_d z hz_ge)
          (hΦ_spec w₀ hw₀.le).1 hz_in
      rw [(hΦ_spec w hw_ge).2, (hΦ_spec w₀ hw₀.le).2] at hlip
      have htri : ‖Φ w - Φ w₀‖ - ‖w - w₀‖ ≤ ‖(Φ w - w) - (Φ w₀ - w₀)‖ := by
        have h := norm_sub_norm_le (Φ w - Φ w₀) (w - w₀)
        have heq : (Φ w - Φ w₀) - (w - w₀) = (Φ w - w) - (Φ w₀ - w₀) := by ring
        rwa [heq] at h
      have hw_eps : ‖w - w₀‖ < ε / 2 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith
    have hev : ∀ᶠ w in 𝓝 w₀, Q.eval (Φ w) = w ^ n := by
      have hopen : IsOpen {w : ℂ | 2 * R1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw₀] with w hw
      exact hΦ_Q w hw.le
    exact hasDerivAt_of_Q_comp_eq_pow hn
      (by intro h0; rw [h0, norm_zero] at hw₀; linarith) hcont hev (hQ'_ne w₀ hw₀)
  refine ⟨Φ, hΦ_Q, fun w hw => (hΦ_spec w hw).2, hΦ_left, hΦ_deriv, hQ'_ne, ?_⟩
  intro w hw
  have htight := hΦ_tight w hw.le
  have hz_le : ‖Φ w‖ ≤ 2 * ‖w‖ := by
    have htri := norm_sub_norm_le (Φ w) w
    linarith
  have hz_ge : ‖w‖ / 2 ≤ ‖Φ w‖ := by
    have htri := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at htri
    linarith
  exact poly_deriv_phi_sub_one_le hn hM₀ hQ hdQ hRQ (hΦ_Q w hw.le) htight (by linarith)
    hz_le hz_ge (by linarith) (hR1_qd (Φ w) (hΦ_ge_R1 w hw.le))

/- ### Section 4: Circle-tail parametrization and uniform 1D integral bound -/

private def tailAlpha (T R : ℝ) : ℝ :=
  2 * Real.arccos (R / (2 * T))

private def tailGamma (n : ℕ) (T : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  (((2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ))

private def tailGammaDeriv (n : ℕ) (T : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  (T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) /
    ((n : ℂ) * (tailGamma n T k θ) ^ (n - 1))

private lemma tailAlpha_pos {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T) :
    0 < tailAlpha T R := by
  have hT : 0 < T := by linarith
  have hlt : R / (2 * T) < 1 := (div_lt_one (by positivity)).mpr hRT
  have harc : 0 < Real.arccos (R / (2 * T)) := Real.arccos_pos.mpr hlt
  unfold tailAlpha; linarith

private lemma tailAlpha_lt_pi {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T) :
    tailAlpha T R < Real.pi := by
  have hT : 0 < T := by linarith
  have hpos : 0 < R / (2 * T) := div_pos hR (by positivity)
  have hle1 : R / (2 * T) ≤ 1 := ((div_lt_one (by positivity)).mpr hRT).le
  have hlt : Real.arccos (R / (2 * T)) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hpos hle1
  unfold tailAlpha; linarith

private lemma two_mul_T_mul_cos_gt_R {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    R < 2 * T * Real.cos (θ / 2) := by
  have hT : 0 < T := by linarith
  have hα_lt : tailAlpha T R < Real.pi := tailAlpha_lt_pi hR hRT
  have habs : |θ| < tailAlpha T R := abs_lt.mpr hθ
  have hhalf_lt : |θ| / 2 < Real.arccos (R / (2 * T)) := by
    unfold tailAlpha at habs; linarith
  have harc_le : Real.arccos (R / (2 * T)) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : Real.cos (Real.arccos (R / (2 * T))) < Real.cos (|θ| / 2) :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
      (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, harc_le⟩) hhalf_lt
  have hcos_arc : Real.cos (Real.arccos (R / (2 * T))) = R / (2 * T) :=
    Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
      ((div_lt_one (by positivity)).mpr hRT).le
  have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.cos_neg]
  rw [hcos_arc, hcos_abs] at hcos_lt
  have hmul := mul_lt_mul_of_pos_left hcos_lt (show 0 < 2 * T by positivity)
  rwa [mul_div_cancel₀ R (by positivity : (2 * T) ≠ 0)] at hmul

private lemma two_mul_T_mul_cos_ge_R {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (hθ : θ ∈ Icc (-tailAlpha T R) (tailAlpha T R)) :
    R ≤ 2 * T * Real.cos (θ / 2) := by
  have hT : 0 < T := by linarith
  have habs : |θ| ≤ tailAlpha T R := abs_le.mpr hθ
  have hhalf_le : |θ| / 2 ≤ Real.arccos (R / (2 * T)) := by
    unfold tailAlpha at habs; linarith
  have harc_le : Real.arccos (R / (2 * T)) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_le : Real.cos (Real.arccos (R / (2 * T))) ≤ Real.cos (|θ| / 2) :=
    Real.strictAntiOn_cos.antitoneOn (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
      (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, harc_le⟩) hhalf_le
  have hcos_arc : Real.cos (Real.arccos (R / (2 * T))) = R / (2 * T) :=
    Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
      ((div_lt_one (by positivity)).mpr hRT).le
  have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.cos_neg]
  rw [hcos_arc, hcos_abs] at hcos_le
  have hmul := mul_le_mul_of_nonneg_left hcos_le (show 0 ≤ 2 * T by positivity)
  rwa [mul_div_cancel₀ R (by positivity : (2 * T) ≠ 0)] at hmul

private lemma two_cos_half_mul_exp {θ : ℝ} :
    ((2 * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      1 + Complex.exp ((θ : ℂ) * Complex.I) := by
  have hcos : ((Real.cos (θ / 2) : ℝ) : ℂ) =
      (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hcos]
  have h1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by ring_nf
  rw [h1]
  have h2 : (2 : ℂ) * ((Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) / 2) *
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    ring
  rw [h2, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h3 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [h3, add_comm]

private lemma tailGamma_pow {n : ℕ} (hn : 2 ≤ n) {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    (tailGamma n T k θ) ^ n = (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT hθ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold tailGamma
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hn_ne, Real.rpow_one, ← Complex.exp_nat_mul]
  have hexp : (n : ℂ) * (Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)) =
      Complex.I * ((θ / 2 : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hnC_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hcast : ((2 * T * Real.cos (θ / 2) : ℝ) : ℂ) =
      (T : ℂ) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, mul_assoc, two_cos_half_mul_exp]

private lemma tailGamma_norm {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    ‖tailGamma n T k θ‖ = (2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT hθ)
  unfold tailGamma
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hmul : Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ) =
      (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma tailGamma_ne_zero {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    tailGamma n T k θ ≠ 0 := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT hθ)
  intro h0
  have h := tailGamma_norm hR hRT k hθ
  rw [h0, norm_zero] at h
  linarith [Real.rpow_pos_of_pos hpos (1 / (n : ℝ))]

private lemma tailGamma_differentiableAt {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    DifferentiableAt ℝ (tailGamma n T k) θ := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT hθ)
  unfold tailGamma
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (2 * T * Real.cos (t / 2)) ^ (1 / (n : ℝ))) θ := by
    refine DifferentiableAt.rpow_const ?_ (Or.inl hpos.ne')
    exact ((Real.differentiableAt_cos.comp θ (differentiableAt_id.div_const 2)).const_mul (2 * T))
  have h2 : DifferentiableAt ℝ (fun t : ℝ => (((2 * T * Real.cos (t / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) θ :=
    Complex.ofRealCLM.differentiableAt.comp θ h1
  have h3 : DifferentiableAt ℝ
      (fun t : ℝ => Complex.exp (Complex.I * (((t + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ))) θ := by
    refine Complex.differentiable_exp.differentiableAt.comp θ ?_
    have hlin : DifferentiableAt ℝ (fun t : ℝ => (t + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ))) θ :=
      (differentiableAt_id.add_const _).div_const _
    exact (Complex.ofRealCLM.differentiableAt.comp θ hlin).const_mul Complex.I
  exact h2.mul h3

private lemma tailGamma_hasDerivAt {n : ℕ} (hn : 2 ≤ n) {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R)) :
    HasDerivAt (tailGamma n T k) (tailGammaDeriv n T k θ) θ := by
  have hdiff := tailGamma_differentiableAt hR hRT k hθ
  have hd_pow : HasDerivAt (fun t : ℝ => (tailGamma n T k t) ^ n)
      ((n : ℂ) * (tailGamma n T k θ) ^ (n - 1) * deriv (tailGamma n T k) θ) θ :=
    hasDerivAt_comp_complex_real (hasDerivAt_pow n (tailGamma n T k θ)) hdiff.hasDerivAt
  have hd_rhs : HasDerivAt (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)))
      ((T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      hasDerivAt_comp_complex_real (Complex.hasDerivAt_exp _) h1
    have h3 : HasDerivAt (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)))
        ((T : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      (h2.const_add (1 : ℂ)).const_mul (T : ℂ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  have hev : (fun t : ℝ => (tailGamma n T k t) ^ n) =ᶠ[𝓝 θ]
      (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact tailGamma_pow hn hR hRT k ht
  have heq : (n : ℂ) * (tailGamma n T k θ) ^ (n - 1) * deriv (tailGamma n T k) θ =
      (T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) :=
    hd_pow.unique (hd_rhs.congr_of_eventuallyEq hev)
  have hden_ne : (n : ℂ) * (tailGamma n T k θ) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (tailGamma_ne_zero hR hRT k hθ))
  have hderiv_eq : deriv (tailGamma n T k) θ = tailGammaDeriv n T k θ := by
    unfold tailGammaDeriv
    exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact heq)
  rw [← hderiv_eq]
  exact hdiff.hasDerivAt

private lemma tailGammaDeriv_continuousOn {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) (k : Fin n) :
    ContinuousOn (tailGammaDeriv n T k) (Ioo (-tailAlpha T R) (tailAlpha T R)) := by
  have hcont_g : ContinuousOn (tailGamma n T k) (Ioo (-tailAlpha T R) (tailAlpha T R)) :=
    fun θ hθ => (tailGamma_differentiableAt hR hRT k hθ).continuousAt.continuousWithinAt
  unfold tailGammaDeriv
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  · exact continuousOn_const.mul (hcont_g.pow (n - 1))
  · intro θ hθ
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ (tailGamma_ne_zero hR hRT k hθ))

private lemma tailGammaDeriv_norm {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) :
    ‖tailGammaDeriv n T k θ‖ = T / ((n : ℝ) * ‖tailGamma n T k θ‖ ^ (n - 1)) := by
  have hT : 0 < T := by linarith
  unfold tailGammaDeriv
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le,
    Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_mul, Complex.norm_natCast, norm_pow]

private lemma exp_I_injOn_Ioo_neg_pi_pi :
    InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Ioo (-Real.pi) Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have him := congrArg Complex.im hm
  have hcast : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, hcast] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [hm0] at him
  simp at him
  exact him

private lemma tailGamma_injOn {n : ℕ} (hn : 2 ≤ n) {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) :
    InjOn (tailGamma n T k) (Ioo (-tailAlpha T R) (tailAlpha T R)) := by
  have hT : 0 < T := by linarith
  have hα_lt : tailAlpha T R < Real.pi := tailAlpha_lt_pi hR hRT
  intro θ₁ h₁ θ₂ h₂ heq
  have hpow := congrArg (fun z : ℂ => z ^ n) heq
  rw [tailGamma_pow hn hR hRT k h₁, tailGamma_pow hn hR hRT k h₂] at hpow
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have h1 := mul_left_cancel₀ hT_ne hpow
  have h2 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    add_left_cancel h1
  exact exp_I_injOn_Ioo_neg_pi_pi ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ h2

private lemma tailGamma_pairwise_disjoint {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    Pairwise (fun j k : Fin n =>
      Disjoint (tailGamma n T j '' Ioo (-tailAlpha T R) (tailAlpha T R))
        (tailGamma n T k '' Ioo (-tailAlpha T R) (tailAlpha T R))) := by
  have hT : 0 < T := by linarith
  have hα_lt : tailAlpha T R < Real.pi := tailAlpha_lt_pi hR hRT
  intro j k hjk
  rw [Set.disjoint_left]
  rintro w ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, heq⟩
  have hpow := congrArg (fun z : ℂ => z ^ n) heq
  rw [tailGamma_pow hn hR hRT j h₁, tailGamma_pow hn hR hRT k h₂] at hpow
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hθ_eq : θ₁ = θ₂ :=
    exp_I_injOn_Ioo_neg_pi_pi ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ (add_left_cancel (mul_left_cancel₀ hT_ne hpow.symm))
  subst hθ_eq
  unfold tailGamma at heq
  have hpos : 0 < (2 * T * Real.cos (θ₁ / 2)) ^ (1 / (n : ℝ)) :=
    Real.rpow_pos_of_pos (lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT h₁)) _
  have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him := congrArg Complex.im hm
  have h1 : (Complex.I * (((θ₁ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)).im =
      (θ₁ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) := by
    rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
  have h2 : (Complex.I * (((θ₁ + 4 * Real.pi * (j : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)).im =
      (θ₁ + 4 * Real.pi * (j : ℝ)) / (2 * (n : ℝ)) := by
    rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
  have h3 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  simp only [Complex.add_im, h1, h2, h3] at him
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff : ((k : ℝ) - (j : ℝ)) = (m : ℝ) * (n : ℝ) := by
    field_simp [hn_pos.ne'] at him
    nlinarith [Real.pi_pos]
  have hdiff_int : ((k : ℤ) - (j : ℤ)) = m * (n : ℤ) := by exact_mod_cast hdiff
  have hk_lt : (k : ℤ) < n := by omega
  have hj_lt : (j : ℤ) < n := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hdiff_int
  exact hjk (Fin.ext (by omega))

private lemma tailSet_X_eq_iUnion {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    {w : ℂ | ‖w ^ n - (T : ℂ)‖ = T ∧ R < ‖w ^ n‖} =
      ⋃ k : Fin n, tailGamma n T k '' Ioo (-tailAlpha T R) (tailAlpha T R) := by
  have hT : 0 < T := by linarith
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  ext w
  simp only [mem_ofPred_eq, mem_iUnion, mem_image]
  constructor
  · rintro ⟨hcirc, hgt⟩
    set u : ℂ := w ^ n
    set z : ℂ := (u - (T : ℂ)) / (T : ℂ)
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_div, hcirc, Complex.norm_real, Real.norm_of_nonneg hT.le, div_self hT.ne']
    have hz_ne_neg1 : z ≠ -1 := by
      intro h
      have hu0 : u = 0 := by
        have h1 : u - (T : ℂ) = -(T : ℂ) := by
          have := (div_eq_iff hT_ne).mp h
          simpa using this
        linear_combination h1
      rw [hu0, norm_zero] at hgt
      linarith
    set θ : ℝ := Complex.arg z
    have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
    have hθ_lt : θ < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi z) ?_
      intro hpi
      have hz_eq := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul, show z.arg = θ from rfl, hpi,
        Complex.exp_pi_mul_I] at hz_eq
      exact hz_ne_neg1 hz_eq.symm
    have hexp_z : Complex.exp ((θ : ℂ) * Complex.I) = z := by
      have hz_eq := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz_norm, Complex.ofReal_one, one_mul] at hz_eq
    have hu_eq : u = (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [hexp_z]
      dsimp [z]
      field_simp [hT_ne]
      ring
    have hu_norm : ‖u‖ = 2 * T * Real.cos (θ / 2) := by
      rw [hu_eq, ← two_cos_half_mul_exp, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hT.le,
        Complex.norm_real]
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
      ring
    have hθ_mem : θ ∈ Ioo (-tailAlpha T R) (tailAlpha T R) := by
      rw [hu_norm] at hgt
      have hcos_gt : R / (2 * T) < Real.cos (θ / 2) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
        rcases le_or_gt 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_div, Real.cos_neg]
      have habs_lt : |θ| / 2 < Real.arccos (R / (2 * T)) := by
        rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ |θ| / 2)
          (by have : |θ| < Real.pi := abs_lt.mpr ⟨hθ_gt, hθ_lt⟩; linarith)]
        exact Real.arccos_lt_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
          (by rwa [hcos_abs]) (Real.cos_le_one _)
      exact abs_lt.mp (by unfold tailAlpha; linarith)
    let k0 : Fin n := ⟨0, by omega⟩
    set w0 : ℂ := tailGamma n T k0 θ
    have hw0_ne : w0 ≠ 0 := tailGamma_ne_zero hR hRT k0 hθ_mem
    have hratio_pow : (w / w0) ^ n = 1 := by
      rw [div_pow, tailGamma_pow hn hR hRT k0 hθ_mem, ← hu_eq, div_self]
      intro hu0; change u = 0 at hu0; rw [hu0, norm_zero] at hgt; linarith
    have hratio_norm : ‖w / w0‖ = 1 := by
      have h1 : ‖w / w0‖ ^ n = 1 := by rw [← norm_pow, hratio_pow, norm_one]
      nlinarith [norm_nonneg (w / w0),
        (pow_left_inj₀ (norm_nonneg (w / w0)) zero_le_one (by omega : n ≠ 0)).mp (by simpa using h1)]
    set φ : ℝ := Complex.arg (w / w0)
    have hexp_ratio : Complex.exp ((φ : ℂ) * Complex.I) = w / w0 := by
      have h := Complex.norm_mul_exp_arg_mul_I (w / w0)
      rwa [hratio_norm, Complex.ofReal_one, one_mul] at h
    have hexp_n : Complex.exp (((n : ℝ) * φ : ℂ) * Complex.I) = 1 := by
      have h1 : Complex.exp (((n : ℝ) * φ : ℂ) * Complex.I) = (Complex.exp ((φ : ℂ) * Complex.I)) ^ n := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1, hexp_ratio, hratio_pow]
    rw [Complex.exp_eq_one_iff] at hexp_n
    obtain ⟨m, hm⟩ := hexp_n
    have hm_re : (n : ℝ) * φ = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      have h1 : (((n : ℝ) * (φ : ℂ)) * Complex.I).im = (n : ℝ) * φ := by
        have : ((n : ℝ) * (φ : ℂ)) * Complex.I = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      have h2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      rwa [h1, h2] at him
    set r_int : ℤ := m % (n : ℤ)
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg m (by omega)
    have hr_lt : r_int < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
    let k : Fin n := ⟨r_int.toNat, by omega⟩
    have hk_cast : (k : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    refine ⟨k, θ, hθ_mem, ?_⟩
    have hq : ∃ q : ℤ, m = r_int + (n : ℤ) * q := ⟨m / (n : ℤ), by
      have := Int.emod_add_mul_ediv m (n : ℤ); linarith⟩
    obtain ⟨q, hq⟩ := hq
    have hφ_eq : φ = 2 * Real.pi * (k : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hm_cast : (m : ℝ) = (k : ℝ) + (n : ℝ) * (q : ℝ) := by
        have : (m : ℝ) = (r_int : ℝ) + (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hk' : (k : ℝ) = (r_int : ℝ) := by exact_mod_cast hk_cast
        linarith
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hm_cast] at hm_re
      field_simp [hn_ne] at hm_re ⊢
      linarith
    have hratio_eq : w / w0 = Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      rw [← hexp_ratio, hφ_eq]
      have h1 : (((2 * Real.pi * (k : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hw_eq : w = w0 * Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      rw [← hratio_eq, mul_div_cancel₀ _ hw0_ne]
    rw [hw_eq]
    dsimp [w0, k0, tailGamma]
    rw [mul_assoc (((2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hnC]
    ring
  · rintro ⟨k, θ, hθ, rfl⟩
    rw [tailGamma_pow hn hR hRT k hθ]
    refine ⟨?_, ?_⟩
    · have hsub : (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) - (T : ℂ) =
          (T : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [← two_cos_half_mul_exp, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hT.le, Complex.norm_real]
      have hpos := lt_trans hR (two_mul_T_mul_cos_gt_R hR hRT hθ)
      have hcos_pos : 0 < Real.cos (θ / 2) := by nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hgt := two_mul_T_mul_cos_gt_R hR hRT hθ
      linarith

private lemma tail_integral_bound {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    ∫ θ in Ioo (-tailAlpha T R) (tailAlpha T R),
      T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) ≤
      Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
  have hT : 0 < T := by linarith
  have hα_pos : 0 < tailAlpha T R := tailAlpha_pos hR hRT
  have hα_lt : tailAlpha T R < Real.pi := tailAlpha_lt_pi hR hRT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set α := tailAlpha T R
  set f : ℝ → ℝ := fun θ => T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))
  have hf_cont : ContinuousOn f (Icc (-α) α) := by
    refine continuousOn_const.div ?_ ?_
    · refine ContinuousOn.rpow_const ?_ ?_
      · exact continuousOn_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
      · intro θ hθ; left
        exact (lt_of_lt_of_le hR (two_mul_T_mul_cos_ge_R hR hRT hθ)).ne'
    · intro θ hθ
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hR (two_mul_T_mul_cos_ge_R hR hRT hθ)) _).ne'
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -α ≤ α)]
  have heven : ∫ θ in (-α)..α, f θ = 2 * ∫ θ in (0 : ℝ)..α, f θ := by
    have hsplit : (∫ θ in (-α)..α, f θ) = (∫ θ in (-α)..0, f θ) + ∫ θ in (0 : ℝ)..α, f θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
        ((hf_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hα_pos.le)).symm
    have hneg : (∫ θ in (-α)..0, f θ) = ∫ θ in (0 : ℝ)..α, f θ := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := -α) (b := 0)
      simp only [neg_neg, neg_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp [f, neg_div, Real.cos_neg]
    linarith
  rw [heven]
  set g : ℝ → ℝ := fun θ => (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
    (Real.pi - θ) ^ (-(1 + 1 / (n : ℝ)))
  have hle_fg : ∀ θ ∈ Icc (0 : ℝ) α, f θ ≤ g θ := by
    intro θ hθ
    have hsub_pos : 0 < Real.pi - θ := by linarith [hθ.2]
    have hsin_ge : (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
      have h1 : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
        rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
      rw [h1]
      have h2 := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ (Real.pi - θ) / 2)
        (by linarith [hθ.1] : (Real.pi - θ) / 2 ≤ Real.pi / 2)
      have h2' : 2 / Real.pi * ((Real.pi - θ) / 2) = (Real.pi - θ) / Real.pi := by ring
      linarith
    have hden_ge : (2 * T / Real.pi) * (Real.pi - θ) ≤ 2 * T * Real.cos (θ / 2) := by
      calc (2 * T / Real.pi) * (Real.pi - θ) = 2 * T * ((Real.pi - θ) / Real.pi) := by ring
        _ ≤ 2 * T * Real.cos (θ / 2) := mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    have hden_pos : 0 < (2 * T / Real.pi) * (Real.pi - θ) := by positivity
    have hpow_ge : ((2 * T / Real.pi) * (Real.pi - θ)) ^ (1 + 1 / (n : ℝ)) ≤
        (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) :=
      Real.rpow_le_rpow hden_pos.le hden_ge (by positivity)
    calc f θ ≤ T / ((2 * T / Real.pi) * (Real.pi - θ)) ^ (1 + 1 / (n : ℝ)) :=
          div_le_div_of_nonneg_left hT.le (Real.rpow_pos_of_pos hden_pos _) hpow_ge
      _ = g θ := by
          dsimp [g]
          rw [Real.mul_rpow (by positivity : 0 ≤ 2 * T / Real.pi) hsub_pos.le,
            Real.rpow_add (by positivity : 0 < 2 * T / Real.pi), Real.rpow_one,
            Real.rpow_neg hsub_pos.le,
            show Real.pi / (2 * T) = (2 * T / Real.pi)⁻¹ by field_simp,
            Real.inv_rpow (by positivity : 0 ≤ 2 * T / Real.pi)]
          field_simp [hT.ne', hpi.ne', (Real.rpow_pos_of_pos (show 0 < 2 * T / Real.pi by positivity) _).ne',
            (Real.rpow_pos_of_pos hsub_pos _).ne']
  have hg_cont : ContinuousOn g (Icc 0 α) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
    intro θ hθ; left; linarith [hθ.2]
  have hint_le : (∫ θ in (0 : ℝ)..α, f θ) ≤ ∫ θ in (0 : ℝ)..α, g θ := by
    refine intervalIntegral.integral_mono_on hα_pos.le
      ((hf_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hα_pos.le)
      (hg_cont.intervalIntegrable_of_Icc hα_pos.le) hle_fg
  set F : ℝ → ℝ := fun θ => (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
    ((n : ℝ) * (Real.pi - θ) ^ (-(1 / (n : ℝ))))
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) α, HasDerivAt F (g θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hα_pos.le] at hθ
    have hsub_pos : 0 < Real.pi - θ := by linarith [hθ.2]
    have h1 : HasDerivAt (fun t : ℝ => Real.pi - t) (-1) θ :=
      (hasDerivAt_id θ).const_sub Real.pi
    have h2 : HasDerivAt (fun t : ℝ => (Real.pi - t) ^ (-(1 / (n : ℝ))))
        (-1 * (-(1 / (n : ℝ))) * (Real.pi - θ) ^ (-(1 / (n : ℝ)) - 1)) θ :=
      h1.rpow_const (Or.inl hsub_pos.ne')
    have h3 := (h2.const_mul (n : ℝ)).const_mul ((Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)))
    have h3_eq : (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
        ((n : ℝ) * (-1 * -(1 / (n : ℝ)) * (Real.pi - θ) ^ (-(1 / (n : ℝ)) - 1))) = g θ := by
      dsimp [g]
      have hexp : -(1 / (n : ℝ)) - 1 = -(1 + 1 / (n : ℝ)) := by ring
      rw [hexp]
      field_simp [hn_pos.ne']
    rw [← h3_eq]
    exact h3
  have hint_g : (∫ θ in (0 : ℝ)..α, g θ) = F α - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.intervalIntegrable_of_Icc hα_pos.le)
  have hF0_nonneg : 0 ≤ F 0 := by
    dsimp [F]; positivity
  have h2T_ge : 2 * R ≤ 2 * T * (Real.pi - α) := by
    have h1 : R / (2 * T) = Real.sin ((Real.pi - α) / 2) := by
      have hcos : Real.cos (α / 2) = R / (2 * T) := by
        dsimp [α, tailAlpha]
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
          ((div_lt_one (by positivity)).mpr hRT).le
      rw [← hcos, show (Real.pi - α) / 2 = Real.pi / 2 - α / 2 by ring, Real.sin_pi_div_two_sub]
    have hsin_le : Real.sin ((Real.pi - α) / 2) ≤ (Real.pi - α) / 2 :=
      Real.sin_le (by linarith)
    rw [← h1] at hsin_le
    have hmul := mul_le_mul_of_nonneg_left hsin_le (show 0 ≤ 4 * T by positivity)
    have h4 : 4 * T * (R / (2 * T)) = 2 * R := by field_simp [hT.ne']; ring
    linarith
  have h2F : 2 * F α ≤ Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
    dsimp [F]
    have hsub_pos : 0 < Real.pi - α := by linarith
    have hcomb : (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) * (Real.pi - α) ^ (-(1 / (n : ℝ))) =
        (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) := by
      rw [Real.rpow_neg hsub_pos.le, ← Real.inv_rpow hsub_pos.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hT.ne', hsub_pos.ne']
    have hle_ratio : Real.pi / (2 * T * (Real.pi - α)) ≤ Real.pi / (2 * R) :=
      div_le_div_of_nonneg_left hpi.le (by positivity) h2T_ge
    have hle_pow : (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) ≤
        (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hle_ratio (by positivity)
    calc 2 * (Real.pi / 2 * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
            ((n : ℝ) * (Real.pi - α) ^ (-(1 / (n : ℝ)))))
        = Real.pi * (n : ℝ) * ((Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
            (Real.pi - α) ^ (-(1 / (n : ℝ)))) := by ring
      _ = Real.pi * (n : ℝ) * (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) := by rw [hcomb]
      _ ≤ Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_pow (by positivity)
  linarith

/- ### Section 5: Main theorem H2 -/

private lemma poly_norm_eval_le_R0 {n : ℕ} {Q : ℂ[X]} (hdQ : Q.natDegree = n)
    {M₀ A : ℝ} (hRQ : R0 n Q ≤ M₀) (hA : 1 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ A) :
    ‖Q.eval z‖ ≤ M₀ * A ^ n := by
  rw [Polynomial.eval_eq_sum_range, hdQ]
  calc ‖∑ k ∈ Finset.range (n + 1), Q.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ * A ^ n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖z‖ ^ k ≤ A ^ k := pow_le_pow_left₀ (norm_nonneg _) hz k
          _ ≤ A ^ n := pow_le_pow_right₀ hA hk_le
    _ = (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖) * A ^ n := by rw [Finset.sum_mul]
    _ ≤ M₀ * A ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold R0 at hRQ; linarith

theorem main_H2 :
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
            R < ‖(H r).eval w‖}).toReal| ≤ ε := by
  intro n hn H_t H hHt_m hHt_d hH_md hH_conv ε hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set M₀ : ℝ := R0 n H_t + 1
  have hM₀ : 2 ≤ M₀ := by linarith [two_le_R0 hHt_m hHt_d]
  obtain ⟨R1, C_der, hR1_ge2M, hC_der, hPhi_all⟩ := exists_uniform_Phi_inf hn M₀ hM₀
  have hR1_ge1 : 1 ≤ R1 := by linarith
  set R_tail : ℝ := (Real.pi / 2) * ((C_der * Real.pi * (n : ℝ) + 1) / ε) ^ n
  have hR_tail_pos : 0 < R_tail := by dsimp [R_tail]; positivity
  set R₀ : ℝ := max (max ((2 * R1) ^ n + 1) (M₀ * (3 * R1) ^ n + 1)) (R_tail + 1)
  have hR₀_pos : 0 < R₀ := by
    have : 0 < (2 * R1) ^ n + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_of_le_left (le_max_left _ _))
  refine ⟨R₀, hR₀_pos, ?_⟩
  intro R hR_ge
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
  have hR_gt_2R1 : (2 * R1) ^ n < R := by
    have h : (2 * R1) ^ n + 1 ≤ R₀ := le_max_of_le_left (le_max_left _ _)
    linarith
  have hR_gt_3R1 : M₀ * (3 * R1) ^ n < R := by
    have h : M₀ * (3 * R1) ^ n + 1 ≤ R₀ := le_max_of_le_left (le_max_right _ _)
    linarith
  have hR_gt_tail : R_tail < R := by
    have h : R_tail + 1 ≤ R₀ := le_max_right _ _
    linarith
  have hev_Ioo : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hev_R0 : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), R0 n (H r) ≤ M₀ := by
    have hR0_tend : Tendsto (fun r : ℝ => R0 n (H r)) (nhdsWithin 1 (Iio 1)) (nhds (R0 n H_t)) := by
      unfold R0
      refine (tendsto_finsetSum _ fun k _ => (hH_conv k).norm).add tendsto_const_nhds
    exact (hR0_tend.eventually (ge_mem_nhds (by dsimp [M₀]; linarith)))
  have hev_T : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), R < 2 * (1 - r ^ 2)⁻¹ := by
    have hlt1 : max (0 : ℝ) (1 - 1 / (R + 1)) < 1 := by
      rw [max_lt_iff]
      refine ⟨zero_lt_one, ?_⟩
      have hpos : 0 < 1 / (R + 1) := by positivity
      linarith
    filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr.1
    have hr_lo : 1 - 1 / (R + 1) < r := lt_of_le_of_lt (le_max_right _ _) hr.1
    have hτ_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hτ_lt : 1 - r ^ 2 < 2 / R := by
      have h1 : 1 - r < 1 / (R + 1) := by linarith
      have h2 : 1 + r < 2 := by linarith [hr.2]
      have h3 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have h4 : 1 / (R + 1) < 1 / R :=
        one_div_lt_one_div_of_lt hR_pos (by linarith)
      have h5 : 2 * (1 / R) = 2 / R := by ring
      nlinarith
    have hmul : R * (1 - r ^ 2) < 2 := by linarith [(lt_div_iff₀ hR_pos).mp hτ_lt]
    rw [show 2 * (1 - r ^ 2)⁻¹ = 2 / (1 - r ^ 2) by rw [div_eq_mul_inv], lt_div_iff₀ hτ_pos]
    exact hmul
  filter_upwards [hev_Ioo, hev_R0, hev_T] with r hr hRQ hRT
  obtain ⟨hQm, hQd⟩ := hH_md r hr
  set Q : ℂ[X] := H r
  set T : ℝ := (1 - r ^ 2)⁻¹
  have hT_pos : 0 < T := by linarith
  have hT_cast : ((1 - r ^ 2 : ℝ) : ℂ)⁻¹ = (T : ℂ) := by
    dsimp [T]; rw [Complex.ofReal_inv]
  simp_rw [hT_cast]
  obtain ⟨Φ, hΦ_Q, hΦ_psi, hΦ_left, hΦ_deriv, hQ'_ne, hΦ_err⟩ := hPhi_all Q hQm hQd hRQ
  set α : ℝ := tailAlpha T R
  have hα_pos : 0 < α := tailAlpha_pos hR_pos hRT
  -- Step A: S_X and S_H decompose into n pairwise disjoint C¹ open curves
  set SX : Set ℂ := {w : ℂ | ‖w ^ n - (T : ℂ)‖ = T ∧ R < ‖w ^ n‖}
  set SH : Set ℂ := {z : ℂ | ‖Q.eval z - (T : ℂ)‖ = T ∧ R < ‖Q.eval z‖}
  have hSX_gt_2R1 : ∀ w ∈ SX, 2 * R1 < ‖w‖ := by
    intro w hw
    have hpow : (2 * R1) ^ n < ‖w‖ ^ n := by
      rw [← norm_pow]; exact lt_trans hR_gt_2R1 hw.2
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg w) hle n
    linarith
  have hSH_eq_img : SH = Φ '' SX := by
    ext z
    constructor
    · intro hz
      have hz_ge : 3 * R1 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        have hle := poly_norm_eval_le_R0 hQd hRQ (by linarith : 1 ≤ 3 * R1) hlt.le
        linarith [hz.2]
      refine ⟨psi n Q z, ?_, hΦ_left z hz_ge⟩
      have hpsi_pow : (psi n Q z) ^ n = Q.eval z :=
        psi_pow_n (by omega) hQm hQd (by linarith)
      exact ⟨by rw [hpsi_pow]; exact hz.1, by rw [hpsi_pow]; exact hz.2⟩
    · rintro ⟨w, hw, rfl⟩
      have hw_gt := hSX_gt_2R1 w hw
      have hQeq := hΦ_Q w hw_gt.le
      exact ⟨by rw [hQeq]; exact hw.1, by rw [hQeq]; exact hw.2⟩
  have hSX_union : SX = ⋃ k : Fin n, tailGamma n T k '' Ioo (-α) α :=
    tailSet_X_eq_iUnion hn hR_pos hRT
  have hSH_union : SH = ⋃ k : Fin n, (Φ ∘ tailGamma n T k) '' Ioo (-α) α := by
    rw [hSH_eq_img, hSX_union, image_iUnion]
    refine iUnion_congr fun k => ?_
    rw [image_comp]
  have hγ_gt_2R1 : ∀ (k : Fin n) (θ : ℝ), θ ∈ Ioo (-α) α → 2 * R1 < ‖tailGamma n T k θ‖ := by
    intro k θ hθ
    have hmem : tailGamma n T k θ ∈ SX := by
      rw [hSX_union]; exact mem_iUnion.mpr ⟨k, θ, hθ, rfl⟩
    exact hSX_gt_2R1 _ hmem
  have hΦ_inj : InjOn Φ {w : ℂ | 2 * R1 < ‖w‖} := by
    intro w₁ h₁ w₂ h₂ heq
    have := congrArg (psi n Q) heq
    rwa [hΦ_psi w₁ h₁.le, hΦ_psi w₂ h₂.le] at this
  -- Step B: Measure of each curve via hausdorffMeasure_one_image_Ioo_eq
  let Φ' : ℂ → ℂ := fun w => (n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)
  let η' : Fin n → ℝ → ℂ := fun k θ => Φ' (tailGamma n T k θ) * tailGammaDeriv n T k θ
  have hγ_meas : ∀ k : Fin n,
      MeasurableSet (tailGamma n T k '' Ioo (-α) α) ∧
      (μH[1] : Measure ℂ) (tailGamma n T k '' Ioo (-α) α) =
        ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal ‖tailGammaDeriv n T k θ‖ := fun k =>
    hausdorffMeasure_one_image_Ioo_eq (by linarith)
      (tailGamma_injOn hn hR_pos hRT k)
      (fun θ hθ => tailGamma_hasDerivAt hn hR_pos hRT k hθ)
      (tailGammaDeriv_continuousOn hn hR_pos hRT k)
  have hη_meas : ∀ k : Fin n,
      MeasurableSet ((Φ ∘ tailGamma n T k) '' Ioo (-α) α) ∧
      (μH[1] : Measure ℂ) ((Φ ∘ tailGamma n T k) '' Ioo (-α) α) =
        ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal ‖η' k θ‖ := by
    intro k
    refine hausdorffMeasure_one_image_Ioo_eq (by linarith) ?_ ?_ ?_
    · intro θ₁ h₁ θ₂ h₂ heq
      exact tailGamma_injOn hn hR_pos hRT k h₁ h₂
        (hΦ_inj (hγ_gt_2R1 k θ₁ h₁) (hγ_gt_2R1 k θ₂ h₂) heq)
    · intro θ hθ
      exact hasDerivAt_comp_complex_real (hΦ_deriv _ (hγ_gt_2R1 k θ hθ))
        (tailGamma_hasDerivAt hn hR_pos hRT k hθ)
    · have hcont_g : ContinuousOn (tailGamma n T k) (Ioo (-α) α) :=
        fun θ hθ => (tailGamma_differentiableAt hR_pos hRT k hθ).continuousAt.continuousWithinAt
      have hcont_Φg : ContinuousOn (Φ ∘ tailGamma n T k) (Ioo (-α) α) := fun θ hθ =>
        ((hΦ_deriv _ (hγ_gt_2R1 k θ hθ)).continuousAt.comp
          (tailGamma_differentiableAt hR_pos hRT k hθ).continuousAt).continuousWithinAt
      have hcont_Φ' : ContinuousOn (fun θ => Φ' (tailGamma n T k θ)) (Ioo (-α) α) := by
        refine ContinuousOn.div (continuousOn_const.mul (hcont_g.pow (n - 1)))
          (Q.derivative.continuous.comp_continuousOn hcont_Φg) ?_
        intro θ hθ; exact hQ'_ne _ (hγ_gt_2R1 k θ hθ)
      exact hcont_Φ'.mul (tailGammaDeriv_continuousOn hn hR_pos hRT k)
  -- Step C: Integrability and finiteness of both measures
  have : IsFiniteMeasure (volume.restrict (Ioo (-α) α)) := ⟨by simp⟩
  have hγ'_int : ∀ k : Fin n, IntegrableOn (fun θ => ‖tailGammaDeriv n T k θ‖) (Ioo (-α) α) := by
    intro k
    refine Integrable.of_bound
      ((tailGammaDeriv_continuousOn hn hR_pos hRT k).norm.aestronglyMeasurable measurableSet_Ioo)
      (T / ((n : ℝ) * (2 * R1) ^ (n - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (norm_nonneg _), tailGammaDeriv_norm hR_pos hRT k]
    have hgt := hγ_gt_2R1 k θ hθ
    have hpow : (2 * R1) ^ (n - 1) ≤ ‖tailGamma n T k θ‖ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hgt.le (n - 1)
    exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (mul_le_mul_of_nonneg_left hpow hn_pos.le)
  have hη'_int : ∀ k : Fin n, IntegrableOn (fun θ => ‖η' k θ‖) (Ioo (-α) α) := by
    intro k
    have hcont_η' : ContinuousOn (η' k) (Ioo (-α) α) := by
      have hcont_g : ContinuousOn (tailGamma n T k) (Ioo (-α) α) :=
        fun θ hθ => (tailGamma_differentiableAt hR_pos hRT k hθ).continuousAt.continuousWithinAt
      have hcont_Φg : ContinuousOn (Φ ∘ tailGamma n T k) (Ioo (-α) α) := fun θ hθ =>
        ((hΦ_deriv _ (hγ_gt_2R1 k θ hθ)).continuousAt.comp
          (tailGamma_differentiableAt hR_pos hRT k hθ).continuousAt).continuousWithinAt
      have hcont_Φ' : ContinuousOn (fun θ => Φ' (tailGamma n T k θ)) (Ioo (-α) α) := by
        refine ContinuousOn.div (continuousOn_const.mul (hcont_g.pow (n - 1)))
          (Q.derivative.continuous.comp_continuousOn hcont_Φg) ?_
        intro θ hθ; exact hQ'_ne _ (hγ_gt_2R1 k θ hθ)
      exact hcont_Φ'.mul (tailGammaDeriv_continuousOn hn hR_pos hRT k)
    refine Integrable.of_bound
      (hcont_η'.norm.aestronglyMeasurable measurableSet_Ioo)
      ((1 + C_der) * (T / ((n : ℝ) * (2 * R1) ^ (n - 1)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [η']
    rw [norm_mul, tailGammaDeriv_norm hR_pos hRT k]
    have hgt := hγ_gt_2R1 k θ hθ
    have herr := hΦ_err _ hgt
    have hΦ'_le : ‖Φ' (tailGamma n T k θ)‖ ≤ 1 + C_der := by
      have htri := norm_sub_norm_le (Φ' (tailGamma n T k θ)) 1
      rw [norm_one] at htri
      have hge1 : 1 ≤ ‖tailGamma n T k θ‖ := by linarith
      have hsq : 1 ≤ ‖tailGamma n T k θ‖ ^ 2 := one_le_pow₀ hge1
      have h1 : C_der / ‖tailGamma n T k θ‖ ^ 2 ≤ C_der := div_le_self hC_der hsq
      linarith
    have hγ'_le : T / ((n : ℝ) * ‖tailGamma n T k θ‖ ^ (n - 1)) ≤ T / ((n : ℝ) * (2 * R1) ^ (n - 1)) := by
      have hpow : (2 * R1) ^ (n - 1) ≤ ‖tailGamma n T k θ‖ ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hgt.le (n - 1)
      exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (mul_le_mul_of_nonneg_left hpow hn_pos.le)
    exact mul_le_mul hΦ'_le hγ'_le (by positivity) (by positivity)
  have hSX_eq : (μH[1] : Measure ℂ) SX =
      ∑ k : Fin n, ENNReal.ofReal (∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖) := by
    rw [hSX_union, measure_iUnion (tailGamma_pairwise_disjoint hn hR_pos hRT)
      (fun k => (hγ_meas k).1), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hγ_meas k).2,
      ← ofReal_integral_eq_lintegral_ofReal (hγ'_int k) (ae_of_all _ fun _ => norm_nonneg _)]
  have hη_disj : Pairwise (fun j k : Fin n =>
      Disjoint ((Φ ∘ tailGamma n T j) '' Ioo (-α) α) ((Φ ∘ tailGamma n T k) '' Ioo (-α) α)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro z ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, heq⟩
    have hw_eq : tailGamma n T j θ₁ = tailGamma n T k θ₂ :=
      hΦ_inj (hγ_gt_2R1 j θ₁ h₁) (hγ_gt_2R1 k θ₂ h₂) heq.symm
    exact Set.disjoint_left.mp (tailGamma_pairwise_disjoint hn hR_pos hRT hjk)
      ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, hw_eq.symm⟩
  have hSH_eq : (μH[1] : Measure ℂ) SH =
      ∑ k : Fin n, ENNReal.ofReal (∫ θ in Ioo (-α) α, ‖η' k θ‖) := by
    rw [hSH_union, measure_iUnion hη_disj (fun k => (hη_meas k).1), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hη_meas k).2,
      ← ofReal_integral_eq_lintegral_ofReal (hη'_int k) (ae_of_all _ fun _ => norm_nonneg _)]
  have hSX_fin : (μH[1] : Measure ℂ) SX ≠ ⊤ := by
    rw [hSX_eq]; exact (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.ofReal_lt_top).ne
  have hSH_fin : (μH[1] : Measure ℂ) SH ≠ ⊤ := by
    rw [hSH_eq]; exact (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.ofReal_lt_top).ne
  refine ⟨hSX_fin, hSH_fin, ?_⟩
  -- Step D: Bound the difference of .toReal values
  have hSX_toReal : ((μH[1] : Measure ℂ) SX).toReal =
      ∑ k : Fin n, ∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖ := by
    rw [hSX_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ =>
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)
  have hSH_toReal : ((μH[1] : Measure ℂ) SH).toReal =
      ∑ k : Fin n, ∫ θ in Ioo (-α) α, ‖η' k θ‖ := by
    rw [hSH_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ =>
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)
  change |(μH[1] SX).toReal - (μH[1] SH).toReal| ≤ ε
  rw [hSX_toReal, hSH_toReal, ← Finset.sum_sub_distrib]
  have hmaj_int : IntegrableOn
      (fun θ => (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))))
      (Ioo (-α) α) := by
    have hcont : ContinuousOn
        (fun θ => (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))))
        (Icc (-α) α) := by
      refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
      · refine ContinuousOn.rpow_const ?_ ?_
        · exact continuousOn_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
        · intro θ hθ; left
          exact (lt_of_lt_of_le hR_pos (two_mul_T_mul_cos_ge_R hR_pos hRT hθ)).ne'
      · intro θ hθ
        exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hR_pos (two_mul_T_mul_cos_ge_R hR_pos hRT hθ)) _).ne'
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hterm_le : ∀ k : Fin n,
      |(∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖) - (∫ θ in Ioo (-α) α, ‖η' k θ‖)| ≤
      (C_der / (n : ℝ)) * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
    intro k
    rw [← integral_sub (hγ'_int k) (hη'_int k)]
    calc |∫ θ in Ioo (-α) α, (‖tailGammaDeriv n T k θ‖ - ‖η' k θ‖)|
        ≤ ∫ θ in Ioo (-α) α, |‖tailGammaDeriv n T k θ‖ - ‖η' k θ‖| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ in Ioo (-α) α,
            (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by
          refine setIntegral_mono_on ((hγ'_int k).sub (hη'_int k)).abs hmaj_int measurableSet_Ioo ?_
          intro θ hθ
          have hpos : 0 < 2 * T * Real.cos (θ / 2) :=
            lt_trans hR_pos (two_mul_T_mul_cos_gt_R hR_pos hRT hθ)
          have hgt := hγ_gt_2R1 k θ hθ
          have herr := hΦ_err _ hgt
          have hnorm_diff : |‖tailGammaDeriv n T k θ‖ - ‖η' k θ‖| ≤
              ‖Φ' (tailGamma n T k θ) - 1‖ * ‖tailGammaDeriv n T k θ‖ := by
            dsimp [η']
            rw [norm_mul, show ‖tailGammaDeriv n T k θ‖ - ‖Φ' (tailGamma n T k θ)‖ * ‖tailGammaDeriv n T k θ‖ =
              (1 - ‖Φ' (tailGamma n T k θ)‖) * ‖tailGammaDeriv n T k θ‖ by ring,
              abs_mul, abs_of_nonneg (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [abs_sub_comm]
            simpa [norm_one] using abs_norm_sub_norm_le (Φ' (tailGamma n T k θ)) 1
          have hprod_eq : (C_der / ‖tailGamma n T k θ‖ ^ 2) * ‖tailGammaDeriv n T k θ‖ =
              (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by
            rw [tailGammaDeriv_norm hR_pos hRT k]
            have hpow : ‖tailGamma n T k θ‖ ^ 2 * ‖tailGamma n T k θ‖ ^ (n - 1) =
                (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
              rw [← pow_add, show 2 + (n - 1) = n + 1 by omega,
                tailGamma_norm hR_pos hRT k hθ, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
              congr 1
              push_cast
              field_simp [hn_pos.ne']
            calc C_der / ‖tailGamma n T k θ‖ ^ 2 * (T / ((n : ℝ) * ‖tailGamma n T k θ‖ ^ (n - 1)))
                = (C_der / (n : ℝ)) * (T / (‖tailGamma n T k θ‖ ^ 2 * ‖tailGamma n T k θ‖ ^ (n - 1))) := by ring
              _ = (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by rw [hpow]
          calc |‖tailGammaDeriv n T k θ‖ - ‖η' k θ‖|
              ≤ ‖Φ' (tailGamma n T k θ) - 1‖ * ‖tailGammaDeriv n T k θ‖ := hnorm_diff
            _ ≤ (C_der / ‖tailGamma n T k θ‖ ^ 2) * ‖tailGammaDeriv n T k θ‖ :=
                mul_le_mul_of_nonneg_right herr (norm_nonneg _)
            _ = (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := hprod_eq
      _ = (C_der / (n : ℝ)) * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
          rw [integral_const_mul]
  have hsum_le : |∑ k : Fin n, ((∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖) -
        (∫ θ in Ioo (-α) α, ‖η' k θ‖))| ≤
      C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
    calc |∑ k : Fin n, ((∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖) -
            (∫ θ in Ioo (-α) α, ‖η' k θ‖))|
        ≤ ∑ k : Fin n, |(∫ θ in Ioo (-α) α, ‖tailGammaDeriv n T k θ‖) -
            (∫ θ in Ioo (-α) α, ‖η' k θ‖)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (C_der / (n : ℝ)) *
            ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = C_der * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
      _ ≤ C_der * (Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (tail_integral_bound hn hR_pos hRT) hC_der
      _ = C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by ring
  have hfinal : C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) ≤ ε := by
    have hratio : Real.pi / (2 * R) ≤ (ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n := by
      have h1 : Real.pi / (2 * R) ≤ Real.pi / (2 * R_tail) :=
        div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
      have h2 : Real.pi / (2 * R_tail) = (ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n := by
        dsimp [R_tail]
        rw [div_pow, div_pow]
        field_simp [hpi.ne', hε.ne', (show (0 : ℝ) < C_der * Real.pi * (n : ℝ) + 1 by positivity).ne']
      linarith
    have hpow : (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) ≤ ε / (C_der * Real.pi * (n : ℝ) + 1) := by
      calc (Real.pi / (2 * R)) ^ (1 / (n : ℝ))
          ≤ ((ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hratio (by positivity)
        _ = ε / (C_der * Real.pi * (n : ℝ) + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    calc C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ))
        ≤ C_der * Real.pi * (n : ℝ) * (ε / (C_der * Real.pi * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (C_der * Real.pi * (n : ℝ) + 1) * (ε / (C_der * Real.pi * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact le_trans hsum_le hfinal

end
end OMA.Erdos114FarPartTailBound

theorem omp2 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.Erdos114FarPartTailBound.main_H2

end OMAOuterCase2


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.main OMAOuterCase1.omp1 OMAOuterCase2.omp2
