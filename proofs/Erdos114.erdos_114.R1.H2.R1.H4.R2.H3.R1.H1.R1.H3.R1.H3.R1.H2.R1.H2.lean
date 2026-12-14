import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Step `H2` of `Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1`: short-arc geometry.
With `P = ⟪z,v⟫`, `R = ⟪z,w⟫`, `S = ⟪v,w⟫ = 1 - 2δ²`, three unit vectors in the plane satisfy
`P² + R² - 2SPR = 1 - S²`. Together with `P, R ≥ S` this gives
`(s - (1+S)) (s - (1+S)(2S-1)) ≥ 0` for `s = P + R`, and `S > -1/2` (from `δ ≤ 173/200`)
forces `s ≥ 1 + S`, i.e. `‖z - (v+w)/2‖ ≤ δ`.
-/

namespace Erdos114ShortArcGeometry

open Complex

theorem sq_norm_eq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

set_option maxHeartbeats 1000000 in
theorem short_arc (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 173/200) (v w z : ℂ) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (hvw : ‖v - w‖ = 2*δ) (hzv : ‖z - v‖ ≤ 2*δ)
    (hzw : ‖z - w‖ ≤ 2*δ) :
    ‖(v + w)/2‖ = Real.sqrt (1 - δ^2) ∧ ‖z - (v + w)/2‖ ≤ δ := by
  have nv : v.re^2 + v.im^2 = 1 := by rw [← sq_norm_eq, hv]; norm_num
  have nw : w.re^2 + w.im^2 = 1 := by rw [← sq_norm_eq, hw]; norm_num
  have nz : z.re^2 + z.im^2 = 1 := by rw [← sq_norm_eq, hz]; norm_num
  have e_vw : (v.re - w.re)^2 + (v.im - w.im)^2 = 4*δ^2 := by
    have := congrArg (·^2) hvw; simp only [sq_norm_eq, sub_re, sub_im] at this; linarith
  have e_zv : (z.re - v.re)^2 + (z.im - v.im)^2 ≤ 4*δ^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hzv 2
    rw [sq_norm_eq] at h; simp only [sub_re, sub_im] at h; nlinarith
  have e_zw : (z.re - w.re)^2 + (z.im - w.im)^2 ≤ 4*δ^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hzw 2
    rw [sq_norm_eq] at h; simp only [sub_re, sub_im] at h; nlinarith
  have hgram0 : (z.re*v.re + z.im*v.im)^2 + (z.re*w.re + z.im*w.im)^2 -
      2*(v.re*w.re + v.im*w.im)*(z.re*v.re + z.im*v.im)*(z.re*w.re + z.im*w.im) =
      1 - (v.re*w.re + v.im*w.im)^2 := by
    linear_combination ((v.re^2 + v.im^2)*(w.re^2 + w.im^2) - (v.re*w.re + v.im*w.im)^2) * nz +
      ((w.re^2 + w.im^2) - (z.re*w.re + z.im*w.im)^2) * nv + (1 - (z.re*v.re + z.im*v.im)^2) * nw
  have hSδ0 : v.re*w.re + v.im*w.im = 1 - 2*δ^2 := by
    linear_combination (-(1:ℝ)/2) * e_vw + (1/2) * nv + (1/2) * nw
  have ezv : (z.re - v.re)^2 + (z.im - v.im)^2 = 2 - 2*(z.re*v.re + z.im*v.im) := by
    linear_combination nz + nv
  have ezw : (z.re - w.re)^2 + (z.im - w.im)^2 = 2 - 2*(z.re*w.re + z.im*w.im) := by
    linear_combination nz + nw
  have e2 : (2*z.re - (v.re + w.re))^2 + (2*z.im - (v.im + w.im))^2 =
      6 - 4*((z.re*v.re + z.im*v.im) + (z.re*w.re + z.im*w.im)) + 2*(v.re*w.re + v.im*w.im) := by
    linear_combination 4*nz + nv + nw
  have evw2 : (v.re + w.re)^2 + (v.im + w.im)^2 = 4*(1 - δ^2) := by
    linear_combination nv + nw + 2*hSδ0
  set P := z.re*v.re + z.im*v.im with hP
  set R := z.re*w.re + z.im*w.im with hR
  set S := v.re*w.re + v.im*w.im with hS
  have hSδ : S = 1 - 2*δ^2 := hSδ0
  have hgram : P^2 + R^2 - 2*S*P*R = 1 - S^2 := hgram0
  have hPS : S ≤ P := by linarith
  have hRS : S ≤ R := by linarith
  have hδsq : δ^2 ≤ (173/200)^2 := pow_le_pow_left₀ hδ.le hδle 2
  have hδpos2 : 0 < δ^2 := by positivity
  have hS1 : S < 1 := by rw [hSδ]; linarith
  have hS2 : -1/2 < S := by rw [hSδ]; norm_num at hδsq ⊢; linarith
  have hq : 0 ≤ (P + R - (1+S)) * (P + R - (1+S)*(2*S-1)) := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2*(1+S)) (sub_nonneg.2 hPS)) (sub_nonneg.2 hRS)
    linear_combination this - hgram
  have hs : 1 + S ≤ P + R := by
    by_contra hlt
    push_neg at hlt
    have h1 : P + R - (1+S)*(2*S-1) ≤ 0 := by
      by_contra h'; push_neg at h'
      have := mul_neg_of_neg_of_pos (sub_neg.2 hlt) h'
      linarith
    nlinarith [mul_pos (by linarith : (0:ℝ) < 2*S+1) (by linarith : (0:ℝ) < 1-S)]
  have hvw2 : ‖v + w‖^2 = 4*(1 - δ^2) := by
    rw [sq_norm_eq]; simp only [add_re, add_im]; exact evw2
  have hm2 : ‖(v + w)/2‖^2 = 1 - δ^2 := by
    rw [norm_div, div_pow, hvw2, Complex.norm_two]; ring
  have hz2 : ‖2*z - (v + w)‖^2 ≤ 4*δ^2 := by
    rw [sq_norm_eq]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat, zero_mul, sub_zero,
      add_zero]
    rw [e2]; linarith
  have hzm : z - (v + w)/2 = (2*z - (v + w))/2 := by ring
  refine ⟨?_, ?_⟩
  · rw [← hm2, Real.sqrt_sq (norm_nonneg _)]
  · have h2 : ‖z - (v + w)/2‖^2 ≤ δ^2 := by
      rw [hzm, norm_div, div_pow, Complex.norm_two]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le (by norm_num)).1 h2

end Erdos114ShortArcGeometry

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 :=
  fun δ hδ hδle v w z hv hw hz hvw hzv hzw =>
    Erdos114ShortArcGeometry.short_arc δ hδ hδle v w z hv hw hz hvw hzv hzw
