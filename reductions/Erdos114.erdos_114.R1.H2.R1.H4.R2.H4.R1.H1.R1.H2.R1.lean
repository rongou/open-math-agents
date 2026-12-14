import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1
import Mathlib

/-!
# Degrees 8 to 15, lower half-diameter regime of Erdős 114

This step reduces `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1.H2` (a length maximizer `p`
of degree `8 ≤ n ≤ 15` with unit critical values and critical half-diameter `δ ≤ D_n` is no longer
than `zⁿ - 1`) to four lemmas, following Teng Zhang, arXiv:2611.12830, Sections 10 to 13.

* `H1` (short-arc normalization and curvature bound, degrees 10 to 15). If all critical values lie
  within `2 D_n` of each other, with `D_10 = 1/4401`, `D_11 = 2/15609` and `D_n = 1/(128 n²)`
  for `12 ≤ n ≤ 15`, the Möbius normalization gives a parameter `τ ≤ T_n` (`T_10 = 1/8800`,
  `T_n = 1/(128 n²)` for `n ≥ 11`) and a centered collinear polynomial `F` whose line deficit
  exceeds the normalized length loss `(2τ)^(-1/n) (L(zⁿ - 1) - L(q))` by at most
  `64 n² τ + 8 n^(3/2) τ^(1 - 1/n)`. This is the statement of the accepted degree `n ≥ 28`
  step `R1.H2.R1.H1.R1.H2.R1.H2` with Zhang's cutoffs (`ten_short_arc_cutoff`,
  `shortArcCutoff_of_chord`) for degrees 10 to 15.
* `H2` (collinear line bound, degrees 10 to 15). Every such normalized `F` has line deficit greater
  than `4/5` (Zhang's certified bounds `841/1000`, `431/500`, `43/50`, `827/1000`, `33/40` and
  `2047/2500`).
* `H3`, `H4` (octic and nonic small diameters). An octic maximizer with `0 < δ ≤ 3/25`, or a nonic
  maximizer with `0 < δ ≤ 1/6`, is no longer than the model (Zhang's octic and nonic diameter
  intervals: no such maximizer exists).

`main` treats a maximizer with a single critical value with the accepted step `R1`
(`length_eq_of_one_unit_critical_value`), proves that every lemniscate has finite length (the grid
argument of the accepted proof of `R1.H2.R1.H1.R1.H2.R1.H1`, repeated below), and checks in each
degree `10 ≤ n ≤ 15` that `64 n² τ + 8 n^(3/2) τ^(1 - 1/n) ≤ 4/5` for `τ ≤ T_n`. With `H2` this
forces `L(p) < L(zⁿ - 1)`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal

private lemma lemniscate_norm_le {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    {z : ℂ} (hz : z ∈ Erdos114.lemniscate p) :
    ‖z‖ ≤ 2 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  set n := p.natDegree
  set S := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hsum : p.eval z = z ^ n + ∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hp.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖p.eval z - ∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖p.eval z‖ + ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
          gcongr
          exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hp1 : ‖p.eval z‖ = 1 := hz
  rw [norm_pow, hp1] at hle
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_pos : 0 < ‖z‖ ^ (n - 1) := pow_pos hz_pos _
  nlinarith

private lemma exists_finset_horiz_inter {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (y : ℝ) :
    ∃ F : Finset ℝ, F.card ≤ 2 * p.natDegree ∧
      ∀ x : ℝ, ‖p.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → x ∈ F := by
  set n := p.natDegree
  set q : ℂ[X] := p.comp (X + C ((y : ℂ) * Complex.I))
  have hlin_monic : (X + C ((y : ℂ) * Complex.I) : ℂ[X]).Monic := monic_X_add_C _
  have hlin_deg : (X + C ((y : ℂ) * Complex.I) : ℂ[X]).natDegree = 1 := natDegree_X_add_C _
  have hq_monic : q.Monic := hp.comp hlin_monic (by rw [hlin_deg]; norm_num)
  have hq_deg : q.natDegree = n := by
    rw [natDegree_comp, hlin_deg, mul_one]
  set u : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (q.coeff k).re * X ^ k
  set v : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k
  have hu_coeff : ∀ k, u.coeff k = if k < n + 1 then (q.coeff k).re else 0 := by
    intro k
    simp [u, finsetSum_coeff]
  have hv_coeff : ∀ k, v.coeff k = if k < n + 1 then (q.coeff k).im else 0 := by
    intro k
    simp [v, finsetSum_coeff]
  have hqn : q.coeff n = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
  have hu_deg_le : u.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hu_coeff, if_neg (by omega)]
  have hu_coeff_n : u.coeff n = 1 := by
    rw [hu_coeff, if_pos (by omega), hqn, Complex.one_re]
  have hu_deg : u.natDegree = n :=
    le_antisymm hu_deg_le (le_natDegree_of_ne_zero (by rw [hu_coeff_n]; norm_num))
  have hv_deg_lt : ∀ k, n ≤ k → v.coeff k = 0 := by
    intro k hk
    rw [hv_coeff]
    split_ifs with h
    · have hkn : k = n := by omega
      subst hkn
      rw [hqn, Complex.one_im]
    · rfl
  have hv_deg_le : v.natDegree ≤ n - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hv_deg_lt k (by omega)
  set P : ℝ[X] := u ^ 2 + v ^ 2 - 1
  have hu2_deg : (u ^ 2).natDegree = 2 * n := by
    rw [natDegree_pow, hu_deg]
  have hu2_coeff : (u ^ 2).coeff (2 * n) = 1 := by
    have hmon : u.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hu_deg, hu_coeff_n]
    have hmon2 : (u ^ 2).Monic := hmon.pow 2
    rw [← hu2_deg]
    exact hmon2.leadingCoeff
  have hv2_deg_le : (v ^ 2).natDegree ≤ 2 * (n - 1) := by
    calc (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
      _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hv_deg_le
  have hv2_coeff : (v ^ 2).coeff (2 * n) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have h1_coeff : (1 : ℝ[X]).coeff (2 * n) = 0 := by
    rw [coeff_one, if_neg (by omega)]
  have hP_coeff : P.coeff (2 * n) = 1 := by
    simp [P, hu2_coeff, hv2_coeff, h1_coeff]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hP_coeff; norm_num at hP_coeff
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have h1 : (u ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (v ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h3 : (1 : ℝ[X]).coeff k = 0 := by rw [coeff_one, if_neg (by omega)]
    simp [P, h1, h2, h3]
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ ≤ 2 * n := hP_deg
  · intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    have hq_eval : q.eval (x : ℂ) = p.eval ((x : ℂ) + (y : ℂ) * Complex.I) := by
      simp [q, eval_comp]
    have hq_sum : q.eval (x : ℂ) = ∑ k ∈ Finset.range (n + 1), q.coeff k * (x : ℂ) ^ k := by
      rw [eval_eq_sum_range' (show q.natDegree < n + 1 by omega)]
    have hre : (q.eval (x : ℂ)).re = u.eval x := by
      rw [hq_sum, Complex.re_sum]
      simp [u, eval_finsetSum, ← Complex.ofReal_pow]
    have him : (q.eval (x : ℂ)).im = v.eval x := by
      rw [hq_sum, Complex.im_sum]
      simp [v, eval_finsetSum, ← Complex.ofReal_pow]
    have hnsq : (u.eval x) ^ 2 + (v.eval x) ^ 2 = 1 := by
      rw [← hre, ← him]
      have hq_norm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hq_eval]; exact hx
      have h1 : ‖q.eval (x : ℂ)‖ ^ 2 = Complex.normSq (q.eval (x : ℂ)) :=
        Complex.sq_norm (q.eval (x : ℂ))
      rw [hq_norm, one_pow, Complex.normSq_apply] at h1
      nlinarith
    simp [P, hnsq]

private lemma exists_finset_vert_inter {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (x : ℝ) :
    ∃ F : Finset ℝ, F.card ≤ 2 * p.natDegree ∧
      ∀ y : ℝ, ‖p.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → y ∈ F := by
  set n := p.natDegree
  set r : ℂ[X] := p.comp (C Complex.I * X)
  set p' : ℂ[X] := C ((-Complex.I) ^ n) * r
  have hIX_deg : (C Complex.I * X : ℂ[X]).natDegree = 1 :=
    natDegree_C_mul_X Complex.I Complex.I_ne_zero
  have hr_deg : r.natDegree = n := by
    rw [natDegree_comp, hIX_deg, mul_one]
  have hr_lc : r.leadingCoeff = Complex.I ^ n := by
    rw [leadingCoeff_comp (by rw [hIX_deg]; norm_num), hp.leadingCoeff, one_mul,
      leadingCoeff_C_mul_X]
  have hp'_lc : p'.coeff n = 1 := by
    rw [coeff_C_mul, ← hr_deg, ← leadingCoeff, hr_lc, hr_deg, ← mul_pow]
    simp
  have hp'_deg_le : p'.natDegree ≤ n := by
    calc p'.natDegree ≤ r.natDegree := natDegree_C_mul_le _ _
      _ = n := hr_deg
  have hp'_deg : p'.natDegree = n :=
    le_antisymm hp'_deg_le (le_natDegree_of_ne_zero (by rw [hp'_lc]; norm_num))
  have hp'_monic : p'.Monic := by
    rw [Polynomial.Monic, leadingCoeff, hp'_deg, hp'_lc]
  obtain ⟨F, hcard, hmem⟩ := exists_finset_horiz_inter hp'_monic (by omega) (-x)
  refine ⟨F, by simpa [hp'_deg] using hcard, fun y hy => hmem y ?_⟩
  have hnorm_I : ‖(-Complex.I) ^ n‖ = 1 := by simp
  have heval : p'.eval ((y : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) =
      (-Complex.I) ^ n * p.eval ((x : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [p', r, eval_mul, eval_C, eval_comp, eval_X, Complex.ofReal_neg]
    congr 2
    ring_nf
    simp [Complex.I_sq]
  rw [heval, norm_mul, hnorm_I, one_mul, hy]

private def openRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo x₀ x₁ ∧ z.im ∈ Ioo y₀ y₁}

private def closedRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc y₀ y₁}

private def rectBdry (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z ∈ closedRect x₀ x₁ y₀ y₁ | z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁}

private lemma isOpen_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRect x₀ x₁ y₀ y₁) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma closure_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (openRect x₀ x₁ y₀ y₁) = closedRect x₀ x₁ y₀ y₁ := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have h1 : openRect x₀ x₁ y₀ y₁ = e ⁻¹' (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) := rfl
  have h2 : closedRect x₀ x₁ y₀ y₁ = e ⁻¹' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := rfl
  rw [h1, h2, ← e.preimage_closure, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne]

private lemma frontier_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (openRect x₀ x₁ y₀ y₁) = rectBdry x₀ x₁ y₀ y₁ := by
  rw [frontier, closure_openRect hx hy, (isOpen_openRect x₀ x₁ y₀ y₁).interior_eq]
  ext z
  simp only [Set.mem_sdiff, closedRect, openRect, rectBdry, mem_ofPred_eq, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    by_contra h
    push Not at h
    exact hnot ⟨⟨lt_of_le_of_ne hx0 h.1.symm, lt_of_le_of_ne hx1 h.2.1⟩,
      ⟨lt_of_le_of_ne hy0 h.2.2.1.symm, lt_of_le_of_ne hy1 h.2.2.2⟩⟩
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hor⟩
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases hor with rfl | rfl | rfl | rfl <;> linarith

private lemma isPreconnected_rectBdry {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    IsPreconnected (rectBdry x₀ x₁ y₀ y₁) := by
  let bot : Set ℂ := (fun x : ℝ => (x : ℂ) + (y₀ : ℂ) * Complex.I) '' Icc x₀ x₁
  let rgt : Set ℂ := (fun y : ℝ => (x₁ : ℂ) + (y : ℂ) * Complex.I) '' Icc y₀ y₁
  let top : Set ℂ := (fun x : ℝ => (x : ℂ) + (y₁ : ℂ) * Complex.I) '' Icc x₀ x₁
  let lft : Set ℂ := (fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * Complex.I) '' Icc y₀ y₁
  have hbot : IsPreconnected bot :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hrgt : IsPreconnected rgt :=
    isPreconnected_Icc.image _
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have htop : IsPreconnected top :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hlft : IsPreconnected lft :=
    isPreconnected_Icc.image _
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hbr : IsPreconnected (bot ∪ rgt) :=
    hbot.union ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I) ⟨x₁, ⟨hx, le_rfl⟩, rfl⟩ ⟨y₀, ⟨le_rfl, hy⟩, rfl⟩ hrgt
  have hbrt : IsPreconnected ((bot ∪ rgt) ∪ top) :=
    hbr.union ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      (Or.inr ⟨y₁, ⟨hy, le_rfl⟩, rfl⟩) ⟨x₁, ⟨hx, le_rfl⟩, rfl⟩ htop
  have hall : IsPreconnected (((bot ∪ rgt) ∪ top) ∪ lft) :=
    hbrt.union ((x₀ : ℂ) + (y₁ : ℂ) * Complex.I)
      (Or.inr ⟨x₀, ⟨le_rfl, hx⟩, rfl⟩) ⟨y₁, ⟨hy, le_rfl⟩, rfl⟩ hlft
  convert hall using 1
  ext z
  simp only [rectBdry, closedRect, mem_ofPred_eq, mem_Icc, mem_union, mem_image, bot, rgt, top, lft]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl | rfl | rfl | rfl⟩
    · exact Or.inr ⟨z.im, ⟨hy0, hy1⟩, Complex.re_add_im z⟩
    · exact Or.inl (Or.inl (Or.inr ⟨z.im, ⟨hy0, hy1⟩, Complex.re_add_im z⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨z.re, ⟨hx0, hx1⟩, Complex.re_add_im z⟩))
    · exact Or.inl (Or.inr ⟨z.re, ⟨hx0, hx1⟩, Complex.re_add_im z⟩)
  · rintro (((⟨x, ⟨hx0, hx1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩) | ⟨x, ⟨hx0, hx1⟩, rfl⟩) |
      ⟨y, ⟨hy0, hy1⟩, rfl⟩)
    · exact ⟨⟨⟨by simpa using hx0, by simpa using hx1⟩, ⟨by simp, by simpa using hy⟩⟩,
        Or.inr (Or.inr (Or.inl (by simp)))⟩
    · exact ⟨⟨⟨by simpa using hx, by simp⟩, ⟨by simpa using hy0, by simpa using hy1⟩⟩,
        Or.inr (Or.inl (by simp))⟩
    · exact ⟨⟨⟨by simpa using hx0, by simpa using hx1⟩, ⟨by simpa using hy, by simp⟩⟩,
        Or.inr (Or.inr (Or.inr (by simp)))⟩
    · exact ⟨⟨⟨by simp, by simpa using hx⟩, ⟨by simpa using hy0, by simpa using hy1⟩⟩,
        Or.inl (by simp)⟩

private lemma closedRect_meet_lemniscate_cases {p : ℂ[X]} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) {z₀ : ℂ}
    (hz₀_rect : z₀ ∈ closedRect x₀ x₁ y₀ y₁) (hz₀_lem : ‖p.eval z₀‖ = 1) :
    (∃ z ∈ closedRect x₀ x₁ y₀ y₁, p.eval z = 0) ∨
      (∃ z ∈ rectBdry x₀ x₁ y₀ y₁, ‖p.eval z‖ = 1) := by
  by_contra h
  push Not at h
  obtain ⟨hno_root, hno_bdry⟩ := h
  set U := openRect x₀ x₁ y₀ y₁
  have hU_ne : U.Nonempty :=
    ⟨((x₀ + x₁) / 2 : ℝ) + ((y₀ + y₁) / 2 : ℝ) * Complex.I,
      ⟨by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max |x₀| |x₁| + max |y₀| |y₁|, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ max |x₀| |x₁| := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le x₀) hz.1.1.le),
        le_trans hz.1.2.le (le_trans (le_abs_self x₁) (le_max_right _ _))⟩
    have him : |z.im| ≤ max |y₀| |y₁| := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le y₀) hz.2.1.le),
        le_trans hz.2.2.le (le_trans (le_abs_self y₁) (le_max_right _ _))⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ max |x₀| |x₁| + max |y₀| |y₁| := add_le_add hre him
  have hcont : Continuous (fun z : ℂ => ‖p.eval z‖) := p.continuous.norm
  have hsub : rectBdry x₀ x₁ y₀ y₁ ⊆
      {z : ℂ | ‖p.eval z‖ < 1} ∪ {z : ℂ | 1 < ‖p.eval z‖} := by
    intro z hz
    exact lt_or_gt_of_ne (hno_bdry z hz)
  have hlr : rectBdry x₀ x₁ y₀ y₁ ⊆ {z : ℂ | ‖p.eval z‖ < 1} ∨
      rectBdry x₀ x₁ y₀ y₁ ⊆ {z : ℂ | 1 < ‖p.eval z‖} := by
    by_contra hboth
    rw [not_or, Set.not_subset, Set.not_subset] at hboth
    obtain ⟨⟨z₁, hz₁, hz₁_ge⟩, ⟨z₂, hz₂, hz₂_le⟩⟩ := hboth
    have hz₁' : 1 < ‖p.eval z₁‖ := lt_of_le_of_ne (not_lt.mp hz₁_ge) (hno_bdry z₁ hz₁).symm
    have hz₂' : ‖p.eval z₂‖ < 1 := lt_of_le_of_ne (not_lt.mp hz₂_le) (hno_bdry z₂ hz₂)
    obtain ⟨z₃, _, h3a, h3b⟩ := isPreconnected_rectBdry hx.le hy.le
      {z : ℂ | ‖p.eval z‖ < 1} {z : ℂ | 1 < ‖p.eval z‖}
      (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont)
      hsub ⟨z₂, hz₂, hz₂'⟩ ⟨z₁, hz₁, hz₁'⟩
    change ‖p.eval z₃‖ < 1 at h3a
    change 1 < ‖p.eval z₃‖ at h3b
    linarith
  rcases hlr with hlt | hgt
  · have hd : DiffContOnCl ℂ (fun z => p.eval z) U := p.differentiable.diffContOnCl
    obtain ⟨z₁, hz₁_fr, hz₁_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm hU_bdd hU_ne hd
    rw [frontier_openRect hx hy] at hz₁_fr
    rw [closure_openRect hx hy] at hz₁_max
    have hle : ‖p.eval z₀‖ ≤ ‖p.eval z₁‖ := hz₁_max hz₀_rect
    have h1 : ‖p.eval z₁‖ < 1 := hlt hz₁_fr
    linarith
  · have hd : DiffContOnCl ℂ (fun z => (p.eval z)⁻¹) U := by
      refine ⟨fun z hz => (p.differentiableAt.inv (hno_root z (by
        rw [← closure_openRect hx hy]; exact subset_closure hz))).differentiableWithinAt, ?_⟩
      rw [closure_openRect hx hy]
      exact fun z hz => (p.continuous.continuousAt.inv₀ (hno_root z hz)).continuousWithinAt
    obtain ⟨z₁, hz₁_fr, hz₁_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm hU_bdd hU_ne hd
    rw [frontier_openRect hx hy] at hz₁_fr
    rw [closure_openRect hx hy] at hz₁_max
    have hle : ‖(p.eval z₀)⁻¹‖ ≤ ‖(p.eval z₁)⁻¹‖ := hz₁_max hz₀_rect
    simp only [norm_inv, hz₀_lem, inv_one] at hle
    have h1 : 1 < ‖p.eval z₁‖ := hgt hz₁_fr
    have hinv : ‖p.eval z₁‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith

private lemma ediam_closedRect_le {x₀ x₁ y₀ y₁ s : ℝ}
    (hx : x₁ - x₀ = s) (hy : y₁ - y₀ = s) :
    Metric.ediam (closedRect x₀ x₁ y₀ y₁) ≤ ENNReal.ofReal (2 * s) := by
  refine Metric.ediam_le fun z hz w hw => ?_
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hre : |z.re - w.re| ≤ s := by
    rw [abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  have him : |z.im - w.im| ≤ s := by
    rw [abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    _ = |z.re - w.re| + |z.im - w.im| := by simp
    _ ≤ s + s := add_le_add hre him
    _ = 2 * s := by ring

private lemma card_grid_hit_le_two {N : ℕ} {R : ℝ} (hR : 0 < R) (hN : 1 ≤ N) (x : ℝ) :
    (Finset.univ.filter fun i : Fin N =>
      x ∈ Icc (-R + (i.val : ℝ) * (2 * R / (N : ℝ)))
        (-R + ((i.val + 1 : ℕ) : ℝ) * (2 * R / (N : ℝ)))).card ≤ 2 := by
  set s : ℝ := 2 * R / (N : ℝ)
  have hs : 0 < s := div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  set S := Finset.univ.filter fun i : Fin N =>
    x ∈ Icc (-R + (i.val : ℝ) * s) (-R + ((i.val + 1 : ℕ) : ℝ) * s)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · set m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_hi : x ≤ -R + ((m.val + 1 : ℕ) : ℝ) * s := (Finset.mem_filter.mp hm_mem).2.2
    have hsub : S.image Fin.val ⊆ {m.val, m.val + 1} := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      have hmi : m.val ≤ i.val := Finset.min'_le S i hi
      have hi_lo : -R + (i.val : ℝ) * s ≤ x := (Finset.mem_filter.mp hi).2.1
      have hle_real : (i.val : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by nlinarith
      have hle_nat : i.val ≤ m.val + 1 := by exact_mod_cast hle_real
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ ({m.val, m.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private theorem lemniscateLength_ne_top (p : ℂ[X]) (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    Erdos114.lemniscateLength p ≠ ⊤ := by
  classical
  set n := p.natDegree
  set R : ℝ := 2 + ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hR_ge : 2 ≤ R := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hR_pos : 0 < R := by linarith
  have hL_box : ∀ z ∈ Erdos114.lemniscate p, z.re ∈ Icc (-R) R ∧ z.im ∈ Icc (-R) R := by
    intro z hz
    have hnrm := lemniscate_norm_le hp hdeg hz
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hnrm),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hnrm)⟩
  let g : ℕ → ℕ → ℝ := fun N k => -R + (k : ℝ) * (2 * R / (N : ℝ))
  let Q : ∀ N : ℕ, Fin N × Fin N → Set ℂ := fun N ij =>
    closedRect (g N ij.1) (g N (ij.1 + 1)) (g N ij.2) (g N (ij.2 + 1))
  let A : ∀ N : ℕ, Finset (Fin N × Fin N) := fun N =>
    Finset.univ.filter fun ij => (Erdos114.lemniscate p ∩ Q N ij).Nonempty
  have hcover : ∀ N : ℕ, 1 ≤ N →
      Erdos114.lemniscate p ⊆ ⋃ ij : A N, Q N ij.1 := by
    intro N hN z hz
    have hbox := hL_box z hz
    set s : ℝ := 2 * R / N
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < s := div_pos (by linarith) hNpos
    have h_idx : ∀ t ∈ Icc (-R) R, ∃ i : Fin N, t ∈ Icc (g N i) (g N (i + 1)) := by
      intro t ⟨ht0, ht1⟩
      set k := min (N - 1) ⌊(t + R) / s⌋₊
      have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · have h1 : (k : ℝ) ≤ (t + R) / s := by
          have : (k : ℝ) ≤ (⌊(t + R) / s⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
          exact this.trans (Nat.floor_le (div_nonneg (by linarith) hs_pos.le))
        have h2 : (k : ℝ) * s ≤ t + R := (le_div_iff₀ hs_pos).mp h1
        change -R + (k : ℝ) * s ≤ t
        linarith
      · change t ≤ -R + ((k + 1 : ℕ) : ℝ) * s
        by_cases hfl : ⌊(t + R) / s⌋₊ ≤ N - 1
        · have hk_eq : k = ⌊(t + R) / s⌋₊ := min_eq_right hfl
          have h1 : (t + R) / s < (k : ℝ) + 1 := by
            rw [hk_eq]; exact Nat.lt_floor_add_one _
          have h2 : t + R < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp h1
          push_cast; linarith
        · have hk_eq : k = N - 1 := min_eq_left (by omega)
          have hkn : (k + 1 : ℕ) = N := by omega
          rw [hkn]
          have : (N : ℝ) * s = 2 * R := mul_div_cancel₀ (2 * R) hNpos.ne'
          linarith
    obtain ⟨i, hi⟩ := h_idx z.re hbox.1
    obtain ⟨j, hj⟩ := h_idx z.im hbox.2
    have hzQ : z ∈ Q N (i, j) := ⟨hi, hj⟩
    have hijA : (i, j) ∈ A N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, hzQ⟩⟩
    exact mem_iUnion.mpr ⟨⟨(i, j), hijA⟩, hzQ⟩
  have hcard : ∀ N : ℕ, 1 ≤ N → (A N).card ≤ 20 * n * N := by
    intro N hN
    set s : ℝ := 2 * R / N
    have hs_pos : 0 < s := div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
    have hg_lt : ∀ k : ℕ, g N k < g N (k + 1) := by
      intro k; simp only [g]; push_cast; nlinarith
    have hH : ∀ k : ℕ, ∃ F : Finset ℝ, F.card ≤ 2 * n ∧
        ∀ x : ℝ, ‖p.eval ((x : ℂ) + (g N k : ℂ) * Complex.I)‖ = 1 → x ∈ F :=
      fun k => exists_finset_horiz_inter hp hdeg (g N k)
    have hV : ∀ k : ℕ, ∃ F : Finset ℝ, F.card ≤ 2 * n ∧
        ∀ y : ℝ, ‖p.eval ((g N k : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → y ∈ F :=
      fun k => exists_finset_vert_inter hp hdeg (g N k)
    choose FH hFH_card hFH_mem using hH
    choose FV hFV_card hFV_mem using hV
    let S_root : Finset (Fin N × Fin N) :=
      p.roots.toFinset.biUnion fun r => Finset.univ.filter fun ij => r ∈ Q N ij
    let S_bot : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun j =>
        (FH j.val).biUnion fun x =>
          (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image fun i => (i, j)
    let S_top : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun j =>
        (FH (j.val + 1)).biUnion fun x =>
          (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image fun i => (i, j)
    let S_lft : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun i =>
        (FV i.val).biUnion fun y =>
          (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image fun j => (i, j)
    let S_rgt : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun i =>
        (FV (i.val + 1)).biUnion fun y =>
          (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image fun j => (i, j)
    have hA_sub : A N ⊆ S_root ∪ S_bot ∪ S_top ∪ S_lft ∪ S_rgt := by
      intro ij hij
      obtain ⟨z₀, hz₀L, hz₀Q⟩ := (Finset.mem_filter.mp hij).2
      rcases closedRect_meet_lemniscate_cases (hg_lt ij.1) (hg_lt ij.2) hz₀Q hz₀L with
        ⟨r, hrQ, hr0⟩ | ⟨z, hzB, hzL⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ?_)))
        refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrQ⟩⟩
        rw [Multiset.mem_toFinset, mem_roots hp.ne_zero, IsRoot.def]
        exact hr0
      · obtain ⟨⟨hz_re, hz_im⟩, hside⟩ := hzB
        have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
        rcases hside with hre0 | hre1 | him0 | him1
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.im, hFV_mem ij.1 z.im (by rw [← hre0, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_im⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.im, hFV_mem (ij.1 + 1) z.im (by rw [← hre1, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_im⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ?_)))
          refine Finset.mem_biUnion.mpr ⟨ij.2, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.re, hFH_mem ij.2 z.re (by rw [← him0, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_re⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨ij.2, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.re, hFH_mem (ij.2 + 1) z.re (by rw [← him1, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_re⟩, rfl⟩⟩⟩
    have h_root_card : S_root.card ≤ 4 * n := by
      have h1 : S_root.card ≤ ∑ r ∈ p.roots.toFinset, (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r : ℂ, (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij).card ≤ 4 := by
        intro r
        have hprod : (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij) =
            (Finset.univ.filter fun i : Fin N => r.re ∈ Icc (g N i) (g N (i + 1))) ×ˢ
            (Finset.univ.filter fun j : Fin N => r.im ∈ Icc (g N j) (g N (j + 1))) := by
          ext ⟨i, j⟩; simp [Q, closedRect]
        rw [hprod, Finset.card_product]
        have hci := card_grid_hit_le_two hR_pos hN r.re
        have hcj := card_grid_hit_le_two hR_pos hN r.im
        exact Nat.mul_le_mul hci hcj
      calc S_root.card ≤ ∑ _r ∈ p.roots.toFinset, 4 := h1.trans (Finset.sum_le_sum fun r _ => h2 r)
        _ = p.roots.toFinset.card * 4 := by simp
        _ ≤ n * 4 := Nat.mul_le_mul_right 4 ((Multiset.toFinset_card_le _).trans (card_roots' p))
        _ = 4 * n := mul_comm n 4
    have h_strip_card : ∀ (F : Fin N → Finset ℝ) (_ : ∀ k, (F k).card ≤ 2 * n),
        ((Finset.univ : Finset (Fin N)).biUnion fun k =>
          (F k).biUnion fun x =>
            (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card ≤ 4 * n * N := by
      intro F hF
      calc _ ≤ ∑ k : Fin N, ((F k).biUnion fun x =>
            (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ x ∈ F k,
            ((Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ _x ∈ F k, 2 := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => ?_
            exact Finset.card_image_le.trans (card_grid_hit_le_two hR_pos hN x)
        _ ≤ ∑ _k : Fin N, (2 * n) * 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (hF k)
        _ = N * (2 * n * 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 4 * n * N := by ring
    have h_strip_card' : ∀ (F : Fin N → Finset ℝ) (_ : ∀ k, (F k).card ≤ 2 * n),
        ((Finset.univ : Finset (Fin N)).biUnion fun k =>
          (F k).biUnion fun y =>
            (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card ≤ 4 * n * N := by
      intro F hF
      calc _ ≤ ∑ k : Fin N, ((F k).biUnion fun y =>
            (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ y ∈ F k,
            ((Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ _y ∈ F k, 2 := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => ?_
            exact Finset.card_image_le.trans (card_grid_hit_le_two hR_pos hN y)
        _ ≤ ∑ _k : Fin N, (2 * n) * 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (hF k)
        _ = N * (2 * n * 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 4 * n * N := by ring
    have hbot_c : S_bot.card ≤ 4 * n * N := h_strip_card (fun j => FH j.val) (fun j => hFH_card j.val)
    have htop_c : S_top.card ≤ 4 * n * N := h_strip_card (fun j => FH (j.val + 1)) (fun j => hFH_card (j.val + 1))
    have hlft_c : S_lft.card ≤ 4 * n * N := h_strip_card' (fun i => FV i.val) (fun i => hFV_card i.val)
    have hrgt_c : S_rgt.card ≤ 4 * n * N := h_strip_card' (fun i => FV (i.val + 1)) (fun i => hFV_card (i.val + 1))
    have h4n : 4 * n ≤ 4 * n * N := Nat.le_mul_of_pos_right _ (by omega)
    have hsum20 : 4 * n * N + 4 * n * N + 4 * n * N + 4 * n * N + 4 * n * N = 20 * n * N := by ring
    calc (A N).card
        ≤ (S_root ∪ S_bot ∪ S_top ∪ S_lft ∪ S_rgt).card := Finset.card_le_card hA_sub
      _ ≤ S_root.card + S_bot.card + S_top.card + S_lft.card + S_rgt.card := by
          have := Finset.card_union_le (S_root ∪ S_bot ∪ S_top ∪ S_lft) S_rgt
          have := Finset.card_union_le (S_root ∪ S_bot ∪ S_top) S_lft
          have := Finset.card_union_le (S_root ∪ S_bot) S_top
          have := Finset.card_union_le S_root S_bot
          omega
      _ ≤ 20 * n * N := by omega
  have hr_tendsto : Tendsto (fun N : ℕ => ENNReal.ofReal (4 * R / (N : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hdiam : ∀ᶠ N in atTop, ∀ ij : A N,
      Metric.ediam (Q N ij.1) ≤ ENNReal.ofReal (4 * R / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN ij
    have hstep : ∀ k : ℕ, g N (k + 1) - g N k = 2 * R / (N : ℝ) := by
      intro k; simp only [g]; push_cast; ring
    have h := ediam_closedRect_le (hstep ij.1.1) (hstep ij.1.2)
    rwa [show 2 * (2 * R / (N : ℝ)) = 4 * R / (N : ℝ) by ring] at h
  have hst : ∀ᶠ N in atTop, Erdos114.lemniscate p ⊆ ⋃ ij : A N, Q N ij.1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hcover N hN
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) (Erdos114.lemniscate p)
    (fun N : ℕ => ENNReal.ofReal (4 * R / (N : ℝ))) hr_tendsto
    (fun N (ij : A N) => Q N ij.1) hdiam hst
  have hsum_le : ∀ᶠ N in atTop,
      ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ) ≤ ENNReal.ofReal (80 * (n : ℝ) * R) := by
    filter_upwards [eventually_ge_atTop 1, hdiam] with N hN hd
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ)
        = ∑ ij : A N, Metric.ediam (Q N ij.1) := by simp
      _ ≤ ∑ _ij : A N, ENNReal.ofReal (4 * R / (N : ℝ)) := Finset.sum_le_sum fun ij _ => hd ij
      _ = ((A N).card : ℝ≥0∞) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ((20 * n * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          gcongr
          exact_mod_cast hcard N hN
      _ = ENNReal.ofReal ((20 * n * N : ℕ) : ℝ) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((20 * n * N : ℕ) : ℝ) * (4 * R / (N : ℝ))) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ = ENNReal.ofReal (80 * (n : ℝ) * R) := by
          congr 1
          push_cast
          field_simp [hNpos.ne']
          ring
  have hliminf_le : Filter.liminf (fun N : ℕ => ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ)) atTop ≤
      ENNReal.ofReal (80 * (n : ℝ) * R) :=
    Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨N, hN1, hN2⟩ := (hb.and hsum_le).exists
      exact hN1.trans hN2)
  unfold Erdos114.lemniscateLength
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans hliminf_le)

private lemma derivative_ne_zero_of_monic_pos {q : ℂ[X]} (hq : q.Monic) (hpos : 0 < q.natDegree) :
    q.derivative ≠ 0 := by
  intro h0
  have hlc : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : ℂ) := by
    rw [coeff_derivative, show q.natDegree - 1 + 1 = q.natDegree by omega, hq.coeff_natDegree,
      one_mul]
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [h0, coeff_zero] at hlc
  have hne : (q.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact hne hlc.symm

private lemma rpow_root_le (n : ℕ) (hn : 0 < n) (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : t ^ (n - 1) ≤ r ^ n) : t ^ (1 - 1 / (n : ℝ)) ≤ r := by
  apply le_of_pow_le_pow_left₀ hn.ne' hr
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (1 - 1 / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  rw [he, Real.rpow_natCast]
  exact h

private lemma rpow_three_halves_le (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (h : (n : ℝ) ^ 3 ≤ s ^ 2) :
    (n : ℝ) ^ ((3 : ℝ) / 2) ≤ s := by
  apply le_of_pow_le_pow_left₀ two_ne_zero hs
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

private lemma err_cell (n : ℕ) (hn : 2 ≤ n) (t r s τ L : ℝ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hr : t ^ (1 - 1 / (n : ℝ)) ≤ r) (hs : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ s)
    (h : 64 * (n : ℝ) ^ 2 * t + 8 * s * r ≤ L) :
    64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ L := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hn1
  have h1 := Real.rpow_le_rpow hτ.le ht he
  have hs0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hτr : 0 ≤ τ ^ (1 - 1 / (n : ℝ)) := Real.rpow_nonneg hτ.le _
  have hn2 : 0 ≤ 64 * (n : ℝ) ^ 2 := by positivity
  have hA := mul_le_mul_of_nonneg_left ht hn2
  have hB := mul_le_mul hs (h1.trans hr) hτr (hs0.trans hs)
  nlinarith only [hA, hB, h]

private lemma err_bound (n : ℕ) (h10 : 10 ≤ n) (h15 : n ≤ 15) (τ : ℝ) (hτ : 0 < τ)
    (ht : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2))) :
    64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ 4 / 5 := by
  interval_cases n
  · rw [if_pos rfl] at ht
    exact err_cell 10 (by norm_num) (1 / 8800) (283 / 1000000) (791 / 25) τ (4 / 5) hτ ht
      (rpow_root_le 10 (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num))
      (rpow_three_halves_le 10 _ (by norm_num) (by norm_num)) (by norm_num)
  · rw [if_neg (by norm_num)] at ht
    exact err_cell 11 (by norm_num) _ (157 / 1000000) (73 / 2) τ (4 / 5) hτ ht
      (rpow_root_le 11 (by norm_num) _ _ (by positivity) (by norm_num) (by norm_num))
      (rpow_three_halves_le 11 _ (by norm_num) (by norm_num)) (by norm_num)
  · rw [if_neg (by norm_num)] at ht
    exact err_cell 12 (by norm_num) _ (31 / 250000) (2079 / 50) τ (4 / 5) hτ ht
      (rpow_root_le 12 (by norm_num) _ _ (by positivity) (by norm_num) (by norm_num))
      (rpow_three_halves_le 12 _ (by norm_num) (by norm_num)) (by norm_num)
  · rw [if_neg (by norm_num)] at ht
    exact err_cell 13 (by norm_num) _ (499 / 5000000) (4689 / 100) τ (4 / 5) hτ ht
      (rpow_root_le 13 (by norm_num) _ _ (by positivity) (by norm_num) (by norm_num))
      (rpow_three_halves_le 13 _ (by norm_num) (by norm_num)) (by norm_num)
  · rw [if_neg (by norm_num)] at ht
    exact err_cell 14 (by norm_num) _ (823 / 10000000) (262 / 5) τ (4 / 5) hτ ht
      (rpow_root_le 14 (by norm_num) _ _ (by positivity) (by norm_num) (by norm_num))
      (rpow_three_halves_le 14 _ (by norm_num) (by norm_num)) (by norm_num)
  · rw [if_neg (by norm_num)] at ht
    exact err_cell 15 (by norm_num) _ (69 / 1000000) (5811 / 100) τ (4 / 5) hτ ht
      (rpow_root_le 15 (by norm_num) _ _ (by positivity) (by norm_num) (by norm_num))
      (rpow_three_halves_le 15 _ (by norm_num) (by norm_num)) (by norm_num)

/-- Short-arc normalization and curvature bound in degrees 10 to 15 (Zhang's short-arc cutoffs). -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609
        else 1 / (128 * (n : ℝ) ^ 2))) →
    ∃ (τ : ℝ) (F : ℂ[X]), 0 < τ ∧ τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
        (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
          (Erdos114.lemniscateLength q).toReal) ≤
        64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

/-- Collinear line bound in degrees 10 to 15: the real-line deficit exceeds 4/5. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    (4 / 5 : ℝ) < (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

/-- Octic small diameters: a maximizer with critical half-diameter in `(0, 3/25]`. -/
def H3 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = 8 →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) →
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ 3 / 25 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 8 - 1)

/-- Nonic small diameters: a maximizer with critical half-diameter in `(0, 1/6]`. -/
def H4 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 9 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = 9 →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) →
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ 1 / 6 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 9 - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1.H2 := by
  intro hsa hline h8 h9 n hn8 hn15 p hp hd hmax hunit hsmall
  have hn0 : 0 < p.natDegree := by omega
  by_cases hm : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y
  swap
  · have hv : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x, p.derivative.IsRoot x → p.eval x = v := by
      by_cases he : ∃ y, p.derivative.IsRoot y
      · obtain ⟨y, hy⟩ := he
        exact ⟨p.eval y, hunit y hy, fun x hx => by
          by_contra hne
          exact hm ⟨x, y, hx, hy, hne⟩⟩
      · exact ⟨1, norm_one, fun x hx => (he ⟨x, hx⟩).elim⟩
    obtain ⟨v, huv, hv⟩ := hv
    have h := (OMA.R_Erdos114_erdos_114_R1.length_eq_of_one_unit_critical_value p hp hn0 v huv
      hv).le
    rwa [hd] at h
  have hfin : (p.eval '' {z | p.derivative.IsRoot z}).Finite :=
    (Polynomial.finite_setOfPred_isRoot (derivative_ne_zero_of_monic_pos hp hn0)).image _
  have hpair : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) := by
    intro x y hx hy
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hfin.isBounded ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hpos : 0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hm
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (hpair x y hx hy)
  by_cases h8n : n = 8
  · subst h8n
    rw [if_pos rfl] at hsmall
    exact h8 p hp hd hmax hunit hpos hsmall
  by_cases h9n : n = 9
  · subst h9n
    rw [if_neg (by norm_num), if_pos rfl] at hsmall
    exact h9 p hp hd hmax hunit hpos hsmall
  have h10 : 10 ≤ n := by omega
  rw [if_neg h8n, if_neg h9n] at hsmall
  have hpair' : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609
        else 1 / (128 * (n : ℝ) ^ 2)) := fun x y hx hy => by
    have := hpair x y hx hy
    linarith
  obtain ⟨τ, F, hτ, hτT, hFm, hFd, hFc, hFre, hp1, hm1, hineq⟩ :=
    hsa n h10 hn15 p hp hd hunit hm hpair'
  have hdef := hline n h10 hn15 F hFm hFd hFc hFre hp1 hm1
  have herr := err_bound n h10 hn15 τ hτ hτT
  have hc : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  have hAB : (Erdos114.lemniscateLength p).toReal <
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal := by
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    have hprod := mul_nonneg hc.le (sub_nonneg.mpr hneg)
    rw [mul_sub] at hprod hineq
    linarith
  by_cases htop : Erdos114.lemniscateLength (X ^ n - 1) = ⊤
  · rw [htop]
    exact le_top
  · exact (ENNReal.toReal_le_toReal (lemniscateLength_ne_top p hp (by omega)) htop).mp hAB.le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1
