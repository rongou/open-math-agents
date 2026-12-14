import OMAReductions.R_mo_121355_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lambert continued fraction tails for hyperbolic tangent

We prove `OMA.R_mo_121355_R1.H1` by combining:
1. A general convergence theorem for regular continued fractions whose positive real
   tail sequence satisfies `U k = d k * U (k + 1) + U (k + 2)`.
2. The elementary integral sequence
   `G z (n + 1) = z^(n + 1) / (2^n * n!) * ∫ x in 0..1, (1 - x^2)^n * cosh (z * x)`,
   with `G z 0 = cosh z`, which satisfies `G z 1 = sinh z`, `0 < G z k`, and
   `G z k = (2 * k + 1) / z * G z (k + 1) + G z (k + 2)` by the fundamental theorem of calculus.
3. Alternating `√s`, `√t` rescaling for both tails.
-/

namespace LambertTanhCF

open OMA.S_mo_121355

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private def digit (a : ℕ) : Mat := !![0, 1; 1, (a : ℤ)]

private def mat (w : List ℕ) : Mat := (w.map digit).prod

private lemma mat_append (x y : List ℕ) : mat (x ++ y) = mat x * mat y := by
  simp [mat]

private lemma word_column (w : List ℕ) :
    (mat w 0 1, mat w 1 1) = (((continuant w).1 : ℤ), ((continuant w).2 : ℤ)) := by
  induction w with
  | nil => simp [mat, continuant]
  | cons a w ih =>
    have h0 := congrArg Prod.fst ih
    have h1 := congrArg Prod.snd ih
    simp [mat, continuant, Matrix.mul_apply, digit, Fin.sum_univ_two] at h0 h1 ⊢
    exact ⟨h1, by rw [h1, h0]; ring⟩

private lemma word_det (w : List ℕ) : (mat w).det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp [mat]
  | cons a w ih =>
    change (digit a * mat w).det = (-1 : ℤ) ^ (w.length + 1)
    rw [Matrix.det_mul, ih, pow_succ]
    simp [digit, Matrix.det_fin_two_of]

private lemma flatMap_pairs (d : ℕ → ℕ) (m : ℕ) :
    (List.range m).flatMap (fun j => [d (2 * j), d (2 * j + 1)]) =
      (List.range (2 * m)).map d := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [List.range_succ, List.flatMap_append, ih, h2, List.range_succ, List.range_succ]
    simp

private lemma take_range_le {n m : ℕ} (h : n ≤ m) :
    (List.range m).take n = List.range n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi1 hi2
    simp

private lemma prefix_pairs_take (d : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap (fun j => [d (2 * j), d (2 * j + 1)])).take n =
      (List.range n).map d := by
  rw [flatMap_pairs, ← List.map_take, take_range_le (by omega)]

private lemma mat_range_succ (d : ℕ → ℕ) (n : ℕ) :
    mat ((List.range (n + 1)).map d) = mat ((List.range n).map d) * digit (d n) := by
  rw [List.range_succ, List.map_append, mat_append]
  simp [mat]

private lemma mat_action (d : ℕ → ℕ) (U : ℕ → ℝ)
    (hrec : ∀ k, U k = (d k : ℝ) * U (k + 1) + U (k + 2)) (n : ℕ) :
    let M := mat ((List.range n).map d)
    (M 0 0 : ℝ) * U (n + 1) + (M 0 1 : ℝ) * U n = U 1 ∧
    (M 1 0 : ℝ) * U (n + 1) + (M 1 1 : ℝ) * U n = U 0 := by
  induction n with
  | zero =>
    simp [mat]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [mat_range_succ]
    have h00 : ((mat ((List.range n).map d) * digit (d n)) 0 0 : ℝ) =
        (mat ((List.range n).map d) 0 1 : ℝ) := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    have h01 : ((mat ((List.range n).map d) * digit (d n)) 0 1 : ℝ) =
        (mat ((List.range n).map d) 0 0 : ℝ) +
          (mat ((List.range n).map d) 0 1 : ℝ) * (d n : ℝ) := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    have h10 : ((mat ((List.range n).map d) * digit (d n)) 1 0 : ℝ) =
        (mat ((List.range n).map d) 1 1 : ℝ) := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    have h11 : ((mat ((List.range n).map d) * digit (d n)) 1 1 : ℝ) =
        (mat ((List.range n).map d) 1 0 : ℝ) +
          (mat ((List.range n).map d) 1 1 : ℝ) * (d n : ℝ) := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]
    constructor
    · linear_combination ih.1 - (mat ((List.range n).map d) 0 1 : ℝ) * hrec n
    · linear_combination ih.2 - (mat ((List.range n).map d) 1 1 : ℝ) * hrec n

private lemma denom_growth (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ mat ((List.range n).map d) 1 0 ∧ (n : ℤ) ≤ mat ((List.range n).map d) 1 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 : (1 : ℤ) ≤ (d 0 : ℤ) := by exact_mod_cast hd 0
    simp [mat, digit, h0]
  | succ n hn ih =>
    rw [mat_range_succ]
    have h10 : (mat ((List.range n).map d) * digit (d n)) 1 0 =
        mat ((List.range n).map d) 1 1 := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    have h11 : (mat ((List.range n).map d) * digit (d n)) 1 1 =
        mat ((List.range n).map d) 1 0 + mat ((List.range n).map d) 1 1 * (d n : ℤ) := by
      simp [Matrix.mul_apply, digit, Fin.sum_univ_two]
    have hdn : (1 : ℤ) ≤ (d n : ℤ) := by exact_mod_cast hd n
    have hnn : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hnonneg : (0 : ℤ) ≤ mat ((List.range n).map d) 1 1 := by linarith
    rw [h10, h11]
    constructor
    · linarith
    · push_cast
      nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hdn)]

private theorem general_cf_tendsto (d : ℕ → ℕ) (U : ℕ → ℝ)
    (hd : ∀ k, 0 < d k) (hU : ∀ k, 0 < U k)
    (hrec : ∀ k, U k = (d k : ℝ) * U (k + 1) + U (k + 2)) :
    Filter.Tendsto (convergent 0 (fun j => [d (2 * j), d (2 * j + 1)]))
      Filter.atTop (nhds (U 1 / U 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  have hNε : 1 / (N : ℝ) < ε := by
    have hlt : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  refine ⟨N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans hN1 hn
  let w := (List.range n).map d
  let M := mat w
  have hconv : convergent 0 (fun j => [d (2 * j), d (2 * j + 1)]) n =
      (M 0 1 : ℝ) / (M 1 1 : ℝ) := by
    unfold convergent
    rw [prefix_pairs_take]
    have hcol := word_column w
    have h0 : ((continuant w).1 : ℝ) = (M 0 1 : ℝ) := by
      exact_mod_cast (congrArg Prod.fst hcol).symm
    have h1 : ((continuant w).2 : ℝ) = (M 1 1 : ℝ) := by
      exact_mod_cast (congrArg Prod.snd hcol).symm
    simp only [Nat.cast_zero, zero_add]
    rw [h0, h1]
  rw [Real.dist_eq, hconv]
  have hact := mat_action d U hrec n
  have hgr := denom_growth d hd n hn1
  have hb : (1 : ℝ) ≤ (M 1 0 : ℝ) := by exact_mod_cast hgr.1
  have hq : (n : ℝ) ≤ (M 1 1 : ℝ) := by exact_mod_cast hgr.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq_pos : (0 : ℝ) < (M 1 1 : ℝ) := lt_of_lt_of_le hn_pos hq
  have hU0 : 0 < U 0 := hU 0
  have hUn : 0 < U n := hU n
  have hUn1 : 0 < U (n + 1) := hU (n + 1)
  have hdet : |(M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ)| = 1 := by
    have hd_int : |M.det| = 1 := by
      simp [M, word_det, abs_pow]
    rw [Matrix.det_fin_two] at hd_int
    exact_mod_cast hd_int
  have hdiff : (M 0 1 : ℝ) / (M 1 1 : ℝ) - U 1 / U 0 =
      -((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ)) * U (n + 1) /
        ((M 1 1 : ℝ) * U 0) := by
    rw [div_sub_div _ _ hq_pos.ne' hU0.ne']
    congr 1
    linear_combination (M 0 1 : ℝ) * hact.2.symm - (M 1 1 : ℝ) * hact.1.symm
  have habs : |(M 0 1 : ℝ) / (M 1 1 : ℝ) - U 1 / U 0| =
      U (n + 1) / ((M 1 1 : ℝ) * U 0) := by
    rw [hdiff, abs_div, abs_mul, abs_neg, hdet, one_mul,
      abs_of_pos hUn1, abs_of_pos (mul_pos hq_pos hU0)]
  have hU0_ge : U (n + 1) ≤ U 0 := by
    have hact2 : (M 1 0 : ℝ) * U (n + 1) + (M 1 1 : ℝ) * U n = U 0 := hact.2
    nlinarith [mul_pos hq_pos hUn]
  have hle_inv : U (n + 1) / ((M 1 1 : ℝ) * U 0) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hq_pos hU0) hn_pos]
    nlinarith
  have hinv_le : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact one_div_le_one_div_of_le hNpos hNn
  linarith

private noncomputable def B (z : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n * Real.cosh (z * x)

private lemma B_pos (z : ℝ) (n : ℕ) : 0 < B z n := by
  unfold B
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact (by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ n * Real.cosh (z * x)).continuousOn
  · intro x hx
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (pow_nonneg h1 n) (Real.cosh_pos _).le
  · refine ⟨0, by norm_num, ?_⟩
    simp

private lemma B_zero (z : ℝ) (hz : 0 < z) : B z 0 = Real.sinh z / z := by
  unfold B
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.sinh (z * t) / z)
        ((1 - x ^ 2) ^ 0 * Real.cosh (z * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => z * t) z x :=
      ((hasDerivAt_id x).const_mul z).congr_deriv (mul_one z)
    have h2 : HasDerivAt (fun t : ℝ => Real.sinh (z * t) / z) (Real.cosh (z * x) * z / z) x :=
      ((Real.hasDerivAt_sinh (z * x)).comp x h1).div_const z
    exact h2.congr_deriv (by rw [pow_zero, one_mul, mul_div_cancel_right₀ _ hz.ne'])
  have hint : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ 0 * Real.cosh (z * x))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ 0 * Real.cosh (z * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma B_rec_zero (z : ℝ) : z ^ 2 * B z 1 + 2 * B z 0 = 2 * Real.cosh z := by
  let H : ℝ → ℝ := fun x => z * (1 - x ^ 2) * Real.sinh (z * x) + 2 * x * Real.cosh (z * x)
  let f1 : ℝ → ℝ := fun x => z ^ 2 * ((1 - x ^ 2) ^ 1 * Real.cosh (z * x))
  let f0 : ℝ → ℝ := fun x => 2 * ((1 - x ^ 2) ^ 0 * Real.cosh (z * x))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (f1 x + f0 x) x := by
    intro x _
    have hzx : HasDerivAt (fun t : ℝ => z * t) z x :=
      ((hasDerivAt_id x).const_mul z).congr_deriv (mul_one z)
    have hs : HasDerivAt (fun t : ℝ => Real.sinh (z * t)) (Real.cosh (z * x) * z) x :=
      (Real.hasDerivAt_sinh (z * x)).comp x hzx
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (z * t)) (Real.sinh (z * x) * z) x :=
      (Real.hasDerivAt_cosh (z * x)).comp x hzx
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
      ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
    have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hsq).congr_deriv (by ring)
    have ht1 : HasDerivAt (fun t : ℝ => z * (1 - t ^ 2) * Real.sinh (z * t)) _ x :=
      (hq.const_mul z).mul hs
    have ht2 : HasDerivAt (fun t : ℝ => 2 * t * Real.cosh (z * t)) _ x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).mul hc
    exact (ht1.add ht2).congr_deriv (by dsimp [f1, f0]; ring)
  have hint1 : IntervalIntegrable f1 MeasureTheory.volume 0 1 :=
    (by dsimp [f1]; fun_prop : Continuous f1).intervalIntegrable _ _
  have hint0 : IntervalIntegrable f0 MeasureTheory.volume 0 1 :=
    (by dsimp [f0]; fun_prop : Continuous f0).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint0)
  rw [intervalIntegral.integral_add hint1 hint0] at hftc
  have hi1 : ∫ x in (0 : ℝ)..1, f1 x = z ^ 2 * B z 1 :=
    intervalIntegral.integral_const_mul (z ^ 2) _
  have hi0 : ∫ x in (0 : ℝ)..1, f0 x = 2 * B z 0 :=
    intervalIntegral.integral_const_mul 2 _
  rw [hi1, hi0] at hftc
  have hval : H 1 - H 0 = 2 * Real.cosh z := by
    dsimp [H]
    simp
  linarith

private lemma B_rec_succ (z : ℝ) (n : ℕ) :
    z ^ 2 * B z (n + 2) +
      2 * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1) + 1) * B z (n + 1) -
      4 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * B z n = 0 := by
  let H : ℝ → ℝ := fun x =>
    z * (1 - x ^ 2) ^ (n + 2) * Real.sinh (z * x) +
      2 * ((n : ℝ) + 2) * x * (1 - x ^ 2) ^ (n + 1) * Real.cosh (z * x)
  let c2 : ℝ := z ^ 2
  let c1 : ℝ := 2 * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1) + 1)
  let c0 : ℝ := 4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)
  let f2 : ℝ → ℝ := fun x => c2 * ((1 - x ^ 2) ^ (n + 2) * Real.cosh (z * x))
  let f1 : ℝ → ℝ := fun x => c1 * ((1 - x ^ 2) ^ (n + 1) * Real.cosh (z * x))
  let f0 : ℝ → ℝ := fun x => c0 * ((1 - x ^ 2) ^ n * Real.cosh (z * x))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (f2 x + f1 x - f0 x) x := by
    intro x _
    have hzx : HasDerivAt (fun t : ℝ => z * t) z x :=
      ((hasDerivAt_id x).const_mul z).congr_deriv (mul_one z)
    have hs : HasDerivAt (fun t : ℝ => Real.sinh (z * t)) (Real.cosh (z * x) * z) x :=
      (Real.hasDerivAt_sinh (z * x)).comp x hzx
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (z * t)) (Real.sinh (z * x) * z) x :=
      (Real.hasDerivAt_cosh (z * x)).comp x hzx
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
      ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
    have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hsq).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 2))
        (((n + 2 : ℕ) : ℝ) * (1 - x ^ 2) ^ (n + 1) * (-(2 * x))) x :=
      hq.pow (n + 2)
    have hp1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ n * (-(2 * x))) x :=
      hq.pow (n + 1)
    have ht1 : HasDerivAt (fun t : ℝ => z * (1 - t ^ 2) ^ (n + 2) * Real.sinh (z * t)) _ x :=
      (hp2.const_mul z).mul hs
    have hx1 : HasDerivAt (fun t : ℝ => 2 * ((n : ℝ) + 2) * t * (1 - t ^ 2) ^ (n + 1)) _ x :=
      ((hasDerivAt_id x).const_mul (2 * ((n : ℝ) + 2))).mul hp1
    have ht2 : HasDerivAt
        (fun t : ℝ => 2 * ((n : ℝ) + 2) * t * (1 - t ^ 2) ^ (n + 1) * Real.cosh (z * t)) _ x :=
      hx1.mul hc
    exact (ht1.add ht2).congr_deriv (by
      dsimp [f2, f1, f0, c2, c1, c0]
      push_cast
      rw [pow_succ (1 - x ^ 2) (n + 1), pow_succ (1 - x ^ 2) n]
      ring)
  have hint2 : IntervalIntegrable f2 MeasureTheory.volume 0 1 :=
    (by dsimp [f2]; fun_prop : Continuous f2).intervalIntegrable _ _
  have hint1 : IntervalIntegrable f1 MeasureTheory.volume 0 1 :=
    (by dsimp [f1]; fun_prop : Continuous f1).intervalIntegrable _ _
  have hint0 : IntervalIntegrable f0 MeasureTheory.volume 0 1 :=
    (by dsimp [f0]; fun_prop : Continuous f0).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint2.add hint1).sub hint0)
  rw [intervalIntegral.integral_sub (hint2.add hint1) hint0,
      intervalIntegral.integral_add hint2 hint1] at hftc
  have hi2 : ∫ x in (0 : ℝ)..1, f2 x = c2 * B z (n + 2) :=
    intervalIntegral.integral_const_mul c2 _
  have hi1 : ∫ x in (0 : ℝ)..1, f1 x = c1 * B z (n + 1) :=
    intervalIntegral.integral_const_mul c1 _
  have hi0 : ∫ x in (0 : ℝ)..1, f0 x = c0 * B z n :=
    intervalIntegral.integral_const_mul c0 _
  rw [hi2, hi1, hi0] at hftc
  have hH1 : H 1 = 0 := by
    dsimp [H]
    simp [zero_pow (show n + 2 ≠ 0 by omega), zero_pow (show n + 1 ≠ 0 by omega)]
  have hH0 : H 0 = 0 := by
    dsimp [H]
    simp
  rw [hH1, hH0, sub_self] at hftc
  exact hftc

private noncomputable def G (z : ℝ) : ℕ → ℝ
  | 0 => Real.cosh z
  | n + 1 => z ^ (n + 1) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * B z n

private lemma G_pos (z : ℝ) (hz : 0 < z) (k : ℕ) : 0 < G z k := by
  cases k with
  | zero => exact Real.cosh_pos z
  | succ n =>
    unfold G
    have hB := B_pos z n
    positivity

private lemma G_one (z : ℝ) (hz : 0 < z) : G z 1 = Real.sinh z := by
  change z ^ 1 / ((2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ)) * B z 0 = Real.sinh z
  rw [B_zero z hz, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    mul_div_cancel₀ _ hz.ne']

private lemma G_rec (z : ℝ) (hz : 0 < z) (k : ℕ) :
    G z k = ((2 * k + 1 : ℕ) : ℝ) / z * G z (k + 1) + G z (k + 2) := by
  cases k with
  | zero =>
    change Real.cosh z = ((2 * 0 + 1 : ℕ) : ℝ) / z *
      (z ^ 1 / ((2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ)) * B z 0) +
      z ^ 2 / ((2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) * B z 1
    have h0 := B_rec_zero z
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_one,
      div_one, Nat.mul_zero, zero_add]
    field_simp [hz.ne']
    linarith
  | succ n =>
    unfold G
    have hrec := B_rec_succ z n
    have hfac1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((n + 2).factorial : ℝ) =
        ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hscale :
        z ^ (n + 1) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * B z n -
          (((2 * (n + 1) + 1 : ℕ) : ℝ) / z *
            (z ^ (n + 2) / ((2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ)) * B z (n + 1)) +
            z ^ (n + 3) / ((2 : ℝ) ^ (n + 2) * ((n + 2).factorial : ℝ)) * B z (n + 2)) =
          -(z ^ (n + 1) / ((2 : ℝ) ^ (n + 2) * ((n + 2).factorial : ℝ))) *
            (z ^ 2 * B z (n + 2) +
              2 * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1) + 1) * B z (n + 1) -
              4 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * B z n) := by
      rw [hfac2, hfac1]
      rw [pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n]
      rw [pow_succ z (n + 2), pow_succ z (n + 1)]
      push_cast
      field_simp [hz.ne', hf0, hn1, hn2, h2n]
      ring
    rw [hrec, mul_zero] at hscale
    linarith

private lemma sqrt_scale_left {q s t : ℕ} :
    Real.sqrt (s : ℝ) * ((q : ℝ) * Real.sqrt ((s : ℝ) * (t : ℝ))) =
      ((q * s : ℕ) : ℝ) * Real.sqrt (t : ℝ) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg s)]
  have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg s)
  push_cast
  linear_combination (q : ℝ) * Real.sqrt (t : ℝ) * hsq

private lemma sqrt_scale_right {q s t : ℕ} :
    Real.sqrt (t : ℝ) * ((q : ℝ) * Real.sqrt ((s : ℝ) * (t : ℝ))) =
      ((q * t : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg s)]
  have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg t)
  push_cast
  linear_combination (q : ℝ) * Real.sqrt (s : ℝ) * hsq

end LambertTanhCF

theorem OMA.solution : OMA.R_mo_121355_R1.H1 := by
  intro q s t hq hs ht
  dsimp only
  let z : ℝ := 1 / ((q : ℝ) * Real.sqrt ((s : ℝ) * (t : ℝ)))
  let r : ℝ := Real.sqrt ((t : ℝ) / (s : ℝ))
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htr : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hz : 0 < z := by dsimp [z]; positivity
  have hinv_z : 1 / z = (q : ℝ) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
    dsimp [z]
    rw [one_div_one_div]
  have hr_eq : r = Real.sqrt (t : ℝ) / Real.sqrt (s : ℝ) := by
    dsimp [r]
    exact Real.sqrt_div (Nat.cast_nonneg t) (s : ℝ)
  constructor
  · let d : ℕ → ℕ := fun k =>
      if k % 2 = 0 then q * (s * (2 * k + 1)) else q * (t * (2 * k + 1))
    let U : ℕ → ℝ := fun k =>
      (if k % 2 = 0 then Real.sqrt (s : ℝ) else Real.sqrt (t : ℝ)) * LambertTanhCF.G z k
    have hd : ∀ k, 0 < d k := by
      intro k
      dsimp [d]
      split_ifs <;> positivity
    have hU : ∀ k, 0 < U k := by
      intro k
      dsimp [U]
      have hG := LambertTanhCF.G_pos z hz k
      split_ifs <;> positivity
    have hrec : ∀ k, U k = (d k : ℝ) * U (k + 1) + U (k + 2) := by
      intro k
      have hG := LambertTanhCF.G_rec z hz k
      dsimp [U, d]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        have hk2 : (k + 2) % 2 = 0 := by omega
        simp only [hk, hk1, hk2, ↓reduceIte]
        rw [hG, div_eq_mul_inv, show z⁻¹ = 1 / z by rw [one_div], hinv_z]
        have hsc := LambertTanhCF.sqrt_scale_left (q := q) (s := s) (t := t)
        push_cast at hsc ⊢
        linear_combination ((2 * (k : ℝ) + 1) * LambertTanhCF.G z (k + 1)) * hsc
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hk2 : (k + 2) % 2 ≠ 0 := by omega
        simp only [hk, hk1, hk2, ↓reduceIte]
        rw [hG, div_eq_mul_inv, show z⁻¹ = 1 / z by rw [one_div], hinv_z]
        have hsc := LambertTanhCF.sqrt_scale_right (q := q) (s := s) (t := t)
        push_cast at hsc ⊢
        linear_combination ((2 * (k : ℝ) + 1) * LambertTanhCF.G z (k + 1)) * hsc
    have hlim := LambertTanhCF.general_cf_tendsto d U hd hU hrec
    have hblocks : (fun j => [d (2 * j), d (2 * j + 1)]) =
        (fun j => [q * (s * (4 * j + 1)), q * (t * (4 * j + 3))]) := by
      funext j
      dsimp [d]
      have h0 : (2 * j) % 2 = 0 := by omega
      have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [h0, h1, ↓reduceIte, List.cons.injEq, and_true]
      constructor <;> ring
    have hval : U 1 / U 0 = r * Real.tanh z := by
      change (Real.sqrt (t : ℝ) * LambertTanhCF.G z 1) /
        (Real.sqrt (s : ℝ) * LambertTanhCF.G z 0) = r * Real.tanh z
      rw [LambertTanhCF.G_one z hz, hr_eq, Real.tanh_eq_sinh_div_cosh]
      change Real.sqrt (t : ℝ) * Real.sinh z / (Real.sqrt (s : ℝ) * Real.cosh z) = _
      have hss : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hsr).ne'
      have hch : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
      field_simp [hss, hch]
    rw [hblocks, hval] at hlim
    exact hlim
  · let d : ℕ → ℕ := fun k =>
      if k % 2 = 0 then q * (s * (2 * k + 3)) else q * (t * (2 * k + 3))
    let U : ℕ → ℝ := fun k =>
      (if k % 2 = 0 then Real.sqrt (s : ℝ) else Real.sqrt (t : ℝ)) * LambertTanhCF.G z (k + 1)
    have hd : ∀ k, 0 < d k := by
      intro k
      dsimp [d]
      split_ifs <;> positivity
    have hU : ∀ k, 0 < U k := by
      intro k
      dsimp [U]
      have hG := LambertTanhCF.G_pos z hz (k + 1)
      split_ifs <;> positivity
    have hrec : ∀ k, U k = (d k : ℝ) * U (k + 1) + U (k + 2) := by
      intro k
      have hG := LambertTanhCF.G_rec z hz (k + 1)
      dsimp [U, d]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        have hk2 : (k + 2) % 2 = 0 := by omega
        simp only [hk, hk1, hk2, ↓reduceIte]
        rw [hG, div_eq_mul_inv, show z⁻¹ = 1 / z by rw [one_div], hinv_z]
        have hsc := LambertTanhCF.sqrt_scale_left (q := q) (s := s) (t := t)
        have h23 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        rw [h23]
        push_cast at hsc ⊢
        linear_combination ((2 * (k : ℝ) + 3) * LambertTanhCF.G z (k + 2)) * hsc
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hk2 : (k + 2) % 2 ≠ 0 := by omega
        simp only [hk, hk1, hk2, ↓reduceIte]
        rw [hG, div_eq_mul_inv, show z⁻¹ = 1 / z by rw [one_div], hinv_z]
        have hsc := LambertTanhCF.sqrt_scale_right (q := q) (s := s) (t := t)
        have h23 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        rw [h23]
        push_cast at hsc ⊢
        linear_combination ((2 * (k : ℝ) + 3) * LambertTanhCF.G z (k + 2)) * hsc
    have hlim := LambertTanhCF.general_cf_tendsto d U hd hU hrec
    have hblocks : (fun j => [d (2 * j), d (2 * j + 1)]) =
        (fun j => [q * (s * (4 * j + 3)), q * (t * (4 * j + 5))]) := by
      funext j
      dsimp [d]
      have h0 : (2 * j) % 2 = 0 := by omega
      have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [h0, h1, ↓reduceIte, List.cons.injEq, and_true]
      constructor <;> ring
    have hval : U 1 / U 0 = r / Real.tanh z - (q : ℝ) * (t : ℝ) := by
      change (Real.sqrt (t : ℝ) * LambertTanhCF.G z 2) /
        (Real.sqrt (s : ℝ) * LambertTanhCF.G z 1) = r / Real.tanh z - (q : ℝ) * (t : ℝ)
      have hG0 := LambertTanhCF.G_rec z hz 0
      have hG1 := LambertTanhCF.G_one z hz
      have hG2 : LambertTanhCF.G z 2 = Real.cosh z - (1 / z) * Real.sinh z := by
        change Real.cosh z = ((2 * 0 + 1 : ℕ) : ℝ) / z * LambertTanhCF.G z 1 +
          LambertTanhCF.G z 2 at hG0
        rw [hG1] at hG0
        norm_num at hG0
        rw [one_div]
        linarith
      rw [hG2, hG1, hinv_z, hr_eq, Real.tanh_eq_sinh_div_cosh]
      have hss : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hsr).ne'
      have hsh : Real.sinh z ≠ 0 := (Real.sinh_pos_iff.mpr hz).ne'
      have hch : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
      have hsc := LambertTanhCF.sqrt_scale_right (q := q) (s := s) (t := t)
      push_cast at hsc
      have hnum : Real.sqrt (t : ℝ) *
          (Real.cosh z - (q : ℝ) * Real.sqrt ((s : ℝ) * (t : ℝ)) * Real.sinh z) =
          Real.sqrt (t : ℝ) * Real.cosh z - (q : ℝ) * (t : ℝ) * Real.sqrt (s : ℝ) * Real.sinh z := by
        linear_combination -Real.sinh z * hsc
      rw [hnum]
      field_simp [hss, hsh, hch]
    rw [hblocks, hval] at hlim
    exact hlim
