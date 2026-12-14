import OMAReductions.R_oeis_a227599_R1
import Mathlib

open Filter Finset MeasureTheory Set
open scoped Topology Pointwise

section GenericGaussian

private def ang (d : ℕ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x

private noncomputable def zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  Complex.exp (Complex.I * (ang d x i : ℂ))

private noncomputable def SS (d : ℕ) (x : Fin d → ℝ) : ℂ := ∑ i, zz d x i

private noncomputable def ZZ (d : ℕ) (x : Fin d → ℝ) : ℂ := ∏ i, zz d x i

private noncomputable def BB (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (SS d x / ((d + 1 : ℕ) : ℂ)) ^ (d + 1) / ZZ d x

private noncomputable def QQ (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (∏ i, (SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)) / ZZ d x

private noncomputable def WW (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖zz d x i - zz d x j‖

private noncomputable def W0 (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d u i - ang d u j|

private noncomputable def mu (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), ang d u i) / ((d + 1 : ℕ) : ℝ)

private noncomputable def yy (d : ℕ) (u : Fin d → ℝ) (i : Fin (d + 1)) : ℝ :=
  ang d u i - mu d u

private noncomputable def VV (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), (yy d u i) ^ 2) / ((d + 1 : ℕ) : ℝ)

private lemma ang_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    ang d (c • u) i = c * ang d u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ang]
  · simp [ang]

private lemma mu_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    mu d (c • u) = c * mu d u := by
  unfold mu
  simp_rw [ang_smul, ← Finset.mul_sum, mul_div_assoc]

private lemma yy_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    yy d (c • u) i = c * yy d u i := by
  unfold yy
  rw [ang_smul, mu_smul, mul_sub]

private lemma sum_yy (d : ℕ) (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), yy d u i = 0 := by
  unfold yy mu
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma VV_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    VV d (c • u) = c ^ 2 * VV d u := by
  unfold VV
  simp_rw [yy_smul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

private lemma VV_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ VV d u := by
  unfold VV
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private lemma W0_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ W0 d u := by
  unfold W0
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _

private lemma W0_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    W0 d (c • u) = |c| ^ ((d + 1) * d) * W0 d u := by
  unfold W0
  have hterm : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      |ang d (c • u) i - ang d (c • u) j| = |c| * |ang d u i - ang d u j| := by
    intro i j _
    rw [ang_smul, ang_smul, ← mul_sub, abs_mul]
  calc
    ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d (c • u) i - ang d (c • u) j|
      = ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (|c| * |ang d u i - ang d u j|) := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hterm i j hj
    _ = ∏ i : Fin (d + 1), (|c| ^ d * ∏ j ∈ univ.erase i, |ang d u i - ang d u j|) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    _ = |c| ^ ((d + 1) * d) * W0 d u := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm d (d + 1)]
          rfl

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((a - b) / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * (((a - b) / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have h2 : ∀ t : ℝ,
      Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin t : ℂ) := by
    intro t
    have he1 : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (-(Complex.I * (t : ℂ))) =
        (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    rw [he1, he2]; ring
  rw [h1, h2, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_I_sub_exp_I]
  have h := @Real.abs_sin_le_abs ((a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma WW_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ WW d x := by
  unfold WW
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

private lemma WW_le_W0 (d : ℕ) (x : Fin d → ℝ) : WW d x ≤ W0 d x := by
  unfold WW W0
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  exact norm_exp_I_sub_le (ang d x i) (ang d x j)

private lemma norm_zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ‖zz d x i‖ = 1 := by
  unfold zz
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_ZZ (d : ℕ) (x : Fin d → ℝ) : ‖ZZ d x‖ = 1 := by
  unfold ZZ
  rw [norm_prod]
  simp [norm_zz]

private lemma norm_SS_le (d : ℕ) (x : Fin d → ℝ) : ‖SS d x‖ ≤ ((d + 1 : ℕ) : ℝ) := by
  unfold SS
  calc
    ‖∑ i : Fin (d + 1), zz d x i‖ ≤ ∑ i : Fin (d + 1), ‖zz d x i‖ := norm_sum_le _ _
    _ = ((d + 1 : ℕ) : ℝ) := by simp [norm_zz]

private lemma norm_BB_le_one (d : ℕ) (x : Fin d → ℝ) : ‖BB d x‖ ≤ 1 := by
  unfold BB
  rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, Complex.norm_natCast]
  have h : ‖SS d x‖ / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact norm_SS_le d x
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) (by positivity)) h

private lemma one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - Real.cos t := by
  have hcos : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    have hsq := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hcos]
  have habs : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : 2 / Real.pi * |t / 2| ≤ Real.sin |t / 2| :=
    Real.mul_le_sin (abs_nonneg _) habs
  have hsin_eq : Real.sin |t / 2| = |Real.sin (t / 2)| := by
    rcases le_or_gt 0 (t / 2) with h | h
    · have ht2 : t / 2 ≤ Real.pi / 2 := by rw [abs_of_nonneg h] at habs; exact habs
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, ht2]))]
    · have ht2 : -(t / 2) ≤ Real.pi / 2 := by rw [abs_of_neg h] at habs; exact habs
      rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
      have : 0 ≤ Real.sin (-(t / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, ht2])
      rw [Real.sin_neg] at this; linarith
  rw [hsin_eq] at hsin
  have hsq : (2 / Real.pi * |t / 2|) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [sq_abs] at hsq
  have hlhs : (2 / Real.pi * |t / 2|) ^ 2 = (1 / Real.pi ^ 2) * t ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hlhs] at hsq
  have h2 : (2 / Real.pi ^ 2) * t ^ 2 = 2 * ((1 / Real.pi ^ 2) * t ^ 2) := by ring
  linarith

private lemma norm_SS_sq_eq (d : ℕ) (x : Fin d → ℝ) :
    ‖SS d x‖ ^ 2 = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Real.cos (ang d x i - ang d x j) := by
  have hre : (SS d x).re = ∑ i : Fin (d + 1), Real.cos (ang d x i) := by
    unfold SS zz
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (SS d x).im = ∑ i : Fin (d + 1), Real.sin (ang d x i) := by
    unfold SS zz
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him, sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]

private lemma norm_BB_and_QQ_le_exp (d : ℕ) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ Real.pi) :
    let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
    ‖BB d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) ∧
    ‖QQ d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
  intro c
  have hc_pos : 0 < c := by unfold c; positivity
  set r : ℝ := ∑ m : Fin d, (x m) ^ 2
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSsq : ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := by
    rw [norm_SS_sq_eq]
    have hdiff : ((d + 1 : ℕ) : ℝ) ^ 2 -
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Real.cos (ang d x i - ang d x j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    have hge : (2 / Real.pi ^ 2) * r ≤
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) := by
      have h0 : ∑ j : Fin (d + 1), (1 - Real.cos (ang d x 0 - ang d x j)) ≤
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)) :=
        Finset.single_le_sum
          (f := fun i : Fin (d + 1) => ∑ j : Fin (d + 1), (1 - Real.cos (ang d x i - ang d x j)))
          (fun i _ => Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (ang d x i - ang d x j)])
          (mem_univ (0 : Fin (d + 1)))
      have h0' : (2 / Real.pi ^ 2) * r ≤ ∑ j : Fin (d + 1), (1 - Real.cos (ang d x 0 - ang d x j)) := by
        rw [Fin.sum_univ_succ]
        have hzero : 1 - Real.cos (ang d x 0 - ang d x 0) = 0 := by simp
        rw [hzero, zero_add]
        dsimp only [r]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have hang : ang d x 0 - ang d x m.succ = -x m := by simp [ang]
        rw [hang, Real.cos_neg]
        exact one_sub_cos_ge (x m) (hx m)
      exact le_trans h0' h0
    linarith
  set a : ℝ := ‖SS d x‖ / ((d + 1 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := div_nonneg (norm_nonneg _) (by positivity)
  have ha_sq : a ^ 2 ≤ 1 - 2 * c * r := by
    dsimp only [a, c]
    rw [div_pow]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hd_pos]
    calc
      ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := hSsq
      _ = (1 - 2 * (1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * r) * ((d + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hd_pos.ne']
  have h1cr_nn : 0 ≤ 1 - c * r := by nlinarith [sq_nonneg a]
  have ha_le : a ≤ 1 - c * r := by
    have hsq : a ^ 2 ≤ (1 - c * r) ^ 2 := by nlinarith [sq_nonneg (c * r)]
    nlinarith [sq_nonneg (a - (1 - c * r))]
  constructor
  · unfold BB
    rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, Complex.norm_natCast]
    change a ^ (d + 1) ≤ Real.exp (-(c / 2) * r)
    have hexp : a ≤ Real.exp (-c * r) := by
      calc a ≤ 1 - c * r := ha_le
        _ = -c * r + 1 := by ring
        _ ≤ Real.exp (-c * r) := Real.add_one_le_exp _
    calc
      a ^ (d + 1) ≤ (Real.exp (-c * r)) ^ (d + 1) := pow_le_pow_left₀ ha_nn hexp (d + 1)
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-c * r)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(c / 2) * r) := by
          apply Real.exp_le_exp.mpr
          have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          nlinarith [mul_nonneg hc_pos.le hr_nn]
  · unfold QQ
    rw [norm_div, norm_ZZ, div_one, norm_prod]
    have hfac : ∀ i : Fin (d + 1),
        ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖ ≤
          Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := by
      intro i
      rw [norm_div, Complex.norm_natCast]
      have htri : ‖SS d x + zz d x i‖ ≤ ((d + 1 : ℕ) : ℝ) * a + 1 := by
        calc
          ‖SS d x + zz d x i‖ ≤ ‖SS d x‖ + ‖zz d x i‖ := norm_add_le _ _
          _ = ((d + 1 : ℕ) : ℝ) * a + 1 := by
              rw [norm_zz]; dsimp only [a]
              have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [mul_div_cancel₀ _ hd]
      have h1 : ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ) ≤
          1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r := by
        have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hd2]
        have hd1 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        have hmul : ((d + 1 : ℕ) : ℝ) * a ≤ ((d + 1 : ℕ) : ℝ) * (1 - c * r) :=
          mul_le_mul_of_nonneg_left ha_le hd1
        have hrhs : (1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) * ((d + 2 : ℕ) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (1 - c * r) + 1 := by
          field_simp [hd2.ne']
          push_cast
          ring
        linarith
      calc
        ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ)
          ≤ -(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r + 1 := by linarith
        _ ≤ Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := Real.add_one_le_exp _
    calc
      ∏ i : Fin (d + 1), ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖
        ≤ ∏ _i : Fin (d + 1), Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hfac i)
      _ = (Real.exp (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) ^ (d + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) := by
            rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(c / 2) * r) := by
            apply Real.exp_le_exp.mpr
            have hcoef : (1 / 2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
              have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
              rw [← mul_div_assoc, le_div_iff₀ hd2]
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              push_cast
              nlinarith
            nlinarith [mul_nonneg hc_pos.le hr_nn]

private lemma integrable_W0_exp_sum_sq (d : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : Fin d → ℝ => W0 d u * Real.exp (-b * ∑ m : Fin d, (u m) ^ 2)) volume := by
  have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2)) volume := by
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2) ≤ C * Real.exp (-(b / 2) * t ^ 2) := by
      refine ⟨(2 : ℝ) ^ (2 * d) * (1 + ((d.factorial : ℝ) / (b / 2) ^ d)), by positivity, fun t => ?_⟩
      have hpow : (1 + |t|) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d) := by
        have hmax : 1 + |t| ≤ 2 * max 1 |t| := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have h1 : (1 + |t|) ^ (2 * d) ≤ (2 * max 1 |t|) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) hmax (2 * d)
        rw [mul_pow] at h1
        have h2 : (max 1 |t|) ^ (2 * d) ≤ 1 + (t ^ 2) ^ d := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h, pow_mul, sq_abs]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (sq_nonneg t) d]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hexp_split : Real.exp (-b * t ^ 2) =
          Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfac : (t ^ 2) ^ d * Real.exp (-(b / 2) * t ^ 2) ≤ (d.factorial : ℝ) / (b / 2) ^ d := by
        have hle := Real.pow_div_factorial_le_exp ((b / 2) * t ^ 2) (by positivity) d
        have hpos : 0 < Real.exp ((b / 2) * t ^ 2) := Real.exp_pos _
        rw [mul_pow] at hle
        have hmul : (b / 2) ^ d * (t ^ 2) ^ d ≤ (d.factorial : ℝ) * Real.exp ((b / 2) * t ^ 2) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))] at hle
          linarith
        rw [show -(b / 2) * t ^ 2 = -((b / 2) * t ^ 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
        linarith
      have h1e : 1 * Real.exp (-(b / 2) * t ^ 2) ≤ 1 := by
        rw [one_mul, Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
      rw [hexp_split]
      calc
        (1 + |t|) ^ (2 * d) * (Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2))
          ≤ ((2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d)) *
              (Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 : ℝ) ^ (2 * d) * (1 * Real.exp (-(b / 2) * t ^ 2) +
              (t ^ 2) ^ d * Real.exp (-(b / 2) * t ^ 2)) * Real.exp (-(b / 2) * t ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (2 * d) * (1 + (d.factorial : ℝ) / (b / 2) ^ d) *
              Real.exp (-(b / 2) * t ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    obtain ⟨C, _, hC⟩ := hbd
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul C).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ (2 * d) * Real.exp (-b * t ^ 2)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      exact hC t
  have hprod : Integrable (fun u : Fin d → ℝ => ∏ m : Fin d, ((1 + |u m|) ^ (2 * d) * Real.exp (-b * (u m) ^ 2)))
      volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => h1d)
  have hle_W0 : ∀ u : Fin d → ℝ, W0 d u ≤ ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
    intro u
    have hab : ∀ x y : ℝ, |x - y| ≤ (1 + |x|) * (1 + |y|) := fun x y => by
      have htri : |x - y| ≤ |x| + |y| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
      nlinarith [abs_nonneg x, abs_nonneg y]
    calc
      W0 d u
        ≤ ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, ((1 + |ang d u i|) * (1 + |ang d u j|)) := by
            unfold W0
            refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hab _ _
      _ = (∏ i : Fin (d + 1), (1 + |ang d u i|) ^ d) *
            (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.add_sub_cancel]
      _ = ∏ i : Fin (d + 1), (1 + |ang d u i|) ^ (2 * d) := by
            have hswap : (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                ∏ j : Fin (d + 1), (1 + |ang d u j|) ^ d := by
              have h1 : ∀ i : Fin (d + 1),
                  (∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                  ∏ j : Fin (d + 1), if j ≠ i then (1 + |ang d u j|) else 1 := by
                intro i
                rw [← Finset.prod_filter]
                congr 1; ext j; simp [Finset.mem_erase, Finset.mem_filter]
              simp_rw [h1]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← Finset.prod_filter]
              have hfilt : univ.filter (fun i : Fin (d + 1) => j ≠ i) = univ.erase j := by
                ext i; simp [Finset.mem_erase, ne_comm]
              rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
            rw [hswap, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_add, two_mul]
      _ = ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
            rw [Fin.prod_univ_succ]
            simp [ang]
  refine hprod.mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * Real.exp (-b * ∑ m : Fin d, (u m) ^ 2)) := by
      unfold W0 ang
      refine Continuous.mul ?_ (by fun_prop)
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      refine Continuous.abs (Continuous.sub ?_ ?_)
      · refine Fin.cases continuous_const (fun m => continuous_apply m) i
      · refine Fin.cases continuous_const (fun m => continuous_apply m) j
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le)]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (hle_W0 u) (Real.exp_pos _).le

private lemma VV_ge_sum_sq (d : ℕ) (u : Fin d → ℝ) :
    (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 ≤ VV d u := by
  have hsum : ∑ m : Fin d, (u m) ^ 2 ≤ 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
    have hterm : ∀ m : Fin d, (u m) ^ 2 ≤ 2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2 := by
      intro m
      have hu : u m = yy d u m.succ - yy d u 0 := by simp [yy, ang]
      rw [hu]; nlinarith [sq_nonneg (yy d u m.succ + yy d u 0)]
    calc
      ∑ m : Fin d, (u m) ^ 2
        ≤ ∑ m : Fin d, (2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2) :=
            Finset.sum_le_sum fun m _ => hterm m
      _ = 2 * (∑ m : Fin d, (yy d u m.succ) ^ 2) + 2 * (d : ℝ) * (yy d u 0) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((d + 1 : ℕ) : ℝ) * ((yy d u 0) ^ 2 + ∑ m : Fin d, (yy d u m.succ) ^ 2) := by
            have hs_nn : 0 ≤ ∑ m : Fin d, (yy d u m.succ) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            push_cast
            nlinarith [sq_nonneg (yy d u 0)]
      _ = 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
            rw [Fin.sum_univ_succ]
  unfold VV
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  have h1 : (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * (∑ m : Fin d, (u m) ^ 2) * ((d + 1 : ℕ) : ℝ) =
      (∑ m : Fin d, (u m) ^ 2) / (2 * ((d + 1 : ℕ) : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [h1, div_le_iff₀ (by positivity)]
  linarith

private lemma integrable_W0_exp_VV (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : Fin d → ℝ => W0 d u * Real.exp (-a * VV d u)) volume := by
  let b : ℝ := a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)
  have hb : 0 < b := by positivity
  refine (integrable_W0_exp_sum_sq d b hb).mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * Real.exp (-a * VV d u)) := by
      have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hW0 : Continuous (W0 d) := by
        unfold W0
        exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hang i).sub (hang j)).abs
      have hmu : Continuous (mu d) := by
        unfold mu
        exact (continuous_finsetSum _ fun i _ => hang i).div_const _
      have hVV : Continuous (VV d) := by
        unfold VV yy
        exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
      exact hW0.mul (Real.continuous_exp.comp (continuous_const.mul hVV))
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (W0_nonneg d u)
    apply Real.exp_le_exp.mpr
    have hV := VV_ge_sum_sq d u
    dsimp only [b]
    have hmul := mul_le_mul_of_nonneg_left hV ha.le
    have hrew : a * (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2) * ∑ m : Fin d, (u m) ^ 2) =
        (a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 := by ring
    linarith

private lemma integral_comp_smul_pi (d : ℕ) (c : ℝ) (hc : 0 < c) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    ∫ x : Fin d → ℝ, f x = c ^ d * ∫ u : Fin d → ℝ, f (c • u) := by
  have hmap : Measure.map (fun u : Fin d → ℝ => c • u) volume =
      ENNReal.ofReal (|c⁻¹| ^ d) • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun u : Fin d → ℝ => c • u) ⁻¹' s = c⁻¹ • s := by
      ext u
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro h; exact ⟨c • u, h, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨v, hv, rfl⟩; simpa [smul_smul, hc.ne'] using hv
    rw [hpre, Measure.addHaar_smul, Module.finrank_fin_fun]
    simp [abs_pow]
  have hint : ∫ u : Fin d → ℝ, f (c • u) =
      (|c⁻¹| ^ d) * ∫ x : Fin d → ℝ, f x := by
    have h1 := MeasureTheory.integral_map (continuous_const_smul c).measurable.aemeasurable
      (by rw [hmap]; exact hf.smul_measure _)
    rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at h1
    exact h1.symm
  rw [hint, abs_of_pos (inv_pos.mpr hc), inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'),
    one_mul]

private lemma integral_W0_exp_VV_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < ∫ u : Fin d → ℝ, W0 d u * Real.exp (-a * VV d u) := by
  let f : (Fin d → ℝ) → ℝ := fun u => W0 d u * Real.exp (-a * VV d u)
  have hf_nn : 0 ≤ f := fun u => mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
  have hf_int : Integrable f volume := integrable_W0_exp_VV d a ha
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hcont : Continuous f := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hW0 : Continuous (W0 d) := by
      unfold W0
      exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hang i).sub (hang j)).abs
    have hmu : Continuous (mu d) := by
      unfold mu
      exact (continuous_finsetSum _ fun i _ => hang i).div_const _
    have hVV : Continuous (VV d) := by
      unfold VV yy
      exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
    exact hW0.mul (Real.continuous_exp.comp (continuous_const.mul hVV))
  let u0 : Fin d → ℝ := fun m => ((m.1 + 1 : ℕ) : ℝ)
  have hu0 : 0 < f u0 := by
    apply mul_pos _ (Real.exp_pos _)
    unfold W0
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hang_val : ∀ k : Fin (d + 1), ang d u0 k = (k.1 : ℝ) := by
      intro k
      refine Fin.cases ?_ (fun m => ?_) k
      · simp [ang]
      · simp [ang, u0]
    rw [hang_val i, hang_val j, abs_pos, sub_ne_zero]
    exact_mod_cast Fin.val_ne_of_ne hne
  have hopen : IsOpen {u : Fin d → ℝ | 0 < f u} := isOpen_lt continuous_const hcont
  have hpos : 0 < volume {u : Fin d → ℝ | 0 < f u} := hopen.measure_pos volume ⟨u0, hu0⟩
  exact lt_of_lt_of_le hpos (measure_mono fun u hu => ne_of_gt hu)

private lemma tendsto_sqrt_mul_sin_div (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n * Real.sin (t / (2 * Real.sqrt n))) atTop (𝓝 (t / 2)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hs : Tendsto (fun n : ℕ => t / (2 * Real.sqrt n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ => 2 * Real.sqrt n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hsq
      exact tendsto_const_nhds.div_atTop hmul
    have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hderiv.tendsto_slope_zero
      refine h0.congr fun x => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hne : ∀ᶠ n : ℕ in atTop, t / (2 * Real.sqrt n) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      exact div_ne_zero ht (by positivity)
    have hcomp : Tendsto (fun n : ℕ => Real.sin (t / (2 * Real.sqrt n)) / (t / (2 * Real.sqrt n)))
        atTop (𝓝 1) :=
      hslope'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs hne)
    have hres := hcomp.const_mul (t / 2)
    rw [mul_one] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (Real.sqrt n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp [ht, hpos]

private lemma abs_sin_sub_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 := Real.sin_gt_sub_cube hpos
    have h2 := Real.sin_lt hpos
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hx, abs_of_nonneg (by linarith)]
    linarith [show (-x) ^ 3 = -(x ^ 3) by ring]
  · simp
  · have h1 := Real.sin_gt_sub_cube hx
    have h2 := Real.sin_lt hx
    rw [abs_of_pos hx, abs_of_nonpos (by linarith)]
    linarith

private lemma tendsto_nat_mul_exp_I_rem (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (Complex.exp (Complex.I * ((y / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((y / Real.sqrt n : ℝ) : ℂ))) atTop (𝓝 ((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
  have hre : Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (y / Real.sqrt n) - 1)) atTop
      (𝓝 (-(y ^ 2 / 2))) := by
    have h := ((tendsto_sqrt_mul_sin_div y).pow 2).const_mul (-2 : ℝ)
    have hlim : (-2 : ℝ) * (y / 2) ^ 2 = -(y ^ 2 / 2) := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : Real.cos (y / Real.sqrt n) - 1 = -2 * (Real.sin (y / (2 * Real.sqrt n))) ^ 2 := by
      have := Real.cos_two_mul' (y / (2 * Real.sqrt n))
      rw [show 2 * (y / (2 * Real.sqrt n)) = y / Real.sqrt n by ring] at this
      have hsq := Real.sin_sq_add_cos_sq (y / (2 * Real.sqrt n))
      linarith
    rw [hcos, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have him : Tendsto (fun n : ℕ => (n : ℝ) * (Real.sin (y / Real.sqrt n) - y / Real.sqrt n))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ => |y| ^ 3 / (6 * Real.sqrt n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => 6 * Real.sqrt n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |Real.sin (y / Real.sqrt n) - y / Real.sqrt n|
        ≤ (n : ℝ) * (|y / Real.sqrt n| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube _) (Nat.cast_nonneg n)
      _ = |y| ^ 3 / (6 * Real.sqrt n) := by
            rw [abs_div, abs_of_pos hpos, div_pow]
            have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            have h3 : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by rw [pow_succ', hsq, mul_comm]
            rw [h3]
            field_simp [hpos.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne')]
  have hcomb : Tendsto (fun n : ℕ =>
      (((n : ℝ) * (Real.cos (y / Real.sqrt n) - 1) : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) * (Real.sin (y / Real.sqrt n) - y / Real.sqrt n) : ℝ) : ℂ))
      atTop (𝓝 (((-(y ^ 2 / 2) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp him))
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hcomb
  refine hcomb.congr fun n => ?_
  rw [mul_comm Complex.I ((y / Real.sqrt n : ℝ) : ℂ), Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast]
  ring

private lemma tendsto_inv_natCast_complex :
    Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun n => by simp

private lemma tendsto_pow_sub_one_exp {w : ℕ → ℂ} {L : ℂ}
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + w n) ^ (n - 1)) atTop (𝓝 (Complex.exp L)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hw
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hlog : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) * Complex.log (1 + w n)) atTop (𝓝 L) := by
    have hderiv : HasDerivAt Complex.log 1 1 := by
      simpa using Complex.hasDerivAt_log (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num)
    have hslope : Tendsto (fun z : ℂ => if z = 0 then (1 : ℂ) else Complex.log (1 + z) / z)
        (𝓝 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 := hderiv.tendsto_slope_zero
      rw [Metric.tendsto_nhds] at h0
      have hmem := eventually_nhdsWithin_iff.mp (h0 ε hε)
      filter_upwards [hmem] with z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [hε]
      · rw [if_neg hz0]
        simpa [smul_eq_mul, div_eq_inv_mul, add_comm] using hz hz0
    have hq : Tendsto (fun n : ℕ => if w n = 0 then (1 : ℂ) else Complex.log (1 + w n) / w n)
        atTop (𝓝 1) := hslope.comp hw0
    have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) - ((n : ℂ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_natCast_complex
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0, one_div]
    have hprod := (hratio.mul hw).mul hq
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hwz : w n = 0
    · simp [hwz]
    · rw [if_neg hwz]
      field_simp [hn0, hwz]
  have hexp := (Complex.continuous_exp.continuousAt.tendsto).comp hlog
  refine hexp.congr' ?_
  have hne : ∀ᶠ n : ℕ in atTop, 1 + w n ≠ 0 := by
    have h1 : Tendsto (fun n : ℕ => 1 + w n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hw0
    exact h1.eventually_ne one_ne_zero
  filter_upwards [hne] with n hn
  change Complex.exp (((n - 1 : ℕ) : ℂ) * Complex.log (1 + w n)) = (1 + w n) ^ (n - 1)
  rw [Complex.exp_nat_mul, Complex.exp_log hn]

private lemma tendsto_finset_prod_expansion {ι : Type*} (s : Finset ι)
    (a L : ι → ℂ) (b : ι → ℕ → ℂ)
    (hb : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      ((∏ i ∈ s, (1 + a i / (Real.sqrt n : ℂ) + b i n)) - 1 -
        (∑ i ∈ s, a i) / (Real.sqrt n : ℂ)))
      atTop (𝓝 ((∑ i ∈ s, L i) + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert k s hk ih =>
    have hbk : Tendsto (fun n : ℕ => (n : ℂ) * b k n) atTop (𝓝 (L k)) :=
      hb k (mem_insert_self k s)
    have hbs : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) :=
      fun i hi => hb i (mem_insert_of_mem hi)
    have hih := ih hbs
    set A : ℂ := ∑ i ∈ s, a i
    set R : ℕ → ℂ := fun n =>
      (∏ i ∈ s, (1 + a i / (Real.sqrt n : ℂ) + b i n)) - 1 - A / (Real.sqrt n : ℂ)
    set RL : ℂ := (∑ i ∈ s, L i) + (A ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2
    have hinv_sqrt : Tendsto (fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun n => by simp
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have hmul := tendsto_inv_natCast_complex.mul hih
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [R]
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    have hcomb : Tendsto (fun n : ℕ =>
        (n : ℂ) * b k n + (n : ℂ) * R n + a k * A +
          a k * ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((Real.sqrt n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n)
        atTop (𝓝 (L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0)) := by
      refine (((((hbk.add hih).add tendsto_const_nhds).add
        ((tendsto_const_nhds.mul hinv_sqrt).mul hih)).add
        (hbk.mul (tendsto_const_nhds.mul hinv_sqrt))).add
        (hbk.mul hR0))
    have hlim_eq : L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0 =
        (∑ i ∈ insert k s, L i) +
          ((∑ i ∈ insert k s, a i) ^ 2 - ∑ i ∈ insert k s, (a i) ^ 2) / 2 := by
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk]
      dsimp only [RL, A]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    have hsq0 : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    have hP : ∏ i ∈ s, (1 + a i / ((Real.sqrt n : ℝ) : ℂ) + b i n) =
        1 + A / ((Real.sqrt n : ℝ) : ℂ) + R n := by
      dsimp only [R]; ring
    rw [hP]
    have hdiv : (n : ℂ) * (a k / ((Real.sqrt n : ℝ) : ℂ) * (A / ((Real.sqrt n : ℝ) : ℂ))) =
        a k * A := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)
      rw [div_mul_div_comm, ← sq, hsq, mul_div_cancel₀ _ hn0]
    have h1 : (n : ℂ) * ((1 + a k / ((Real.sqrt n : ℝ) : ℂ) + b k n) *
          (1 + A / ((Real.sqrt n : ℝ) : ℂ) + R n) - 1 -
          (a k + A) / ((Real.sqrt n : ℝ) : ℂ)) =
        (n : ℂ) * b k n + (n : ℂ) * R n +
          (n : ℂ) * (a k / ((Real.sqrt n : ℝ) : ℂ) * (A / ((Real.sqrt n : ℝ) : ℂ))) +
          a k * ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((Real.sqrt n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n := by
      simp only [div_eq_mul_inv]
      ring
    rw [h1, hdiv]

private lemma BB_shift (d : ℕ) (x : Fin d → ℝ) :
    BB d x = ((∑ i : Fin (d + 1), Complex.exp (Complex.I * (yy d x i : ℂ))) /
      ((d + 1 : ℕ) : ℂ)) ^ (d + 1) := by
  unfold BB SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      Complex.exp (Complex.I * (ang d x i : ℂ)) =
        Complex.exp (Complex.I * (mu d x : ℂ)) * Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum : (∑ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      Complex.exp (Complex.I * (mu d x : ℂ)) *
        ∑ i : Fin (d + 1), Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => hshift i
  have hprod : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    have h1 : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
        Complex.exp (∑ i : Fin (d + 1), Complex.I * (ang d x i : ℂ)) := by
      rw [Complex.exp_sum]
    rw [h1, ← Finset.mul_sum, ← Complex.exp_nat_mul]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd]
  rw [hsum, hprod, mul_div_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]

private lemma QQ_shift (d : ℕ) (x : Fin d → ℝ) :
    QQ d x = ∏ i : Fin (d + 1),
      (((∑ j : Fin (d + 1), Complex.exp (Complex.I * (yy d x j : ℂ))) +
        Complex.exp (Complex.I * (yy d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
  unfold QQ SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      Complex.exp (Complex.I * (ang d x i : ℂ)) =
        Complex.exp (Complex.I * (mu d x : ℂ)) * Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum : (∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) =
      Complex.exp (Complex.I * (mu d x : ℂ)) *
        ∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => hshift j
  have hprod : (∏ i : Fin (d + 1), Complex.exp (Complex.I * (ang d x i : ℂ))) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.exp_nat_mul]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd]
  rw [hprod]
  have hnum : (∏ i : Fin (d + 1),
      ((∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) +
        Complex.exp (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) =
      (Complex.exp (Complex.I * (mu d x : ℂ))) ^ (d + 1) *
        ∏ i : Fin (d + 1),
          (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
    have hfac : ∀ i : Fin (d + 1),
        ((∑ j : Fin (d + 1), Complex.exp (Complex.I * (ang d x j : ℂ))) +
          Complex.exp (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ) =
        Complex.exp (Complex.I * (mu d x : ℂ)) *
          (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
      intro i; rw [hsum, hshift i, ← mul_add, mul_div_assoc]
    calc
      _ = ∏ i : Fin (d + 1), (Complex.exp (Complex.I * (mu d x : ℂ)) *
            (((∑ j : Fin (d + 1), Complex.exp (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
              Complex.exp (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ))) :=
          Finset.prod_congr rfl fun i _ => hfac i
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]

private lemma tendsto_BB_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((Real.sqrt n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    Complex.exp (Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let s : ℕ → ℂ := fun n => (∑ i : Fin (d + 1), r i n) / ((d + 1 : ℕ) : ℂ)
  have hs : Tendsto (fun n : ℕ => (n : ℂ) * s n) atTop (𝓝 (-(VV d u : ℂ) / 2)) := by
    have hsum := tendsto_finsetSum univ (fun i _ => hr i)
    have hdiv := hsum.div_const ((d + 1 : ℕ) : ℂ)
    have hlim : (∑ i : Fin (d + 1), ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 1 : ℕ) : ℂ) =
        -(VV d u : ℂ) / 2 := by
      unfold VV
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_natCast, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [s]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hs
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  let w : ℕ → ℂ := fun n => (1 + s n) ^ (d + 1) - 1
  have hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop
      (𝓝 (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ))) := by
    have hgeom : ∀ n : ℕ, (n : ℂ) * w n =
        ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by
      intro n
      dsimp only [w]
      have h := geom_sum_mul (1 + s n) (d + 1)
      have h1 : (1 + s n) - 1 = s n := by ring
      rw [h1] at h
      calc
        (n : ℂ) * ((1 + s n) ^ (d + 1) - 1) = (n : ℂ) * ((∑ j ∈ range (d + 1), (1 + s n) ^ j) * s n) := by
            rw [h]
        _ = ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by ring
    simp_rw [hgeom]
    have hsum1 : Tendsto (fun n : ℕ => ∑ j ∈ range (d + 1), (1 + s n) ^ j) atTop
        (𝓝 ((d + 1 : ℕ) : ℂ)) := by
      have h := tendsto_finsetSum (range (d + 1)) fun j _ =>
        ((tendsto_const_nhds (x := (1 : ℂ))).add hs0).pow j
      simpa using h
    have hmul := hs.mul hsum1
    have hlim : (-(VV d u : ℂ) / 2) * ((d + 1 : ℕ) : ℂ) =
        -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by ring
    rwa [hlim] at hmul
  have hpow := tendsto_pow_sub_one_exp hw
  refine hpow.congr fun n => ?_
  have hBB : BB d ((Real.sqrt n)⁻¹ • u) = 1 + w n := by
    rw [BB_shift]
    dsimp only [w]
    rw [add_sub_cancel]
    congr 1
    have hsum_y : ∑ i : Fin (d + 1), Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) = 0 := by
      have : ∀ i : Fin (d + 1),
          Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) =
            (Complex.I / (Real.sqrt n : ℂ)) * (yy d u i : ℂ) := by
        intro i; push_cast; ring
      simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy, Complex.ofReal_zero, mul_zero]
    have hsum_e : (∑ i : Fin (d + 1), Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) i : ℂ))) =
        ((d + 1 : ℕ) : ℂ) + ∑ i : Fin (d + 1), r i n := by
      have he : ∀ i : Fin (d + 1),
          Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) i : ℂ)) =
            1 + Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) + r i n := by
        intro i
        rw [yy_smul, inv_mul_eq_div]
        dsimp only [r]; ring
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_y, add_zero]
    rw [hsum_e, add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
  rw [hBB]

private lemma tendsto_QQ_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => QQ d ((Real.sqrt n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    Complex.exp (Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let a : Fin (d + 1) → ℂ := fun i => Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)
  let b : Fin (d + 1) → ℕ → ℂ := fun i n =>
    ((∑ j : Fin (d + 1), r j n) + r i n) / ((d + 2 : ℕ) : ℂ)
  let L : Fin (d + 1) → ℂ := fun i =>
    (-(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) + (yy d u i : ℂ) ^ 2)) / (2 * ((d + 2 : ℕ) : ℂ))
  have hb : ∀ i ∈ (univ : Finset (Fin (d + 1))),
      Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) := by
    intro i _
    have hsum := (tendsto_finsetSum univ (fun j _ => hr j)).add (hr i)
    have hdiv := hsum.div_const ((d + 2 : ℕ) : ℂ)
    have hlim : ((∑ j : Fin (d + 1), ((-(yy d u j ^ 2 / 2) : ℝ) : ℂ)) +
        ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 2 : ℕ) : ℂ) = L i := by
      dsimp only [L]
      unfold VV
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hd2 : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_natCast, Finset.sum_neg_distrib, ← Finset.sum_div]
      field_simp [hd1, hd2]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [b]
    rw [← Finset.mul_sum, ← mul_add, mul_div_assoc]
  have hexp_prod := tendsto_finset_prod_expansion (univ : Finset (Fin (d + 1))) a L b hb
  have hsum_a : ∑ i : Fin (d + 1), a i = 0 := by
    dsimp only [a]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy,
      Complex.ofReal_zero, mul_zero, zero_div]
  simp only [hsum_a, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hexp_prod
  have hlim_eq : (∑ i : Fin (d + 1), L i) + (-(∑ i : Fin (d + 1), (a i) ^ 2)) / 2 =
      -(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ) := by
    have hsum_yy2 : ∑ i : Fin (d + 1), (yy d u i : ℂ) ^ 2 = ((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) := by
      unfold VV
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      push_cast
      rw [mul_div_cancel₀ _ hd1]
    have hsumL : ∑ i : Fin (d + 1), L i = -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by
      dsimp only [L]
      rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_yy2]
      have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
      push_cast
      field_simp [hd2]
      ring
    have hsuma2 : ∑ i : Fin (d + 1), (a i) ^ 2 =
        -(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ)) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
      dsimp only [a]
      have hterm : ∀ i : Fin (d + 1),
          (Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)) ^ 2 =
            -((yy d u i : ℂ) ^ 2) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
        intro i; rw [div_pow, mul_pow, Complex.I_sq]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib, hsum_yy2]
    rw [hsumL, hsuma2]
    have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
    push_cast
    field_simp [hd2]
    ring
  rw [hlim_eq] at hexp_prod
  have hpow := tendsto_pow_sub_one_exp hexp_prod
  refine hpow.congr fun n => ?_
  congr 1
  rw [add_sub_cancel, QQ_shift]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsum_y : ∑ j : Fin (d + 1), Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) = 0 := by
    have : ∀ j : Fin (d + 1),
        Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) =
          (Complex.I / (Real.sqrt n : ℂ)) * (yy d u j : ℂ) := by
      intro j; push_cast; ring
    simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_yy, Complex.ofReal_zero, mul_zero]
  have he : ∀ j : Fin (d + 1),
      Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) j : ℂ)) =
        1 + Complex.I * ((yy d u j / Real.sqrt n : ℝ) : ℂ) + r j n := by
    intro j
    rw [yy_smul, inv_mul_eq_div]
    dsimp only [r]; ring
  rw [he i]
  have hsum_e : (∑ j : Fin (d + 1), Complex.exp (Complex.I * (yy d ((Real.sqrt n)⁻¹ • u) j : ℂ))) =
      ((d + 1 : ℕ) : ℂ) + ∑ j : Fin (d + 1), r j n := by
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_y, add_zero]
  rw [hsum_e]
  dsimp only [a, b]
  have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  have hterm_a : Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ) / (Real.sqrt n : ℂ) =
      Complex.I * ((yy d u i / Real.sqrt n : ℝ) : ℂ) / ((d : ℂ) + 2) := by
    push_cast; ring
  rw [hterm_a]
  push_cast
  field_simp [hd2]
  ring

private lemma tendsto_WW_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u))
      atTop (𝓝 (W0 d u)) := by
  have hfac : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      Tendsto (fun n : ℕ => Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i -
        zz d ((Real.sqrt n)⁻¹ • u) j‖) atTop (𝓝 |ang d u i - ang d u j|) := by
    intro i j _
    have h := ((tendsto_sqrt_mul_sin_div (ang d u i - ang d u j)).abs).const_mul (2 : ℝ)
    have hlim : 2 * |(ang d u i - ang d u j) / 2| = |ang d u i - ang d u j| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hlim] at h
    refine h.congr fun n => ?_
    unfold zz
    rw [norm_exp_I_sub_exp_I, ang_smul, ang_smul, ← mul_sub, inv_mul_eq_div, div_div, mul_comm (Real.sqrt n) 2,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
    ring
  have hprod : Tendsto (fun n : ℕ => ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i,
      (Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖))
      atTop (𝓝 (W0 d u)) := by
    unfold W0
    exact tendsto_finsetProd univ fun i _ => tendsto_finsetProd (univ.erase i) fun j hj => hfac i j hj
  refine hprod.congr fun n => ?_
  unfold WW
  have h1 : ∀ i : Fin (d + 1),
      (∏ j ∈ univ.erase i, (Real.sqrt n * ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖)) =
      (Real.sqrt n) ^ d * ∏ j ∈ univ.erase i, ‖zz d ((Real.sqrt n)⁻¹ • u) i - zz d ((Real.sqrt n)⁻¹ • u) j‖ := by
    intro i
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d (d + 1)]

private lemma tendsto_BB_zero (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((Real.sqrt n)⁻¹ • u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmul : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • u) atTop (𝓝 (0 : Fin d → ℝ)) := by
    simpa using hinv.smul_const u
  have hcont : Continuous (BB d) := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hzz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hang i)))
    unfold BB SS ZZ
    refine Continuous.div ?_ (continuous_finsetProd _ fun i _ => hzz i) ?_
    · exact (((continuous_finsetSum _ fun i _ => hzz i).div_const _).pow (d + 1))
    · intro x
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
  have hBB0 : BB d 0 = 1 := by
    unfold BB SS ZZ zz ang
    have h0 : ∀ i : Fin (d + 1), Complex.exp (Complex.I * ((Fin.cases (0 : ℝ) (0 : Fin d → ℝ) i : ℝ) : ℂ)) = 1 := by
      intro i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hd1, one_pow, Finset.prod_const, div_one]
  rw [← hBB0]
  exact hcont.continuousAt.tendsto.comp hsmul

private lemma tendsto_scaled_Jint (d : ℕ) (b : Bool) :
    let α : ℝ := if b then ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 else 1
    Tendsto (fun n : ℕ =>
      (Real.sqrt n) ^ (d * (d + 2)) *
        ∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
          WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)
      atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
  intro α
  let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  let bound : (Fin d → ℝ) → ℝ := fun u => W0 d u * Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2)
  have hbound_int : Integrable bound volume := integrable_W0_exp_sum_sq d (c / 4) (by positivity)
  let F : ℕ → (Fin d → ℝ) → ℝ := fun n u =>
    if n < 2 then 0 else
      Set.indicator {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n}
        (fun u => (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u) *
          (BB d ((Real.sqrt n)⁻¹ • u) *
            (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re) u
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn : n < 2
    · simp only [F, if_pos hn]; exact aestronglyMeasurable_const
    · simp only [F, if_neg hn]
      have hset : MeasurableSet {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} := by
        have : {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} =
            ⋂ i : Fin d, {u : Fin d → ℝ | |u i| ≤ Real.pi * Real.sqrt n} := by
          ext u; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
      have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_ang i)))
      have hcont_WW : Continuous (WW d) :=
        continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hcont_zz i).sub (hcont_zz j)).norm
      have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
      have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
        Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
      have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
      have hcont_BB : Continuous (BB d) :=
        ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
      have hcont_QQ : Continuous (QQ d) :=
        (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
      have hcont_inner : Continuous (fun u : Fin d → ℝ =>
          (Real.sqrt n) ^ ((d + 1) * d) * WW d ((Real.sqrt n)⁻¹ • u) *
            (BB d ((Real.sqrt n)⁻¹ • u) *
              (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re) := by
        have hsc : Continuous (fun u : Fin d → ℝ => (Real.sqrt n)⁻¹ • u) := continuous_const_smul _
        refine (continuous_const.mul (hcont_WW.comp hsc)).mul ?_
        refine Complex.continuous_re.comp ((hcont_BB.comp hsc).mul ?_)
        cases b
        · exact (hcont_BB.comp hsc).pow (n - 1)
        · exact (hcont_QQ.comp hsc).pow (n - 1)
      exact hcont_inner.aestronglyMeasurable.indicator hset
  have hF_bd : ∀ n : ℕ, ∀ᵐ u : Fin d → ℝ ∂volume, ‖F n u‖ ≤ bound u := by
    intro n
    filter_upwards with u
    by_cases hn : n < 2
    · simp only [F, if_pos hn, norm_zero]
      exact mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
    · simp only [F, if_neg hn]
      by_cases hu : ∀ i, |u i| ≤ Real.pi * Real.sqrt n
      · rw [Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu)]
        have hn1 : 1 ≤ n := by omega
        have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
        set x : Fin d → ℝ := (Real.sqrt n)⁻¹ • u
        have hx : ∀ i, |x i| ≤ Real.pi := by
          intro i
          simp only [x, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
          rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
          exact hu i
        have hW : (Real.sqrt n) ^ ((d + 1) * d) * WW d x ≤ W0 d u := by
          calc
            (Real.sqrt n) ^ ((d + 1) * d) * WW d x
              ≤ (Real.sqrt n) ^ ((d + 1) * d) * W0 d x :=
                  mul_le_mul_of_nonneg_left (WW_le_W0 d x) (by positivity)
            _ = (Real.sqrt n) ^ ((d + 1) * d) * (|(Real.sqrt n)⁻¹| ^ ((d + 1) * d) * W0 d u) := by
                  rw [W0_smul]
            _ = W0 d u := by
                  rw [abs_of_pos (inv_pos.mpr hsq_pos), inv_pow, ← mul_assoc,
                    mul_inv_cancel₀ (pow_ne_zero _ hsq_pos.ne'), one_mul]
        have hBQ := norm_BB_and_QQ_le_exp d x hx
        have hbase : ‖if b then QQ d x else BB d x‖ ≤ Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
          cases b
          · exact hBQ.1
          · exact hBQ.2
        have hsum_x : ∑ m : Fin d, (x m) ^ 2 = (∑ m : Fin d, (u m) ^ 2) / (n : ℝ) := by
          have hterm : ∀ m : Fin d, (x m) ^ 2 = (u m) ^ 2 / (n : ℝ) := by
            intro m
            simp only [x, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
              div_eq_inv_mul]
          simp_rw [hterm, ← Finset.sum_div]
        have hre_bd : |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re| ≤
            Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
          calc
            |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re|
              ≤ ‖BB d x * (if b then QQ d x else BB d x) ^ (n - 1)‖ := Complex.abs_re_le_norm _
            _ = ‖BB d x‖ * ‖if b then QQ d x else BB d x‖ ^ (n - 1) := by rw [norm_mul, norm_pow]
            _ ≤ 1 * (Real.exp (-(c / 2) * ∑ m : Fin d, (x m) ^ 2)) ^ (n - 1) :=
                  mul_le_mul (norm_BB_le_one d x)
                    (pow_le_pow_left₀ (norm_nonneg _) hbase (n - 1)) (by positivity) (by norm_num)
            _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ)))) := by
                  rw [one_mul, ← Real.exp_nat_mul, hsum_x]
            _ ≤ Real.exp (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
                  apply Real.exp_le_exp.mpr
                  have hr_nn : 0 ≤ ∑ m : Fin d, (u m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
                  have hhalf : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
                    rw [Nat.cast_sub hn1, Nat.cast_one, le_div_iff₀ (by linarith)]
                    linarith
                  have hlhs : ((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ))) =
                      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (c / 2 * ∑ m : Fin d, (u m) ^ 2) := by ring
                  rw [hlhs]
                  nlinarith [mul_nonneg (show 0 ≤ c / 2 by positivity) hr_nn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (WW_nonneg d x))]
        exact mul_le_mul hW hre_bd (abs_nonneg _) (W0_nonneg d u)
      · rw [Set.indicator_of_notMem (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu), norm_zero]
        exact mul_nonneg (W0_nonneg d u) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ u : Fin d → ℝ ∂volume,
      Tendsto (fun n => F n u) atTop
        (𝓝 (W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
    filter_upwards with u
    have hpow_lim : Tendsto (fun n : ℕ =>
        (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1))
        atTop (𝓝 (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ)))) := by
      cases b
      · simpa [α] using tendsto_BB_scaled d u
      · simpa [α] using tendsto_QQ_scaled d u
    have hre_lim : Tendsto (fun n : ℕ =>
        (BB d ((Real.sqrt n)⁻¹ • u) *
          (if b then QQ d ((Real.sqrt n)⁻¹ • u) else BB d ((Real.sqrt n)⁻¹ • u)) ^ (n - 1)).re)
        atTop (𝓝 (Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
      have hmul := (tendsto_BB_zero d u).mul hpow_lim
      rw [one_mul] at hmul
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hmul
      have hval : (Complex.exp (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ))).re =
          Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u) := by
        have harg : -(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ) =
            ((-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
      rwa [hval] at hre
    have hprod := (tendsto_WW_scaled d u).mul hre_lim
    refine hprod.congr' ?_
    have hev_in : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, |u i| ≤ Real.pi * Real.sqrt n := by
      have hall : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, |u i| ≤ Real.pi * Real.sqrt n := by
        intro i
        have htop : Tendsto (fun n : ℕ => Real.pi * Real.sqrt n) atTop atTop :=
          Tendsto.const_mul_atTop Real.pi_pos
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        exact htop.eventually_ge_atTop |u i|
      exact Filter.eventually_all.mpr hall
    filter_upwards [eventually_ge_atTop 2, hev_in] with n hn hin
    simp only [F, if_neg (show ¬n < 2 by omega),
      Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hin)]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hset_x : MeasurableSet {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
    have : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        ⋂ i : Fin d, {x : Fin d → ℝ | |x i| ≤ Real.pi} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
  have hmeas_g : AEStronglyMeasurable
      (Set.indicator {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}
        (fun x => WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)) volume := by
    have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_ang i)))
    have hcont_WW : Continuous (WW d) :=
      continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hcont_zz i).sub (hcont_zz j)).norm
    have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
    have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
      Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
    have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
    have hcont_BB : Continuous (BB d) :=
      ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
    have hcont_QQ : Continuous (QQ d) :=
      (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
    have hcont_g : Continuous (fun x : Fin d → ℝ =>
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) := by
      refine hcont_WW.mul (Complex.continuous_re.comp (hcont_BB.mul ?_))
      cases b
      · exact hcont_BB.pow (n - 1)
      · exact hcont_QQ.pow (n - 1)
    exact hcont_g.aestronglyMeasurable.indicator hset_x
  rw [← MeasureTheory.integral_indicator hset_x,
    integral_comp_smul_pi d (Real.sqrt n)⁻¹ (inv_pos.mpr hsq_pos) _ hmeas_g]
  have hpow_split : (Real.sqrt n) ^ (d * (d + 2)) * ((Real.sqrt n)⁻¹) ^ d =
      (Real.sqrt n) ^ ((d + 1) * d) := by
    rw [show d * (d + 2) = (d + 1) * d + d by ring, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hsq_pos.ne'), mul_one]
  rw [← mul_assoc, hpow_split, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [F, if_neg (show ¬n < 2 by omega)]
  have hiff : (∀ i : Fin d, |((Real.sqrt n)⁻¹ • u) i| ≤ Real.pi) ↔
      (∀ i : Fin d, |u i| ≤ Real.pi * Real.sqrt n) := by
    refine forall_congr' fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
    rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
  by_cases hu : ∀ i, |u i| ≤ Real.pi * Real.sqrt n
  · rw [Set.indicator_of_mem (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu),
      Set.indicator_of_mem (show ((Real.sqrt n)⁻¹ • u) ∈ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from hiff.mpr hu)]; ring
  · rw [Set.indicator_of_notMem (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * Real.sqrt n} from hu),
      Set.indicator_of_notMem (show ((Real.sqrt n)⁻¹ • u) ∉ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from mt hiff.mp hu),
      mul_zero]

private theorem gaussian_comparison_generic (d : ℕ) :
    let α : ℝ := ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2
    let I (n : ℕ) (b : Bool) : ℝ :=
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) /
        (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d)
    Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt α) ^ (d * (d + 2)))) := by
  intro α I
  have hα_pos : 0 < α := by positivity
  have ht := tendsto_scaled_Jint d true
  have hf := tendsto_scaled_Jint d false
  simp only [↓reduceIte] at ht
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hf
  set C0 : ℝ := ∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * VV d u)
  have hC0_pos : 0 < C0 := integral_W0_exp_VV_pos d (((d + 1 : ℕ) : ℝ) / 2) (by positivity)
  have hC1 : (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)) =
      (1 / (Real.sqrt α) ^ (d * (d + 2))) * C0 := by
    let g : (Fin d → ℝ) → ℝ := fun u =>
      W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)
    have hg_int : Integrable g volume := by
      have : g = fun u => W0 d u * Real.exp (-((((d + 1 : ℕ) : ℝ) / 2 * α)) * VV d u) := by
        ext u; dsimp only [g]; congr 1; congr 1; ring
      rw [this]
      exact integrable_W0_exp_VV d (((d + 1 : ℕ) : ℝ) / 2 * α) (by positivity)
    rw [integral_comp_smul_pi d (Real.sqrt α)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)) g
      hg_int.aestronglyMeasurable]
    have hscale : ∀ v : Fin d → ℝ,
        g ((Real.sqrt α)⁻¹ • v) =
          ((Real.sqrt α)⁻¹) ^ ((d + 1) * d) *
            (W0 d v * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * VV d v)) := by
      intro v
      dsimp only [g]
      rw [W0_smul, VV_smul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hα_pos))]
      simp only [inv_pow, Real.sq_sqrt hα_pos.le]
      have hcancel : -(((d + 1 : ℕ) : ℝ) / 2) * α * (α⁻¹ * VV d v) =
          -(((d + 1 : ℕ) : ℝ) / 2) * VV d v := by
        field_simp [hα_pos.ne']
      rw [hcancel]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← pow_add, show d + (d + 1) * d = d * (d + 2) by ring, inv_pow, one_div]
  change Tendsto _ atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * Real.exp (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) at ht
  rw [hC1] at ht
  have hdiv := ht.div hf hC0_pos.ne'
  rw [mul_div_cancel_right₀ _ hC0_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d) ≠ 0 := by positivity
  have hsq : (Real.sqrt n) ^ (d * (d + 2)) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  dsimp only [I]
  simp only [Pi.div_apply, Bool.false_eq_true, ↓reduceIte]
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hsq]

end GenericGaussian

theorem OMA.solution : OMA.R_oeis_a227599_R1.H2 := by
  have h := gaussian_comparison_generic 7
  have hα : ((7 + 1 : ℕ) * (7 + 3 : ℕ) : ℝ) / ((7 + 2 : ℕ) : ℝ) ^ 2 = (80 / 81 : ℝ) := by norm_num
  have hexp : 7 * (7 + 2) = 63 := by norm_num
  dsimp only at h
  rw [hα, hexp] at h
  unfold OMA.R_oeis_a227599_R1.H2
  refine h.congr' ?_
  filter_upwards with n
  dsimp only [WW, BB, QQ, SS, ZZ, zz, ang]
  norm_num
