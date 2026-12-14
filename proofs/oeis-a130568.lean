import OMAStatements.S_oeis_a130568

/-!
Banks and Shparlinski (arXiv:0708.1015, Lemma 3.2) express Beatty membership
as an interval condition modulo one. For the golden ratio, one Fourier
frequency suffices because the interval contains a semicircle in its interior.

The divisor sum for `log n` turns its triangularly weighted Fourier sum into
a sum of weighted geometric progressions indexed by prime powers. Primes
outside the semicircle contribute a negative term proportional to the
Chebyshev sum. Proper prime powers are controlled by the convergence of
the sum of `log p / p^k` for `k ≥ 2`.
-/

open Finset Filter ArithmeticFunction
open scoped Topology

noncomputable section

namespace OMA.BeattyPrimes

private abbrev φ : ℝ := Real.goldenRatio
private def β : ℝ := (2 * φ)⁻¹

private lemma beta_gt : (1 : ℝ) / 4 < β := by
  unfold β
  rw [← one_div, lt_div_iff₀ (by positivity : 0 < 2 * φ)]
  linarith [Real.goldenRatio_lt_two]

private lemma beta_mul : β * (2 * φ) = 1 :=
  inv_mul_cancel₀ (by positivity)

private lemma beta_irrational : Irrational β := by
  unfold β
  exact (Real.goldenRatio_irrational.ratCast_mul (q := 2) (by norm_num)).inv

private def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

private lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  simp [e, Complex.exp_re]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp]

private def primeMass (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private lemma mem_of_near_integer {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    {j : ℤ} (hj : |β * (p : ℝ) - j| ≤ (1 : ℝ) / 4) :
    ∃ n : ℕ, 0 < n ∧ S_oeis_a130568.a n = p := by
  have h := abs_lt.mp (hj.trans_lt beta_gt)
  have hprod := beta_mul
  have hphi : 0 < 2 * φ := by positivity
  have hl := mul_lt_mul_of_pos_right h.1 hphi
  have hu := mul_lt_mul_of_pos_right h.2 hphi
  have hnorm : (β * (p : ℝ) - j) * (2 * φ) = (p : ℝ) - 2 * (j : ℝ) * φ := by
    calc
      _ = (β * (2 * φ)) * (p : ℝ) - 2 * (j : ℝ) * φ := by ring
      _ = _ := by rw [hprod, one_mul]
  rw [neg_mul, hprod, hnorm] at hl
  rw [hprod, hnorm] at hu
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
  have hjR : 0 < (j : ℝ) :=
    pos_of_mul_pos_left (show 0 < (j : ℝ) * (2 * φ) by linarith) hphi.le
  have hjN : (j.toNat : ℝ) = j := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j by exact_mod_cast hjR.le)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp₂.ne'
  have hkR : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  have hjpos : 0 < j.toNat := by exact_mod_cast (show (0 : ℝ) < j.toNat by rwa [hjN])
  refine ⟨j.toNat, hjpos, ?_⟩
  have hfloor : ⌊(j.toNat : ℝ) * φ⌋₊ = k := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [hjN]
    constructor <;> linarith
  change 1 + 2 * ⌊(j.toNat : ℝ) * φ⌋₊ = p
  omega

private lemma cos_le_of_not_mem {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ S_oeis_a130568.a n = p) :
    (e (β * p)).re ≤ 0 := by
  let x := β * (p : ℝ)
  let y := Int.fract x
  have hy : 0 ≤ y := Int.fract_nonneg _
  have hy₁ : y < 1 := Int.fract_lt_one _
  have hlo : (1 : ℝ) / 4 ≤ y := by
    have h' := fun hj => h (mem_of_near_integer hp hp₂ (j := ⌊x⌋) hj)
    change ¬ |y| ≤ (1 : ℝ) / 4 at h'
    rw [abs_of_nonneg hy] at h'
    linarith
  have hhi : y ≤ 1 - (1 : ℝ) / 4 := by
    have h' := fun hj => h (mem_of_near_integer hp hp₂ (j := ⌊x⌋ + 1) hj)
    have he : x - (((⌊x⌋ : ℤ) + 1 : ℤ) : ℝ) = y - 1 := by
      simp only [y, Int.fract, Int.cast_add, Int.cast_one, sub_sub]
    change ¬ |x - (((⌊x⌋ : ℤ) + 1 : ℤ) : ℝ)| ≤ (1 : ℝ) / 4 at h'
    rw [he, abs_of_nonpos (by linarith)] at h'
    linarith
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * y) := by
    rw [show 2 * Real.pi * x = 2 * Real.pi * y + (⌊x⌋ : ℤ) * (2 * Real.pi) by
      unfold y Int.fract; ring, Real.cos_add_int_mul_two_pi]
  rw [e_re, show β * (p : ℝ) = x by rfl, hcos]
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  exact Real.cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [mul_le_mul_of_nonneg_left hlo hπ])
    (by linarith [mul_le_mul_of_nonneg_left hhi hπ])

private lemma sum_primeMass (N : ℕ) :
    ∑ n ∈ Icc 1 N, primeMass n = Chebyshev.theta N := by
  unfold Chebyshev.theta primeMass
  rw [sum_filter, Nat.floor_natCast]
  rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]

private lemma pm_le (n : ℕ) : primeMass n ≤ vonMangoldt n := by
  by_cases hn : n.Prime
  · simp [primeMass, hn, vonMangoldt_apply_prime hn]
  · simp [primeMass, hn, vonMangoldt_nonneg]

private def z : ℂ := e β

private lemma z_pow (d : ℕ) : z ^ d = e (β * d) := by
  rw [z, e, ← Complex.exp_nat_mul, e]
  push_cast
  ring_nf

private lemma norm_z_pow (d : ℕ) : ‖z ^ d‖ = 1 := by rw [z_pow, norm_e]

private lemma z_pow_ne_one {d : ℕ} (hd : 0 < d) : z ^ d ≠ 1 := by
  intro h
  rw [z_pow, e] at h
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h
  apply (irrational_iff_ne_rational β).mp beta_irrational j (d : ℤ) (by exact_mod_cast hd.ne')
  have hi := congrArg Complex.im hj
  push_cast at hi
  simp [Complex.mul_im] at hi
  have hr : β * (d : ℝ) = j := by
    apply mul_left_cancel₀ (a := 2 * Real.pi) (by positivity)
    linarith only [hi]
  push_cast
  exact (eq_div_iff (by positivity : (d : ℝ) ≠ 0)).mpr hr

private lemma geom_bound {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) (k : ℕ) :
    ‖∑ i ∈ range k, w ^ i‖ ≤ 2 / ‖1 - w‖ := by
  rw [geom_sum_eq hne, norm_div, ← norm_neg (1 - w), neg_sub]
  have hk : ‖w ^ k - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖w ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = _ := by simp [norm_pow, hw]; norm_num
  gcongr

private def triangle (w : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range k, ((k : ℂ) - i - 1) * w ^ (i + 1)

private lemma triangle_succ (w : ℂ) (k : ℕ) :
    triangle w (k + 1) = triangle w k + w * ∑ i ∈ range k, w ^ i := by
  unfold triangle
  rw [sum_range_succ, mul_sum, ← sum_add_distrib]
  push_cast
  rw [add_sub_cancel_left, sub_self, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

private lemma triangle_eq {w : ℂ} (hw : w ≠ 1) (k : ℕ) :
    triangle w k = (k : ℂ) * w / (1 - w) - w * (1 - w ^ k) / (1 - w) ^ 2 := by
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
      rw [triangle_succ, ih, geom_sum_eq hw, pow_succ]
      push_cast
      field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hw.symm]
      ring

private lemma one_sub_norm_sq {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - w‖ ^ 2 = 2 * (1 - w.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq w, hw]
  simp
  ring

private lemma re_div_one_sub {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    (w / (1 - w)).re = -1 / 2 := by
  have h₀ : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos : 0 < ‖1 - w‖ ^ 2 := by positivity
  rw [one_sub_norm_sq hw] at hpos
  rw [show w / (1 - w) = (1 - w)⁻¹ - 1 by field_simp; ring,
    Complex.sub_re, Complex.one_re, Complex.inv_re, Complex.normSq_eq_norm_sq,
    one_sub_norm_sq hw, Complex.sub_re, Complex.one_re]
  field_simp [show 1 - w.re ≠ 0 by linarith]
  ring

/-- The real part is a negative linear term plus an error from a geometric sum. -/
private lemma triangle_re_bound {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) (k : ℕ) :
    (triangle w k).re ≤ -(k : ℝ) / 2 + 2 / ‖1 - w‖ ^ 2 := by
  rw [triangle_eq hne, Complex.sub_re, mul_div_assoc, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, re_div_one_sub hw hne]
  have hb : ‖w * (1 - w ^ k) / (1 - w) ^ 2‖ ≤ 2 / ‖1 - w‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, hw, one_mul]
    have ht := norm_sub_le (1 : ℂ) (w ^ k)
    rw [norm_one, norm_pow, hw, one_pow, show (1 : ℝ) + 1 = 2 by norm_num] at ht
    gcongr
  linarith [Complex.abs_re_le_norm (w * (1 - w ^ k) / (1 - w) ^ 2),
    neg_abs_le (w * (1 - w ^ k) / (1 - w) ^ 2).re]

private lemma triangle_re_le {w : ℂ} (hw : ‖w‖ = 1) (hle : w.re ≤ 0) (k : ℕ) :
    (triangle w k).re ≤ 0 := by
  have hne : w ≠ 1 := by rintro rfl; norm_num at hle
  have hden : 2 ≤ ‖1 - w‖ ^ 2 := by rw [one_sub_norm_sq hw]; linarith
  have hbound := triangle_re_bound hw hne k
  have hdiv : 2 / ‖1 - w‖ ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr hden
  match k with
  | 0 => simp [triangle]
  | 1 => simp [triangle]
  | k + 2 =>
      have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
      linarith

private lemma triangle_re_le_neg {w : ℂ} (hw : ‖w‖ = 1) (hle : w.re ≤ 0)
    {k : ℕ} (hk : 4 ≤ k) : (triangle w k).re ≤ -(k : ℝ) / 4 := by
  have hne : w ≠ 1 := by rintro rfl; norm_num at hle
  have hden : 2 ≤ ‖1 - w‖ ^ 2 := by rw [one_sub_norm_sq hw]; linarith
  have hdiv : 2 / ‖1 - w‖ ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr hden
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [triangle_re_bound hw hne k]

private def inner (N d : ℕ) : ℝ :=
  ∑ i ∈ range (N / d), ((N : ℝ) - (d : ℝ) * (i + 1)) * ((z ^ d) ^ (i + 1)).re

/-- A nonintegral cutoff `N / d` interpolates between the adjoining triangular sums. -/
private lemma inner_eq (N d : ℕ) :
    inner N d = ((d : ℝ) - (N % d : ℕ)) * (triangle (z ^ d) (N / d)).re +
      (N % d : ℕ) * (triangle (z ^ d) (N / d + 1)).re := by
  unfold inner triangle
  rw [sum_range_succ, Complex.add_re]
  have hzero : (↑(N / d + 1 : ℕ) - ↑(N / d) - (1 : ℂ)) = 0 := by push_cast; ring
  rw [hzero, zero_mul, Complex.zero_re, add_zero]
  simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im, sub_self, sub_zero, zero_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hN : (d : ℝ) * (N / d : ℕ) + (N % d : ℕ) = (N : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N d)
  push_cast
  linear_combination -hN * ((z ^ d) ^ (i + 1)).re

private def bound (d : ℕ) : ℝ := d * (2 / ‖1 - z ^ d‖ ^ 2)

private lemma bound_nonneg (d : ℕ) : 0 ≤ bound d := by unfold bound; positivity

private lemma inner_le_bound (N : ℕ) {d : ℕ} (hd : 0 < d) : inner N d ≤ bound d := by
  rw [inner_eq, bound]
  have hr : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have h (k : ℕ) : (triangle (z ^ d) k).re ≤ 2 / ‖1 - z ^ d‖ ^ 2 := by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith [triangle_re_bound (norm_z_pow d) (z_pow_ne_one hd) k]
  calc
    _ ≤ ((d : ℝ) - (N % d : ℕ)) * (2 / ‖1 - z ^ d‖ ^ 2) +
        (N % d : ℕ) * (2 / ‖1 - z ^ d‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hr))
        (mul_le_mul_of_nonneg_left (h _) (by positivity))
    _ = _ := by ring

private lemma inner_nonpos (N : ℕ) {d : ℕ} (hd : 0 < d) (h : (z ^ d).re ≤ 0) :
    inner N d ≤ 0 := by
  rw [inner_eq]
  have hr : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
      (triangle_re_le (norm_z_pow d) h _))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (triangle_re_le (norm_z_pow d) h _))

private lemma inner_le_neg {N d : ℕ} (hd : 0 < d) (hNd : 4 * d ≤ N)
    (h : (z ^ d).re ≤ 0) : inner N d ≤ -(N : ℝ) / 8 := by
  rw [inner_eq]
  have hr : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hq : 4 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hNd
  have hq₁ : 4 ≤ N / d + 1 := by omega
  have hN : (N : ℝ) ≤ 2 * ((d : ℝ) * (N / d : ℕ)) := by
    have hdiv := Nat.div_add_mod N d
    have hdq : d ≤ d * (N / d) := by
      simpa using Nat.mul_le_mul_left d (show 1 ≤ N / d by omega)
    have hrem := Nat.mod_lt N hd
    exact_mod_cast (show N ≤ 2 * (d * (N / d)) by omega)
  have htri₁ := triangle_re_le_neg (norm_z_pow d) h hq
  have htri₂ : (triangle (z ^ d) (N / d + 1)).re ≤ -((N / d : ℕ) : ℝ) / 4 := by
    have ht := triangle_re_le_neg (norm_z_pow d) h hq₁
    push_cast at ht
    linarith
  calc
    _ ≤ ((d : ℝ) - (N % d : ℕ)) * (-((N / d : ℕ) : ℝ) / 4) +
        (N % d : ℕ) * (-((N / d : ℕ) : ℝ) / 4) :=
      add_le_add (mul_le_mul_of_nonneg_left htri₁ (sub_nonneg.mpr hr))
        (mul_le_mul_of_nonneg_left htri₂ (by positivity))
    _ = -((d : ℝ) * (N / d : ℕ)) / 4 := by ring
    _ ≤ _ := by linarith

private lemma inner_le_trivial (N : ℕ) {d : ℕ} (hd : 0 < d) :
    inner N d ≤ (N : ℝ) ^ 2 / d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold inner
  calc
    _ ≤ ∑ _ ∈ range (N / d), (N : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hmul : (d : ℝ) * (i + 1) ≤ N := by
        exact_mod_cast ((Nat.mul_le_mul_left d
          (show i + 1 ≤ N / d from Nat.succ_le_of_lt (mem_range.mp hi))).trans (Nat.mul_div_le N d))
      have hnorm := Complex.re_le_norm ((z ^ d) ^ (i + 1))
      rw [norm_pow, norm_z_pow, one_pow] at hnorm
      calc
        _ ≤ ((N : ℝ) - (d : ℝ) * (i + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hmul)
        _ ≤ _ := by rw [mul_one]; exact sub_le_self _ (by positivity)
    _ = (N / d : ℕ) * (N : ℝ) := by simp
    _ ≤ _ := by
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
        rw [le_div_iff₀ hdR, mul_comm]
        exact_mod_cast Nat.mul_div_le N d
      calc
        _ ≤ ((N : ℝ) / d) * (N : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = _ := by ring

private def logSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, Real.log n * (z ^ n).re

private def B : ℝ := 2 / ‖1 - z‖

private lemma B_nonneg : 0 ≤ B := by unfold B; positivity

private lemma logSum_abs (N : ℕ) : |logSum N| ≤ 2 * B * Real.log N := by
  have hnorm : ‖z‖ = 1 := by simpa only [pow_one] using norm_z_pow 1
  have hne : z ≠ 1 := by simpa only [pow_one] using z_pow_ne_one (d := 1) (by decide)
  let g (i : ℕ) := (z ^ i).re
  let f (i : ℕ) := Real.log (i : ℝ)
  have hG (k : ℕ) : |∑ i ∈ range k, g i| ≤ B := by
    rw [show (∑ i ∈ range k, g i) = (∑ i ∈ range k, z ^ i).re by
      simp [g, Complex.re_sum]]
    exact (Complex.abs_re_le_norm _).trans (geom_bound hnorm hne k)
  have hmono (i : ℕ) : 0 ≤ f (i + 1) - f i := by
    by_cases hi : i = 0
    · simp [f, hi]
    · exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by push_cast; linarith))
  have htel : ∑ i ∈ range N, (f (i + 1) - f i) = f N := by
    rw [range_eq_Ico, sum_Ico_sub f (Nat.zero_le N)]
    simp [f]
  have heq : logSum N = ∑ i ∈ range (N + 1), f i • g i := by
    unfold logSum
    rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_eq_sub _ (by omega)]
    simp [f, g, smul_eq_mul]
  rw [heq, sum_range_by_parts f g, Nat.add_sub_cancel]
  simp only [smul_eq_mul]
  calc
    _ ≤ |f N * ∑ i ∈ range (N + 1), g i| +
        |∑ i ∈ range N, (f (i + 1) - f i) * ∑ j ∈ range (i + 1), g j| :=
      abs_sub _ _
    _ ≤ (f N) * B + ∑ i ∈ range N, (f (i + 1) - f i) * B := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg N)]
        exact mul_le_mul_of_nonneg_left (hG _) (Real.log_natCast_nonneg N)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hmono i)]
        exact mul_le_mul_of_nonneg_left (hG _) (hmono i)
    _ = _ := by rw [← sum_mul, htel]; dsimp [f]; ring

private def weightedLogSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((N : ℝ) - n) * Real.log n * (z ^ n).re

private lemma weightedLogSum_eq_sum (N : ℕ) :
    weightedLogSum N = ∑ k ∈ range N, logSum k := by
  unfold weightedLogSum logSum
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ _ ∈ (range N).filter (fun k => n ≤ k),
        Real.log n * (z ^ n).re := by
      refine sum_congr rfl fun n hn => ?_
      rw [show (range N).filter (fun k => n ≤ k) = Ico n N by ext; simp [and_comm],
        sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (mem_Icc.mp hn).2]
      ring
    _ = ∑ k ∈ range N, ∑ n ∈ (Icc 1 N).filter (fun n => n ≤ k),
        Real.log n * (z ^ n).re := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      congr 1
      ext n
      simp only [mem_filter, mem_Icc]
      have := mem_range.mp hk
      omega

private lemma weightedLogSum_abs (N : ℕ) :
    |weightedLogSum N| ≤ 2 * B * (N : ℝ) * Real.log N := by
  rw [weightedLogSum_eq_sum]
  calc
    _ ≤ ∑ k ∈ range N, |logSum k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range N, 2 * B * Real.log N := by
      refine sum_le_sum fun k hk => (logSum_abs k).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity [B_nonneg])
      by_cases hk₀ : k = 0
      · simpa [hk₀] using Real.log_natCast_nonneg N
      · exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hk).le)
    _ = _ := by simp; ring

private lemma inner_reindex (N : ℕ) {d : ℕ} (hd : 0 < d) :
    inner N d =
      ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), ((N : ℝ) - n) * (z ^ n).re := by
  unfold inner
  refine sum_bij (fun i _ => d * (i + 1)) ?_ ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.succ_pos i), ?_⟩, dvd_mul_right _ _⟩
    exact (Nat.mul_le_mul_left d (Nat.succ_le_of_lt (mem_range.mp hi))).trans (Nat.mul_div_le N d)
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd he)
  · intro n hn
    obtain ⟨hn', k, rfl⟩ := mem_filter.mp hn
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hn'
    have hle : k ≤ N / d :=
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using (mem_Icc.mp hn').2)
    refine ⟨k - 1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
  · intro i _
    rw [pow_mul]
    push_cast
    rfl

/-- Expand `log n` as a sum of von Mangoldt weights over divisors. -/
private lemma weightedLogSum_divisor (N : ℕ) :
    weightedLogSum N = ∑ d ∈ Icc 1 N, vonMangoldt d * inner N d := by
  unfold weightedLogSum
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ n),
        vonMangoldt d * (((N : ℝ) - n) * (z ^ n).re) := by
      refine sum_congr rfl fun n hn => ?_
      have hn' := mem_Icc.mp hn
      have hset : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · exact fun h => ⟨h.2, by omega⟩
        · rintro ⟨hd, _⟩
          have hnpos : 0 < n := by omega
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hn'.2⟩, hd⟩
      rw [hset, ← sum_mul, vonMangoldt_sum]
      ring
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n),
        vonMangoldt d * (((N : ℝ) - n) * (z ^ n).re) := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum, ← inner_reindex N (mem_Icc.mp hd).1]

private def powerWeight (n : ℕ) : ℝ := (vonMangoldt n - primeMass n) / (n : ℝ)

private lemma powerWeight_nonneg (n : ℕ) : 0 ≤ powerWeight n :=
  div_nonneg (sub_nonneg.mpr (pm_le n)) (Nat.cast_nonneg n)

private lemma powerWeight_prime {p : ℕ} (hp : p.Prime) : powerWeight p = 0 := by
  simp [powerWeight, primeMass, hp, vonMangoldt_apply_prime hp]

private lemma summable_log_div_sq : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  have hg := (Real.summable_one_div_nat_rpow (p := 3 / 2)).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hg.mul_left 2)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnR]
    norm_num
  calc
    _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Real.log_le_rpow_div hnR.le (by norm_num)) (by positivity)
    _ = _ := by rw [← hprod]; field_simp

private lemma summable_powerWeight : Summable powerWeight := by
  let P := {p : ℕ // p.Prime}
  let g (x : P × ℕ) : ℕ := (x.1 : ℕ) ^ (x.2 + 2)
  have hg : Function.Injective g := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨hp, hi⟩ := p.property.pow_inj' q.property (by omega : i + 2 ≠ 0)
      (by omega : j + 2 ≠ 0) h
    exact Prod.ext (Subtype.ext hp) (by omega)
  have hzero : ∀ n ∉ Set.range g, powerWeight n = 0 := by
    intro n hn
    by_cases hp : n.Prime
    · exact powerWeight_prime hp
    by_cases hpow : IsPrimePow n
    · obtain ⟨p, k, hp', hk, rfl⟩ := hpow
      have hk₂ : 2 ≤ k := by
        by_contra! h
        have : k = 1 := by omega
        exact hp (by simpa [this] using hp'.nat_prime)
      exact (hn ⟨(⟨p, hp'.nat_prime⟩, k - 2), by simp [g, Nat.sub_add_cancel hk₂]⟩).elim
    · simp [powerWeight, primeMass, hp, vonMangoldt_eq_zero_iff.mpr hpow]
  refine (hg.summable_iff hzero).mp ?_
  let f (p : P) := Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2
  have hf : Summable f := summable_log_div_sq.comp_injective Subtype.val_injective
  have hh : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable (fun x : P × ℕ => f x.1 * (1 / 2 : ℝ) ^ x.2) := by
    refine (summable_prod_of_nonneg (fun x => by dsimp [f]; positivity)).mpr
      ⟨fun p => hh.mul_left (f p), ?_⟩
    simp only [tsum_mul_left]
    exact hf.mul_right _
  refine Summable.of_nonneg_of_le (fun x => powerWeight_nonneg (g x)) (fun x => ?_) hdom
  rcases x with ⟨p, k⟩
  have hnp : ¬ Nat.Prime (g (p, k)) := by
    intro hp
    have he : (p : ℕ) ^ (k + 2) = (g (p, k)) ^ 1 := by simp [g]
    have hh := p.property.pow_inj' hp (by omega : k + 2 ≠ 0) (by decide : 1 ≠ 0) he
    omega
  change powerWeight (g (p, k)) ≤ f p * (1 / 2 : ℝ) ^ k
  rw [powerWeight, primeMass, if_neg hnp, sub_zero]
  change vonMangoldt ((p : ℕ) ^ (k + 2)) / ↑((p : ℕ) ^ (k + 2)) ≤ _
  rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime p.property, Nat.cast_pow]
  have hpR : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  have hcast : 0 < ((p : ℕ) : ℝ) := by linarith
  calc
    _ = f p * (1 / ((p : ℕ) : ℝ)) ^ k := by unfold f; rw [pow_add, div_pow, one_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
      exact pow_le_pow_left₀ (by positivity) ((one_div_le_one_div hcast (by norm_num)).mpr hpR) k

private lemma powerWeight_tail {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ M ≥ K, ∀ N, (∑ d ∈ Ioc M N, powerWeight d) ≤ ε := by
  have hsmall : ∀ᶠ L : ℕ in atTop, (∑' i : ℕ, powerWeight (i + L)) < ε :=
    (tendsto_sum_nat_add powerWeight).eventually (gt_mem_nhds hε)
  obtain ⟨L, hL, hLε⟩ := ((eventually_ge_atTop (K + 1)).and hsmall).exists
  let M := L - 1
  have hML : M + 1 = L := by dsimp [M]; omega
  refine ⟨M, by dsimp [M]; omega, fun N => ?_⟩
  have hs : Summable (fun i : ℕ => powerWeight (i + L)) :=
    (summable_nat_add_iff L).mpr summable_powerWeight
  calc
    ∑ d ∈ Ioc M N, powerWeight d = ∑ i ∈ range (N - M), powerWeight (i + L) := by
      symm
      refine sum_bij (fun i _ => i + L) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        have := mem_range.mp hi
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ he
        omega
      · intro d hd
        have := mem_Ioc.mp hd
        exact ⟨d - L, mem_range.mpr (by omega), by omega⟩
    _ ≤ ∑' i : ℕ, powerWeight (i + L) := hs.sum_le_tsum _ (fun i _ => powerWeight_nonneg _)
    _ ≤ ε := hLε.le

private lemma log_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log N ≤ ε * (N : ℝ) := by
  have h := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound hε)
  filter_upwards [h] with N hN
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg N),
    abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] using hN

private lemma weightedLogSum_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |weightedLogSum N| ≤ ε * (N : ℝ) ^ 2 := by
  have hB : 0 < 2 * B + 1 := by linarith [B_nonneg]
  filter_upwards [log_small (div_pos hε hB)] with N hN
  have hlog := Real.log_natCast_nonneg N
  calc
    _ ≤ 2 * B * (N : ℝ) * Real.log N := weightedLogSum_abs N
    _ ≤ (2 * B + 1) * (N : ℝ) * Real.log N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) hlog
    _ ≤ (2 * B + 1) * (N : ℝ) * ((ε / (2 * B + 1)) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by field_simp

private lemma theta_linear :
    ∀ᶠ N : ℕ in atTop, (Real.log 2 / 2) * (N : ℝ) ≤ Chebyshev.theta N := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < Real.log 2 / 8 := by positivity
  have hroot := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hε)
  filter_upwards [log_small hε, hroot, eventually_ge_atTop (8 : ℕ)] with N h₁ h₂ hN
  have hN₀ : (0 : ℝ) ≤ N := by positivity
  have hNR : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h₂' : Real.log N ≤ (Real.log 2 / 8) * Real.sqrt N := by
    simpa only [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg N),
      abs_of_nonneg (Real.rpow_nonneg hN₀ (1 / 2))] using h₂
  have hlog : Real.log ((N : ℝ) + 1) ≤ (Real.log 2 / 4) * N := by
    have h : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + Real.log N := by
      rw [← Real.log_mul (by norm_num) (show (N : ℝ) ≠ 0 by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h' := mul_le_mul_of_nonneg_left hNR hε.le
    linarith
  have hrootlog : 2 * Real.sqrt N * Real.log N ≤ (Real.log 2 / 4) * N := by
    calc
      _ ≤ 2 * Real.sqrt N * ((Real.log 2 / 8) * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left h₂' (by positivity)
      _ = (Real.log 2 / 4) * (Real.sqrt N) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hN₀]
  linarith [Chebyshev.theta_ge N]

private lemma sum_Icc_split (f : ℕ → ℝ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ d ∈ Icc 1 N, f d = (∑ d ∈ Icc 1 M, f d) + ∑ d ∈ Ioc M N, f d := by
  have h₁ (n : ℕ) : Icc 1 n = Ico 1 (n + 1) := by ext; simp
  have h₂ : Ioc M N = Ico (M + 1) (N + 1) := by ext; simp
  rw [h₁, h₁, h₂, sum_Ico_consecutive f (by omega) (by omega)]

private def smallTerms (M : ℕ) : ℝ := ∑ d ∈ Icc 1 M, vonMangoldt d * bound d

private lemma smallTerms_nonneg (M : ℕ) : 0 ≤ smallTerms M :=
  sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (bound_nonneg d)

private lemma weightedLogSum_upper {M X : ℕ} (hM : 1 ≤ M) (hMX : M ≤ X)
    (hprime : ∀ p > M, p.Prime → (z ^ p).re ≤ 0) :
    weightedLogSum (4 * X) ≤ smallTerms M -
      ((4 * X : ℕ) : ℝ) / 8 * (Chebyshev.theta X - Chebyshev.theta M) +
      ((4 * X : ℕ) : ℝ) ^ 2 * ∑ d ∈ Ioc M (4 * X), powerWeight d := by
  let N := 4 * X
  have hXN : X ≤ N := by dsimp [N]; omega
  change weightedLogSum N ≤ smallTerms M -
    (N : ℝ) / 8 * (Chebyshev.theta X - Chebyshev.theta M) +
    (N : ℝ) ^ 2 * ∑ d ∈ Ioc M N, powerWeight d
  rw [weightedLogSum_divisor, sum_Icc_split _ hM (hMX.trans hXN)]
  have hs : ∑ d ∈ Icc 1 M, vonMangoldt d * inner N d ≤ smallTerms M :=
    sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (inner_le_bound N (mem_Icc.mp hd).1) vonMangoldt_nonneg
  have ht : ∑ d ∈ Ioc M N, vonMangoldt d * inner N d ≤
      ∑ d ∈ Ioc M N, ((if d ≤ X then -((N : ℝ) / 8) * primeMass d else 0) +
        (N : ℝ) ^ 2 * powerWeight d) := by
    refine sum_le_sum fun d hd => ?_
    have hdpos : 0 < d := lt_of_le_of_lt (by omega) (mem_Ioc.mp hd).1
    by_cases hp : d.Prime
    · have hpz := hprime d (mem_Ioc.mp hd).1 hp
      have hlog := Real.log_natCast_nonneg d
      simp only [powerWeight_prime hp, mul_zero, add_zero, primeMass, if_pos hp,
        vonMangoldt_apply_prime hp]
      split_ifs with hdx
      · rw [mul_comm (-((N : ℝ) / 8))]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [neg_div] using inner_le_neg hdpos (Nat.mul_le_mul_left 4 hdx) hpz) hlog
      · exact mul_nonpos_of_nonneg_of_nonpos hlog (inner_nonpos N hdpos hpz)
    · simp only [powerWeight, primeMass, if_neg hp, sub_zero, mul_zero, ite_self, zero_add]
      calc
        _ ≤ vonMangoldt d * ((N : ℝ) ^ 2 / d) :=
          mul_le_mul_of_nonneg_left (inner_le_trivial N hdpos) vonMangoldt_nonneg
        _ = _ := by ring
  have hcut : (Ioc M N).filter (fun d => d ≤ X) = Ioc M X := by
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  have hsum : ∑ d ∈ Ioc M X, primeMass d = Chebyshev.theta X - Chebyshev.theta M := by
    have h := sum_Icc_split primeMass hM hMX
    rw [sum_primeMass, sum_primeMass] at h
    linarith
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, hcut, ← mul_sum, hsum] at ht
  linarith

private theorem infinitude :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 0 < n ∧ S_oeis_a130568.a n = p}.Infinite := by
  by_contra h
  obtain ⟨K, hK⟩ := (Set.not_infinite.mp h).bddAbove
  let κ : ℝ := Real.log 2 / 2
  have hκ : 0 < κ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let ε : ℝ := κ / 128
  have hε : 0 < ε := div_pos hκ (by norm_num)
  obtain ⟨M, hM, htail⟩ := powerWeight_tail hε (max K 2)
  have hprime (p : ℕ) (hpM : M < p) (hp : p.Prime) : (z ^ p).re ≤ 0 := by
    rw [z_pow]
    apply cos_le_of_not_mem hp (by omega)
    intro hpseq
    have hpK := hK (show p ∈ {p : ℕ | p.Prime ∧ ∃ n : ℕ, 0 < n ∧ S_oeis_a130568.a n = p}
      from ⟨hp, hpseq⟩)
    have hKM : K ≤ M := (le_max_left K 2).trans hM
    exact (not_lt_of_ge (hpK.trans hKM)) hpM
  have hM₁ : 1 ≤ M := by omega
  let C := smallTerms M
  have hC : 0 ≤ C := smallTerms_nonneg M
  obtain ⟨A, hA⟩ := exists_nat_ge ((C + Chebyshev.theta M) / (κ / 8))
  obtain ⟨D, hD⟩ := eventually_atTop.mp (weightedLogSum_small hε)
  have havail : ∀ᶠ X : ℕ in atTop, M ≤ X ∧ A ≤ X ∧ D ≤ X ∧
      κ * (X : ℝ) ≤ Chebyshev.theta X :=
    (eventually_ge_atTop M).and ((eventually_ge_atTop A).and
      ((eventually_ge_atTop D).and theta_linear))
  obtain ⟨X, hMX, hAX, hDX, hθ⟩ := havail.exists
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (hM₁.trans hMX)
  have hX₀ : (0 : ℝ) < X := by linarith
  have hAC : C + Chebyshev.theta M ≤ κ / 8 * (X : ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < κ / 8)).mp
    exact hA.trans (Nat.cast_le.mpr hAX)
  have hfixed : C + ((4 * X : ℕ) : ℝ) / 8 * Chebyshev.theta M ≤ κ / 8 * (X : ℝ) ^ 2 := by
    calc
      _ ≤ (X : ℝ) * (C + Chebyshev.theta M) := by
        have h₁ := mul_le_mul_of_nonneg_right hX₁ hC
        have h₂ := mul_le_mul_of_nonneg_right (show (X : ℝ) / 2 ≤ X by linarith)
          (Chebyshev.theta_nonneg M)
        push_cast
        linarith
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hAC hX₀.le]
  have hup := weightedLogSum_upper hM₁ hMX hprime
  change weightedLogSum (4 * X) ≤ C - _ + _ at hup
  have hErr := mul_le_mul_of_nonneg_left (htail (4 * X)) (sq_nonneg ((4 * X : ℕ) : ℝ))
  have hMain := mul_le_mul_of_nonneg_left hθ
    (show (0 : ℝ) ≤ ((4 * X : ℕ) : ℝ) / 8 by positivity)
  have hlo := (neg_le_neg (hD (4 * X) (by omega))).trans (neg_abs_le (weightedLogSum (4 * X)))
  push_cast at hup hErr hMain hlo hfixed
  dsimp [ε] at hErr hlo
  nlinarith only [hup, hErr, hMain, hlo, hfixed, mul_pos hκ (sq_pos_of_pos hX₀)]

end OMA.BeattyPrimes

theorem OMA.solution : type_of% @OMA.S_oeis_a130568.main := by
  exact OMA.BeattyPrimes.infinitude
