import OMAStatements.S_mo_373431
import Mathlib

namespace OMA.S_mo_373431.Helper

open Complex ComplexConjugate Filter

private noncomputable def radius (t : ℝ) : ℝ := Complex.normSq (critZero t)

private lemma radius_eq (t : ℝ) : radius t = 1 / 4 + t ^ 2 := by
  simp [radius, critZero, Complex.normSq_mk]
  ring

private lemma radius_pos (t : ℝ) : 0 < radius t := by
  rw [radius_eq]
  positivity

private lemma radius_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    radius s ≤ radius t := by
  rw [radius_eq, radius_eq]
  linarith [pow_le_pow_left₀ hs hst 2]

private lemma radius_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    radius s < radius t := by
  rw [radius_eq, radius_eq]
  linarith [pow_lt_pow_left₀ hst hs (by decide : (2 : ℕ) ≠ 0)]

private lemma crit_re (t : ℝ) : (critZero t).re = 1 / 2 := rfl
private lemma crit_im (t : ℝ) : (critZero t).im = t := rfl

private lemma one_sub_crit (t : ℝ) : 1 - critZero t = conj (critZero t) := by
  apply Complex.ext <;> norm_num [crit_re, crit_im]

private lemma norm_sq_coords (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  ring

private lemma lehmer_crit (r : ℕ) (t : ℝ) :
    lehmerTerm r (critZero t) = ((2 * ((critZero t)⁻¹ ^ r).re : ℝ) : ℂ) := by
  unfold lehmerTerm
  rw [one_sub_crit, ← map_inv₀, ← map_pow, Complex.add_conj]

private noncomputable def g (r : ℕ) (t : ℝ) : ℝ := (lehmerTerm r (critZero t)).re

private lemma g_eq (r : ℕ) (t : ℝ) : g r t = 2 * ((critZero t)⁻¹ ^ r).re := by
  unfold g
  rw [lehmer_crit, Complex.ofReal_re]

private lemma power_coords (r : ℕ) (t : ℝ) :
    (((critZero t)⁻¹ ^ r).re ^ 2 + ((critZero t)⁻¹ ^ r).im ^ 2) * radius t ^ r = 1 := by
  rw [← norm_sq_coords, map_pow, Complex.normSq_inv, inv_pow]
  change (radius t ^ r)⁻¹ * radius t ^ r = 1
  exact inv_mul_cancel₀ (pow_pos (radius_pos t) r).ne'

private lemma g_upper (r : ℕ) (t : ℝ) : g r t ^ 2 * radius t ^ r ≤ 4 := by
  rw [g_eq]
  have h := power_coords r t
  nlinarith only [h, mul_nonneg (sq_nonneg ((critZero t)⁻¹ ^ r).im)
    (pow_nonneg (radius_pos t).le r)]

private lemma g_lower (r : ℕ) (t : ℝ) :
    2 * t ^ 2 / radius t ≤
      g r t ^ 2 * radius t ^ r + g (r + 1) t ^ 2 * radius t ^ (r + 1) := by
  rw [g_eq, g_eq, pow_succ (critZero t)⁻¹ r, Complex.mul_re, Complex.inv_re,
    Complex.inv_im, crit_re, crit_im, pow_succ (radius t) r]
  change 2 * t ^ 2 / radius t ≤
    (2 * ((critZero t)⁻¹ ^ r).re) ^ 2 * radius t ^ r +
    (2 * (((critZero t)⁻¹ ^ r).re * (1 / 2 / radius t) -
      ((critZero t)⁻¹ ^ r).im * (-t / radius t))) ^ 2 * (radius t ^ r * radius t)
  rw [div_le_iff₀ (radius_pos t)]
  have h := power_coords r t
  have hR := radius_pos t
  have he := radius_eq t
  have hP := pow_nonneg hR.le r
  generalize ((critZero t)⁻¹ ^ r).re = a at *
  generalize ((critZero t)⁻¹ ^ r).im = b at *
  generalize radius t ^ r = P at *
  generalize radius t = R at *
  have hcalc :
      ((2 * a) ^ 2 * P + (2 * (a * (1 / 2 / R) - b * (-t / R))) ^ 2 * (P * R)) * R =
      (2 * a) ^ 2 * P * R + 4 * (a / 2 + b * t) ^ 2 * P := by
    field_simp [hR.ne']
    ring
  rw [hcalc, he]
  nlinarith only [congrArg (fun x : ℝ => 2 * t ^ 2 * x) h,
    mul_nonneg hP (sq_nonneg (a + b * t)), mul_nonneg hP (sq_nonneg (a * t))]

lemma part1 (t : ℝ) (r : ℕ) :
    (lehmerTerm r (critZero t)).im = 0 ∧
    g r t ^ 2 ≤ 4 / radius t ^ r ∧
    g r t ^ 2 * radius t ^ r + g (r + 1) t ^ 2 * radius t ^ (r + 1) ≥
      2 * t ^ 2 / radius t := by
  exact ⟨by rw [lehmer_crit, Complex.ofReal_im],
    (le_div_iff₀ (pow_pos (radius_pos t) r)).2 (g_upper r t), g_lower r t⟩

private lemma sumC_re (k : ℕ) (f : ℕ → ℂ) : (sumC k f).re = sumR k (fun j => (f j).re) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumC, sumR, Complex.add_re, ih]

private lemma sumR_abs_bound (k : ℕ) (f b : ℕ → ℝ) (d : ℝ)
    (h : ∀ j, j < k → |f j| ≤ b j * d) :
    |sumR k f| ≤ sumR k b * d := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    simp only [sumR, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega)))

private lemma term_abs_le (t T : ℝ) (r : ℕ) (hr : 2 ≤ r) (hT : 0 < T)
    (htr : T ≤ radius t) :
    |g r t| ≤ (radius t)⁻¹ * (4 / T ^ (r / 2 - 1)) := by
  set R := radius t
  have hR : 0 < R := radius_pos t
  have hR4 : 1 / 4 ≤ R := by
    change 1 / 4 ≤ radius t
    rw [radius_eq]
    linarith [sq_nonneg t]
  set k := r / 2 - 1 with hk
  have hcases : r = 2 + 2 * k ∨ r = 2 + 2 * k + 1 := by omega
  have hp : R ^ 2 * T ^ (2 * k) ≤ R ^ (2 + 2 * k) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le htr _) (by positivity)
  have he : R ^ (2 + 2 * k) ≤ 4 * R ^ r := by
    rcases hcases with he | ho
    · rw [← he]
      linarith only [pow_nonneg hR.le r]
    · rw [ho, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hR4 (pow_nonneg hR.le (2 + 2 * k))]
  have hsq : g r t ^ 2 ≤ 4 / R ^ r := (part1 t r).2.1
  refine abs_le.2 (abs_le_of_sq_le_sq' (hsq.trans ?_) (by positivity))
  calc
    4 / R ^ r ≤ 16 / (R ^ 2 * T ^ (2 * k)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hp.trans he]
    _ = (R⁻¹ * (4 / T ^ k)) ^ 2 := by
      rw [mul_pow, inv_pow, div_pow, ← pow_mul, mul_comm k 2]
      ring

lemma part2a (M : ℕ) (ts : ℕ → ℝ) (T C : ℝ) (hT : 0 < T)
    (hge : ∀ j, j < M → T ≤ radius (ts j))
    (hsum : sumR M (fun j => (radius (ts j))⁻¹) ≤ C)
    (r : ℕ) (hr : 2 ≤ r) :
    |(sumC M (fun j => lehmerTerm r (critZero (ts j)))).re| ≤ 4 * C / T ^ (r / 2 - 1) := by
  rw [sumC_re]
  calc
    _ ≤ sumR M (fun j => (radius (ts j))⁻¹) * (4 / T ^ (r / 2 - 1)) :=
      sumR_abs_bound M _ _ _ (fun j hj => term_abs_le (ts j) T r hr hT (hge j hj))
    _ ≤ C * (4 / T ^ (r / 2 - 1)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

private lemma tail_sq (j : ℕ) (hj : 2 ≤ j) (T C D : ℝ) (hT : 0 < T)
    (h : |D| ≤ 4 * C / T ^ (j / 2 - 1)) :
    D ^ 2 ≤ (16 * C ^ 2 * (T ^ 2 + T ^ 3)) / T ^ j := by
  set k := j / 2 - 1 with hk
  obtain ⟨d, hd, he⟩ : ∃ d : ℕ, (d = 2 ∨ d = 3) ∧ j = 2 * k + d := by
    refine ⟨j - 2 * k, ?_, ?_⟩ <;> omega
  have hpow : T ^ j = (T ^ k) ^ 2 * T ^ d := by
    rw [← pow_mul, mul_comm k 2, ← pow_add, ← he]
  have hbound : T ^ d ≤ T ^ 2 + T ^ 3 := by
    rcases hd with rfl | rfl <;> linarith only [pow_nonneg hT.le 2, pow_nonneg hT.le 3]
  calc
    D ^ 2 ≤ (4 * C / T ^ k) ^ 2 := by
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ ≤ _ := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), hpow]
      nlinarith only [mul_le_mul_of_nonneg_left hbound
        (mul_nonneg (sq_nonneg (4 * C)) (sq_nonneg (T ^ k)))]

private lemma scaled_bound (j : ℕ) (W V T X q a b : ℝ)
    (hW : 0 < W) (hV : 0 < V) (hT : 0 < T) (hX : 0 ≤ X)
    (hWT : W / T ≤ q) (hWV : W / V ≤ q)
    (hd : (a - b) ^ 2 ≤ X / T ^ j) (hb : b ^ 2 * V ^ j ≤ 4) :
    a ^ 2 * W ^ j ≤ (2 * X + 8) * q ^ j := by
  have hb' := (le_div_iff₀ (pow_pos hV j)).2 hb
  have ha : a ^ 2 ≤ 2 * (X / T ^ j) + 2 * (4 / V ^ j) := by
    nlinarith only [sq_nonneg (a - 2 * b), hd, hb']
  calc
    a ^ 2 * W ^ j ≤ (2 * (X / T ^ j) + 2 * (4 / V ^ j)) * W ^ j :=
      mul_le_mul_of_nonneg_right ha (pow_nonneg hW.le j)
    _ = 2 * X * (W / T) ^ j + 8 * (W / V) ^ j := by rw [div_pow, div_pow]; ring
    _ ≤ 2 * X * q ^ j + 8 * q ^ j :=
      add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hW.le hT.le) hWT _) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hW.le hV.le) hWV _) (by norm_num))
    _ = _ := by ring

lemma part2b (N : ℕ) (ρ : ℕ → ℂ) (t T C y0 e : ℝ)
    (ht : 0 < t) (hρ : ρ N = critZero t) (hT : radius t < T)
    (_ : 0 ≤ C) (hy0 : 0 < y0) (he : 0 < e) :
    ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
      rStar ≤ r →
      |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / T ^ (r / 2 - 1) →
      |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / T ^ ((r + 1) / 2 - 1) →
      ∀ y : ℝ, y0 ≤ y →
        recoveryResidual r N σ ρ (critZero y) = 0 →
        recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
        |y - t| < e := by
  let R := radius t
  let U := radius (t + e)
  let L := radius (max (t - e) 0)
  have hR : 0 < R := radius_pos t
  have hU : 0 < U := radius_pos _
  have hL : 0 < L := radius_pos _
  have hT0 : 0 < T := hR.trans hT
  have hRU : R < U := radius_lt ht.le (by linarith)
  have hLR : L < R := radius_lt (le_max_right _ _) (max_lt (by linarith) ht)
  let q := max (R / T) (max (R / U) (L / R))
  have hqT : R / T ≤ q := le_max_left _ _
  have hqU : R / U ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqL : L / R ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hq0 : 0 ≤ q := (div_nonneg hR.le hT0.le).trans hqT
  have hq1 : q < 1 := max_lt ((div_lt_one hT0).2 hT)
    (max_lt ((div_lt_one hU).2 hRU) ((div_lt_one hR).2 hLR))
  let X := 16 * C ^ 2 * (T ^ 2 + T ^ 3)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let δ := min (2 * t ^ 2 / R) (2 * y0 ^ 2 / R)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hlim : Tendsto (fun j : ℕ => (2 * X + 8) * q ^ j) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * X + 8)
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds (half_pos hδ)))
  refine ⟨max r0 2, ?_⟩
  intro r σ hr hd hd' y hy hy1 hy2
  have hY := radius_pos y
  have hposy : 0 < y := hy0.trans_le hy
  have hr2 : 2 ≤ r := le_of_max_le_right hr
  have hrge : r0 ≤ r := le_of_max_le_left hr
  have diff (j : ℕ) (hj : recoveryResidual j N σ ρ (critZero y) = 0) :
      (σ j - lehmerPartial j (N + 1) ρ).re = g j y - g j t := by
    have hσ : σ j = lehmerPartial j N ρ + lehmerTerm j (critZero y) := sub_eq_zero.1 hj
    have hp : lehmerPartial j (N + 1) ρ = lehmerPartial j N ρ + lehmerTerm j (ρ N) := rfl
    rw [hσ, hp, hρ]
    simp only [Complex.sub_re, Complex.add_re, g]
    ring
  rw [diff r hy1] at hd
  rw [diff (r + 1) hy2] at hd'
  have d1 := tail_sq r hr2 T C _ hT0 hd
  have d2 := tail_sq (r + 1) (by omega) T C _ hT0 hd'
  have e1 := hr0 r hrge
  have e2 := hr0 (r + 1) (by omega)
  change (2 * X + 8) * q ^ r < δ / 2 at e1
  change (2 * X + 8) * q ^ (r + 1) < δ / 2 at e2
  by_contra h
  have h' : e ≤ |y - t| := le_of_not_gt h
  rcases (le_abs.1 h').elim Or.inr Or.inl with hlo | hhi
  · have hyL : radius y ≤ L := radius_mono hposy.le
      ((show y ≤ t - e by linarith).trans (le_max_left _ _))
    have hyR : radius y ≤ R := hyL.trans hLR.le
    have hzT : radius y / T ≤ q :=
      (div_le_div_of_nonneg_right hyR hT0.le).trans hqT
    have hzR : radius y / R ≤ q :=
      (div_le_div_of_nonneg_right hyL hR.le).trans hqL
    have low := g_lower r y
    have hδlo : δ ≤ 2 * y ^ 2 / radius y := by
      apply (min_le_right _ _).trans
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hy 2) (by norm_num)) hR.le).trans
        (div_le_div_of_nonneg_left (by positivity) hY hyR)
    have a1 := scaled_bound r (radius y) R T X q _ _ hY hR hT0 hX hzT hzR d1 (g_upper r t)
    have a2 := scaled_bound (r + 1) (radius y) R T X q _ _ hY hR hT0 hX hzT hzR d2 (g_upper (r + 1) t)
    linarith only [a1, a2, low, hδlo, e1, e2]
  · have hyU : U ≤ radius y := radius_mono (by linarith) (by linarith)
    have hz : R / radius y ≤ q := (div_le_div_of_nonneg_left hR.le hU hyU).trans hqU
    have d1' : (g r t - g r y) ^ 2 ≤ X / T ^ r := by
      rw [← neg_sub, neg_sq]
      exact d1
    have d2' : (g (r + 1) t - g (r + 1) y) ^ 2 ≤ X / T ^ (r + 1) := by
      rw [← neg_sub, neg_sq]
      exact d2
    have a1 := scaled_bound r R (radius y) T X q _ _ hR hY hT0 hX hqT hz d1' (g_upper r y)
    have a2 := scaled_bound (r + 1) R (radius y) T X q _ _ hR hY hT0 hX hqT hz d2' (g_upper (r + 1) y)
    have low := g_lower r t
    have hδhi : δ ≤ 2 * t ^ 2 / R := min_le_left _ _
    linarith only [a1, a2, low, hδhi, e1, e2]

lemma part3 (r : ℕ) (t : ℝ) (_ : 1 ≤ r) (_ : 0 < t) :
    ∃ u : ℝ, t < u ∧ (2 : ℝ) / 3 < (radius t / radius u) ^ r := by
  have hrad : Continuous radius := by
    simp only [show radius = fun x => 1 / 4 + x ^ 2 from funext radius_eq]
    fun_prop
  have hc : Continuous (fun u => (radius t / radius u) ^ r) :=
    (continuous_const.div hrad (fun u => (radius_pos u).ne')).pow r
  have ho : IsOpen {u : ℝ | (2 : ℝ) / 3 < (radius t / radius u) ^ r} :=
    isOpen_lt continuous_const hc
  have ht : t ∈ {u : ℝ | (2 : ℝ) / 3 < (radius t / radius u) ^ r} := by
    change (2 : ℝ) / 3 < (radius t / radius t) ^ r
    rw [div_self (radius_pos t).ne', one_pow]
    norm_num
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ho t ht
  refine ⟨t + d / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show t + d / 2 - t = d / 2 by ring, abs_of_pos (half_pos hd)]
  linarith

private lemma sumC_congr {k : ℕ} {f g : ℕ → ℂ} (h : ∀ j, j < k → f j = g j) :
    sumC k f = sumC k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumC]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private lemma sumC_zero (k : ℕ) : sumC k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumC, add_zero, ih]

private lemma sumC_sub (k : ℕ) (f g : ℕ → ℂ) :
    sumC k (fun j => f j - g j) = sumC k f - sumC k g := by
  induction k with
  | zero => simp [sumC]
  | succ k ih => simp only [sumC, ih]; ring

private lemma sumC_mul_left (k : ℕ) (x : ℂ) (f : ℕ → ℂ) :
    sumC k (fun j => x * f j) = x * sumC k f := by
  induction k with
  | zero => simp [sumC]
  | succ k ih => simp only [sumC, ih, mul_add]

private lemma sumC_add (k : ℕ) (f g : ℕ → ℂ) :
    sumC k (fun j => f j + g j) = sumC k f + sumC k g := by
  induction k with
  | zero => simp [sumC]
  | succ k ih => simp only [sumC, ih]; ring

private lemma sumC_shift (k : ℕ) (f : ℕ → ℂ) :
    sumC (k + 1) f = f 0 + sumC k (fun j => f (j + 1)) := by
  induction k with
  | zero => simp [sumC]
  | succ k ih =>
    change sumC (k + 1) f + f (k + 1) = f 0 + (sumC k (fun j => f (j + 1)) + f (k + 1))
    rw [ih, add_assoc]

private lemma sumC_mulLinearFactor (a : ℂ) (c f : ℕ → ℂ) (m : ℕ) :
    sumC (m + 1) (fun j => f j * mulLinearFactor a c (m - j)) =
      sumC (m + 1) (fun j => f j * c (m - j)) -
        a * sumC m (fun j => f j * c (m - 1 - j)) := by
  simp only [sumC, Nat.sub_self]
  have hs : sumC m (fun j => f j * mulLinearFactor a c (m - j)) =
      sumC m (fun j => f j * c (m - j) - a * (f j * c (m - 1 - j))) := by
    apply sumC_congr
    intro j hj
    have hk : m - j = (m - 1 - j) + 1 := by omega
    rw [hk, mulLinearFactor]
    ring
  rw [show mulLinearFactor a c 0 = c 0 from rfl, hs, sumC_sub, sumC_mul_left]
  ring

private lemma mulLinearFactor_recurrence (a : ℂ) (c S : ℕ → ℂ)
    (hc : ∀ n : ℕ, (n : ℂ) * c n + sumC n (fun j => S (j + 1) * c (n - 1 - j)) = 0) :
    ∀ n : ℕ, (n : ℂ) * mulLinearFactor a c n +
      sumC n (fun j => (S (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (n - 1 - j)) = 0 := by
  intro n
  cases n with
  | zero => simp [sumC]
  | succ m =>
    have h1 : sumC (m + 1) (fun j => S (j + 1) * mulLinearFactor a c (m - j)) =
        -((m + 1 : ℂ) * c (m + 1)) + a * ((m : ℂ) * c m) := by
      rw [sumC_mulLinearFactor]
      have hm1 := hc (m + 1)
      have hm0 := hc m
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hm1
      rw [eq_neg_of_add_eq_zero_right hm1, eq_neg_of_add_eq_zero_right hm0]
      ring
    have h2 : sumC (m + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (m - j)) = a * c m := by
      rw [sumC_mulLinearFactor, sumC_shift]
      have hs : sumC m (fun j => a ^ (j + 1 + 1) * c (m - (j + 1))) =
          sumC m (fun j => a * (a ^ (j + 1) * c (m - 1 - j))) := by
        apply sumC_congr
        intro j _
        rw [show m - (j + 1) = m - 1 - j by omega, pow_succ']
        ring
      rw [hs, sumC_mul_left]
      simp
    have hs : sumC (m + 1) (fun j => (S (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (m - j)) =
        sumC (m + 1) (fun j => S (j + 1) * mulLinearFactor a c (m - j)) +
        sumC (m + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (m - j)) := by
      rw [← sumC_add]
      apply sumC_congr
      intro j _
      rw [add_mul]
    change ((m + 1 : ℕ) : ℂ) * mulLinearFactor a c (m + 1) + sumC (m + 1) _ = 0
    simp only [Nat.add_sub_cancel] at *
    rw [hs, h1, h2, mulLinearFactor]
    push_cast
    ring

lemma part4 (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ) :
    (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0 := by
  induction m generalizing n with
  | zero =>
    have hsum : sumC n (fun j => lehmerPartial (j + 1) 0 ρ * pairProdCoeff 0 ρ (n - 1 - j)) = 0 :=
      (sumC_congr (fun _ _ => by simp [lehmerPartial, sumC])).trans (sumC_zero n)
    rw [hsum, add_zero]
    cases n <;> simp [pairProdCoeff]
  | succ m ih =>
    let S : ℕ → ℂ := fun r => lehmerPartial r m ρ
    let a : ℂ := (ρ m)⁻¹
    let b : ℂ := (1 - ρ m)⁻¹
    have ih1 := mulLinearFactor_recurrence a (pairProdCoeff m ρ) S ih
    have ih2 := mulLinearFactor_recurrence b (mulLinearFactor a (pairProdCoeff m ρ))
      (fun r => S r + a ^ r) ih1 n
    refine Eq.trans (congrArg (fun s : ℂ => (n : ℂ) * pairProdCoeff (m + 1) ρ n + s) ?_) ih2
    apply sumC_congr
    intro j _
    change (lehmerPartial (j + 1) (m + 1) ρ) * pairProdCoeff (m + 1) ρ (n - 1 - j) =
      (S (j + 1) + a ^ (j + 1) + b ^ (j + 1)) *
        mulLinearFactor b (mulLinearFactor a (pairProdCoeff m ρ)) (n - 1 - j)
    have hleh : lehmerPartial (j + 1) (m + 1) ρ = S (j + 1) + a ^ (j + 1) + b ^ (j + 1) := by
      simp only [S, a, b, lehmerPartial, sumC, lehmerTerm]
      ring
    rw [hleh, pairProdCoeff]

lemma part5a (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq (1 - z⁻¹) = 1 ↔ z.re = 1 / 2 := by
  have h : 1 - z⁻¹ = (z - 1) * z⁻¹ := by
    rw [sub_mul, one_mul, mul_inv_cancel₀ hz]
  rw [h, map_mul, Complex.normSq_inv, mul_inv_eq_one₀ (Complex.normSq_pos.2 hz).ne',
    norm_sq_coords, norm_sq_coords]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  constructor <;> intro he <;> linarith only [he]

private lemma keiper_crit (t : ℝ) (n : ℕ) :
    keiperLiTerm n (critZero t) = ((2 - 2 * ((1 - (critZero t)⁻¹) ^ n).re : ℝ) : ℂ) := by
  unfold keiperLiTerm
  have h : 1 - (1 - critZero t)⁻¹ = conj (1 - (critZero t)⁻¹) := by
    rw [one_sub_crit, map_sub, map_one, map_inv₀]
  rw [h, ← map_pow]
  have e (w : ℂ) : (1 - w) + (1 - conj w) = 2 - (w + conj w) := by ring
  rw [e, Complex.add_conj]
  push_cast
  ring

private lemma unit_crit (t : ℝ) : Complex.normSq (1 - (critZero t)⁻¹) = 1 :=
  (part5a (critZero t) (Complex.normSq_pos.1 (radius_pos t))).2 (crit_re t)

private lemma unit_pow (z : ℂ) (hz : Complex.normSq z = 1) (n : ℕ) :
    (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = 1 := by
  rw [← norm_sq_coords, map_pow, hz, one_pow]

lemma part5b (t : ℝ) (n : ℕ) :
    (keiperLiTerm n (critZero t)).im = 0 ∧
    0 ≤ (keiperLiTerm n (critZero t)).re ∧
    (keiperLiTerm n (critZero t)).re ≤ 4 := by
  rw [keiper_crit, Complex.ofReal_im, Complex.ofReal_re]
  set z := (1 - (critZero t)⁻¹) ^ n
  have h := unit_pow _ (unit_crit t) n
  change z.re ^ 2 + z.im ^ 2 = 1 at h
  have hs : z.re ^ 2 ≤ 1 := by linarith only [h, sq_nonneg z.im]
  have ha := abs_le_of_sq_le_sq' (show z.re ^ 2 ≤ (1 : ℝ) ^ 2 by simpa using hs) zero_le_one
  obtain ⟨hl, hu⟩ := ha
  exact ⟨rfl, by linarith only [hu], by linarith only [hl]⟩

private lemma power_re_nonpos (z : ℂ) (hz : Complex.normSq z = 1) (hi : 0 < z.im) :
    ∃ n : ℕ, 1 ≤ n ∧ (z ^ n).re ≤ 0 := by
  by_contra h
  have hp (n : ℕ) (hn : 1 ≤ n) : 0 < (z ^ n).re :=
    lt_of_not_ge (fun hn' => h ⟨n, hn, hn'⟩)
  have hr : 0 < z.re := by simpa only [pow_one] using hp 1 le_rfl
  have hz' := unit_pow z hz 1
  simp only [pow_one] at hz'
  have hr1 : z.re < 1 := by nlinarith only [hz', sq_pos_of_pos hi, hr]
  have hind (n : ℕ) (hn : 1 ≤ n) : 0 < (z ^ n).im ∧ (z ^ n).re ≤ z.re ^ n := by
    induction n, hn using Nat.le_induction with
    | base => simpa only [pow_one] using And.intro hi (le_rfl : z.re ≤ z.re)
    | succ k hk ih =>
      rw [pow_succ z k, Complex.mul_im, Complex.mul_re, pow_succ z.re k]
      exact ⟨add_pos (mul_pos (hp k hk) hi) (mul_pos ih.1 hr),
        (sub_le_self _ (mul_nonneg ih.1.le hi.le)).trans
          (mul_le_mul_of_nonneg_right ih.2 hr.le)⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hi))))
  let n := max N 1
  have hn : 1 ≤ n := le_max_right _ _
  have hn' := hN n (le_max_left N 1)
  change z.re ^ n < min (1 / 2) (z.im / 2) at hn'
  have hnr : (z ^ n).re < 1 / 2 := (hind n hn).2.trans_lt (hn'.trans_le (min_le_left _ _))
  have hnr' : (z ^ n).re < z.im / 2 := (hind n hn).2.trans_lt (hn'.trans_le (min_le_right _ _))
  have hni : 1 / 2 < (z ^ n).im := by
    by_contra hnot
    have hr2 := pow_lt_pow_left₀ hnr (hp n hn).le (by decide : (2 : ℕ) ≠ 0)
    have hi2 := pow_le_pow_left₀ (hind n hn).1.le (le_of_not_gt hnot) 2
    nlinarith only [unit_pow z hz n, hr2, hi2]
  have hnext := hp (n + 1) (by omega)
  rw [pow_succ, Complex.mul_re] at hnext
  nlinarith only [hnext, mul_le_mul_of_nonneg_left hr1.le (hp n hn).le,
    mul_lt_mul_of_pos_right hni hi, hnr']

lemma part5c (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero t)).re := by
  have hi : 0 < (1 - (critZero t)⁻¹).im := by
    rw [Complex.sub_im, Complex.one_im, Complex.inv_im, crit_im, zero_sub, neg_div, neg_neg]
    exact div_pos ht (radius_pos t)
  obtain ⟨n, hn, hp⟩ := power_re_nonpos _ (unit_crit t) hi
  refine ⟨n, hn, ?_⟩
  rw [keiper_crit, Complex.ofReal_re]
  linarith only [hp]

end OMA.S_mo_373431.Helper

open OMA.S_mo_373431.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_373431.main :=
  ⟨part1, part2a, part2b, part3, fun m ρ n _ => part4 m ρ n, ⟨part5a, part5b, part5c⟩⟩
