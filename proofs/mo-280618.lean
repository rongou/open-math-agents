import OMAStatements.S_mo_280618

/-
Crux. For all f, W, G, F : ℝ → ℝ, assume W and F are continuous on [0,1/2].
For every r in (0,1/2], W has derivative G(r), F has derivative f(r)G(r),
and |G(r)| ≤ 4/r. For every r in [0,1/2], |W(r)| ≤ r² and |f(r)| ≤ 6r³.
For every r,s in [0,1/2], |f(r)-f(s)| ≤ 30|r-s|. Then for all u,v,z
with 0 ≤ u ≤ z ≤ v ≤ 1/2,
|f(z)(W(v)-W(u))-(F(v)-F(u))| ≤ 500(v-u)√(v-u).
-/

open Set MeasureTheory
open OMA.S_mo_280618

private abbrev J := Icc (0 : ℝ) (1 / 2)

private lemma increment_bound {f g : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt f (g r) r)
    (hg : ∀ r ∈ Ioo a b, |g r| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f g h hf hd
  have he' : f b - f a = g r * (b - a) :=
    (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he |>.symm
  rw [he', abs_mul, abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (hg r hr) (sub_nonneg.mpr h.le)

private lemma tagged_defect (f W G F : ℝ → ℝ)
    (hW : ContinuousOn W J) (hF : ContinuousOn F J)
    (hdW : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), HasDerivAt W (G r) r)
    (hdF : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), HasDerivAt F (f r * G r) r)
    (hG : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), |G r| ≤ 4 / r)
    (hWb : ∀ r ∈ J, |W r| ≤ r ^ 2)
    (hfb : ∀ r ∈ J, |f r| ≤ 6 * r ^ 3)
    (hfl : ∀ r ∈ J, ∀ s ∈ J, |f r - f s| ≤ 30 * |r - s|)
    {u v z : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) (hv : v ≤ 1 / 2) :
    |f z * (W v - W u) - (F v - F u)| ≤ 500 * (v - u) * √(v - u) := by
  have huv := huz.trans hzv
  let h := v - u
  let a := √h
  have hh : 0 ≤ h := sub_nonneg.mpr huv
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = h := Real.sq_sqrt hh
  have ha1 : a ≤ 1 := by
    dsimp [a]
    simpa using Real.sqrt_le_sqrt (show h ≤ 1 by dsimp [h]; linarith)
  have hh_le_a : h ≤ a := by
    rw [← ha2]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hz0 := hu.trans huz
  have hv0 := hu.trans huv
  have hzu : z ∈ J := ⟨hz0, hzv.trans hv⟩
  have huu : u ∈ J := ⟨hu, huv.trans hv⟩
  have hvv : v ∈ J := ⟨hu.trans huv, hv⟩
  have hsub : Icc u v ⊆ J := fun _ hr => ⟨hu.trans hr.1, hr.2.trans hv⟩
  have hrj : ∀ r ∈ Ioo u v, r ∈ Ioc (0 : ℝ) (1 / 2) :=
    fun _ hr => ⟨hu.trans_lt hr.1, hr.2.le.trans hv⟩
  change _ ≤ 500 * h * a
  by_cases hua : u ≤ a
  · have hv2 : v ≤ 2 * a := by dsimp [h] at hh_le_a; linarith
    have hFinc : |F v - F u| ≤ 24 * v ^ 2 * h :=
      increment_bound huv (hF.mono hsub) (fun r hr => hdF r (hrj r hr)) (by
        intro r hr
        have hr0 := (hrj r hr).1
        have hrJ : r ∈ J := ⟨hr0.le, (hrj r hr).2⟩
        calc
          |f r * G r| = |f r| * |G r| := abs_mul _ _
          _ ≤ (6 * r ^ 3) * (4 / r) := by gcongr; exacts [hfb r hrJ, hG r (hrj r hr)]
          _ = 24 * r ^ 2 := by field_simp; ring
          _ ≤ 24 * v ^ 2 := by gcongr; exact hr.2.le)
    have hWinc : |W v - W u| ≤ 2 * v ^ 2 := calc
      _ ≤ |W v| + |W u| := abs_sub _ _
      _ ≤ v ^ 2 + u ^ 2 := add_le_add (hWb v hvv) (hWb u huu)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v + u by linarith)]
    have hfz : |f z| ≤ 6 * v ^ 3 :=
      (hfb z hzu).trans (by gcongr)
    calc
      _ ≤ |f z * (W v - W u)| + |F v - F u| := abs_sub _ _
      _ ≤ (6 * v ^ 3) * (2 * v ^ 2) + 24 * v ^ 2 * h := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hfz hWinc (abs_nonneg _) (by positivity)) hFinc
      _ ≤ (6 * (2 * a) ^ 3) * (2 * (2 * a) ^ 2) + 24 * (2 * a) ^ 2 * h := by
        gcongr <;> positivity
      _ = 384 * (a ^ 2 * h * a) + 96 * (h * h) := by rw [← ha2]; ring
      _ ≤ _ := by
        have h1 : a ^ 2 * h * a ≤ h * a := by
          have : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right this (show 0 ≤ h * a by positivity)
        have h2 := mul_le_mul_of_nonneg_left hh_le_a hh
        nlinarith [mul_nonneg hh ha]
  · have hua' : a < u := lt_of_not_ge hua
    have hu' : 0 < u := ha.trans_lt hua'
    let E := fun r => f z * W r - F r
    have hEc : ContinuousOn E (Icc u v) :=
      ((hW.mono hsub).const_mul (f z)).sub (hF.mono hsub)
    have hEd (r : ℝ) (hr : r ∈ Ioo u v) : HasDerivAt E ((f z - f r) * G r) r := by
      rw [sub_mul]
      exact ((hdW r (hrj r hr)).const_mul (f z)).sub (hdF r (hrj r hr))
    have hE := increment_bound (M := 120 * a) huv hEc hEd
      (by
        intro r hr
        have hr0 := (hrj r hr).1
        have hrJ : r ∈ J := ⟨hr0.le, (hrj r hr).2⟩
        have hzr : |z - r| ≤ h := by
          dsimp [h]
          exact abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have har : a ≤ r := hua'.le.trans hr.1.le
        rw [abs_mul]
        calc
          _ ≤ (30 * h) * (4 / r) := by
            apply mul_le_mul _ (hG r (hrj r hr)) (abs_nonneg _) (by positivity)
            exact (hfl z hzu r hrJ).trans (by gcongr)
          _ ≤ 120 * a := by
            rw [show 30 * h * (4 / r) = 120 * h / r by ring]
            apply (div_le_iff₀ hr0).2
            rw [← ha2]
            nlinarith [mul_nonneg ha (sub_nonneg.mpr (hua'.le.trans hr.1.le))])
    rw [show f z * (W v - W u) - (F v - F u) = E v - E u by dsimp [E]; ring]
    exact hE.trans (by nlinarith [mul_nonneg hh ha])

private lemma young_of_defect {f W F : ℝ → ℝ}
    (hF0 : F 0 = 0)
    (hdef : ∀ {u v z : ℝ}, 0 ≤ u → u ≤ z → z ≤ v → v ≤ 1 / 2 →
      |f z * (W v - W u) - (F v - F u)| ≤ 500 * (v - u) * √(v - u))
    {t : ℝ} (ht : t ∈ J) : HasYoungIntegral f W t (F t) := by
  intro ε hε
  let a := ε / 1000
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a ^ 2, by positivity, ?_⟩
  intro n p tag hp0 hpn hp
  have hm : Monotone (fun i : ℕ => p (min i n)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · simp only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      exact (hp i hi).1.trans (hp i hi).2.1
    · have hn := Nat.le_of_not_gt hi
      simp only [min_eq_right hn, min_eq_right (hn.trans (Nat.le_succ i))]
      exact le_rfl
  have hp' (i : ℕ) (hi : i ≤ n) : p i ∈ Icc 0 t := by
    have hlo := hm (Nat.zero_le i)
    have hhi := hm hi
    simp only [min_eq_left hi, min_self, min_eq_left (Nat.zero_le n), hp0, hpn] at hlo hhi
    exact ⟨hlo, hhi⟩
  let A := fun i : ℕ => f (tag i) * (W (p (i + 1)) - W (p i))
  let B := fun i : ℕ => F (p (i + 1)) - F (p i)
  have hB : ∑ i ∈ Finset.range n, B i = F t := by
    dsimp [B]
    rw [Finset.sum_range_sub (fun i => F (p i)), hp0, hpn, hF0, sub_zero]
  change |(∑ i ∈ Finset.range n, A i) - F t| < ε
  rw [← hB, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |A i - B i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (500 * a) * (p (i + 1) - p i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨h1, h2, h3⟩ := hp i hi'
      have hstep := sub_nonneg.mpr (h1.trans h2)
      have hsqrt : √(p (i + 1) - p i) ≤ a := by
        have hsqrt := Real.sqrt_le_sqrt h3.le
        rwa [Real.sqrt_sq ha.le] at hsqrt
      refine (hdef (hp' i hi'.le).1 h1 h2 ((hp' (i+1) hi').2.trans ht.2)).trans ?_
      calc
        _ ≤ 500 * (p (i + 1) - p i) * a :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = _ := by ring
    _ = 500 * a * t := by rw [← Finset.mul_sum, Finset.sum_range_sub, hp0, hpn, sub_zero]
    _ < ε := by
      have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
      have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 500 * a by positivity)
      dsimp [a] at this ⊢
      linarith

private noncomputable def phase (t : ℝ) : ℝ := (t ^ 2)⁻¹
private noncomputable def oscS (t : ℝ) : ℝ := Real.sin (phase t)
private noncomputable def oscC (t : ℝ) : ℝ := Real.cos (phase t)
private noncomputable def driver (t : ℝ) : ℝ := t ^ 2 * oscC t
private noncomputable def driver' (t : ℝ) : ℝ := 2 * t * oscC t + 2 / t * oscS t
private noncomputable def amplitude (t : ℝ) : ℝ := 6 * max 0 (t ^ 3) * oscS t
private noncomputable def displacement (t : ℝ) : ℝ := 2 * t ^ 3 + 3 * t ^ 5 * (oscS t * oscC t)
private noncomputable def driftValue (t : ℝ) : ℝ := 3 * t ^ 4 * (oscS t * oscC t)
private noncomputable def clip (t u : ℝ) : ℝ := min (max 0 (t ^ 3)) (max 0 (u - 1))
private noncomputable def diffusion (t u : ℝ) : ℝ := 6 * (oscS t * clip t u)
private noncomputable def drift (t u : ℝ) : ℝ := 3 * t * (oscS t * oscC t) * clip t u
private noncomputable def primitive (t : ℝ) : ℝ :=
  displacement t - ∫ r in (0 : ℝ)..t, driftValue r

private lemma abs_oscS (t : ℝ) : |oscS t| ≤ 1 := Real.abs_sin_le_one _
private lemma abs_oscC (t : ℝ) : |oscC t| ≤ 1 := Real.abs_cos_le_one _

private lemma abs_osc_product (t : ℝ) : |oscS t * oscC t| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (abs_oscS t) (abs_oscC t) (abs_nonneg _) (by norm_num)

private lemma deriv_phase {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt phase (-(2 / t ^ 3)) t := by
  have h := ((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht)
  convert h using 1 <;> try rfl
  simp only [id_eq, Pi.pow_apply] <;> field_simp
  ring

private lemma deriv_oscS {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscS (-(2 / t ^ 3) * oscC t) t := by
  change HasDerivAt (fun r => Real.sin (phase r)) (-(2 / t ^ 3) * oscC t) t
  simpa only [oscC, mul_comm] using (deriv_phase ht).sin

private lemma deriv_oscC {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscC (2 / t ^ 3 * oscS t) t := by
  change HasDerivAt (fun r => Real.cos (phase r)) (2 / t ^ 3 * oscS t) t
  simpa only [oscS, neg_mul_neg, mul_comm] using (deriv_phase ht).cos

private lemma deriv_driver {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt driver (driver' t) t := by
  have h := ((hasDerivAt_id t).pow 2).mul (deriv_oscC ht)
  convert h using 1 <;> try rfl
  simp only [driver', id_eq, Pi.pow_apply]
  field_simp
  ring

private lemma deriv_displacement {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt displacement
      (12 * t ^ 2 * oscS t ^ 2 + 15 * t ^ 4 * (oscS t * oscC t)) t := by
  have hpow (n : ℕ) := (hasDerivAt_id t).pow n
  have h := ((hpow 3).const_mul 2).add
    (((hpow 5).const_mul 3).mul ((deriv_oscS ht).mul (deriv_oscC ht)))
  convert h using 1 <;> try rfl
  have htrig : oscC t ^ 2 = 1 - oscS t ^ 2 := by
    have := Real.sin_sq_add_cos_sq (phase t)
    dsimp [oscC, oscS]
    linarith
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  linear_combination 6 * t ^ 2 * htrig

private lemma continuous_power_mul {g : ℝ → ℝ} {n : ℕ} {M : ℝ}
    (hn : n ≠ 0) (hg : ∀ x, |g x| ≤ M)
    (hc : ∀ x ≠ 0, ContinuousAt g x) :
    Continuous (fun t => t ^ n * g t) := by
  apply continuous_iff_continuousAt.2
  intro t
  by_cases ht : t = 0
  · subst t
    unfold ContinuousAt
    simp only [zero_pow hn, zero_mul]
    apply squeeze_zero_norm (a := fun x : ℝ => |x| ^ n * M)
    · intro x
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hg x) (by positivity)
    · have h : ContinuousAt (fun x : ℝ => |x| ^ n * M) 0 :=
        ((continuous_abs.pow n).mul continuous_const).continuousAt
      simpa only [ContinuousAt, abs_zero, zero_pow hn, zero_mul] using h
  · exact ((continuous_id.pow n).continuousAt).mul (hc t ht)

private lemma continuous_driver : Continuous driver :=
  continuous_power_mul (by decide) abs_oscC (fun _ h => (deriv_oscC h).continuousAt)

private lemma continuous_osc_product {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun r => oscS r * oscC r) t :=
  (deriv_oscS ht).continuousAt.mul (deriv_oscC ht).continuousAt

private lemma continuous_displacement : Continuous displacement := by
  have h : Continuous (fun t => t ^ 5 * (oscS t * oscC t)) :=
    continuous_power_mul (by decide) abs_osc_product (fun _ => continuous_osc_product)
  unfold displacement
  convert ((continuous_id.pow 3).const_mul 2).add (h.const_mul 3) using 1
  funext t
  simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  ring

private lemma continuous_driftValue : Continuous driftValue := by
  have h : Continuous (fun t => t ^ 4 * (oscS t * oscC t)) :=
    continuous_power_mul (by decide) abs_osc_product (fun _ => continuous_osc_product)
  unfold driftValue
  convert h.const_mul 3 using 1
  funext t
  ring

private lemma deriv_driftIntegral (t : ℝ) :
    HasDerivAt (fun v => ∫ r in (0 : ℝ)..v, driftValue r) (driftValue t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_driftValue.intervalIntegrable _ _)
    (continuous_driftValue.stronglyMeasurableAtFilter _ _) continuous_driftValue.continuousAt

private lemma continuous_primitive : Continuous primitive :=
  continuous_displacement.sub (continuous_iff_continuousAt.2
    fun t => (deriv_driftIntegral t).continuousAt)

private lemma deriv_primitive {t : ℝ} (ht : 0 < t) :
    HasDerivAt primitive (amplitude t * driver' t) t := by
  have h := (deriv_displacement ht.ne').sub (deriv_driftIntegral t)
  convert h using 1 <;> try rfl
  unfold amplitude driver' driftValue
  rw [max_eq_right (show 0 ≤ t ^ 3 by positivity)]
  field_simp
  ring

private lemma driver_bound (t : ℝ) : |driver t| ≤ t ^ 2 := by
  rw [driver, abs_mul, abs_of_nonneg (sq_nonneg _)]
  simpa using mul_le_mul_of_nonneg_left (abs_oscC t) (sq_nonneg t)

private lemma driver'_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |driver' t| ≤ 4 / t := by
  unfold driver'
  have h1 : |2 * t * oscC t| ≤ 2 * t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    simpa using mul_le_mul_of_nonneg_left (abs_oscC t) (by positivity : 0 ≤ 2 * t)
  have h2 : |2 / t * oscS t| ≤ 2 / t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / t)]
    simpa using mul_le_mul_of_nonneg_left (abs_oscS t) (by positivity : 0 ≤ 2 / t)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  apply (le_div_iff₀ ht).2
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]

private lemma j_bounds {t : ℝ} (ht : t ∈ J) : 0 ≤ t ∧ t ≤ 1 :=
  ⟨ht.1, ht.2.trans (by norm_num)⟩

private lemma absdiff_of_order {g φ : ℝ → ℝ}
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → |g t - g s| ≤ φ (t - s))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |g t - g s| ≤ φ |t - s| := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using h s hs t ht hst
  · rw [abs_sub_comm (g t) (g s), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h t ht s hs hts

private lemma driver_holder_ordered (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J)
    (hst : s ≤ t) : |driver t - driver s| ≤ 8 * (t - s) ^ (2 / 3 : ℝ) := by
  rcases hst.eq_or_lt with h | h
  · subst t
    simp
  have hh : 0 < t - s := sub_pos.mpr h
  have hh1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
  let a := (t - s) ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hh _
  have ha1 : a ≤ 1 := Real.rpow_le_one hh.le hh1 (by norm_num)
  have ha2 : a ^ 2 = (t - s) ^ (2 / 3 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  have ha3 : a ^ 3 = t - s := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  have hha : t - s ≤ a := by
    rw [← ha3]
    have hsq : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hsq)]
  rw [← ha2]
  by_cases hsa : s ≤ a
  · have ht2 : t ≤ 2 * a := by linarith
    calc
      _ ≤ |driver t| + |driver s| := abs_sub _ _
      _ ≤ t ^ 2 + s ^ 2 := add_le_add (driver_bound t) (driver_bound s)
      _ ≤ (2 * a) ^ 2 + a ^ 2 := add_le_add
        (pow_le_pow_left₀ ht.1 ht2 _) (pow_le_pow_left₀ hs.1 hsa _)
      _ ≤ _ := by nlinarith [sq_nonneg a]
  · have hsa' : a < s := lt_of_not_ge hsa
    have hsub : Icc s t ⊆ J := fun _ hr => ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have hinc := increment_bound hst (continuous_driver.continuousOn.mono hsub)
      (fun r hr => deriv_driver ((ha.trans (hsa'.trans hr.1)).ne'))
      (M := 4 / a) (by
        intro r hr
        have har := hsa'.trans hr.1
        have hr0 := ha.trans har
        have hr1 : r ≤ 1 := hr.2.le.trans (j_bounds ht).2
        exact (driver'_bound hr0 hr1).trans (div_le_div_of_nonneg_left (by norm_num) ha har.le))
    refine hinc.trans ?_
    rw [← ha3]
    calc
      4 / a * a ^ 3 = 4 * a ^ 2 := by field_simp
      _ ≤ _ := by nlinarith [sq_nonneg a]

private lemma holder_of_abs {g : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {C : NNReal}
    (h : ∀ s ∈ J, ∀ t ∈ J, |g s - g t| ≤ (C : ℝ) * |s - t| ^ α) :
    HolderOnWith C (Real.toNNReal α) g J := by
  intro s hs t ht
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (Real.toNNReal α).coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hα,
    ← dist_nndist, ← dist_nndist, Real.dist_eq, Real.dist_eq]
  exact h s hs t ht

private lemma abs_time_le_one {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |s - t| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

private lemma driver_holder (α : ℝ) (hα : 0 < α) (hα' : α < 3 / 5) :
    ∃ C : NNReal, HolderOnWith C (Real.toNNReal α) driver J := by
  refine ⟨8, holder_of_abs hα.le ?_⟩
  intro s hs t ht
  have h := absdiff_of_order (g := driver) (φ := fun h => 8 * h ^ (2 / 3 : ℝ))
    driver_holder_ordered ht hs
  refine h.trans ?_
  have hr := Real.rpow_le_rpow_of_exponent_ge' (y := (2 / 3 : ℝ))
    (abs_nonneg (s - t)) (abs_time_le_one hs ht) hα.le (by linarith)
  simpa using mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 8)

private lemma displacement_ge {t : ℝ} (ht : t ∈ J) :
    t ^ 3 ≤ displacement t := by
  have ht0 := ht.1
  have ht2 := ht.2
  have hp := (abs_le.mp (abs_osc_product t)).1
  have hc : 3 * t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2), mul_nonneg (sub_nonneg.mpr ht2)
      (show 0 ≤ t + 1 / 2 by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * t ^ 5 by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hc (show 0 ≤ t ^ 3 by positivity)
  unfold displacement
  nlinarith only [hmul, hmul']

private lemma displacement_lip_ordered (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J)
    (hst : s ≤ t) : |displacement t - displacement s| ≤ 27 * (t - s) := by
  refine increment_bound (g := fun r => 12 * r ^ 2 * oscS r ^ 2 +
    15 * r ^ 4 * (oscS r * oscC r)) hst continuous_displacement.continuousOn ?_ ?_
  · intro r hr
    exact deriv_displacement (hs.1.trans_lt hr.1).ne'
  · intro r hr
    have hr0 := hs.1.trans hr.1.le
    have hr1 := hr.2.le.trans (j_bounds ht).2
    have hs2 : |oscS r ^ 2| ≤ 1 := by
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_oscS r) 2
    calc
      _ ≤ |12 * r ^ 2 * oscS r ^ 2| + |15 * r ^ 4 * (oscS r * oscC r)| := abs_add_le _ _
      _ ≤ 12 * r ^ 2 + 15 * r ^ 4 := by
        rw [abs_mul (12 * r ^ 2), abs_mul (15 * r ^ 4),
          abs_of_nonneg (by positivity : 0 ≤ 12 * r ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 15 * r ^ 4)]
        simpa using add_le_add
          (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 12 * r ^ 2))
          (mul_le_mul_of_nonneg_left (abs_osc_product r) (by positivity : 0 ≤ 15 * r ^ 4))
      _ ≤ 27 := by
        have h2 := pow_le_pow_left₀ hr0 hr1 2
        have h4 := pow_le_pow_left₀ hr0 hr1 4
        rw [one_pow] at h2 h4
        linarith


private lemma clip_bounds (t u : ℝ) (ht : 0 ≤ t) :
    0 ≤ clip t u ∧ clip t u ≤ t ^ 3 := by
  unfold clip
  rw [max_eq_right (show 0 ≤ t ^ 3 by positivity)]
  exact ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩

private lemma clip_space (t u v : ℝ) : |clip t u - clip t v| ≤ |u - v| := by
  unfold clip
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  apply max_le (abs_nonneg _)
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp [max_eq_right (abs_nonneg (u - v))]

private lemma clip_time (s t u : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    |clip t u - clip s u| ≤ 3 * (t - s) := by
  have hs0 := hs.1
  have ht0 := ht.1
  have hs1 := (j_bounds hs).2
  have ht1 := (j_bounds ht).2
  have h3 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs0 hst _
  unfold clip
  rw [max_eq_right (show 0 ≤ t ^ 3 by positivity), max_eq_right (show 0 ≤ s ^ 3 by positivity)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr h3)]
  have hpoly : t ^ 2 + t * s + s ^ 2 ≤ 3 := by
    have h1 := pow_le_pow_left₀ ht0 ht1 2
    have h2 := pow_le_pow_left₀ hs0 hs1 2
    have h3 := mul_le_mul ht1 hs1 hs0 (by norm_num : (0 : ℝ) ≤ 1)
    rw [one_pow] at h1 h2
    rw [one_mul] at h3
    linarith
  calc
    _ = (t - s) * (t ^ 2 + t * s + s ^ 2) := by ring
    _ ≤ (t - s) * 3 := mul_le_mul_of_nonneg_left hpoly (sub_nonneg.mpr hst)
    _ = _ := mul_comm _ _

private lemma diffusion_time_ordered (u s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J)
    (hst : s ≤ t) : |diffusion t u - diffusion s u| ≤ 30 * (t - s) := by
  have hc := clip_bounds s u hs.1
  have hterm : |(oscS t - oscS s) * clip s u| ≤ 2 * (t - s) := by
    rcases hs.1.eq_or_lt with he | hs0
    · have hzero : clip s u = 0 := by
        subst s
        simp [clip]
      rw [hzero, mul_zero, abs_zero]
      positivity
    · have hsin : |oscS t - oscS s| ≤ (2 / s ^ 3) * (t - s) := by
        refine increment_bound (g := fun r => -(2 / r ^ 3) * oscC r) hst ?_ ?_ ?_
        · intro r hr
          exact (deriv_oscS (hs0.trans_le hr.1).ne').continuousAt.continuousWithinAt
        · exact fun r hr => deriv_oscS (hs0.trans hr.1).ne'
        · intro r hr
          have hr0 := hs0.trans hr.1
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / r ^ 3)]
          calc
            _ ≤ 2 / r ^ 3 := by
              simpa using mul_le_mul_of_nonneg_left (abs_oscC r) (by positivity : 0 ≤ 2 / r ^ 3)
            _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ hs0.le hr.1.le _)
      rw [abs_mul, abs_of_nonneg hc.1]
      calc
        _ ≤ (2 / s ^ 3) * (t - s) * s ^ 3 :=
          mul_le_mul hsin hc.2 hc.1 (by positivity)
        _ = _ := by field_simp
  have hterm' : |oscS t * (clip t u - clip s u)| ≤ 3 * (t - s) := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_oscS t) (clip_time s t u hs ht hst) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)
  rw [show diffusion t u - diffusion s u =
    6 * ((oscS t - oscS s) * clip s u + oscS t * (clip t u - clip s u)) by
      unfold diffusion; ring]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have hh := (abs_add_le ((oscS t - oscS s) * clip s u)
    (oscS t * (clip t u - clip s u))).trans (add_le_add hterm hterm')
  linarith

private lemma diffusion_time {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (u : ℝ) :
    |diffusion t u - diffusion s u| ≤ 30 * |t - s| :=
  absdiff_of_order (g := fun r => diffusion r u) (φ := fun r => 30 * r)
    (diffusion_time_ordered u) hs ht

private lemma diffusion_space (t u v : ℝ) :
    |diffusion t u - diffusion t v| ≤ 30 * |u - v| := by
  rw [show diffusion t u - diffusion t v = 6 * (oscS t * (clip t u - clip t v)) by
    unfold diffusion; ring]
  rw [abs_mul, abs_mul (oscS t), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have h := mul_le_mul (abs_oscS t) (clip_space t u v) (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  rw [one_mul] at h
  linarith [abs_nonneg (u - v)]

private lemma drift_factor {t : ℝ} (ht : t ∈ J) :
    |3 * t * (oscS t * oscC t)| ≤ 3 := by
  have ht0 := ht.1
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * t)]
  have h := mul_le_mul_of_nonneg_left (abs_osc_product t) (show 0 ≤ 3 * t by positivity)
  linarith [(j_bounds ht).2]

private lemma drift_space (t : ℝ) (ht : t ∈ J) (u v : ℝ) :
    |drift t u - drift t v| ≤ 30 * |u - v| := by
  rw [show drift t u - drift t v =
    (3 * t * (oscS t * oscC t)) * (clip t u - clip t v) by unfold drift; ring, abs_mul]
  have h := mul_le_mul (drift_factor ht) (clip_space t u v) (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 3)
  linarith [abs_nonneg (u - v)]

private lemma drift_coefficient : IsCoefficient (1 / 2) drift := by
  constructor
  · unfold drift clip oscS oscC phase
    fun_prop
  · refine ⟨3, fun t ht u => ?_⟩
    have hc := clip_bounds t u ht.1
    have h3 := pow_le_pow_left₀ ht.1 (j_bounds ht).2 3
    unfold drift
    rw [abs_mul, abs_of_nonneg hc.1]
    have hc1 : clip t u ≤ 1 := hc.2.trans (by simpa using h3)
    simpa using mul_le_mul (drift_factor ht) hc1 hc.1 (by norm_num : (0 : ℝ) ≤ 3)

private lemma diffusion_coefficient : IsCoefficient (1 / 2) diffusion := by
  constructor
  · unfold diffusion clip oscS phase
    fun_prop
  · refine ⟨6, fun t ht u => ?_⟩
    have hc := clip_bounds t u ht.1
    have h3 := pow_le_pow_left₀ ht.1 (j_bounds ht).2 3
    unfold diffusion
    rw [abs_mul, abs_mul (oscS t), abs_of_nonneg hc.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have hc1 : clip t u ≤ 1 := hc.2.trans (by simpa using h3)
    have h := mul_le_mul (abs_oscS t) hc1 hc.1 (by norm_num : (0 : ℝ) ≤ 1)
    linarith


private noncomputable def movingPath (t : ℝ) : ℝ := 1 + max (t ^ 3) (displacement t)

private lemma movingPath_eq {t : ℝ} (ht : t ∈ J) :
    movingPath t = 1 + displacement t := by
  rw [movingPath, max_eq_right (displacement_ge ht)]

private lemma clip_stationary (t : ℝ) : clip t 1 = 0 := by
  unfold clip
  rw [sub_self, max_self, min_eq_right (le_max_left _ _)]

private lemma clip_movingPath (t : ℝ) : clip t (movingPath t) = max 0 (t ^ 3) := by
  unfold clip movingPath
  rw [show 1 + max (t ^ 3) (displacement t) - 1 = max (t ^ 3) (displacement t) by ring]
  exact min_eq_left (max_le_max le_rfl (le_max_left _ _))

private lemma diffusion_movingPath : (fun t => diffusion t (movingPath t)) = amplitude := by
  funext t
  rw [diffusion, clip_movingPath, amplitude]
  ring

private lemma drift_movingPath {t : ℝ} (ht : t ∈ J) : drift t (movingPath t) = driftValue t := by
  have ht0 := ht.1
  rw [drift, clip_movingPath, driftValue, max_eq_right (show 0 ≤ t ^ 3 by positivity)]
  ring

private lemma amplitude_bound {t : ℝ} (ht : t ∈ J) : |amplitude t| ≤ 6 * t ^ 3 := by
  have ht0 := ht.1
  rw [amplitude, max_eq_right (show 0 ≤ t ^ 3 by positivity),
    abs_mul (6 * t ^ 3), abs_of_nonneg (by positivity : 0 ≤ 6 * t ^ 3)]
  simpa using mul_le_mul_of_nonneg_left (abs_oscS t) (show 0 ≤ 6 * t ^ 3 by positivity)

private lemma amplitude_eq_diffusion {t : ℝ} (ht : t ∈ J) : amplitude t = diffusion t 2 := by
  have ht0 := ht.1
  have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 (j_bounds ht).2 3
  unfold amplitude diffusion clip
  rw [max_eq_right (show 0 ≤ t ^ 3 by positivity)]
  norm_num
  rw [min_eq_left ht3]
  ring

private lemma amplitude_lip {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |amplitude t - amplitude s| ≤ 30 * |t - s| := by
  rw [amplitude_eq_diffusion ht, amplitude_eq_diffusion hs]
  exact diffusion_time hs ht 2

private lemma young_movingPath {t : ℝ} (ht : t ∈ J) :
    HasYoungIntegral (fun r => diffusion r (movingPath r)) driver t (primitive t) := by
  rw [diffusion_movingPath]
  refine young_of_defect (by simp [primitive, displacement]) ?_ ht
  exact tagged_defect amplitude driver driver' primitive
    continuous_driver.continuousOn continuous_primitive.continuousOn
    (fun r hr => deriv_driver hr.1.ne') (fun r hr => deriv_primitive hr.1)
    (fun r hr => driver'_bound hr.1 (j_bounds ⟨hr.1.le, hr.2⟩).2)
    (fun r _ => driver_bound r) (fun _ => amplitude_bound)
    (fun _ hr _ hs => amplitude_lip hs hr)

private lemma movingPath_holder : HolderOnWith 27 (Real.toNNReal (11 / 20)) movingPath J := by
  apply holder_of_abs (by norm_num)
  intro s hs t ht
  rw [movingPath_eq hs, movingPath_eq ht, add_sub_add_left_eq_sub]
  have h := absdiff_of_order (g := displacement) (φ := fun r => 27 * r)
    displacement_lip_ordered ht hs
  have hr := Real.rpow_le_rpow_of_exponent_ge' (y := (1 : ℝ)) (z := (11 / 20 : ℝ))
    (abs_nonneg (s - t)) (abs_time_le_one hs ht) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hr
  exact h.trans (by exact_mod_cast mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 27))

private lemma positive_solution (x I : ℝ → ℝ)
    (hh : ∃ C : NNReal, HolderOnWith C (Real.toNNReal (11 / 20)) x J)
    (hp : ∀ t ∈ J, 0 ≤ x t)
    (hy : ∀ t ∈ J, HasYoungIntegral (fun r => diffusion r (x r)) driver t (I t))
    (he : ∀ t ∈ J, x t = 1 + (∫ r in (0 : ℝ)..t, drift r (x r)) + I t) :
    IsSolution (1 / 2) 1 (11 / 20) drift diffusion driver x := by
  refine ⟨hh, x, I, fun t ht => ⟨hy t ht, he t ht, ?_⟩⟩
  have hmax (r : ℝ) (hr : r ∈ Icc 0 t) : max (-(x r)) 0 = 0 :=
    max_eq_right (neg_nonpos.mpr (hp r ⟨hr.1, hr.2.trans ht.2⟩))
  have himage : (fun r => max (-(x r)) 0) '' Icc 0 t = {0} := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mem_singleton_iff.mpr (hmax r hr)
    · intro hy
      have hy' := mem_singleton_iff.mp hy
      subst y
      have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
      exact ⟨0, h0, hmax 0 h0⟩
  rw [himage, sub_self]
  exact isLUB_singleton

private lemma stationary_solution :
    IsSolution (1 / 2) 1 (11 / 20) drift diffusion driver (fun _ => 1) := by
  apply positive_solution (fun _ => 1) (fun _ => 0)
  · exact ⟨0, holder_of_abs (by norm_num) (by intro s hs t ht; simp)⟩
  · intro t ht
    norm_num
  · intro t ht ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro n p tag hp0 hpn htag
    simpa [diffusion, clip_stationary] using hε
  · intro t ht
    simp [drift, clip_stationary]

private lemma moving_solution : IsSolution (1 / 2) 1 (11 / 20) drift diffusion driver movingPath := by
  apply positive_solution movingPath primitive
  · exact ⟨27, movingPath_holder⟩
  · intro t ht
    rw [movingPath_eq ht]
    have ht0 := ht.1
    have hd : 0 ≤ displacement t := (show 0 ≤ t ^ 3 by positivity).trans (displacement_ge ht)
    positivity
  · exact fun _ => young_movingPath
  · intro t ht
    have hi : (∫ r in (0 : ℝ)..t, drift r (movingPath r)) =
        ∫ r in (0 : ℝ)..t, driftValue r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      exact drift_movingPath ⟨hr.1, hr.2.trans ht.2⟩
    rw [movingPath_eq ht, hi, primitive]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280618.main) := by
  intro unique
  have h := unique (1 / 2) 1 30 1 (3 / 5) (11 / 20) drift diffusion driver
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    drift_coefficient diffusion_coefficient drift_space
    (fun t _ u v => diffusion_space t u v)
    (by intro s hs t ht u; simpa using diffusion_time hs ht u)
    (by simp [driver]) driver_holder _ _ stationary_solution moving_solution
  have ht : (1 / 2 : ℝ) ∈ J := ⟨by norm_num, le_rfl⟩
  have he := h ht
  change (1 : ℝ) = movingPath (1 / 2) at he
  rw [movingPath_eq ht] at he
  have hd := displacement_ge ht
  norm_num at hd
  linarith
