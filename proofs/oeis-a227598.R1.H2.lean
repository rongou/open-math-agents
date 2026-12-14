import OMAReductions.R_oeis_a227598_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! After dilation by the inverse square root of the index, the two integrals
have the same Vandermonde factor. Their Gaussian quadratic forms differ
by the scalar 63/64. The Vandermonde dilation argument follows the merged
A227578 reduction by @minimumnz. -/

namespace A227598

open Filter Finset MeasureTheory
open scoped Topology

private abbrev E := Fin 6 → ℝ
private def angle (x : E) : Fin 7 → ℝ := Fin.cases 0 x
private noncomputable def cis (u : ℝ) : ℂ := Complex.exp (Complex.I * u)
private noncomputable def z (x : E) (i : Fin 7) := cis (angle x i)
private noncomputable def phase (x : E) := ∏ i, z x i
private noncomputable def raw (b : Bool) (x : E) (i : Fin 7) : ℂ :=
  if b then ((∑ j, z x j) + z x i) / 8 else (∑ j, z x j) / 7
private noncomputable def F (b : Bool) (x : E) := (∏ i, raw b x i) / phase x
private noncomputable def W (x : E) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
private noncomputable def V (x : E) :=
  ∏ i, ∏ j ∈ univ.erase i, |angle x i - angle x j|
private def domain : Set E := {x | ∀ i, |x i| ≤ Real.pi}
private noncomputable def scale (n : ℕ) := (Real.sqrt n)⁻¹
private noncomputable def mean {m : ℕ} (a : Fin m → ℝ) := (∑ j, a j) / m
private noncomputable def variance {m : ℕ} (a : Fin m → ℝ) :=
  (∑ j, (a j - mean a)^2) / m
private noncomputable def quad (x : E) := ∑ i, (angle x i - mean (angle x))^2
private noncomputable def h (b : Bool) : ℝ := if b then 63/64 else 1

private lemma angle_smul (t : ℝ) (x : E) (i : Fin 7) :
    angle (t • x) i = t * angle x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle, Pi.smul_apply]

private lemma angle_cts (i : Fin 7) : Continuous (fun x : E => angle x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply _

private lemma cis_zero : cis 0 = 1 := by simp [cis]
private lemma cis_norm (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_I_mul_ofReal u
private lemma cis_ne (u : ℝ) : cis u ≠ 0 := Complex.exp_ne_zero _
private lemma cis_sub (u v : ℝ) : cis (u-v) = cis u / cis v := by
  simp [cis, mul_sub, Complex.exp_sub]

private lemma cis_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    cis (∑ i ∈ s, a i) = ∏ i ∈ s, cis (a i) := by
  simp [cis, Finset.mul_sum, Complex.exp_sum]

private lemma scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma scale_sq {n : ℕ} (hn : 0 < n) : (n : ℝ) * scale n ^ 2 = 1 := by
  simp [scale, inv_pow, Real.sq_sqrt, hn.ne']

private lemma scale_sqrt {n : ℕ} (hn : 0 < n) : Real.sqrt n * scale n = 1 :=
  mul_inv_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'

/-- The linear term is removed before multiplying by the index. -/
private lemma cis_second (u : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (cis (scale n * u) - 1 - Complex.I * (scale n * u : ℝ)))
      atTop (𝓝 (-(u:ℂ)^2 / 2)) := by
  by_cases hu : u = 0
  · subst u
    simp [cis_zero]
  let w (n : ℕ) : ℂ := Complex.I * (scale n * u : ℝ)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa [w] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (scale_zero.mul_const u)).const_mul Complex.I
  have ht := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.comp hw)
  have aux := (ht.mul_const (-(u:ℂ)^2)).add_const (-(u:ℂ)^2/2)
  simp only [zero_mul, zero_add] at aux
  apply aux.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : (n:ℂ) * (scale n:ℂ)^2 = 1 := by exact_mod_cast scale_sq hn
  have he : (n:ℂ) * (w n)^2 = -(u:ℂ)^2 := by
    dsimp [w]
    push_cast
    calc _ = ((n:ℂ) * (scale n:ℂ)^2) * Complex.I^2 * (u:ℂ)^2 := by ring
         _ = _ := by rw [hs, Complex.I_sq]; ring
  have hwne : w n ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne') hu
  change (Complex.exp (w n) - ∑ i ∈ range (2+1), w n^i / i.factorial) / (w n)^2 *
    (-(u:ℂ)^2) + (-(u:ℂ)^2)/2 = (n:ℂ)*(Complex.exp (w n)-1-w n)
  rw [← he]
  norm_num [sum_range_succ, Nat.factorial]
  field_simp [hwne]
  ring

private noncomputable def centered {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℂ :=
  (∑ j, cis (t * (a j - mean a))) / m

private lemma centered_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    centered a 0 = 1 := by simp [centered, cis_zero, hm.ne']

private lemma centered_cont {m : ℕ} (a : Fin m → ℝ) : Continuous (centered a) := by
  unfold centered cis
  fun_prop

private lemma centered_raw {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    centered a t = ((∑ j, cis (t*a j))/m) / cis (t*mean a) := by
  simp only [centered, mul_sub, cis_sub, ← sum_div]
  ring

private lemma centered_power {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    Tendsto (fun n : ℕ => centered a (scale n)^(n-1)) atTop
      (𝓝 (Complex.exp (-(variance a:ℂ)/2))) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let u := fun j => a j - mean a
  have hsum : ∑ j, u j = 0 := by
    simp only [u, mean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hu : ∑ j, (u j : ℂ) = 0 := by exact_mod_cast hsum
  have hv : ((∑ j, ((-(u j:ℂ)^2)/2)) / m) = -(variance a:ℂ)/2 := by
    rw [← sum_div, Finset.sum_neg_distrib]
    simp only [variance, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    change -((∑ j, (u j:ℂ)^2)) / 2 / m = -((∑ j, (u j:ℂ)^2) / m) / 2
    ring
  have lim : Tendsto (fun n : ℕ => (n:ℂ)*(centered a (scale n)-1)) atTop
      (𝓝 (-(variance a:ℂ)/2)) := by
    rw [← hv]
    apply ((tendsto_finsetSum univ (fun j _ => cis_second (u j))).div_const (m:ℂ)).congr
    intro n
    simp only [← mul_sum, sum_sub_distrib, Complex.ofReal_mul, ← Finset.mul_sum,
      ← mul_assoc, hu, mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, centered, u]
    field_simp
  have hz : Tendsto (fun n => centered a (scale n)) atTop (𝓝 1) :=
    centered_zero hm a ▸ (centered_cont a).continuousAt.tendsto.comp scale_zero
  have ht := Complex.tendsto_one_add_pow_exp_of_tendsto lim
  simp only [add_sub_cancel] at ht
  have hr := ht.div hz one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0, hz.eventually_ne one_ne_zero] with n hn hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pow_succ, hne]

private def augmented (a : Fin 7 → ℝ) (i : Fin 7) : Fin 8 → ℝ := Fin.cases (a i) a

private lemma normalized_product {m : ℕ} (rows : Fin 7 → Fin m → ℝ) (x : E) (t : ℝ)
    (b : Bool) (hr : ∀ i, (∑ j, cis (t * rows i j))/(m:ℂ) = raw b (t • x) i)
    (hm : ∑ i, mean (rows i) = ∑ i, angle x i) :
    ∏ i, centered (rows i) t = F b (t • x) := by
  simp only [centered_raw, hr, prod_div_distrib, F, phase, z, angle_smul]
  rw [← cis_sum, ← cis_sum, ← mul_sum, ← mul_sum, hm]

private lemma kernel_power (b : Bool) (x : E) :
    Tendsto (fun n : ℕ => F b (scale n • x)^(n-1)) atTop
      (𝓝 (Real.exp (-h b * quad x / 2) : ℂ)) := by
  have product_limit {m : ℕ} (hm : 0 < m) (rows : Fin 7 → Fin m → ℝ)
      (hp : ∀ t, ∏ i, centered (rows i) t = F b (t • x))
      (hv : (∑ i, variance (rows i)) = h b * quad x) :
      Tendsto (fun n : ℕ => F b (scale n • x)^(n-1)) atTop
        (𝓝 (Real.exp (-h b * quad x / 2) : ℂ)) := by
    have H := tendsto_finsetProd univ (fun i _ => centered_power hm (rows i))
    simp only [Finset.prod_pow, hp, ← Complex.exp_sum, ← sum_div, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, hv] at H
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, neg_mul] using H
  cases b with
  | false =>
    apply product_limit (m := 7) (by decide) (fun _ => angle x)
    · intro t
      apply normalized_product
      · intro i
        simp [raw, z, angle_smul]
      · simp [mean]
        ring
    · simp [variance, quad, h]
      ring
  | true =>
    apply product_limit (m := 8) (by decide) (augmented (angle x))
    · intro t
      apply normalized_product
      · intro i
        simp [raw, z, angle_smul, augmented, Fin.sum_univ_succ, add_comm]
      · simp only [mean, augmented, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Nat.cast_ofNat]
        ring
    · simp [variance, augmented, mean, quad, h, Fin.sum_univ_succ]
      ring

private lemma z_cont (i : Fin 7) : Continuous (fun x : E => z x i) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (angle_cts i)))

private lemma F_cont (b : Bool) : Continuous (F b) := by
  apply Continuous.div
  · apply continuous_finsetProd
    intro i _
    cases b <;> simp only [raw, Bool.false_eq_true, ↓reduceIte]
    · exact (continuous_finsetSum _ fun j _ => z_cont j).div_const _
    · exact ((continuous_finsetSum _ fun j _ => z_cont j).add (z_cont i)).div_const _
  · exact continuous_finsetProd _ fun i _ => z_cont i
  · exact fun x => prod_ne_zero_iff.mpr (fun i _ => cis_ne _)

private lemma F_zero (b : Bool) : F b 0 = 1 := by
  have ha (i : Fin 7) : angle 0 i = 0 := Fin.cases rfl (fun _ => rfl) i
  cases b <;> norm_num [F, raw, phase, z, ha, cis_zero]

private lemma W_cont : Continuous W :=
  continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    ((z_cont i).sub (z_cont j)).norm

private lemma V_cont : Continuous V :=
  continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    ((angle_cts i).sub (angle_cts j)).abs

private lemma quad_cont : Continuous quad :=
  continuous_finsetSum _ fun i _ => ((angle_cts i).sub
    ((continuous_finsetSum _ fun j _ => angle_cts j).div_const _)).pow 2

private lemma V_nonneg (x : E) : 0 ≤ V x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _

private lemma V_smul (t : ℝ) (x : E) : V (t • x) = |t|^42 * V x := by
  simp [V, angle_smul, ← mul_sub, abs_mul, prod_mul_distrib, ← pow_mul]

private lemma quad_smul (t : ℝ) (x : E) : quad (t • x) = t^2 * quad x := by
  simp only [quad, angle_smul, mean, ← mul_sum, mul_div_assoc, ← mul_sub, mul_pow]

private lemma chord_le (u v : ℝ) : ‖cis u - cis v‖ ≤ |u-v| := by
  have h : cis u - cis v = (cis (u-v)-1) * cis v := by
    rw [cis_sub]; field_simp [cis_ne]
  rw [h, norm_mul, cis_norm, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma W_le (x : E) : W x ≤ V x := by
  apply Finset.prod_le_prod
  · exact fun _ _ => prod_nonneg fun _ _ => norm_nonneg _
  · exact fun _ _ => Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => chord_le _ _)

private lemma scaled_W_le {n : ℕ} (hn : 0 < n) (x : E) :
    (Real.sqrt n)^42 * W (scale n • x) ≤ V x := by
  calc _ ≤ (Real.sqrt n)^42 * V (scale n • x) := by gcongr; exact W_le _
       _ = _ := by
         rw [V_smul, abs_of_nonneg (show 0 ≤ scale n from inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_assoc,
           ← mul_pow, scale_sqrt hn, one_pow, one_mul]

private lemma scaled_W (x : E) : Tendsto (fun n : ℕ =>
    (Real.sqrt n)^42 * W (scale n • x)) atTop (𝓝 (V x)) := by
  have deriv (a : ℝ) : HasDerivAt (fun t : ℝ => cis (t*a)) (Complex.I*a) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).mul_const a).ofReal_comp
    simpa [cis] using (H.const_mul Complex.I).cexp
  have hpos : Tendsto scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_zero, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))⟩
  have chord (u v : ℝ) : Tendsto (fun n : ℕ => Real.sqrt n *
      ‖cis (scale n * u) - cis (scale n * v)‖) atTop (𝓝 |u-v|) := by
    have H := (((deriv u).sub (deriv v)).tendsto_slope_zero_right.comp hpos).norm
    simpa [Function.comp_def, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← mul_sub, norm_mul, ← Complex.ofReal_sub] using H
  have H := tendsto_finsetProd univ (fun i _ => tendsto_finsetProd (univ.erase i)
    (fun j _ => chord (angle x i) (angle x j)))
  apply H.congr
  intro n
  simp [W, z, angle_smul, prod_mul_distrib, ← pow_mul]

private lemma rescale_zero (x : E) : Tendsto (fun n => scale n • x) atTop (𝓝 0) := by
  simpa using scale_zero.smul_const x

private noncomputable def energy (x : E) := ∑ i, (x i)^2

private lemma energy_nonneg (x : E) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_smul (t : ℝ) (x : E) : energy (t • x) = t^2 * energy x := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

/-- Pair the fixed phase 1 with any one of the six moving phases. -/
private lemma pair_bound {u : ℝ} (hu : |u| ≤ Real.pi) :
    ‖1 + cis u‖ ≤ 2 - u^2/16 := by
  have hc := Real.cos_le_one_sub_mul_cos_sq hu
  have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hfrac : (1:ℝ)/8 ≤ 2 / Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcos : Real.cos u ≤ 1 - u^2/8 := by
    nlinarith [mul_le_mul_of_nonneg_right hfrac (sq_nonneg u)]
  have hre : (cis u).re = Real.cos u := by simp [cis, Complex.exp_re]
  have hn : ‖1 + cis u‖^2 = 2 + 2*Real.cos u := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq (cis u), cis_norm]
    norm_num [hre]
  have htwo : ‖1 + cis u‖ ≤ 2 := calc
    _ ≤ ‖(1:ℂ)‖ + ‖cis u‖ := norm_add_le _ _
    _ = 2 := by norm_num [cis_norm]
  nlinarith [sq_nonneg (2-‖1+cis u‖)]

private lemma sum_bound (x : E) (hx : x ∈ domain) (j : Fin 6) :
    ‖∑ i, z x i‖ ≤ 7 - (x j)^2/16 := by
  let f := fun k : Fin 6 => cis (x k)
  have he : (∑ i, z x i) = (1 + cis (x j)) + ∑ k ∈ univ.erase j, f k := by
    rw [Fin.sum_univ_succ]
    change cis 0 + ∑ k, f k = _
    rw [cis_zero, ← add_sum_erase _ _ (mem_univ j), ← add_assoc]
  have rest : ‖∑ k ∈ univ.erase j, f k‖ ≤ 5 := by
    calc _ ≤ ∑ k ∈ univ.erase j, ‖f k‖ := norm_sum_le _ _
         _ = _ := by simp [f, cis_norm]
  rw [he]
  linarith [norm_add_le (1 + cis (x j)) (∑ k ∈ univ.erase j, f k), pair_bound (hx j)]

private lemma raw_bound (b : Bool) (x : E) (hx : x ∈ domain) (i : Fin 7) (j : Fin 6) :
    ‖raw b x i‖ ≤ Real.exp (-(x j)^2 / 128) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have hs := sum_bound x hx j
  have hz : ‖z x i‖ = 1 := cis_norm _
  cases b <;> simp only [raw, Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_ofNat]
  · nlinarith [sq_nonneg (x j)]
  · linarith [norm_add_le (∑ k, z x k) (z x i)]

private lemma F_bound (b : Bool) (x : E) (hx : x ∈ domain) :
    ‖F b x‖ ≤ Real.exp (-energy x / 128) := by
  have ph : ‖phase x‖ = 1 := by simp [phase, norm_prod, z, cis_norm]
  have first : ‖raw b x 0‖ ≤ 1 := (raw_bound b x hx 0 0).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0)]))
  rw [F, norm_div, ph, div_one, norm_prod, Fin.prod_univ_succ]
  calc _ ≤ 1 * ∏ j, Real.exp (-(x j)^2 / 128) :=
          mul_le_mul first (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => raw_bound b x hx j.succ j)) (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
       _ = _ := by rw [one_mul, ← Real.exp_sum, ← sum_div, sum_neg_distrib, energy]

private lemma V_bound (x : E) : V x ≤ 2^42 * (energy x)^21 := by
  let r := Real.sqrt (energy x)
  have hr : r ^ 2 = energy x := Real.sq_sqrt (energy_nonneg _)
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  have one (i : Fin 7) : |angle x i| ≤ r := by
    refine Fin.cases (by simpa [angle] using hn) (fun j => ?_) i
    change |x j| ≤ r
    have le : (x j)^2 ≤ energy x :=
      single_le_sum (f := fun k => (x k)^2) (fun k _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (x j), abs_nonneg (x j)]
  calc V x ≤ ∏ i : Fin 7, ∏ _j ∈ univ.erase i, (2*r) := by
         apply Finset.prod_le_prod (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
         exact fun i _ => Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
           linarith [abs_sub (angle x i) (angle x j), one i, one j])
       _ = 2^42 * (energy x)^21 := by
         simp only [prod_const, card_erase_of_mem, mem_univ, card_univ, Fintype.card_fin]
         norm_num
         rw [← pow_mul, mul_pow, ← hr, ← pow_mul]
         norm_num

private noncomputable def C : ℝ := 2^42 * (Nat.factorial 21 : ℝ) * 512^21

private lemma polynomial_bound (x : E) : V x * Real.exp (-energy x / 256) ≤
    C * Real.exp (-energy x / 512) := by
  let e := energy x
  have h := Real.pow_div_factorial_le_exp (e/512) (div_nonneg (energy_nonneg x) (by norm_num)) 21
  have hfac : (0:ℝ) < Nat.factorial 21 := by positivity
  have upper : e^21 ≤ (Nat.factorial 21 : ℝ)*512^21 * Real.exp (e/512) := by
    have hh := (div_le_iff₀ hfac).mp h
    rw [div_pow, div_le_iff₀ (by positivity)] at hh
    linarith
  calc _ ≤ (2^42 * e^21) * Real.exp (-e / 256) :=
            mul_le_mul_of_nonneg_right (V_bound _) (Real.exp_pos _).le
       _ ≤ (2^42 * ((Nat.factorial 21 : ℝ)*512^21 * Real.exp (e/512))) *
            Real.exp (-e/256) := by gcongr
       _ = _ := by
         unfold C
         rw [show -(energy x)/512 = e/512 + (-e/256) by dsimp [e]; ring, Real.exp_add]
         ring

private lemma integrable_majorant : Integrable (fun x : E => C * Real.exp (-energy x / 512)) := by
  have H := Integrable.fintype_prod (μ := fun _ : Fin 6 => (volume : Measure ℝ))
    (f := fun (_ : Fin 6) (u : ℝ) => Real.exp (-(1/512)*u^2))
    (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/512))
  apply (H.const_mul C).congr
  exact Filter.Eventually.of_forall fun x => by
    change C * (∏ i, Real.exp (-(1/512) * x i^2)) = C * Real.exp (-energy x / 512)
    rw [← Real.exp_sum, ← mul_sum, energy]
    ring_nf

private noncomputable def core (n : ℕ) (b : Bool) (x : E) :=
  W x * ((F false x) * (F b x)^(n-1)).re

private noncomputable def scaled (n : ℕ) (b : Bool) (x : E) :=
  (Real.sqrt n)^42 * domain.indicator (core n b) (scale n • x)

private noncomputable def limitFn (b : Bool) (x : E) :=
  V x * Real.exp (-h b * quad x / 2)

private lemma limit_cont (b : Bool) : Continuous (limitFn b) :=
  V_cont.mul (Real.continuous_exp.comp ((continuous_const.mul quad_cont).div_const _))

private lemma domain_meas : MeasurableSet domain := by
  change MeasurableSet {x : E | ∀ i, |x i| ≤ Real.pi}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : Fin 6 =>
    (isClosed_le (continuous_abs.comp (continuous_apply i : Continuous (fun x : E => x i)))
      continuous_const).measurableSet

private lemma scaled_meas (n : ℕ) (b : Bool) : AEStronglyMeasurable (scaled n b) := by
  have hc : Continuous (core n b) := W_cont.mul
    (Complex.continuous_re.comp ((F_cont false).mul ((F_cont b).pow _)))
  exact (measurable_const.mul
    ((hc.measurable.indicator domain_meas).comp (continuous_const_smul _).measurable)).aestronglyMeasurable

private lemma scaled_limit (b : Bool) (x : E) :
    Tendsto (fun n => scaled n b x) atTop (𝓝 (limitFn b x)) := by
  have hz := (F_cont false).continuousAt.tendsto.comp (rescale_zero x)
  rw [F_zero] at hz
  have hp := Complex.continuous_re.continuousAt.tendsto.comp (hz.mul (kernel_power b x))
  simp only [one_mul, Complex.ofReal_re] at hp
  have H := (scaled_W x).mul hp
  have box : ∀ᶠ n in atTop, scale n • x ∈ domain := by
    apply Filter.eventually_all.mpr
    intro i
    have H := ((continuous_apply i).abs.continuousAt.tendsto.comp (rescale_zero x))
    have L : |(0 : E) i| < Real.pi := by simpa using Real.pi_pos
    exact (H.eventually_lt_const L).mono (fun _ q => q.le)
  apply H.congr'
  filter_upwards [box] with n hn
  simp only [scaled, Set.indicator_of_mem hn, core, Function.comp_apply, mul_assoc]

private lemma scaled_bound (b : Bool) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    ‖scaled n b x‖ ≤ C * Real.exp (-energy x / 512) := by
  by_cases hx : scale n • x ∈ domain
  · have hb := F_bound b _ hx
    have hf : ‖F false (scale n • x)‖ ≤ 1 := (F_bound false _ hx).trans
      (Real.exp_le_one_iff.mpr (by linarith [energy_nonneg (scale n • x)]))
    have hn' : 0 < n := by omega
    have hnR : (n:ℝ) * scale n^2 = 1 := scale_sq hn'
    have hhalf : 1/2 ≤ ((n-1:ℕ):ℝ)*scale n^2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (scale n))]
    have hp : ‖F b (scale n • x)‖^(n-1) ≤ Real.exp (-energy x/256) := by
      apply (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      rw [← Real.exp_nat_mul, Real.exp_le_exp, energy_smul]
      nlinarith [mul_le_mul_of_nonneg_right hhalf (energy_nonneg x)]
    have hr : |((F false (scale n • x)) * F b (scale n • x)^(n-1)).re| ≤
        Real.exp (-energy x/256) := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul hf hp (pow_nonneg (norm_nonneg _) _) zero_le_one
    have hw : 0 ≤ W (scale n • x) := prod_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _
    rw [scaled, Set.indicator_of_mem hx, core, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), abs_mul, abs_of_nonneg hw, ← mul_assoc]
    exact (mul_le_mul (scaled_W_le hn' x) hr (abs_nonneg _) (V_nonneg _)).trans (polynomial_bound x)
  · simp only [scaled, Set.indicator_of_notMem hx, mul_zero, norm_zero]
    exact mul_nonneg (by unfold C; positivity) (Real.exp_pos _).le

private noncomputable def J (n : ℕ) (b : Bool) := ∫ x in domain, core n b x

private lemma integral_limit (b : Bool) :
    Tendsto (fun n : ℕ => (Real.sqrt n)^48 * J n b) atTop (𝓝 (∫ x, limitFn b x)) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun x : E => C * Real.exp (-energy x/512))
    (Eventually.of_forall (fun n => scaled_meas n b))
    ((eventually_ge_atTop 2).mono fun n hn => ae_of_all _ (scaled_bound b hn))
    integrable_majorant (ae_of_all _ (scaled_limit b))
  apply H.congr
  intro n
  unfold scaled scale
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _
    (Real.sqrt_nonneg _), integral_indicator domain_meas]
  simp [smul_eq_mul, J, ← mul_assoc, ← pow_add]

private lemma denominator_pos : 0 < ∫ x, limitFn false x := by
  have hi : Integrable (limitFn false) := integrable_majorant.mono'
    (limit_cont false).aestronglyMeasurable (ae_of_all _ (fun x =>
      le_of_tendsto (scaled_limit false x).norm
        ((eventually_ge_atTop 2).mono fun n hn => scaled_bound false hn x)))
  let x : E := fun i => (i.val+1 : ℕ)
  have he (i : Fin 7) : angle x i = (i.val:ℝ) := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [angle, x]
  have hv : V x ≠ 0 := prod_ne_zero_iff.mpr (fun i _ =>
    prod_ne_zero_iff.mpr (fun j hj => by
      rw [abs_ne_zero, he, he, sub_ne_zero]
      exact fun q => (mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast q.symm))))
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) (limit_cont false) hi
    (fun y => mul_nonneg (V_nonneg y) (Real.exp_pos _).le)
    (mul_ne_zero hv (Real.exp_ne_zero _))

private lemma gaussian_scaling :
    (∫ x, limitFn true x) = (1/(Real.sqrt (63/64:ℝ))^48) * ∫ x, limitFn false x := by
  let r := Real.sqrt (63/64:ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r^2 = (63/64:ℝ) := Real.sq_sqrt (by norm_num)
  have scale_gauss (x : E) : limitFn true x = (r^42)⁻¹ * limitFn false (r • x) := by
    simp only [limitFn, V_smul, quad_smul, abs_of_pos hr, h, ↓reduceIte, Bool.false_eq_true]
    rw [hr2]
    field_simp [hr.ne']
  simp_rw [scale_gauss]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le)]
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  change _ = 1/r^48 * _
  field_simp [hr.ne']

private lemma ratio : Tendsto (fun n => J n true / J n false) atTop
    (𝓝 (1/(Real.sqrt (63/64:ℝ))^48)) := by
  have H := (integral_limit true).div (integral_limit false) denominator_pos.ne'
  rw [gaussian_scaling, mul_div_cancel_right₀ _ denominator_pos.ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne')

theorem main : OMA.R_oeis_a227598_R1.H2 := by
  apply ratio.congr
  intro n
  let c : ℝ := (Nat.factorial 7 : ℝ) * (2*Real.pi)^6
  have hc : c ≠ 0 := by dsimp [c]; positivity
  change _ = ((_ / c) / (_ / c))
  rw [div_div_div_cancel_right₀ hc]
  simp [J, core, F, raw, phase, z, cis, angle, W, domain, div_pow]

end A227598

theorem OMA.solution : OMA.R_oeis_a227598_R1.H2 := A227598.main
