import OMAStatements.S_mo_204500

open Filter MeasureTheory Set Real
open scoped Topology ContDiff

namespace OMA.Mo204500

open OMA.S_mo_204500

/- A nonzero limit of the scaled error gives the sharp power of decay. -/
private theorem q0 (e : ℕ → ℝ) (C : ℝ) (hC : C ≠ 0)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * e n) atTop (𝓝 C)) :
    (∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → |e n| ≤ K / (n : ℝ) ^ (3 : ℕ)) ∧
      ∀ s : ℝ, 3 < s → ¬ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
        |e n| ≤ K / (n : ℝ) ^ s := by
  have ha : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * |e n|) atTop (𝓝 |C|) := by
    simpa only [Function.comp_def, abs_mul, abs_pow, Nat.abs_cast] using
      (continuous_abs.tendsto C).comp h
  have hab : 0 < |C| := abs_pos.mpr hC
  constructor
  · have hb := ha.eventually_lt_const (show |C| < |C| + 1 by linarith)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hb
    let B : ℝ := ∑ i ∈ Finset.range m, (i : ℝ) ^ 3 * |e i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨|C| + 1 + B, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [mul_comm]
    by_cases hmn : m ≤ n
    · have hh := hm n hmn
      exact hh.le.trans (le_add_of_nonneg_right hB)
    · have hh : (n : ℝ) ^ 3 * |e n| ≤ B :=
        Finset.single_le_sum (f := fun i : ℕ => (i : ℝ) ^ 3 * |e i|)
          (fun i (_ : i ∈ Finset.range m) => by positivity)
          (Finset.mem_range.mpr (lt_of_not_ge hmn))
      exact hh.trans (le_add_of_nonneg_left (by positivity))
  · intro s hs
    rintro ⟨K, hK⟩
    have hl := ha.eventually_const_lt (show |C| / 2 < |C| by linarith)
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (s - 3)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    have hg' := (tendsto_atTop.1 hg) (max 1 (K / (|C| / 2) + 1))
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, hln, hgn, hn⟩ := (hl.and (hg'.and h1)).exists
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp : (n : ℝ) ^ s = (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (s - 3) := by
      conv_lhs => rw [show s = 3 + (s - 3) by ring, Real.rpow_add hn0]
      rw [Real.rpow_ofNat]
    have hbound := (le_div_iff₀ (Real.rpow_pos_of_pos hn0 s)).mp (hK n hn)
    rw [hp, ← mul_assoc, mul_comm |e n|] at hbound
    have hlt : K / (|C| / 2) < (n : ℝ) ^ (s - 3) :=
      (show K / (|C| / 2) < K / (|C| / 2) + 1 by linarith).trans_le
        ((le_max_right _ _).trans hgn)
    have hlt' := (div_lt_iff₀ (show 0 < |C| / 2 by positivity)).mp hlt
    have hm := mul_lt_mul_of_pos_right hln (Real.rpow_pos_of_pos hn0 (s - 3))
    rw [mul_comm] at hlt'
    exact (not_lt_of_ge hbound) (hlt'.trans hm)

private theorem q1 (x : Fin 3 → ℝ) : nsq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold nsq at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> assumption
  · rintro rfl
    simp [nsq]

private theorem q2 {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < nsq x :=
  lt_of_le_of_ne (by unfold nsq; positivity) (Ne.symm (mt (q1 x).mp hx))

private theorem q3 (q a b : ℝ) (hq : 0 < q) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => (t - a) * exp (-q * t)) (Ioi b) ∧
    (∫ t in Ioi b, (t - a) * exp (-q * t)) =
      exp (-q * b) * ((b - a) / q + 1 / q ^ 2) := by
  let G : ℝ → ℝ := fun t => -((t - a) / q + 1 / q ^ 2) * exp (-q * t)
  have hd (t : ℝ) : HasDerivAt G ((t - a) * exp (-q * t)) t := by
    have h₁ := (((hasDerivAt_id t).sub_const a).div_const q).add_const (1 / q ^ 2)
    have h₂ := ((hasDerivAt_id t).const_mul (-q)).exp
    convert h₁.neg.mul h₂ using 1
    all_goals first | rfl | (simp [id]; field_simp [hq.ne']; ring)
  have hnon (t : ℝ) (ht : t ∈ Ioi b) : 0 ≤ (t - a) * exp (-q * t) :=
    mul_nonneg (sub_nonneg.mpr (hab.trans ht.le)) (exp_pos _).le
  have h₀ : Tendsto (fun t : ℝ => exp (-q * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have h₁ : Tendsto (fun t : ℝ => t * exp (-q * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq
  have hG : Tendsto G atTop (𝓝 0) := by
    have hrew : G = fun t => -(q⁻¹ * (t * exp (-q * t)) +
        (1 / q ^ 2 - a / q) * exp (-q * t)) := by
      funext t
      dsimp [G]
      ring
    rw [hrew]
    have H := ((h₁.const_mul q⁻¹).add (h₀.const_mul (1 / q ^ 2 - a / q))).neg
    convert H using 1
    simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) hnon hG, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) hnon hG]
  dsimp [G]
  ring

private theorem q4 (D : ℝ → ℝ) (hm : Measurable D)
    (hi : IntegrableOn (fun t : ℝ => t * D t) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (((n : ℝ)⁻¹) ^ (2 : ℕ)),
      (t - ((n : ℝ)⁻¹) ^ (2 : ℕ)) * D t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), t * D t)) := by
  let h : ℕ → ℝ := fun n => ((n : ℝ)⁻¹) ^ (2 : ℕ)
  have h₀ : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.pow 2
  have hconv : ∀ n : ℕ,
      (∫ t in Ioi (h n), (t - h n) * D t) =
      ∫ t in Ioi (0 : ℝ), (Ioi (h n)).indicator (fun t => (t - h n) * D t) t := by
    intro n
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by dsimp [h]; positivity))]
  change Tendsto (fun n : ℕ => ∫ t in Ioi (h n), (t - h n) * D t) _ _
  simp_rw [hconv]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖t * D t‖) ?_ hi.norm ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    exact ((measurable_id.sub_const _).mul hm).indicator measurableSet_Ioi
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hn0 : 0 ≤ h n := by dsimp [h]; positivity
    by_cases hnt : t ∈ Ioi (h n)
    · rw [indicator_of_mem hnt, norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hnt.le),
        Real.norm_of_nonneg (mem_Ioi.mp ht).le]
      exact mul_le_mul_of_nonneg_right (sub_le_self t hn0) (norm_nonneg _)
    · rw [indicator_of_notMem hnt, norm_zero]
      exact norm_nonneg _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have H : Tendsto (fun n => (t - h n) * D t) atTop (𝓝 (t * D t)) := by
      simpa only [sub_zero] using (((tendsto_const_nhds (x := t)).sub h₀).mul_const (D t))
    refine H.congr' ?_
    filter_upwards [h₀.eventually_lt_const (mem_Ioi.mp ht)] with n hn
    rw [indicator_of_mem (mem_Ioi.mpr hn)]

/- The transformed quartic terms have a fixed sign at small times. A finite cube of q41 points
bounds the large-time contribution. -/
private theorem q5 {t : ℝ} (ht : 0 < t) (hT : t ≤ 1 / 2)
    (z : ℤ) :
    0 ≤ 3 / 4 - 3 * (π ^ 2 * (z : ℝ) ^ 2 / t) + (π ^ 2 * (z : ℝ) ^ 2 / t) ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
    norm_num
  have hz' : 1 ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have hh : z ^ 2 ≠ 0 := pow_ne_zero _ hz
      have hp : 0 ≤ z ^ 2 := sq_nonneg z
      omega
    exact_mod_cast this
  have hπ : 3 < π := by linarith [Real.pi_gt_d2]
  have h₀ : (3 : ℝ) ≤ π ^ 2 * (z : ℝ) ^ 2 / t := by
    apply (le_div_iff₀ ht).mpr
    have h₁ : (9 : ℝ) ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hz' (sq_nonneg π)]
  nlinarith [mul_nonneg (show 0 ≤ π ^ 2 * (z : ℝ) ^ 2 / t by positivity) (sub_nonneg.mpr h₀)]

private theorem q6 :
    (∫ t in Ioi (1 / 2 : ℝ), (3 / 4 : ℝ) * π ^ (3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) <
      79 / 10 := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1 / 2)]
  have he : (-5 / 2 : ℝ) + 1 = -(3 / 2) := by norm_num
  rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hp : π < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hπ : 0 < π := Real.pi_pos
  have heq : (3 / 4 : ℝ) * π ^ (3 / 2 : ℝ) *
      (-( (1 / 2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ / -(3 / 2)) =
      (2 * π) ^ (3 / 2 : ℝ) / 2 := by
    rw [show (2 * π : ℝ) = π / (1 / 2) by ring, Real.div_rpow hπ.le (by norm_num)]
    ring
  rw [heq]
  have hsq : (((2 * π) ^ (3 / 2 : ℝ)) / 2) ^ (2 : ℕ) = (2 * π) ^ (3 : ℕ) / 4 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * π)]
    norm_num [show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]
  have hcube := pow_lt_pow_left₀ (show 2 * π < (44 / 7 : ℝ) by linarith) (by positivity)
    (show (3 : ℕ) ≠ 0 by decide)
  nlinarith [show 0 ≤ (2 * π) ^ (3 / 2 : ℝ) by positivity]

private theorem q7 : (6064 / 10000 : ℝ) < exp (-1 / 2) := by
  have h := Real.one_sub_div_pow_le_exp_neg (n := 1024) (t := 1 / 2) (by norm_num)
  refine lt_of_lt_of_le ?_ (by simpa only [neg_div] using h)
  rw [show (1 - 1 / 2 / ((1024 : ℕ) : ℝ)) = 2047 / 2048 by norm_num,
    show (1024 : ℕ) = (16 * 8) * 8 by decide, pow_mul, pow_mul]
  have H₁ : (992216 / 1000000 : ℝ) ≤ (2047 / 2048 : ℝ) ^ 16 := by norm_num
  have H₂ : (939398 / 1000000 : ℝ) ≤ (992216 / 1000000 : ℝ) ^ 8 := by norm_num
  have H₃ : (6064 / 10000 : ℝ) < (939398 / 1000000 : ℝ) ^ 8 := by norm_num
  exact H₃.trans_le (pow_le_pow_left₀ (by norm_num)
    (H₂.trans (pow_le_pow_left₀ (by norm_num) H₁ 8)) 8)

private def q8 (k : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => k i

private def q9 (k : Fin 3 → ℤ) : ℕ :=
  (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 + (k 2).natAbs ^ 2

private theorem q10 (k : Fin 3 → ℤ) : (q9 k : ℝ) = nsq (q8 k) := by
  simp [q9, nsq, q8, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private def q11 : Fin 7 × Fin 7 × Fin 7 ↪ (Fin 3 → ℤ) where
  toFun k := ![(k.1.val : ℤ) - 3, (k.2.1.val : ℤ) - 3, (k.2.2.val : ℤ) - 3]
  inj' := by
    intro a b h
    have h₀ := congr_fun h 0
    have h₁ := congr_fun h 1
    have h₂ := congr_fun h 2
    simp at h₀ h₁ h₂
    exact Prod.ext (Fin.ext h₀) (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

private noncomputable def q12 (k : Fin 3 → ℤ) : ℝ :=
  (k 0 : ℝ) ^ 4 * (6064 / 10000 : ℝ) ^ q9 k *
    (1 / (2 * q9 k : ℝ) + 1 / (q9 k : ℝ) ^ 2)

private noncomputable def q13 (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 4 * exp (-nsq x * t)

private theorem q14 (k : Fin 3 → ℤ) :
    q12 k ≤ ∫ t in Ioi (1 / 2 : ℝ), t * q13 t (q8 k) := by
  by_cases hk : k = 0
  · subst k
    simp [q12, q8, q13]
  have hx : q8 k ≠ 0 := by
    intro h
    apply hk
    ext i
    have hh : (k i : ℝ) = 0 := congr_fun h i
    exact_mod_cast hh
  have hq : (0 : ℝ) < q9 k := q10 k ▸ q2 hx
  have h := (q3 (q9 k) 0 (1 / 2) hq (by norm_num)).2
  have he (t : ℝ) : t * q13 t (q8 k) =
      (k 0 : ℝ) ^ 4 * ((t - 0) * exp (-q9 k * t)) := by
    simp only [q13, ← q10, q8, sub_zero]
    ring
  simp_rw [he, integral_const_mul, h]
  rw [q12]
  have he₀ : exp (-(q9 k : ℝ) * (1 / 2)) = exp (-1 / 2) ^ q9 k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he₀]
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 6064 / 10000 by norm_num)
    q7.le (q9 k)
  have he₁ : ((1 / 2 : ℝ) - 0) / q9 k + 1 / (q9 k : ℝ) ^ 2 =
      1 / (2 * q9 k : ℝ) + 1 / (q9 k : ℝ) ^ 2 := by ring
  rw [he₁, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

private theorem q15 (k : Fin 3 → ℤ) :
    IntegrableOn (fun t => t * q13 t (q8 k)) (Ioi (1 / 2 : ℝ)) := by
  by_cases hk : k = 0
  · subst k
    simp [q13, q8]
  have hx : q8 k ≠ 0 := by
    intro h
    apply hk
    ext i
    have hh : (k i : ℝ) = 0 := congr_fun h i
    exact_mod_cast hh
  have h := (q3 (nsq (q8 k)) 0 (1 / 2) (q2 hx) (by norm_num)).1
  have he : (fun t => t * q13 t (q8 k)) =
      (fun t => (k 0 : ℝ) ^ 4 * ((t - 0) * exp (-nsq (q8 k) * t))) := by
    funext t
    simp [q13, q8]
    ring
  rw [he]
  exact h.const_mul _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem q16 : (8 : ℝ) <
    ∑ k : Fin 7 × Fin 7 × Fin 7, q12 (q11 k) := by
  let w (a b c : ℕ) : ℝ :=
    let i : ℤ := (a : ℤ) - 3
    let j : ℤ := (b : ℤ) - 3
    let k : ℤ := (c : ℤ) - 3
    let q := i.natAbs ^ 2 + j.natAbs ^ 2 + k.natAbs ^ 2
    (i : ℝ) ^ 4 * (6064 / 10000 : ℝ) ^ q * (1 / (2 * q : ℝ) + 1 / (q : ℝ) ^ 2)
  change 8 < ∑ k : Fin 7 × Fin 7 × Fin 7, w k.1.val k.2.1.val k.2.2.val
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_succ, Fin.val_zero]
  norm_num [w, Int.natAbs]

private theorem q17
    (hs : ∀ t > 1 / 2, Summable (fun k : Fin 3 → ℤ => q13 t (q8 k)))
    (hi : IntegrableOn (fun t => t * ∑' k : Fin 3 → ℤ, q13 t (q8 k))
      (Ioi (1 / 2 : ℝ))) :
    (8 : ℝ) < ∫ t in Ioi (1 / 2 : ℝ), t * ∑' k : Fin 3 → ℤ, q13 t (q8 k) := by
  refine q16.trans_le ?_
  calc
    (∑ k : Fin 7 × Fin 7 × Fin 7, q12 (q11 k)) ≤
        ∑ k : Fin 7 × Fin 7 × Fin 7, ∫ t in Ioi (1 / 2 : ℝ),
          t * q13 t (q8 (q11 k)) :=
      Finset.sum_le_sum fun k _ => q14 _
    _ = ∫ t in Ioi (1 / 2 : ℝ), ∑ k : Fin 7 × Fin 7 × Fin 7,
          t * q13 t (q8 (q11 k)) :=
      (integral_finsetSum _ (fun k _ => q15 _)).symm
    _ ≤ _ := by
      refine setIntegral_mono_on (integrable_finsetSum _ (fun k _ =>
        q15 (q11 k))) hi measurableSet_Ioi ?_
      intro t ht
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by linarith [mem_Ioi.mp ht])
      calc
        (∑ i, q13 t (q8 (q11 i))) =
            ∑ k ∈ Finset.univ.map q11, q13 t (q8 k) := by
          exact (Finset.sum_map _ _ (fun k => q13 t (q8 k))).symm
        _ ≤ _ := (hs t ht).sum_le_tsum _ (fun k _ => by unfold q13; positivity)

private def q18 : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun k := (k 0, k 1, k 2)
  invFun k := ![k.1, k.2.1, k.2.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem q19 {u v w : ℤ → ℝ} (hu : Summable u)
    (hv : Summable v) (hw : Summable w) :
    Summable (fun k : Fin 3 → ℤ => u (k 0) * (v (k 1) * w (k 2))) := by
  exact (q18.summable_iff (f := fun k : ℤ × ℤ × ℤ => u k.1 * (v k.2.1 * w k.2.2))).mpr
    (summable_mul_of_summable_norm hu.norm (summable_mul_of_summable_norm hv.norm hw.norm).norm)

private theorem q20 {u v w : ℤ → ℝ} (hu : Summable u)
    (hv : Summable v) (hw : Summable w) :
    (∑' k : Fin 3 → ℤ, u (k 0) * (v (k 1) * w (k 2))) =
      (∑' k, u k) * ((∑' k, v k) * (∑' k, w k)) := by
  rw [tsum_mul_tsum_of_summable_norm hv.norm hw.norm,
    tsum_mul_tsum_of_summable_norm hu.norm (summable_mul_of_summable_norm hv.norm hw.norm).norm]
  exact (q18.tsum_eq (fun k : ℤ × ℤ × ℤ => u k.1 * (v k.2.1 * w k.2.2)))

private theorem q21 (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => (k : ℝ) ^ p * exp (-a * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => (n : ℝ) ^ p * exp (-a * (n : ℝ) ^ 2)) := by
    refine (Real.summable_pow_mul_exp_neg_nat_mul p ha).of_nonneg_of_le
      (fun _ => by positivity) (fun n => ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h₀ : n ≤ n ^ 2 := by cases n <;> simp [pow_two]
    have h₁ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h₀
    exact mul_le_mul_of_nonpos_left h₁ (by linarith)
  refine ⟨by simpa using h, ?_⟩
  have H := h.mul_left ((-1 : ℝ) ^ p)
  apply H.congr
  intro n
  push_cast
  rw [neg_pow, neg_sq]
  ring

private theorem q22 {t : ℝ} (ht : 0 < t) :
    Summable (fun k : Fin 3 → ℤ => q13 t (q8 k)) := by
  have H := q19 (q21 4 ht) (q21 0 ht)
    (q21 0 ht)
  convert H using 1
  funext k
  rw [q13, nsq, show -(q8 k 0 ^ 2 + q8 k 1 ^ 2 + q8 k 2 ^ 2) * t =
    -t * q8 k 0 ^ 2 + (-t * q8 k 1 ^ 2 + -t * q8 k 2 ^ 2) by ring]
  simp [q8, exp_add, mul_assoc]

/- Differentiating the Gaussian q23 identity twice gives the transformation for the fourth
q13. -/
private noncomputable def q23 (p : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) ^ (2 * p) * exp (-t * (k : ℝ) ^ 2)

private theorem q24 (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (q23 p) (-q23 (p + 1) t) t := by
  let g (k : ℤ) (s : ℝ) := (k : ℝ) ^ (2 * p) * exp (-s * (k : ℝ) ^ 2)
  let g' (k : ℤ) (s : ℝ) := -((k : ℝ) ^ (2 * (p + 1)) * exp (-s * (k : ℝ) ^ 2))
  have hnon (k : ℤ) : 0 ≤ (k : ℝ) ^ (2 * (p + 1)) := by
    rw [pow_mul]
    positivity
  have hd (k : ℤ) (s : ℝ) (_ : s ∈ Ioi (t / 2)) : HasDerivAt (g k) (g' k s) s := by
    have H := ((((hasDerivAt_id s).neg).mul_const ((k : ℝ) ^ 2)).exp).const_mul
      ((k : ℝ) ^ (2 * p))
    convert H using 1
    all_goals first | rfl | (simp [g', id, show 2 * (p + 1) = 2 * p + 2 by omega, pow_add]; ring)
  have hbd (k : ℤ) (s : ℝ) (hs : s ∈ Ioi (t / 2)) :
      ‖g' k s‖ ≤ (k : ℝ) ^ (2 * (p + 1)) * exp (-(t / 2) * (k : ℝ) ^ 2) := by
    change ‖-((k : ℝ) ^ (2 * (p + 1)) * exp (-s * (k : ℝ) ^ 2))‖ ≤ _
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (hnon k) (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hnon k)
    exact mul_le_mul_of_nonneg_right (by linarith [mem_Ioi.mp hs]) (sq_nonneg _)
  have ht' : t ∈ Ioi (t / 2) := by exact mem_Ioi.mpr (by linarith)
  have H := hasDerivAt_tsum_of_isPreconnected
    (q21 (2 * (p + 1)) (by linarith : 0 < t / 2)) isOpen_Ioi
    (convex_Ioi (t / 2)).isPreconnected hd hbd ht' (q21 (2 * p) ht) ht'
  have he : (∑' k, g' k t) = -q23 (p + 1) t := by simp [g', q23, tsum_neg]
  rw [← he]
  exact H

private theorem q25 {t : ℝ} (ht : 0 < t) :
    q23 0 t = sqrt π * t ^ (-1 / 2 : ℝ) * q23 0 (π ^ 2 / t) := by
  have hπ := Real.pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq (a := t / π) (div_pos ht hπ)
  simp only [q23, mul_zero, pow_zero, one_mul]
  have hl : -π * (t / π) = -t := by field_simp
  have hr : -π / (t / π) = -(π ^ 2 / t) := by field_simp
  rw [hl, hr] at h
  rw [h, Real.div_rpow ht.le hπ.le, neg_div, Real.rpow_neg ht.le]
  simp [Real.sqrt_eq_rpow, div_eq_mul_inv]

private noncomputable def q26 (t : ℝ) : ℝ := sqrt π * t ^ (-1 / 2 : ℝ)

private noncomputable def q27 (t : ℝ) : ℝ := π ^ 2 / t

private theorem q28 {t : ℝ} (ht : 0 < t) :
    HasDerivAt q26 (-q26 t / (2 * t)) t := by
  have H := (hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul (sqrt π)
  have he : sqrt π * ((-1 / 2 : ℝ) * t ^ (-1 / 2 - 1 : ℝ)) = -q26 t / (2 * t) := by
    rw [Real.rpow_sub_one ht.ne']
    unfold q26
    ring
  rw [← he]
  exact H

private theorem q29 {t : ℝ} (ht : 0 < t) :
    HasDerivAt q27 (-q27 t / t) t := by
  have H := (hasDerivAt_const t (π ^ 2)).div (hasDerivAt_id t) ht.ne'
  have he : (0 * id t - π ^ 2 * 1) / id t ^ 2 = -q27 t / t := by
    simp [q27, pow_two, div_div, neg_div]
  rw [← he]
  exact H

private theorem q30 {t : ℝ} (ht : 0 < t) :
    q23 1 t = q26 t / t * (q23 0 (q27 t) / 2 - q27 t * q23 1 (q27 t)) := by
  have hD : 0 < q27 t := by unfold q27; positivity
  have Hd := ((q28 ht).mul ((q24 0 hD).comp t (q29 ht)))
  have He : (fun s => q26 s * q23 0 (q27 s)) =ᶠ[𝓝 t] q23 0 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (q25 hs).symm
  have H := (Hd.congr_of_eventuallyEq He.symm).deriv.symm.trans (q24 0 ht).deriv
  simp only [Function.comp_apply, zero_add] at H
  rw [← neg_inj, ← H]
  field_simp [ht.ne']
  ring

private theorem q31 {t : ℝ} (ht : 0 < t) :
    q23 2 t = q26 t / t ^ 2 *
      (3 / 4 * q23 0 (q27 t) - 3 * q27 t * q23 1 (q27 t) +
        q27 t ^ 2 * q23 2 (q27 t)) := by
  have hD : 0 < q27 t := by unfold q27; positivity
  have Hd := q29 ht
  have h1 := (q24 0 hD).comp t Hd
  have h2 := (q24 1 hD).comp t Hd
  have Hp := (q28 ht).div (hasDerivAt_id t) ht.ne'
  have Hr := Hp.mul ((h1.div_const 2).sub (Hd.mul h2))
  have He : (fun s => q26 s / s * (q23 0 (q27 s) / 2 -
      q27 s * q23 1 (q27 s))) =ᶠ[𝓝 t] q23 1 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (q30 hs).symm
  have H := (Hr.congr_of_eventuallyEq He.symm).deriv.symm.trans (q24 1 ht).deriv
  simp only [Function.comp_apply, id_eq, zero_add, Nat.reduceAdd, Pi.sub_apply, Pi.mul_apply, Pi.div_apply] at H
  rw [← neg_inj]
  rw [← H]
  field_simp
  ring

private theorem q32 (h : ℝ) (x : Fin 3 → ℝ) : nsq (h • x) = h ^ 2 * nsq x := by
  simp [nsq, Pi.smul_apply, smul_eq_mul]
  ring

private theorem q33 (x : Fin 3 → ℝ) : x 0 ^ 4 / nsq x ^ 2 ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    simp [nsq]
  apply (div_le_iff₀ (pow_pos (q2 hx) 2)).mpr
  rw [one_mul, show x 0 ^ 4 = (x 0 ^ 2) ^ 2 by ring]
  apply pow_le_pow_left₀ (sq_nonneg _)
  unfold nsq
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem q34 {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ) :
    IntegrableOn (fun t => (t - h ^ 2) * q13 t x) (Ioi (h ^ 2)) ∧
    f (fun y => exp (-nsq y)) (h • x) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * q13 t x := by
  by_cases hx : x = 0
  · subst x
    simp [f, q13]
  have hq := q2 hx
  have hx' : h • x ≠ 0 := smul_ne_zero hh.ne' hx
  have H := q3 (nsq x) (h ^ 2) (h ^ 2) hq le_rfl
  have he : (fun t => (t - h ^ 2) * q13 t x) =
      (fun t => x 0 ^ 4 * ((t - h ^ 2) * exp (-nsq x * t))) := by
    funext t
    unfold q13
    ring
  rw [he, integral_const_mul, H.2, f, if_neg hx', q32]
  refine ⟨H.1.const_mul _, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, sub_self, zero_div, zero_add]
  rw [show -(h ^ 2 * nsq x) = -nsq x * h ^ 2 by ring]
  field_simp [hh.ne', hq.ne']

private theorem q35 (h : ℝ) (x : Fin 3 → ℝ) :
    0 ≤ f (fun y => exp (-nsq y)) (h • x) ∧
      f (fun y => exp (-nsq y)) (h • x) ≤ exp (-nsq x * h ^ 2) := by
  by_cases hx : h • x = 0
  · simp [f, hx, exp_nonneg]
  rw [f, if_neg hx]
  constructor
  · positivity
  · rw [q32, show -(h ^ 2 * nsq x) = -nsq x * h ^ 2 by ring]
    simpa only [one_mul, q32] using mul_le_mul_of_nonneg_right (q33 (h • x))
      (exp_nonneg (-nsq x * h ^ 2))

private theorem q36 {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Fin 3 → ℝ => exp (-nsq x * a)) := by
  have h : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, exp (-a * x i ^ 2)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ha)
  have he (x : Fin 3 → ℝ) : exp (-nsq x * a) = ∏ i : Fin 3, exp (-a * x i ^ 2) := by
    rw [← exp_sum, Fin.sum_univ_three, nsq]
    congr 1
    ring
  simpa only [he] using h

private theorem q37 {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin 3 → ℤ => exp (-nsq (q8 k) * a)) := by
  have h₀ : Summable (fun k : ℤ => exp (-a * (k : ℝ) ^ 2)) := by
    simpa using q21 0 ha
  have h := q19 h₀ h₀ h₀
  apply h.congr
  intro k
  rw [← exp_add, ← exp_add, nsq]
  simp only [q8]
  congr 1
  ring

private theorem q38 {h : ℝ} (hh : 0 < h) :
    (∫ x, f (fun y => exp (-nsq y)) (h • x)) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * ∫ x, q13 t x := by
  let μ : Measure ℝ := volume.restrict (Ioi (h ^ 2))
  let G : (Fin 3 → ℝ) × ℝ → ℝ := fun p => (p.2 - h ^ 2) * q13 p.2 p.1
  have hnsq : Continuous nsq := by unfold nsq; fun_prop
  have hG : Continuous G := by unfold G q13; fun_prop
  have he (x : Fin 3 → ℝ) : (∫ t, ‖G (x,t)‖ ∂μ) = f (fun y => exp (-nsq y)) (h • x) := by
    rw [(q34 hh x).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (by unfold q13; positivity))
  have hi : Integrable G (volume.prod μ) := by
    apply (integrable_prod_iff hG.measurable.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun x => (q34 hh x).1), ?_⟩
    simp_rw [he]
    apply (q36 (pow_pos hh 2)).mono'
    · apply Measurable.aestronglyMeasurable
      have hf : Measurable (f (fun y => exp (-nsq y))) := by
        unfold f
        exact Measurable.ite (isClosed_singleton.measurableSet) measurable_const (by fun_prop)
      exact hf.comp (by fun_prop)
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (q35 h x).1]
        exact (q35 h x).2
  calc
    _ = ∫ x, ∫ t, G (x,t) ∂μ := by simp_rw [(q34 hh _).2]; rfl
    _ = ∫ t, (∫ x, G (x,t)) ∂μ :=
      integral_integral_swap (f := fun x t => G (x,t)) hi
    _ = _ := by simp [G, μ, integral_const_mul]

private theorem q39 {h : ℝ} (hh : 0 < h) :
    (∑' k : Fin 3 → ℤ, f (fun y => exp (-nsq y)) (h • q8 k)) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * ∑' k : Fin 3 → ℤ, q13 t (q8 k) := by
  simp_rw [(q34 hh _).2, ← tsum_mul_left]
  apply integral_tsum_of_summable_integral_norm (fun k => (q34 hh _).1)
  have he (k : Fin 3 → ℤ) :
      (∫ t in Ioi (h ^ 2), ‖(t - h ^ 2) * q13 t (q8 k)‖) =
        f (fun y => exp (-nsq y)) (h • q8 k) := by
    rw [(q34 hh _).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (by unfold q13; positivity))
  simp_rw [he]
  exact (q37 (pow_pos hh 2)).of_nonneg_of_le
    (fun k => (q35 h (q8 k)).1)
    (fun k => (q35 h (q8 k)).2)

private noncomputable def q40 (t : ℝ) : ℝ := (3 / 4) * π ^ (3 / 2 : ℝ) * t ^ (-7 / 2 : ℝ)

private noncomputable def q41 (t : ℝ) : ℝ := ∑' k : Fin 3 → ℤ, q13 t (q8 k)

private noncomputable def q42 (t : ℝ) : ℝ := q40 t - q41 t

private theorem q43 {t : ℝ} (ht : 0 < t) :
    q40 t = 3 / 4 * (q26 t) ^ 3 / t ^ 2 := by
  have h₁ : (sqrt π) ^ (3 : ℕ) = π ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    norm_num
  have h₂ : (t ^ (-1 / 2 : ℝ)) ^ (3 : ℕ) = t ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    norm_num
  rw [q40, q26, mul_pow, h₁, h₂, div_eq_mul_inv, ← mul_assoc]
  have hpow : t ^ (-7 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) * (t ^ (2 : ℕ))⁻¹ := by
    rw [show (-7 / 2 : ℝ) = -3 / 2 + -(2 : ℝ) by norm_num, Real.rpow_add ht,
      Real.rpow_neg ht.le, Real.rpow_ofNat]
  rw [hpow]
  ring

private theorem q44 {t : ℝ} (ht : 0 < t) :
    t * q40 t = (3 / 4) * π ^ (3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ) := by
  have he : t * t ^ (-7 / 2 : ℝ) = t ^ (-5 / 2 : ℝ) := by
    rw [show (-5 / 2 : ℝ) = 1 + (-7 / 2) by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [q40, ← he]
  ring

private theorem q45 {t : ℝ} (ht : 0 < t) :
    q41 t = q23 2 t * (q23 0 t * q23 0 t) := by
  have h := q20 (q21 4 ht) (q21 0 ht)
    (q21 0 ht)
  rw [q41]
  unfold q23
  convert h using 1
  apply tsum_congr
  intro k
  rw [q13, nsq, show -(q8 k 0 ^ 2 + q8 k 1 ^ 2 + q8 k 2 ^ 2) * t =
    -t * q8 k 0 ^ 2 + (-t * q8 k 1 ^ 2 + -t * q8 k 2 ^ 2) by ring]
  simp [q8, exp_add, mul_assoc]

private theorem q46 {t : ℝ} (ht : 0 < t) : 1 ≤ q23 0 t := by
  simpa [q23] using (q21 0 ht).sum_le_tsum ({0} : Finset ℤ)
    (fun z _ => by positivity)

set_option maxHeartbeats 1500000 in
private theorem q47 {t : ℝ} (ht : 0 < t) (hT : t ≤ 1 / 2) : q42 t ≤ 0 := by
  let d := q27 t
  have hd : 0 < d := by dsimp [d, q27]; positivity
  have hp : 0 ≤ q26 t := by unfold q26; positivity
  have h₀ : q26 t ≤ q23 0 t := by
    rw [q25 ht]
    exact le_mul_of_one_le_right hp (q46 hd)
  let u (z : ℤ) := (3 / 4 - 3 * (d * (z : ℝ) ^ 2) + (d * (z : ℝ) ^ 2) ^ 2) *
    exp (-d * (z : ℝ) ^ 2)
  have he (z : ℤ) : u z =
      (3 / 4) * ((z : ℝ) ^ 0 * exp (-d * (z : ℝ) ^ 2)) -
      (3 * d) * ((z : ℝ) ^ 2 * exp (-d * (z : ℝ) ^ 2)) +
      d ^ 2 * ((z : ℝ) ^ 4 * exp (-d * (z : ℝ) ^ 2)) := by
    dsimp [u]
    ring
  have hsum : Summable u := by
    change Summable (fun z => u z)
    simp_rw [he]
    exact (((q21 0 hd).mul_left _).sub
      ((q21 2 hd).mul_left _)).add ((q21 4 hd).mul_left _)
  have hu (z : ℤ) : 0 ≤ u z := by
    apply mul_nonneg _ (exp_nonneg _)
    have hdz : d * (z : ℝ) ^ 2 = π ^ 2 * (z : ℝ) ^ 2 / t := by
      unfold d q27
      ring
    rw [hdz]
    exact q5 ht hT z
  have hsum0 : (3 / 4 : ℝ) ≤ ∑' z, u z := by
    simpa [u] using hsum.sum_le_tsum ({0} : Finset ℤ) (fun z _ => hu z)
  have he' : (∑' z, u z) =
      3 / 4 * q23 0 d - 3 * d * q23 1 d + d ^ 2 * q23 2 d := by
    simp_rw [he]
    have h₀s := (q21 0 hd).mul_left (3 / 4)
    have h₁s := (q21 2 hd).mul_left (3 * d)
    have h₂s := (q21 4 hd).mul_left (d ^ 2)
    rw [(h₀s.sub h₁s).tsum_add h₂s, h₀s.tsum_sub h₁s,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rfl
  have h₂ : q26 t / t ^ 2 * (3 / 4) ≤ q23 2 t := by
    rw [q31 ht]
    exact mul_le_mul_of_nonneg_left (he' ▸ hsum0) (by positivity)
  have hb₀ : 0 ≤ q23 0 t := hp.trans h₀
  have hb₂ : 0 ≤ q26 t / t ^ 2 * (3 / 4) := by positivity
  rw [q42, sub_nonpos, q45 ht, q43 ht]
  calc
    _ = (q26 t / t ^ 2 * (3 / 4)) * (q26 t * q26 t) := by ring
    _ ≤ _ := mul_le_mul h₂ (mul_le_mul h₀ h₀ hp hb₀) (mul_nonneg hp hp) (hb₂.trans h₂)

private theorem q48 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * q40 t) (Ioi a) := by
  have H := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1) ha).const_mul
    ((3 / 4 : ℝ) * π ^ (3 / 2 : ℝ))
  exact IntegrableOn.congr_fun H (fun t ht => (q44 (ha.trans ht)).symm) measurableSet_Ioi

private theorem q49
    (hi : IntegrableOn (fun t => t * q42 t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), t * q42 t) < -(2 / 25) := by
  have hs : IntegrableOn (fun t => t * q42 t) (Ioc 0 (1 / 2)) :=
    hi.mono_set Ioc_subset_Ioi_self
  have hl : IntegrableOn (fun t => t * q42 t) (Ioi (1 / 2)) :=
    hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have hs0 : (∫ t in Ioc (0 : ℝ) (1 / 2), t * q42 t) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioc
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (q47 ht.1 ht.2)
  have hC := q48 (by norm_num : (0 : ℝ) < 1 / 2)
  have hL : IntegrableOn (fun t => t * q41 t) (Ioi (1 / 2)) := by
    have H := hC.sub hl
    have he : (fun t : ℝ => t * q40 t - t * q42 t) = fun t => t * q41 t := by
      funext t
      unfold q42
      ring
    change IntegrableOn (fun t => t * q40 t - t * q42 t) _ at H
    simpa only [he] using H
  have hCbound : (∫ t in Ioi (1 / 2 : ℝ), t * q40 t) < 79 / 10 := by
    convert q6 using 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      q44 ((by norm_num : (0 : ℝ) < 1 / 2).trans ht))
  have hLbound : (8 : ℝ) < ∫ t in Ioi (1 / 2 : ℝ), t * q41 t :=
    q17 (fun t ht => q22 (by linarith)) hL
  have hsplit : (∫ t in Ioi (1 / 2 : ℝ), t * q42 t) =
      (∫ t in Ioi (1 / 2 : ℝ), t * q40 t) -
      (∫ t in Ioi (1 / 2 : ℝ), t * q41 t) := by
    simpa only [q42, mul_sub] using integral_sub hC hL
  have hd : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2)) :=
    disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
    setIntegral_union hd measurableSet_Ioi hs hl, hsplit]
  linarith

private theorem q50 {t : ℝ} (ht : 0 < t) :
    (∫ x, q13 t x) = q40 t := by
  let g : Fin 3 → ℝ → ℝ := ![fun x => x ^ 4 * exp (-t * x ^ 2),
    fun x => exp (-t * x ^ 2), fun x => exp (-t * x ^ 2)]
  have he (x : Fin 3 → ℝ) : q13 t x = ∏ i : Fin 3, g i (x i) := by
    rw [Fin.prod_univ_three, q13, nsq, show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * t =
      -t * x 0 ^ 2 + (-t * x 1 ^ 2 + -t * x 2 ^ 2) by ring, exp_add, exp_add]
    change x 0 ^ 4 * _ = (x 0 ^ 4 * exp (-t * x 0 ^ 2)) *
      exp (-t * x 1 ^ 2) * exp (-t * x 2 ^ 2)
    ring
  simp_rw [he, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  change ((∫ x : ℝ, x ^ 4 * exp (-t * x ^ 2)) * (∫ x : ℝ, exp (-t * x ^ 2)) *
    (∫ x : ℝ, exp (-t * x ^ 2))) = q40 t
  have HG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) two_pos (by norm_num) ht
  have g25 : Gamma (5 / 2 : ℝ) = 3 / 4 * sqrt π := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hf : (∫ x : ℝ, x ^ 4 * exp (-t * x ^ 2)) = (3 / 4) * sqrt π * t ^ (-5 / 2 : ℝ) := by
    calc
      _ = ∫ x : ℝ, |x| ^ (4 : ℝ) * exp (-t * |x| ^ (2 : ℝ)) := by
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        rw [Real.rpow_ofNat, Real.rpow_ofNat, sq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
        ring
      _ = _ := by
        change (∫ x : ℝ, (fun y : ℝ => y ^ (4 : ℝ) * exp (-t * y ^ (2 : ℝ))) |x|) = _
        rw [integral_comp_abs (f := fun y : ℝ => y ^ (4 : ℝ) * exp (-t * y ^ (2 : ℝ))), HG]
        norm_num [g25]
        ring
  rw [hf, integral_gaussian, mul_assoc ((3 / 4) * sqrt π * t ^ (-5 / 2 : ℝ)),
    ← sq, sq_sqrt (div_nonneg Real.pi_pos.le ht.le), q40]
  have hπ : sqrt π * π = π ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  rw [show (-7 / 2 : ℝ) = -5 / 2 - 1 by norm_num, Real.rpow_sub_one ht.ne', ← hπ]
  ring

private theorem q51 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * q41 t) (Ioi a) := by
  have hbase := (q3 (1 / 2) 0 a (by norm_num) ha.le).1
  have H := hbase.mul_const (q41 (a / 2))
  refine H.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold q41 q13
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))] with t ht
    have ht0 : 0 < t := ha.trans ht
    have hl0 : 0 ≤ q41 t := by
      unfold q41
      exact tsum_nonneg fun _ => by unfold q13; positivity
    rw [Real.norm_of_nonneg (mul_nonneg ht0.le hl0), sub_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht0.le
    unfold q41
    rw [← tsum_mul_left]
    refine (q22 ht0).tsum_le_tsum ?_
      ((q22 (by linarith : 0 < a / 2)).mul_left _)
    intro k
    by_cases hk : k = 0
    · subst k
      simp [q13, q8]
    have hk' : q8 k ≠ 0 := by
      intro h
      apply hk
      ext i
      have hh : (k i : ℝ) = 0 := congr_fun h i
      exact_mod_cast hh
    have hq : 1 ≤ nsq (q8 k) := by
      rw [← q10]
      have hq0 : 0 < (q9 k : ℝ) := q10 k ▸ q2 hk'
      have hn : 1 ≤ q9 k := by
        exact Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hq0)
      exact_mod_cast hn
    rw [q13, q13, ← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h₁ : t / 2 ≤ t - a / 2 := by linarith [mem_Ioi.mp ht]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ nsq (q8 k) by linarith)
    have h₃ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ t / 2)
    linarith [h₃.trans h₂]

/- The Laplace representation expresses the scaled Gaussian error as a weighted integral of the
difference of the two moments. -/
private theorem q52 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * err (fun x => exp (-nsq x)) n =
      ∫ t in Ioi (((n : ℝ)⁻¹) ^ (2 : ℕ)), (t - ((n : ℝ)⁻¹) ^ (2 : ℕ)) * q42 t := by
  let h := (n : ℝ)⁻¹
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := inv_pos.mpr hn0
  have ha : 0 < h ^ 2 := pow_pos hh 2
  have hM : IntegrableOn (fun t => (t - h ^ 2) * q40 t) (Ioi (h ^ 2)) := by
    apply (q48 ha).mono'
    · unfold q40
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := h ^ 2))] with t ht
      have hnon : 0 ≤ q40 t := by
        have ht0 : 0 < t := ha.trans ht
        unfold q40
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hnon)]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) hnon
  have hL : IntegrableOn (fun t => (t - h ^ 2) * q41 t) (Ioi (h ^ 2)) := by
    apply (q51 ha).mono'
    · unfold q41 q13
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := h ^ 2))] with t ht
      have hnon : 0 ≤ q41 t := tsum_nonneg fun _ => by unfold q13; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hnon)]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) hnon
  have hscale := Measure.integral_comp_smul_of_nonneg volume (f (fun x => exp (-nsq x))) h (hR := hh.le)
  have hC : (n : ℝ) ^ 3 * (∫ x, f (fun y => exp (-nsq y)) x) =
      ∫ t in Ioi (h ^ 2), (t - h ^ 2) * q40 t := by
    rw [show (n : ℝ) ^ 3 = (h ^ 3)⁻¹ by simp [h, inv_pow]]
    simp only [show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp [Module.finrank_fintype_fun_eq_card]] at hscale
    rw [← smul_eq_mul, ← hscale, q38 hh]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [q50 (ha.trans ht)])
  have hS (k : Fin 3 → ℤ) : (fun i => (k i : ℝ) / n) = h • q8 k := by
    funext i
    simp [h, q8, div_eq_mul_inv, mul_comm]
  unfold err
  simp_rw [hS]
  rw [mul_sub, ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ hn0.ne'), one_mul, hC,
    q39 hh]
  simpa only [q42, mul_sub, q41] using (integral_sub hM hL).symm

private abbrev q53 := Fin 3 → ℝ
private abbrev q54 := Fin 3 → ℤ

private theorem q55 : Module.finrank ℝ q53 = 3 := by
  simp [Module.finrank_fintype_fun_eq_card]

private theorem q56 (x : q53) : ‖x‖ ^ 2 ≤ nsq x := by
  have hn : 0 ≤ nsq x := by unfold nsq; positivity
  have h : ‖x‖ ≤ sqrt (nsq x) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have hs : (x i) ^ 2 ≤ nsq x := by
      fin_cases i
      · change x 0 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · change x 1 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · change x 2 ^ 2 ≤ nsq x
        unfold nsq
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [sq_sqrt hn, sq_abs (x i), abs_nonneg (x i), sqrt_nonneg (nsq x)]
  simpa only [sq_sqrt hn] using pow_le_pow_left₀ (norm_nonneg x) h 2

private noncomputable def q57 (x : q53) : ℝ :=
  nsq x + expNegInvGlue (1 - 2 * nsq x)

private theorem q58 (x : q53) : 0 < q57 x := by
  unfold q57
  by_cases hx : x = 0
  · subst x
    simp [nsq, expNegInvGlue.pos_of_pos]
  · exact add_pos_of_pos_of_nonneg (q2 hx) (expNegInvGlue.nonneg _)

private theorem q59 (x : q53) (hx : (1 / 2 : ℝ) ≤ nsq x) : q57 x = nsq x := by
  simp [q57, expNegInvGlue.zero_of_nonpos (show 1 - 2 * nsq x ≤ 0 by linarith)]

private theorem q60 : ContDiff ℝ ∞ nsq := by unfold nsq; fun_prop

private theorem q61 : ContDiff ℝ ∞ q57 := by
  unfold q57
  have h := q60
  exact h.add (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul h)))

private theorem q62 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : F → G) (hH : ContDiff ℝ ∞ H) (a : F) (e : E →L[ℝ] F) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (fun y => H (a + e y)) x =
      (iteratedFDeriv ℝ j H (a + e x)).compContinuousLinearMap (fun _ => e) := by
  have h : ContDiff ℝ ∞ (fun z => H (a + z)) := hH.comp (contDiff_const.add contDiff_id)
  rw [show (fun y => H (a + e y)) = (fun z => H (a + z)) ∘ e by rfl,
    e.iteratedFDeriv_comp_right h x (ENat.natCast_le_of_coe_top_le_withTop le_rfl j), iteratedFDeriv_comp_add_left]

private theorem q63 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : F → ℝ) {s : Set F} (ho : IsOpen s)
    (hH : ContDiffOn ℝ ∞ H s) (a : F) (e : E →L[ℝ] F) (j : ℕ) (x : E) (hx : a + e x ∈ s) :
    iteratedFDeriv ℝ j (fun y => H (a + e y)) x =
      (iteratedFDeriv ℝ j H (a + e x)).compContinuousLinearMap (fun _ => e) := by
  let t := (a + ·) ⁻¹' s
  have ht : IsOpen t := ho.preimage (continuous_const.add continuous_id)
  have he : IsOpen (e ⁻¹' t) := ht.preimage e.continuous
  have hd : ContDiffOn ℝ ∞ (fun z => H (a + z)) t :=
    hH.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hx' : e x ∈ t := hx
  have hh := e.iteratedFDerivWithin_comp_right hd ht.uniqueDiffOn he.uniqueDiffOn hx'
    (i := j) (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  rw [iteratedFDerivWithin_of_isOpen j he hx', iteratedFDerivWithin_of_isOpen j ht hx',
    iteratedFDeriv_comp_add_left] at hh
  exact hh

/- A smooth family that is even in a parameter and vanishes at parameter zero is quadratically
small on compact sets. -/
private theorem q64 (H : ℝ × q53 → ℝ) (hs : ContDiff ℝ ∞ H)
    (hz : ∀ x, H (0, x) = 0) (he : ∀ t x, H (-t, x) = H (t, x)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : q53, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ j (fun y => H (t, y)) x‖ ≤ B * t ^ 2 := by
  let e : q53 →L[ℝ] ℝ × q53 := ContinuousLinearMap.inr ℝ ℝ q53
  let T := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (ι := Fin j) (fun _ => e)
  let D := fun p : ℝ × q53 => T (iteratedFDeriv ℝ j H p)
  have hd : ContDiff ℝ ∞ D :=
    T.contDiff.comp (hs.iteratedFDeriv_right (by
      change ((⊤ : ℕ∞) : ℕ∞ω) + (j : ℕ∞) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      rw [← WithTop.coe_add, top_add]))
  have hD (t : ℝ) (x : q53) : D (t, x) = iteratedFDeriv ℝ j (fun y => H (t, y)) x := by
    have hh := q62 H hs (t, (0 : q53)) e j x
    simpa [D, T, e] using hh.symm
  have hDz (x : q53) : D (0, x) = 0 := by
    rw [hD, show (fun y => H (0, y)) = fun _ => 0 from funext hz]
    cases j <;> simp
  have hDe (t : ℝ) (x : q53) : D (-t, x) = D (t, x) := by
    rw [hD, hD, show (fun y => H (-t, y)) = fun y => H (t, y) from funext (he t)]
  let v : ℝ × q53 := (1, 0)
  let D₁ := fun p => fderiv ℝ D p v
  let D₂ := fun p => fderiv ℝ D₁ p v
  have hd₁ : ContDiff ℝ ∞ D₁ := (hd.fderiv_right (by simp)).clm_apply contDiff_const
  have hd₂ : Continuous D₂ := ((hd₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have deriv_D (t : ℝ) (x : q53) : HasDerivAt (fun a => D (a, x)) (D₁ (t, x)) t := by
    have hlin : HasDerivAt (fun a : ℝ => (a, x)) v t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
  have deriv_D₁ (t : ℝ) (x : q53) : HasDerivAt (fun a => D₁ (a, x)) (D₂ (t, x)) t := by
    have hlin : HasDerivAt (fun a : ℝ => (a, x)) v t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd₁.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
  have hd₁z (x : q53) : D₁ (0, x) = 0 := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hb : HasDerivAt (fun a => D (a, x)) (D₁ (0, x)) (-(0 : ℝ)) := by simpa using deriv_D 0 x
    have h : HasDerivAt (fun a => D (-a, x)) (-D₁ (0, x)) 0 := by
      simpa only [Function.comp_def, neg_one_smul] using hb.scomp_of_eq (0 : ℝ) hn rfl
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun a => (hDe a x).symm)
    have heq := (deriv_D 0 x).unique h'
    have htwo : (2 : ℝ) • D₁ (0, x) = 0 := by
      rw [two_smul, eq_neg_iff_add_eq_zero.mp heq]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : q53) 1)).exists_bound_of_continuousOn
    (f := D₂) hd₂.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht x hx => ?_⟩
  have hb (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) : ‖D₂ (a, x)‖ ≤ max B 0 :=
    (hB (a, x) ⟨⟨ha.1, ha.2.le⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩).trans
      (le_max_left _ _)
  have hb₁ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : ‖D₁ (a, x)‖ ≤ max B 0 * a := by
    simpa [hd₁z x] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun a _ => (deriv_D₁ a x).hasDerivWithinAt) hb a ha
  have hb₂ (a : ℝ) (ha : a ∈ Ico (0 : ℝ) t) : ‖D₁ (a, x)‖ ≤ max B 0 * t :=
    (hb₁ a ⟨ha.1, ha.2.le.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left ha.2.le (le_max_right _ _))
  rw [← hD]
  simpa [hDz x, pow_two, mul_assoc] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun a _ => (deriv_D a x).hasDerivWithinAt) hb₂ t ⟨ht.1, le_rfl⟩

private noncomputable def q65 (Ψ : q53 → ℝ) (x : q53) : ℝ :=
  (x 0 ^ 4 / nsq x ^ 2) * (Ψ x - exp (-nsq x))

private theorem q66 (Ψ : q53 → ℝ) (x : q53) :
    q65 Ψ x = f Ψ x - f (fun y => exp (-nsq y)) x := by
  by_cases hx : x = 0
  · subst x
    simp [q65, f]
  · simp [q65, f, hx, mul_sub]

private theorem q67 (Ψ : q53 → ℝ) (hs : ContDiff ℝ ∞ Ψ) {x : q53}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (q65 Ψ) x := by
  unfold q65
  have hd := q60.contDiffAt (x := x)
  exact ((contDiffAt_apply ℝ ℝ (0 : Fin 3) x).pow 4 |>.div (hd.pow 2)
    (pow_ne_zero _ (q2 hx).ne')).mul (hs.contDiffAt.sub hd.neg.exp)

private theorem q68 (Ψ : q53 → ℝ) (hs : ContDiff ℝ ∞ Ψ) :
    Measurable (q65 Ψ) := by
  unfold q65 nsq
  have := hs.continuous
  fun_prop

private theorem q69 (Ψ : q53 → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x : q53, ‖q65 Ψ x‖ ≤ B * ‖x‖ ^ 2) ∧
      (∀ x : q53, x ≠ 0 →
        ‖iteratedFDeriv ℝ 4 (q65 Ψ) x‖ ≤ B / ‖x‖ ^ 2 ∧
        (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 (q65 Ψ) x‖ ≤ B / ‖x‖ ^ 4)) := by
  let A (y : q53) := y 0 ^ 4 / q57 y ^ 2
  have ha : ContDiff ℝ ∞ A := (by fun_prop : ContDiff ℝ ∞ (fun y : q53 => y 0 ^ 4)).div
    (q61.pow 2) (fun y => pow_ne_zero _ (q58 y).ne')
  let H (p : ℝ × q53) := A p.2 * (Ψ (p.1 • p.2) - exp (-nsq (p.1 • p.2)))
  have hh : ContDiff ℝ ∞ H := by
    have hi : ContDiff ℝ ∞ (fun p : ℝ × q53 => p.1 • p.2) := by fun_prop
    exact (ha.comp contDiff_snd).mul ((hs.comp hi).sub ((q60.comp hi).neg.exp))
  have hz (y : q53) : H (0, y) = 0 := by simp [H, h0, nsq]
  have he (t : ℝ) (y : q53) : H (-t, y) = H (t, y) := by
    have h : nsq ((-t) • y) = nsq (t • y) := by rw [q32, q32, neg_sq]
    simp only [H, h, hr _ _ h]
  let J (p : ℝ × q53) := -A p.2 * expNegInvGlue (p.1 ^ 2 / q57 p.2)
  have hj : ContDiff ℝ ∞ J := (ha.comp contDiff_snd).neg.mul
    (expNegInvGlue.contDiff.comp ((contDiff_fst.pow 2).div (q61.comp contDiff_snd)
      (fun p => (q58 p.2).ne')))
  have hjz (y : q53) : J (0, y) = 0 := by simp [J]
  have hje (t : ℝ) (y : q53) : J (-t, y) = J (t, y) := by simp [J]
  obtain ⟨B₀, hB₀, hb₀⟩ := q64 H hh hz he 0
  obtain ⟨B₁, hB₁, hb₁⟩ := q64 H hh hz he 4
  obtain ⟨B₂, hB₂, hb₂⟩ := q64 J hj hjz hje 4
  let B := B₀ + B₁ + B₂ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have near (x : q53) (hx : x ≠ 0) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun y => H (‖x‖, y)) (‖x‖⁻¹ • x)‖ =
        ‖x‖ ^ i * ‖iteratedFDeriv ℝ i (q65 Ψ) x‖ := by
    let r := ‖x‖
    let y := r⁻¹ • x
    have hr0 : 0 < r := norm_pos_iff.mpr hx
    have hy : ‖y‖ = 1 := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      exact inv_mul_cancel₀ hr0.ne'
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hns : 1 / 2 < nsq y := by nlinarith [q56 y]
    have heq : (fun z => H (r, z)) =ᶠ[𝓝 y] (fun z => q65 Ψ (r • z)) := by
      filter_upwards [q60.continuous.continuousAt.eventually_const_lt hns] with z hz
      have hh := q59 z hz.le
      simp only [H, A, hh, q65, q32, Pi.smul_apply, smul_eq_mul]
      field_simp [hr0.ne']
    rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
    have Hscale : iteratedFDeriv ℝ i (fun z => q65 Ψ (r • z)) y =
        r ^ i • iteratedFDeriv ℝ i (q65 Ψ) (r • y) := by
      let e : q53 →L[ℝ] q53 := r • ContinuousLinearMap.id ℝ q53
      have h := q63 (q65 Ψ) (s := ({0} : Set q53)ᶜ)
        isOpen_compl_singleton (fun z hz => (q67 Ψ hs hz).contDiffWithinAt)
        (0 : q53) e i y (by simpa [e, hxy] using hx)
      have h' : iteratedFDeriv ℝ i (fun z => q65 Ψ (r • z)) y =
          (iteratedFDeriv ℝ i (q65 Ψ) (r • y)).compContinuousLinearMap (fun _ => e) := by
        simpa [e] using h
      rw [h']
      ext v
      change iteratedFDeriv ℝ i (q65 Ψ) (r • y) (fun j => r • v j) =
        r ^ i • iteratedFDeriv ℝ i (q65 Ψ) (r • y) v
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Hscale, hxy, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hr0]
  have far (x : q53) (hx : 1 < ‖x‖) :
      ‖iteratedFDeriv ℝ 4 (fun y => J (‖x‖⁻¹, y)) (‖x‖⁻¹ • x)‖ =
        ‖x‖ ^ 4 * ‖iteratedFDeriv ℝ 4 (q65 Ψ) x‖ := by
    let r := ‖x‖
    let y := r⁻¹ • x
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hy : ‖y‖ = 1 := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      exact inv_mul_cancel₀ hr0.ne'
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hns : 1 / 2 < nsq y := by nlinarith [q56 y]
    have hf : 1 < nsq (r • y) := by rw [hxy]; nlinarith [q56 x]
    have heq : (fun z => J (r⁻¹, z)) =ᶠ[𝓝 y] (fun z => H (r, z)) := by
      have hcont : Continuous fun z : q53 => nsq (r • z) :=
        q60.continuous.comp (continuous_const_smul r)
      filter_upwards [q60.continuous.continuousAt.eventually_const_lt hns,
        hcont.continuousAt.eventually_const_lt hf] with z hz hfz
      have hp : 0 < nsq z := by linarith
      have he : -( (r⁻¹ ^ 2 / nsq z)⁻¹) = -nsq (r • z) := by
        rw [q32]
        field_simp [hr0.ne', hp.ne']
      change -A z * expNegInvGlue (r⁻¹ ^ 2 / q57 z) = _
      dsimp only [H]
      rw [q59 z hz.le, expNegInvGlue, if_neg (not_le_of_gt (by positivity)), he,
        hc (r • z) hfz, zero_sub, neg_mul, mul_neg]
    rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
    exact near x (norm_pos_iff.mp hr0) 4
  have hunit (x : q53) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨B, hB, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = 0
    · simp [hx, q65]
    by_cases h : ‖x‖ ≤ 1
    · have h' := hb₀ ‖x‖ ⟨norm_nonneg _, h⟩ _ (hunit x hx)
      rw [near x hx 0, pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _))
    · have h' : 1 < nsq x := by nlinarith [q56 x, norm_nonneg x]
      have hA : 0 ≤ x 0 ^ 4 / nsq x ^ 2 := by positivity
      rw [q65, hc x h', zero_sub, norm_mul, norm_neg, Real.norm_of_nonneg hA,
        Real.norm_of_nonneg (exp_nonneg _)]
      refine (mul_le_mul (q33 x) (Real.exp_le_one_iff.mpr (by linarith)) (exp_nonneg _)
        zero_le_one).trans ?_
      dsimp [B]
      nlinarith [mul_nonneg (show 0 ≤ B₀ + B₁ + B₂ by positivity) (sq_nonneg ‖x‖)]
  · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ht (h : 1 < ‖x‖) : ‖iteratedFDeriv ℝ 4 (q65 Ψ) x‖ * ‖x‖ ^ 4 ≤ B := by
      have h' := hb₂ (‖x‖⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ h.le⟩ _ (hunit x hx)
      rw [far x h, mul_comm (‖x‖ ^ 4)] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ h.le) 2) hB₂).trans
        (by simp; dsimp [B]; linarith))
    refine ⟨?_, fun h => (le_div_iff₀ (by positivity)).mpr (ht h)⟩
    apply (le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr
    by_cases h : ‖x‖ ≤ 1
    · have h' := hb₁ ‖x‖ ⟨hp.le, h⟩ _ (hunit x hx)
      rw [near x hx 4] at h'
      have h'': (‖iteratedFDeriv ℝ 4 (q65 Ψ) x‖ * ‖x‖ ^ 2) * ‖x‖ ^ 2 ≤ B₁ * ‖x‖ ^ 2 := by
        convert h' using 1
        ring
      exact (le_of_mul_le_mul_right h'' (by positivity : 0 < ‖x‖ ^ 2)).trans (by dsimp [B]; linarith)
    · apply (mul_le_mul_of_nonneg_left (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 by
        nlinarith [pow_nonneg hp.le 2, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
         (sq_nonneg ‖x‖), mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (pow_nonneg hp.le 3)])
        (norm_nonneg _)).trans (ht (lt_of_not_ge h))

open BoxIntegral.unitPartition

private noncomputable def q70 (n : ℕ) (k : q54) : q53 := fun i => (k i : ℝ) / n

private noncomputable def q71 (n : ℕ) (x : q53) : q53 := q70 n (index n x)

private noncomputable def q72 (n j : ℕ) (x : q53) : q53 :=
  q71 n x + (j : ℝ) • (x - q71 n x)

private theorem q73 (n : ℕ) : Measurable (q71 n) := by
  apply (measurable_of_countable (q70 n)).comp
  exact measurable_pi_iff.mpr fun i => (measurable_const.mul (measurable_pi_apply i)).ceil.sub_const 1

private theorem q74 (n j : ℕ) : Measurable (q72 n j) :=
  (q73 n).add ((measurable_id.sub (q73 n)).const_smul (j : ℝ))

private theorem q75 (n : ℕ) [NeZero n] (x : q53) :
    x ∈ box n (index n x) := mem_box_iff_index.mpr rfl

private theorem q76 (n : ℕ) [NeZero n] (x : q53) :
    ‖x - q71 n x‖ ≤ (n : ℝ)⁻¹ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := mem_box_iff.mp (q75 n x) i
  change |x i - ((index n x i : ℤ) : ℝ) / n| ≤ (n : ℝ)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1.le)]
  calc
    _ ≤ ((index n x i : ℝ) + 1) / n - (index n x i : ℝ) / n :=
      sub_le_sub_right hi.2 _
    _ = _ := by ring

private theorem q77 (n : ℕ) [NeZero n] (s : Set q53) (hs : MeasurableSet s) :
    volume s = ∑' k : q54, volume (s ∩ (box n k : Set q53)) := by
  have hu : (⋃ k : q54, s ∩ (box n k : Set q53)) = s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨index n x, hx, q75 n x⟩⟩
  conv_lhs => rw [← hu]
  rw [measure_iUnion]
  · exact fun i k hik => ((disjoint (n := n)).mp hik).mono inter_subset_right inter_subset_right
  · intro k
    exact hs.inter (box n k).measurableSet_coe

private def q78 (j : ℕ) [NeZero j] : (q54 × (Fin 3 → Fin j)) ≃ q54 where
  toFun p i := (p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val
  invFun m :=
    (fun i => m i / (j : ℤ) + m i % (j : ℤ),
      fun i => ⟨(m i % (j : ℤ)).toNat, by
        have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
        have hp := Int.emod_nonneg (m i) hj.ne'
        have ht := Int.emod_lt_of_pos (m i) hj
        omega⟩)
  left_inv p := by
    have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
    have hq (i : Fin 3) : (((p.2 i).val : ℤ) % (j : ℤ)) = (p.2 i).val := by
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (p.2 i).isLt)
    have hd (i : Fin 3) : (((p.2 i).val : ℤ) / (j : ℤ)) = 0 := by
      exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (p.2 i).isLt)
    have er (i : Fin 3) :
        ((p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val) % (j : ℤ) = (p.2 i).val := by
      rw [add_comm, Int.add_mul_emod_self_right, hq]
    have eq (i : Fin 3) :
        ((p.1 i - (p.2 i).val) * (j : ℤ) + (p.2 i).val) / (j : ℤ) = p.1 i - (p.2 i).val := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hj.ne', hd, zero_add]
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
    · change _ / (j : ℤ) + _ % (j : ℤ) = _
      rw [er, eq, sub_add_cancel]
    · change (_ % (j : ℤ)).toNat = _
      rw [er, Int.toNat_natCast]
  right_inv m := by
    funext i
    have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos_of_neZero
    change (m i / (j : ℤ) + m i % (j : ℤ) - ↑(m i % (j : ℤ)).toNat) * (j : ℤ) +
      ↑(m i % (j : ℤ)).toNat = m i
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hj.ne'), add_sub_cancel_right,
      mul_comm, Int.mul_ediv_add_emod]

/- Integer dilation about the corner of each q70 cell covers each point with constant
multiplicity, compensating for the Jacobian. -/
private theorem q79 (n j : ℕ) [NeZero n] [NeZero j] :
    MeasurePreserving (q72 n j) volume volume := by
  have hj : 0 < (j : ℝ) := by exact_mod_cast j.pos_of_neZero
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
  let c := ENNReal.ofReal (((j : ℝ) ^ 3)⁻¹)
  have hc : c * (Fintype.card (Fin 3 → Fin j) : ENNReal) = 1 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, c]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (j : ℝ)),
      ← ENNReal.ofReal_mul (by positivity)]
    simp [hj.ne']
  have ht (s : Set q53) (hs : MeasurableSet s) (p : q54 × (Fin 3 → Fin j)) :
      volume (q72 n j ⁻¹' s ∩ (box (j * n) (q78 j p) : Set q53)) =
        c * volume (s ∩ (box n p.1 : Set q53)) := by
    let l : q54 := fun i => p.1 i - (p.2 i).val
    let a : q53 := q70 n l - (j : ℝ) • q70 n l
    let F : q53 → q53 := fun x => a + (j : ℝ) • x
    have hcoord (x : q53) (i : Fin 3) :
        (n : ℝ) * F x i = (j : ℝ) * (n : ℝ) * x i - ((j : ℝ) - 1) * (l i : ℝ) := by
      dsimp [F, a, q70]
      field_simp [hn.ne']
      ring
    have hm (i : Fin 3) : ((q78 j p i : ℤ) : ℝ) = (l i : ℝ) * (j : ℝ) + (p.2 i).val := by
      change ((l i * (j : ℤ) + ((p.2 i).val : ℤ) : ℤ) : ℝ) = _
      push_cast
      rfl
    have hbox (x : q53) : x ∈ box (j * n) (q78 j p) ↔ F x ∈ box n p.1 := by
      rw [mem_box_iff', mem_box_iff']
      push_cast
      apply forall_congr' fun i => ?_
      rw [hcoord, hm]
      have hp : (p.1 i : ℝ) = (l i : ℝ) + (p.2 i).val := by simp [l]
      rw [hp]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hc' (x : q53) (hx : x ∈ box (j * n) (q78 j p)) : index n x = l := by
      apply mem_box_iff_index.mp
      intro i
      have hh := mem_box_iff'.mp hx i
      push_cast at hh
      rw [hm] at hh
      have h₀ : (0 : ℝ) ≤ (p.2 i).val := by positivity
      have h₁ : ((p.2 i).val : ℝ) + 1 ≤ j := by exact_mod_cast (p.2 i).isLt
      change (l i : ℝ) / n < x i ∧ x i ≤ ((l i : ℝ) + 1) / n
      constructor
      · apply (div_lt_iff₀ hn).mpr
        apply (mul_lt_mul_iff_left₀ hj).mp
        linarith only [hh.1, h₀]
      · apply (le_div_iff₀ hn).mpr
        apply (mul_le_mul_iff_left₀ hj).mp
        linarith only [hh.2, h₁]
    have hF (x : q53) (hx : x ∈ box (j * n) (q78 j p)) : q72 n j x = F x := by
      simp only [q72, q71, hc' x hx, F, a, smul_sub]
      abel
    have hpre : q72 n j ⁻¹' s ∩ (box (j * n) (q78 j p) : Set q53) =
        F ⁻¹' (s ∩ (box n p.1 : Set q53)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hs, hx⟩ => ⟨hF x hx ▸ hs, (hbox x).mp hx⟩,
        fun ⟨hs, hx⟩ => ⟨(hF x ((hbox x).mpr hx)).symm ▸ hs, (hbox x).mpr hx⟩⟩
    rw [hpre, show F = (a + ·) ∘ ((j : ℝ) • ·) by rfl, preimage_comp,
      Measure.addHaar_preimage_smul volume hj.ne', q55,
      abs_of_nonneg (by positivity)]
    have hp := measurePreserving_add_left (volume : Measure q53) a
    rw [← Measure.map_apply hp.measurable (hs.inter (box n p.1).measurableSet_coe), hp.map_eq]
  refine ⟨q74 n j, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (q74 n j) hs,
    q77 (j * n) _ ((q74 n j) hs),
    ← (q78 j).tsum_eq]
  simp_rw [ht s hs]
  rw [ENNReal.tsum_prod (f := fun (k : q54) (_ : Fin 3 → Fin j) => c * volume (s ∩ (box n k : Set q53)))]
  simp_rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑' k : q54, (Fintype.card (Fin 3 → Fin j) : ENNReal) *
        (c * volume (s ∩ (box n k : Set q53)))) =
      ∑' k : q54, volume (s ∩ (box n k : Set q53)) := by
        apply tsum_congr
        intro k
        rw [← mul_assoc, mul_comm _ c, hc, one_mul]
    _ = volume s := (q77 n s hs).symm

private theorem q80 (g : q53 → ℝ) (n : ℕ) [NeZero n]
    (hs : Summable fun k : q54 => ‖g (q70 n k)‖) :
    Integrable (fun x => g (q71 n x)) ∧
    (∫ x, g (q71 n x)) = (1 / (n : ℝ) ^ 3) * ∑' k : q54, g (q70 n k) := by
  let S : q54 → Set q53 := fun k => box n k
  let G := fun x => g (q71 n x)
  have hu : (⋃ k, S k) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_, q75 n x⟩
  have hm (k : q54) : MeasurableSet (S k) := (box n k).measurableSet_coe
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := fun _ _ h => (disjoint (n := n)).mp h
  have he (k : q54) : EqOn G (fun _ => g (q70 n k)) (S k) := fun x hx => by
    simp only [G, q71, mem_box_iff_index.mp hx]
  have hi (k : q54) : IntegrableOn G (S k) :=
    (integrableOn_const (C := g (q70 n k)) (hs := by simp [S, NeZero.ne n])).congr_fun (he k).symm (hm k)
  have hvol (k : q54) : volume.real (S k) = 1 / (n : ℝ) ^ 3 := by
    simp [S, measureReal_def]
  have hg (k : q54) : (∫ x in S k, ‖G x‖) = (1 / (n : ℝ) ^ 3) * ‖g (q70 n k)‖ := by
    rw [setIntegral_congr_fun (hm k) (fun x hx => congrArg norm (he k hx)),
      setIntegral_const, hvol, smul_eq_mul]
  have hI : IntegrableOn G (⋃ k, S k) := integrableOn_iUnion_of_summable_integral_norm hi
    (by simpa only [hg] using hs.mul_left (1 / (n : ℝ) ^ 3))
  refine ⟨by simpa [hu] using hI, ?_⟩
  have H := integral_iUnion hm hd hI
  rw [hu, setIntegral_univ] at H
  rw [H, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [setIntegral_congr_fun (hm k) (he k), setIntegral_const, hvol, smul_eq_mul]

private noncomputable def q81 (g : q53 → ℝ) (a u : q53) : ℝ :=
  g (a + (4 : ℝ) • u) - 4 * g (a + (3 : ℝ) • u) +
    6 * g (a + (2 : ℝ) • u) - 4 * g (a + u) + g a

private theorem q82 (a b c d e C : ℝ)
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C) (he : ‖e‖ ≤ C) :
    ‖a - 4 * b + 6 * c - 4 * d + e‖ ≤ 16 * C := by
  simp only [Real.norm_eq_abs, abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, he.1, he.2]

private theorem q83 (g : q53 → ℝ) (a u : q53)
    (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set q53)) (C : ℝ) (hC : 0 ≤ C)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 4, a + t • u ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 4, ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ C) :
    ‖q81 g a u‖ ≤ 4096 * C * ‖u‖ ^ 4 := by
  let S := Icc (0 : ℝ) 4
  let v : ℝ →L[ℝ] q53 := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let F (t : ℝ) := g (a + t • u)
  have ho : IsOpen ({0}ᶜ : Set q53) := isOpen_compl_singleton
  have h₁ : ∀ t ∈ S, ContDiffAt ℝ ∞ F t := by
    intro t ht
    have H := (hg _ (hseg t ht)).contDiffAt (ho.mem_nhds (hseg t ht))
    exact H.comp t (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have h₄ : ContDiffOn ℝ 4 F S :=
    fun t ht => ((h₁ t ht).of_le (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)).contDiffWithinAt
  have hb' (t : ℝ) (ht : t ∈ S) : ‖iteratedDerivWithin 4 F S t‖ ≤ C * ‖u‖ ^ 4 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 4))
      ((h₁ t ht).of_le (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)) ht,
      iteratedDeriv_eq_iteratedFDeriv]
    have h := q63 g ho hg a v 4 t (hseg t ht)
    change iteratedFDeriv ℝ 4 F t = _ at h
    rw [h]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [v, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    exact ((iteratedFDeriv ℝ 4 g (a + t • u)).le_opNorm _).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hb t ht) (by positivity))
  let P := taylorWithinEval F 3 S 0
  have hh (t : ℝ) (ht : t ∈ S) : ‖F t - P t‖ ≤ 256 * (C * ‖u‖ ^ 4) := by
    have ht' := taylor_mean_remainder_bound (n := 3) (by norm_num : (0 : ℝ) ≤ 4)
      h₄ ht hb'
    change ‖F t - P t‖ ≤ _ at ht' ⊢
    refine ht'.trans ?_
    have hpow := pow_le_pow_left₀ ht.1 ht.2 4
    norm_num at hpow ⊢
    linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ C * ‖u‖ ^ 4 by positivity),
      show 0 ≤ C * ‖u‖ ^ 4 by positivity]
  have heq : P 4 - 4 * P 3 + 6 * P 2 - 4 * P 1 + P 0 = 0 := by
    dsimp only [P]
    simp only [taylorWithinEval_succ F 2 S 0, taylorWithinEval_succ F 1 S 0,
      taylorWithinEval_succ F 0 S 0, taylor_within_zero_eval, smul_eq_mul, sub_zero]
    ring
  have hin (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 4) : t ∈ S := ⟨h₀, h₁⟩
  have H := q82 _ _ _ _ _ _ (hh 4 (hin _ (by norm_num) (by norm_num)))
    (hh 3 (hin _ (by norm_num) (by norm_num))) (hh 2 (hin _ (by norm_num) (by norm_num)))
    (hh 1 (hin _ (by norm_num) (by norm_num))) (hh 0 (hin _ (by norm_num) (by norm_num)))
  have he : q81 g a u =
      (F 4 - P 4) - 4 * (F 3 - P 3) + 6 * (F 2 - P 2) - 4 * (F 1 - P 1) + (F 0 - P 0) := by
    have h' : q81 g a u = F 4 - 4 * F 3 + 6 * F 2 - 4 * F 1 + F 0 := by
      simp [q81, F]
    rw [h']
    linarith only [heq]
  rw [he]
  convert H using 1
  ring

private theorem q84 (n : ℕ) [NeZero n] (x : q53) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
    ‖q71 n x + t • (x - q71 n x) - x‖ ≤ 5 * (n : ℝ)⁻¹ := by
  have he : q71 n x + t • (x - q71 n x) - x = (t - 1) • (x - q71 n x) := by
    rw [sub_smul, one_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (q76 n x) (norm_nonneg _) (by norm_num)

private theorem q85 (g : q53 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ B * ‖x‖ ^ 2)
    (hs : ContDiffOn ℝ ∞ g ({0}ᶜ : Set q53))
    (hd : ∀ x ≠ 0, ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 2 ∧
      (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 4))
    (n : ℕ) [NeZero n] (x : q53) :
    let h := (n : ℝ)⁻¹
    let d := q81 g (q71 n x) (x - q71 n x)
    (‖x‖ ≤ 10 * h → ‖d‖ ≤ 3600 * B * h ^ 2) ∧
      (10 * h < ‖x‖ → ‖d‖ ≤ 16384 * B / ‖x‖ ^ 2 * h ^ 4) ∧
      (10 * h < ‖x‖ → 2 < ‖x‖ → ‖d‖ ≤ 65536 * B / ‖x‖ ^ 4 * h ^ 4) := by
  dsimp only
  let h := (n : ℝ)⁻¹
  let r := ‖x‖
  let a := q71 n x
  let u := x - a
  have hstep : ∀ t ∈ Icc (0 : ℝ) 4, ‖a + t • u - x‖ ≤ 5 * h := q84 n x
  have hu : ‖u‖ ≤ h := q76 n x
  have hu4 : ‖u‖ ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
  refine ⟨fun hnear => ?_, fun hfar => ?_, fun hfar hlarge => ?_⟩
  · have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : ‖g (a + t • u)‖ ≤ B * (15 * h) ^ 2 := by
      have hh := norm_le_insert' (a + t • u) x
      exact (hg _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hstep t ht]) 2) hB)
    have bi (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 4) := hb t ⟨h₀, h₁⟩
    have H := q82 _ _ _ _ _ _ (bi 4 (by norm_num) (by norm_num))
      (bi 3 (by norm_num) (by norm_num)) (bi 2 (by norm_num) (by norm_num))
      (bi 1 (by norm_num) (by norm_num)) (bi 0 (by norm_num) (by norm_num))
    convert H using 1
    · simp [q81, a, u]
    · ring
  · have hpos : 0 < r / 2 := by
      have hi : 0 ≤ h := by dsimp [h]; positivity
      change 10 * h < r at hfar
      linarith
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : r / 2 ≤ ‖a + t • u‖ := by
      have hh := norm_le_insert' x (a + t • u)
      rw [norm_sub_rev] at hh
      linarith [hstep t ht]
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : a + t • u ≠ 0 :=
      norm_pos_iff.mp (hpos.trans_le (hl t ht))
    have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
        ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ B / (r / 2) ^ 2 :=
      (hd _ (hz t ht)).1.trans (div_le_div_of_nonneg_left hB (by positivity)
        (pow_le_pow_left₀ hpos.le (hl t ht) 2))
    refine (q83 g a u hs _ (by positivity) hz hH).trans ?_
    refine (mul_le_mul_of_nonneg_left hu4 (by positivity : 0 ≤ 4096 * (B / (r / 2) ^ 2))).trans_eq ?_
    ring
  · have hpos : 0 < r / 2 := by
      have hi : 0 ≤ h := by dsimp [h]; positivity
      change 10 * h < r at hfar
      linarith
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : r / 2 ≤ ‖a + t • u‖ := by
      have hh := norm_le_insert' x (a + t • u)
      rw [norm_sub_rev] at hh
      linarith [hstep t ht]
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) : a + t • u ≠ 0 :=
      norm_pos_iff.mp (hpos.trans_le (hl t ht))
    have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
        ‖iteratedFDeriv ℝ 4 g (a + t • u)‖ ≤ B / (r / 2) ^ 4 :=
      ((hd _ (hz t ht)).2 (by linarith [hl t ht])).trans (div_le_div_of_nonneg_left hB
        (by positivity) (pow_le_pow_left₀ hpos.le (hl t ht) 4))
    refine (q83 g a u hs _ (by positivity) hz hH).trans ?_
    refine (mul_le_mul_of_nonneg_left hu4 (by positivity : 0 ≤ 4096 * (B / (r / 2) ^ 4))).trans_eq ?_
    ring

private noncomputable def q86 (g : q53 → ℝ) (n : ℕ) (x : q53) :=
  (n : ℝ) ^ 3 * q81 g (q71 n x) (x - q71 n x)

private theorem q87 (g : q53 → ℝ) (n : ℕ) (x : q53) :
    q86 g n x = (n : ℝ) ^ 3 *
      (g (q72 n 4 x) - 4 * g (q72 n 3 x) + 6 * g (q72 n 2 x) -
        4 * g (q72 n 1 x) + g (q71 n x)) := by
  simp [q86, q81, q72]

private theorem q88 :
    Integrable (fun x : q53 => (Metric.closedBall (0 : q53) 10).indicator (fun z => 1 / ‖z‖ ^ 2) x +
      1 / (1 + ‖x‖) ^ 4) := by
  apply Integrable.add
  · rw [integrable_indicator_iff measurableSet_closedBall]
    refine IntegrableOn.mono_set (t := Metric.ball (0 : q53) 11) ?_ (Metric.closedBall_subset_ball (by norm_num))
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [q55]; norm_num) (by rw [q55]; norm_num) ?_ ?_
    · exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x‖ ^ 2), one_mul, Real.rpow_neg (norm_nonneg _),
          Real.rpow_ofNat, one_div]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  · have h := integrable_one_add_norm (μ := (volume : Measure q53)) (r := 4) (by rw [q55]; norm_num)
    have he : (fun x : q53 => (1 + ‖x‖) ^ (-(4 : ℝ))) = fun x => 1 / (1 + ‖x‖) ^ 4 := by
      funext x
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, one_div]
    rwa [he] at h

/- Integrating fourth differences cancels the dilated q70 terms and leaves the quadrature error. -/
private theorem q89 (g : q53 → ℝ) (hm : Measurable g) (hi : Integrable g)
    (hl : ∀ n : ℕ, 1 ≤ n → Summable fun k : q54 => ‖g (q70 n k)‖)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ x, ‖g x‖ ≤ B * ‖x‖ ^ 2)
    (hs : ContDiffOn ℝ ∞ g ({0}ᶜ : Set q53))
    (hd : ∀ x ≠ 0, ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 2 ∧
      (1 < ‖x‖ → ‖iteratedFDeriv ℝ 4 g x‖ ≤ B / ‖x‖ ^ 4)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ((∫ x, g x) - 1 / (n : ℝ) ^ 3 * ∑' k : q54, g (q70 n k)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hae : ∀ᵐ x : q53, x ≠ 0 := by
    exact volume.ae_ne 0
  have hscaled (n : ℕ) (hn : 1 ≤ n) (x : q53) :
      let h := (n : ℝ)⁻¹
      (‖x‖ ≤ 10 * h → ‖q86 g n x‖ ≤ 3600 * B / h) ∧
      (10 * h < ‖x‖ → ‖q86 g n x‖ ≤ 16384 * B / ‖x‖ ^ 2 * h) ∧
      (10 * h < ‖x‖ → 2 < ‖x‖ → ‖q86 g n x‖ ≤ 65536 * B / ‖x‖ ^ 4 * h) := by
    let : NeZero n := ⟨by omega⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos_of_neZero
    obtain ⟨H₁, H₂, H₃⟩ := q85 g B hB hg hs hd n x
    simp only [q86, norm_mul, norm_pow, Real.norm_eq_abs (n : ℝ), Nat.abs_cast]
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh hl => ?_⟩
    · refine (mul_le_mul_of_nonneg_left (H₁ hh) (by positivity)).trans_eq ?_
      field_simp [hn0.ne']
    · refine (mul_le_mul_of_nonneg_left (H₂ hh) (by positivity)).trans_eq ?_
      rw [show (n : ℝ) ^ 3 * (16384 * B / ‖x‖ ^ 2 * ((n : ℝ)⁻¹) ^ 4) =
        16384 * B / ‖x‖ ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ)⁻¹) ^ 4) by ring]
      congr 1
      field_simp [hn0.ne']
    · refine (mul_le_mul_of_nonneg_left (H₃ hh hl) (by positivity)).trans_eq ?_
      rw [show (n : ℝ) ^ 3 * (65536 * B / ‖x‖ ^ 4 * ((n : ℝ)⁻¹) ^ 4) =
        65536 * B / ‖x‖ ^ 4 * ((n : ℝ) ^ 3 * ((n : ℝ)⁻¹) ^ 4) by ring]
      congr 1
      field_simp [hn0.ne']
  let E := fun x : q53 => (Metric.closedBall (0 : q53) 10).indicator (fun z => 1 / ‖z‖ ^ 2) x +
    1 / (1 + ‖x‖) ^ 4
  have hE (x : q53) : 0 ≤ E x := add_nonneg
    (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
  have H : Tendsto (fun n : ℕ => ∫ x, q86 g n x) atTop (𝓝 (∫ _ : q53, 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (1048576 * B) * E x) ?_
      (q88.const_mul _) ?_ ?_
    · intro n
      rw [show q86 g n = _ from funext (q87 g n)]
      have h (j : ℕ) := hm.comp (q74 n j)
      have h₀ := hm.comp (q73 n)
      exact (measurable_const.mul
        ((((h 4).sub (measurable_const.mul (h 3))).add (measurable_const.mul (h 2))).sub
          (measurable_const.mul (h 1)) |>.add h₀)).aestronglyMeasurable
    · intro n
      filter_upwards [hae] with x hx
      by_cases hn : 1 ≤ n
      swap
      · have : n = 0 := by omega
        subst n
        simp only [q86, Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (hE x)
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      let h := (n : ℝ)⁻¹
      have hh : 0 < h := by dsimp [h]; positivity
      have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hn'
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨H₁, H₂, H₃⟩ := hscaled n hn x
      by_cases hb : ‖x‖ ≤ 10
      · have hin : x ∈ Metric.closedBall (0 : q53) 10 := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hgoal : (1048576 * B) / ‖x‖ ^ 2 ≤ (1048576 * B) * E x := by
          simp only [E, indicator_of_mem hin, mul_add, mul_one_div]
          exact le_add_of_nonneg_right (by positivity)
        refine le_trans ?_ hgoal
        by_cases Hnear : ‖x‖ ≤ 10 * h
        · refine (H₁ Hnear).trans ?_
          have hsq : ‖x‖ ^ 2 ≤ (10 * h) ^ 2 := pow_le_pow_left₀ hx'.le Hnear 2
          apply (le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr
          refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3600 * B / h)).trans ?_
          calc
            _ = 360000 * B * h := by field_simp [hh.ne']; ring
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh1 hB]
        · refine (H₂ (lt_of_not_ge Hnear)).trans ?_
          calc
            _ ≤ 16384 * B / ‖x‖ ^ 2 := mul_le_of_le_one_right (by positivity) hh1
            _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
      · have hl : 10 < ‖x‖ := lt_of_not_ge hb
        have hfar : 10 * h < ‖x‖ := by linarith
        have hout : x ∉ Metric.closedBall (0 : q53) 10 := by simpa [Metric.mem_closedBall, dist_zero_right]
        simp only [E, indicator_of_notMem hout, zero_add, mul_one_div]
        refine (H₃ hfar (by linarith)).trans ?_
        refine (mul_le_of_le_one_right (by positivity) hh1).trans ?_
        have hp : (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        calc
          _ ≤ (65536 * B) / (1 + ‖x‖) ^ 4 * 2 ^ 4 := by
            have hh := div_le_div_of_nonneg_left (show 0 ≤ 65536 * B by positivity)
              (show 0 < (1 + ‖x‖) ^ 4 by positivity) hp
            calc
              _ = (65536 * B) / (2 * ‖x‖) ^ 4 * 2 ^ 4 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring
    · filter_upwards [hae] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply squeeze_zero_norm' (a := fun n : ℕ => (16384 * B / ‖x‖ ^ 2) * (n : ℝ)⁻¹)
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          hinv.eventually_lt_const (show 0 < ‖x‖ / 10 by positivity)] with n hn ht
        exact (hscaled n hn x).2.1 (by linarith)
      · simpa only [mul_zero] using hinv.const_mul (16384 * B / ‖x‖ ^ 2)
  have Hneg := H.neg
  simp only [integral_zero, neg_zero] at Hneg
  refine Hneg.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let : NeZero n := ⟨by omega⟩
  obtain ⟨h₀, h₀'⟩ := q80 g n (hl n hn)
  have h (j : ℕ) [NeZero j] : Integrable (fun x => g (q72 n j x)) ∧
      (∫ x, g (q72 n j x)) = ∫ x, g x := by
    have hp := q79 n j
    refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
    calc
      _ = ∫ x, g x ∂Measure.map (q72 n j) volume :=
        (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]
  obtain ⟨h₁, e₁⟩ := h 1
  obtain ⟨h₂, e₂⟩ := h 2
  obtain ⟨h₃, e₃⟩ := h 3
  obtain ⟨h₄, e₄⟩ := h 4
  simp_rw [q87]
  have h43 := h₄.sub (h₃.const_mul 4)
  have h432 := h43.add (h₂.const_mul 6)
  have h4321 := h432.sub (h₁.const_mul 4)
  have e43210 := integral_add h4321 h₀
  have e4321 := integral_sub h432 (h₁.const_mul 4)
  have e432 := integral_add h43 (h₂.const_mul 6)
  simp only [Pi.add_apply, Pi.sub_apply] at e43210 e4321 e432
  rw [integral_const_mul, e43210, e4321, e432, integral_sub h₄ (h₃.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, e₁, e₂, e₃, e₄, h₀']
  ring

private theorem q90 (Ψ : q53 → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (err Ψ n - err (fun x => exp (-nsq x)) n))
      atTop (𝓝 0) := by
  let G : q53 → ℝ := fun x => exp (-nsq x)
  have hg (x : q53) : ‖f G x‖ ≤ G x := by
    have H := q35 1 x
    simp only [one_smul, one_pow, mul_one] at H
    exact (Real.norm_of_nonneg H.1).trans_le H.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : q53) 1).exists_bound_of_continuousOn hs.continuous.continuousOn
  have hnon : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self (by norm_num)))
  have hb (x : q53) : ‖f Ψ x‖ ≤ (C * exp 1) * G x := by
    by_cases hx : x = 0
    · simp [hx, f, G, nsq]; positivity
    by_cases H : 1 < nsq x
    · simp [f, hx, hc _ H, G]; positivity
    have hn : ‖x‖ ≤ 1 := by nlinarith [q56 x, norm_nonneg x]
    have hrx : x ∈ Metric.closedBall (0 : q53) 1 := by simpa [Metric.mem_closedBall, dist_zero_right]
    rw [f, if_neg hx, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x 0 ^ 4 / nsq x ^ 2)]
    calc
      _ ≤ C := (mul_le_mul_of_nonneg_right (q33 x) (norm_nonneg _)).trans (by simpa using hC x hrx)
      _ ≤ _ := by
        dsimp [G]
        rw [mul_assoc, ← exp_add]
        exact le_mul_of_one_le_right hnon (Real.one_le_exp_iff.mpr (by linarith))
  have hm (P : q53 → ℝ) (hP : Measurable P) : Measurable (f P) := by
    have he : f P = fun x => x 0 ^ 4 / nsq x ^ 2 * P x := by
      funext x
      by_cases hx : x = 0
      · subst x
        simp [f]
      · simp [f, hx]
    rw [he]
    unfold nsq
    fun_prop
  have hG : Measurable G := (continuous_exp.comp q60.continuous.neg).measurable
  have hgi : Integrable G := by simpa [G] using q36 (by norm_num : (0 : ℝ) < 1)
  have hGi : Integrable (f G) := hgi.mono' (hm _ hG).aestronglyMeasurable (ae_of_all _ hg)
  have hΨi : Integrable (f Ψ) := (hgi.const_mul (C * exp 1)).mono'
    (hm _ hs.continuous.measurable).aestronglyMeasurable (ae_of_all _ hb)
  have hsum (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : q54 => G (q70 n k)) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (q37 (show 0 < ((n : ℝ)⁻¹) ^ 2 by positivity)).congr
    intro k
    have h : q70 n k = (n : ℝ)⁻¹ • q8 k := by
      funext i
      simp [q70, q8, div_eq_mul_inv, mul_comm]
    rw [h]
    dsimp only [G]
    rw [q32]
    congr 1
    ring
  have hΨs (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : q54 => ‖f Ψ (q70 n k)‖) :=
    ((hsum n hn).mul_left (C * exp 1)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hb _)
  have hGs (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : q54 => ‖f G (q70 n k)‖) :=
    (hsum n hn).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hg _)
  have hR : q65 Ψ = fun x => f Ψ x - f G x := funext (q66 Ψ)
  have hi : Integrable (q65 Ψ) := by
    rw [hR]
    exact hΨi.sub hGi
  have hls (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : q54 => ‖q65 Ψ (q70 n k)‖) :=
    ((hΨs n hn).add (hGs n hn)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by
      rw [q66]; exact norm_sub_le _ _)
  obtain ⟨B, hB, hpt, hder⟩ := q69 Ψ hs hr h0 hc
  refine (q89 _ (q68 Ψ hs) hi hls B hB hpt
    (fun x hx => (q67 Ψ hs hx).contDiffWithinAt) hder).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have he : (∑' k : q54, q65 Ψ (q70 n k)) =
      (∑' k : q54, f Ψ (q70 n k)) - ∑' k : q54, f G (q70 n k) := by
    have Ha := (hΨs n hn).of_norm
    have Hb := (hGs n hn).of_norm
    simpa only [q66, G] using (Ha.hasSum.sub Hb.hasSum).tsum_eq
  change (n : ℝ) ^ 3 * ((∫ x, q65 Ψ x) - 1 / (n : ℝ) ^ 3 *
      (∑' k : q54, q65 Ψ (q70 n k))) = (n : ℝ) ^ 3 *
    (((∫ x, f Ψ x) - 1 / (n : ℝ) ^ 3 * ∑' k : q54, f Ψ (q70 n k)) -
      ((∫ x, f G x) - 1 / (n : ℝ) ^ 3 * ∑' k : q54, f G (q70 n k)))
  rw [he, hR, integral_sub hΨi hGi]
  ring

private theorem q91 (p : ℕ) (s : ℝ) : 0 ≤ q23 p s := by
  apply tsum_nonneg
  intro k
  rw [pow_mul]
  positivity

private theorem q92 (p : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    q23 p s - (0 : ℝ) ^ (2 * p) ≤ exp (-s / 2) * q23 p (1 / 2) := by
  classical
  let f (z : ℤ) := (z : ℝ) ^ (2 * p) * exp (-s * (z : ℝ) ^ 2)
  have hf : Summable f := q21 _ (by linarith)
  change (∑' z, f z) - _ ≤ _
  rw [hf.tsum_eq_add_tsum_ite 0]
  have h0 : f 0 = (0 : ℝ) ^ (2 * p) := by simp [f]
  rw [h0, add_sub_cancel_left]
  unfold q23
  rw [← tsum_mul_left]
  have hnon (z : ℤ) : 0 ≤ (z : ℝ) ^ (2 * p) := by rw [pow_mul]; positivity
  have hfs : Summable (fun z => if z = 0 then 0 else f z) :=
    hf.of_nonneg_of_le (fun z => by split_ifs; simp; exact mul_nonneg (hnon z) (exp_nonneg _))
      (fun z => by split_ifs; exact mul_nonneg (hnon z) (exp_nonneg _); rfl)
  apply hfs.tsum_le_tsum _ ((q21 _ (by norm_num)).mul_left _)
  intro z
  by_cases hz : z = 0
  · rw [if_pos hz]
    exact mul_nonneg (exp_nonneg _) (mul_nonneg (hnon z) (exp_nonneg _))
  rw [if_neg hz]
  have hz' : 1 ≤ (z : ℝ) ^ 2 := by
    have H : (1 : ℤ) ≤ z ^ 2 := by
      have hn := pow_ne_zero 2 hz
      have hp := sq_nonneg z
      omega
    exact_mod_cast H
  have hq := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz')
  have hz0 := mul_nonneg (sub_nonneg.mpr hz') (by linarith : 0 ≤ s)
  unfold f
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hnon z)
  nlinarith

set_option maxHeartbeats 1500000 in
/- The q23 transformation cancels the constant term and leaves exponentially decaying terms at
small times. -/
private theorem q93 :
    ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ‖t * q42 t‖ ≤ B := by
  let A := q23 0 (1 / 2)
  let W := 1 + A
  let U := q23 2 (1 / 2)
  let H := (3 / 4 : ℝ) * A * (W ^ 2 + W + 1) + U * W ^ 2
  have hA : 0 ≤ A := q91 _ _
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hU : 0 ≤ U := q91 _ _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨(sqrt π) ^ 3 * H * π ^ 4 * 46080, fun t ht => ?_⟩
  have hpos := ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2]
  let d := q27 t
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hd : 1 ≤ d := by
    dsimp [d, q27]
    apply (le_div_iff₀ hpos).mpr
    linarith
  let E := exp (-d / 2)
  have hE : 0 ≤ E := exp_nonneg _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let S := q23 0 d
  have hS0 : 1 ≤ S := q46 (by linarith)
  have hS : S - 1 ≤ E * A := by simpa [S, E, A] using q92 0 hd
  have hSW : S ≤ W := by
    have hh := mul_le_mul_of_nonneg_right hE1 hA
    dsimp [W]
    linarith
  have hSq : S ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hSW 2
  have hQ : q23 2 d ≤ E * U := by simpa [E, U] using q92 2 hd
  have hcube : S ^ 3 - 1 ≤ E * A * (W ^ 2 + W + 1) := by
    rw [show S ^ 3 - 1 = (S - 1) * (S ^ 2 + S + 1) by ring]
    exact mul_le_mul hS (by linarith) (by linarith [sq_nonneg S]) (mul_nonneg hE hA)
  have hquart : d ^ 2 * q23 2 d * S ^ 2 ≤ d ^ 2 * (E * U) * W ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)) hSq (sq_nonneg _)
      (by positivity)
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hbracket : (3 / 4 * S - 3 * d * q23 1 d + d ^ 2 * q23 2 d) * (S * S) - 3 / 4 ≤
      H * E * d ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hd2
      (show 0 ≤ (3 / 4 : ℝ) * (E * A * (W ^ 2 + W + 1)) by positivity)
    have h₂ : 0 ≤ 3 * d * q23 1 d * S ^ 2 := by
      exact mul_nonneg (mul_nonneg (by linarith) (q91 _ _)) (sq_nonneg _)
    dsimp only [H]
    linarith only [hcube, hquart, h₁, h₂]
  have hdef : -(t * q42 t) = (q26 t ^ 3 / t) *
      ((3 / 4 * S - 3 * d * q23 1 d + d ^ 2 * q23 2 d) * (S * S) - 3 / 4) := by
    unfold q42
    rw [q43 hpos, q45 hpos, q31 hpos, q25 hpos]
    change -(t * (3 / 4 * q26 t ^ 3 / t ^ 2 -
      q26 t / t ^ 2 * (3 / 4 * S - 3 * d * q23 1 d + d ^ 2 * q23 2 d) *
      ((q26 t * S) * (q26 t * S)))) = _
    field_simp [hpos.ne']
    ring
  have hp : 0 ≤ q26 t := by unfold q26; positivity
  have hp' : q26 t ≤ sqrt π / t := by
    unfold q26
    rw [div_eq_mul_inv]
    calc
      _ ≤ sqrt π * t ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by norm_num)) (sqrt_nonneg _)
      _ = _ := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hexp : E ≤ 46080 * t ^ 6 := by
    have h₁ : E ≤ exp (-(1 / (2 * t))) := by
      apply Real.exp_le_exp.mpr
      dsimp [d, q27]
      have h := div_le_div_of_nonneg_right hpi hpos.le
      rw [show -(1 / (2 * t)) = -(1 / t) / 2 by ring]
      linarith
    have h₂ := Real.pow_div_factorial_le_exp (1 / (2 * t)) (by positivity) 6
    have h₃ := (inv_le_inv₀ (exp_pos _)
      (by positivity : 0 < (1 / (2 * t)) ^ (6 : ℕ) / (Nat.factorial 6 : ℝ))).mpr h₂
    have he : (((1 / (2 * t)) ^ (6 : ℕ) / (Nat.factorial 6 : ℝ)))⁻¹ = 46080 * t ^ 6 := by
      norm_num [div_pow, mul_pow, Nat.factorial]
      field_simp [hpos.ne']
      norm_num
    rw [← Real.exp_neg, he] at h₃
    exact h₁.trans h₃
  have hT := pow_le_pow_left₀ hp hp' 3
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (q47 hpos ht.2)), hdef]
  calc
    _ ≤ (q26 t ^ 3 / t) * (H * E * d ^ 2) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ ≤ ((sqrt π / t) ^ 3 / t) * (H * (46080 * t ^ 6) * d ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_right hT hpos.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hH) (sq_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by
      dsimp [d, q27]
      field_simp [hpos.ne']

private theorem q94 : IntegrableOn (fun t => t * q42 t) (Ioi 0) := by
  obtain ⟨B, hB⟩ := q93
  have hf : Measurable (fun t => t * q42 t) := by unfold q42 q40 q41 q13; fun_prop
  have hnear : IntegrableOn (fun t => t * q42 t) (Ioc 0 (1 / 2)) := by
    have hc : IntegrableOn (fun _ : ℝ => B) (Ioc 0 (1 / 2)) :=
      integrableOn_const (hs := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
    refine hc.mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono hB
  have hfar := (q48 (by norm_num : (0 : ℝ) < 1 / 2)).sub
    (q51 (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2), integrableOn_union]
  exact ⟨hnear, by simpa only [q42, mul_sub, ← Pi.sub_def] using hfar⟩

private theorem q95 (Ψ : (Fin 3 → ℝ) → ℝ) (hs : ContDiff ℝ ∞ Ψ)
    (hr : ∀ x y, nsq x = nsq y → Ψ x = Ψ y)
    (h0 : Ψ 0 = 1) (hc : ∀ x, 1 < nsq x → Ψ x = 0) :
    ∃ C : ℝ, C < -(2 / 25) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * err Ψ n) atTop (𝓝 C) := by
  let C := ∫ t in Ioi (0 : ℝ), t * q42 t
  refine ⟨C, q49 q94, ?_⟩
  have hm : Measurable q42 := by unfold q42 q40 q41 q13 nsq q8; fun_prop
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * err (fun x => exp (-nsq x)) n) atTop (𝓝 C) := by
    refine (q4 q42 hm q94).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (q52 hn).symm
  have H := (q90 Ψ hs hr h0 hc).add hg
  simpa only [zero_add, ← mul_add, sub_add_cancel] using H

end OMA.Mo204500

theorem OMA.solution : type_of% @OMA.S_mo_204500.main := by
  intro Ψ hs hr h0 hc
  obtain ⟨C, hC, hlim⟩ := OMA.Mo204500.q95 Ψ hs hr h0 hc
  exact OMA.Mo204500.q0 _ C (by linarith) hlim
