import OMAStatements.S_mo_504373

/- References:
pisco, Dirichlet series that gives power of π at positive even integer, 2025, https://mathoverflow.net/questions/504373
Diego Marques and Josimar Ramirez, On exceptional sets, 2016, https://doi.org/10.1017/S0004972716000216 (historical reference for Stäckel interpolation).
-/

open Filter Topology Polynomial

namespace OMA.MO504373

private theorem small_adjustment (u v w ε : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hε : 0 < ε) :
    ∃ c : ℝ, ‖c‖ < ε ∧ ∃ q : ℚ, u + c * v = (q : ℝ) * w := by
  let δ := ε * ‖v‖ / ‖w‖
  have hδ : 0 < δ := div_pos (mul_pos hε (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hw)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show u / w - δ < u / w + δ by linarith)
  have hq : ‖(q : ℝ) - u / w‖ < δ := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨((q : ℝ) - u / w) * w / v, ?_, q, ?_⟩
  · rw [norm_div, norm_mul, div_lt_iff₀ (norm_pos_iff.mpr hv)]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hw)).mp hq
  · field_simp
    <;> ring

private theorem small_coefficients (p : ℝ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : ℝ, ‖c‖ < δ →
      ∀ k : ℕ, ‖(C c * p).coeff k‖ ≤ ε / (k.factorial : ℝ) := by
  let M : ℝ := 1 + ∑ j ∈ p.support, ‖p.coeff j‖ * (j.factorial : ℝ)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨ε / M, div_pos hε hM, ?_⟩
  intro c hc k
  have hk : 0 < (k.factorial : ℝ) := by positivity
  rw [coeff_C_mul, norm_mul, le_div_iff₀ hk, mul_assoc]
  have hle : ‖p.coeff k‖ * (k.factorial : ℝ) ≤ M := by
    by_cases h : k ∈ p.support
    · have hh := Finset.single_le_sum (f := fun j => ‖p.coeff j‖ * (j.factorial : ℝ))
        (fun j _ => mul_nonneg (norm_nonneg _) (by positivity)) h
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
    · simp [notMem_support_iff.mp h, hM.le]
  exact ((mul_le_mul_of_nonneg_left hle (norm_nonneg c)).trans
    (le_of_lt ((lt_div_iff₀ hM).mp hc)))

private noncomputable def roots (x : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  (X - C 4) * ∏ j ∈ Finset.range n, (X - C (x j))

private theorem roots_old (x : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    (roots x n).eval (x j) = 0 := by
  rw [roots, eval_mul, eval_prod]
  have h : (∏ i ∈ Finset.range n, (X - C (x i) : ℝ[X]).eval (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
  rw [h, mul_zero]

private theorem roots_four (x : ℕ → ℝ) (n : ℕ) :
    (roots x n).eval 4 = 0 := by
  simp [roots]

private theorem roots_ne (x : ℕ → ℝ) (n : ℕ) (t : ℝ) (h₄ : t ≠ 4)
    (hx : ∀ j < n, t ≠ x j) : (roots x n).eval t ≠ 0 := by
  rw [roots, eval_mul, eval_prod]
  refine mul_ne_zero (by simpa using sub_ne_zero.mpr h₄) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simpa using sub_ne_zero.mpr (hx j (Finset.mem_range.mp hj))

private theorem step (x w : ℕ → ℝ) (hx : Function.Injective x)
    (hx₀ : ∀ j, x j ≠ 0) (hx₄ : ∀ j, x j ≠ 4) (hw : ∀ j, w j ≠ 0)
    (n : ℕ) (p : ℝ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ p' : ℝ[X],
      (∀ k < n, p'.coeff k = p.coeff k) ∧
      (∃ q : ℚ, p'.coeff n = (q : ℝ)) ∧
      (∀ j < n, p'.eval (x j) = p.eval (x j)) ∧
      (∃ q : ℚ, p'.eval (x n) = (q : ℝ) * w n) ∧
      p'.eval 4 = p.eval 4 ∧
      ∀ k, ‖p'.coeff k‖ ≤ ‖p.coeff k‖ + (ε + ε) / (k.factorial : ℝ) := by
  let r := roots x n
  let P : ℝ[X] := X ^ n * r
  let Q : ℝ[X] := X ^ (n + 1) * r
  have hp : P.coeff n ≠ 0 := by
    have h0 : r.eval 0 ≠ 0 :=
      roots_ne x n 0 (by norm_num) (fun j _ => (hx₀ j).symm)
    rwa [show P.coeff n = r.eval 0 by
      dsimp only [P]
      rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]]
  have hq : Q.eval (x n) ≠ 0 := by
    dsimp only [Q]
    rw [eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ (hx₀ n)) (roots_ne x n _ (hx₄ n)
      (fun j hj h => (Nat.ne_of_lt hj) (hx h.symm)))
  obtain ⟨δ, hδ, hsmallP⟩ := small_coefficients P ε hε
  obtain ⟨c, hc, a, ha⟩ := small_adjustment (p.coeff n) (P.coeff n) 1 δ hp one_ne_zero hδ
  let p₁ := p + C c * P
  obtain ⟨δ', hδ', hsmallQ⟩ := small_coefficients Q ε hε
  obtain ⟨d, hd, b, hb⟩ := small_adjustment (p₁.eval (x n)) (Q.eval (x n)) (w n) δ'
    hq (hw n) hδ'
  refine ⟨p₁ + C d * Q, ?_, ⟨a, ?_⟩, ?_, ⟨b, ?_⟩, ?_, ?_⟩
  · intro k hk
    have hP : P.coeff k = 0 := by
      dsimp only [P]
      rw [coeff_X_pow_mul']
      simp [not_le.mpr hk]
    have hQ : Q.coeff k = 0 := by
      dsimp only [Q]
      rw [coeff_X_pow_mul']
      simp [show ¬ n + 1 ≤ k by omega]
    simp [p₁, coeff_add, coeff_C_mul, hP, hQ]
  · have hQ : Q.coeff n = 0 := by
      dsimp only [Q]
      rw [coeff_X_pow_mul']
      simp
    simpa [p₁, coeff_add, coeff_C_mul, hQ] using ha
  · intro j hj
    have hr : r.eval (x j) = 0 := roots_old x hj
    simp [p₁, P, Q, hr]
  · simpa only [eval_add, eval_mul, eval_C] using hb
  · have hr : r.eval 4 = 0 := roots_four x n
    simp [p₁, P, Q, hr]
  · intro k
    simp only [p₁, coeff_add]
    calc
      _ ≤ ‖p.coeff k + (C c * P).coeff k‖ + ‖(C d * Q).coeff k‖ := norm_add_le _ _
      _ ≤ ‖p.coeff k‖ + ‖(C c * P).coeff k‖ + ‖(C d * Q).coeff k‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖p.coeff k‖ + (ε + ε) / (k.factorial : ℝ) := by
        rw [add_div, ← add_assoc]
        exact add_le_add (add_le_add_right (hsmallP c hc k) _) (hsmallQ d hd k)

private theorem stable {A : Type*} (f : ℕ → A) (a : ℕ)
    (h : ∀ n ≥ a, f (n + 1) = f n) : ∀ n ≥ a, f n = f a := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (h n hn).trans ih

private theorem eval_tsum (p : ℝ[X]) (t : ℝ) :
    (∑' k : ℕ, p.coeff k * t ^ k) = p.eval t := by
  rw [eval_eq_sum_range, tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  intro k hk
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]

private theorem interpolation (x w : ℕ → ℝ) (hx : Function.Injective x)
    (hx₀ : ∀ j, x j ≠ 0) (hx₄ : ∀ j, x j ≠ 4) (hw : ∀ j, w j ≠ 0) :
    ∃ c : ℕ → ℝ,
      (∀ k, ∃ q : ℚ, c k = (q : ℝ)) ∧
      (∀ k, ‖c k‖ ≤ 2 / (k.factorial : ℝ)) ∧
      (∀ j, ∃ q : ℚ, (∑' k : ℕ, c k * (x j) ^ k) = (q : ℝ) * w j) ∧
      (∑' k : ℕ, c k * (4 : ℝ) ^ k) = 1 := by
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n / 4
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let p (n : ℕ) : ℝ[X] := Nat.rec 1
    (fun i P => (step x w hx hx₀ hx₄ hw i P (ε i) (hε i)).choose) n
  have hp (n : ℕ) := (step x w hx hx₀ hx₄ hw n (p n) (ε n) (hε n)).choose_spec
  have hp₀ : p 0 = 1 := rfl
  have hP (n k : ℕ) : ‖(p n).coeff k‖ ≤ (2 - (1 / 2 : ℝ) ^ n) / (k.factorial : ℝ) := by
    induction n with
    | zero =>
      rw [hp₀]
      rcases k with _ | k <;> norm_num [coeff_one] <;> positivity
    | succ n ih =>
      refine (hp n).2.2.2.2.2 k |>.trans ?_
      calc
        _ ≤ (2 - (1 / 2 : ℝ) ^ n) / (k.factorial : ℝ) +
            (ε n + ε n) / (k.factorial : ℝ) := add_le_add_left ih _
        _ = _ := by rw [← add_div, pow_succ]; congr 1; dsimp [ε]; ring
  have hB (n k : ℕ) : ‖(p n).coeff k‖ ≤ 2 / (k.factorial : ℝ) :=
    (hP n k).trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  let c (k : ℕ) := (p (k + 1)).coeff k
  have hcoeff (k : ℕ) : ∀ n ≥ k + 1, (p n).coeff k = c k :=
    stable (fun n => (p n).coeff k) (k + 1) (fun n hn => (hp n).1 k (by omega))
  have hlim (t : ℝ) :
      Tendsto (fun n => (p n).eval t) atTop (𝓝 (∑' k : ℕ, c k * t ^ k)) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun n k : ℕ => (p n).coeff k * t ^ k)
      (g := fun k : ℕ => c k * t ^ k)
      ((Real.summable_pow_div_factorial ‖t‖).mul_left 2)
      (fun k => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        rw [hcoeff k n hn])
      (Eventually.of_forall (fun n k => by
        rw [norm_mul, norm_pow]
        calc
          _ ≤ (2 / (k.factorial : ℝ)) * ‖t‖ ^ k :=
            mul_le_mul_of_nonneg_right (hB n k) (by positivity)
          _ = _ := by ring))
    simpa only [eval_tsum] using h
  refine ⟨c, fun k => (hp k).2.1, fun k => hB (k + 1) k, ?_, ?_⟩
  · intro j
    obtain ⟨q, hq⟩ := (hp j).2.2.2.1
    have he := stable (fun n => (p n).eval (x j)) (j + 1)
      (fun n hn => (hp n).2.2.1 j (by omega))
    have ht : Tendsto (fun n => (p n).eval (x j)) atTop (𝓝 ((q : ℝ) * w j)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact ((he n hn).trans hq).symm
    exact ⟨q, tendsto_nhds_unique (hlim _) ht⟩
  · have he := stable (fun n => (p n).eval 4) 0 (fun n _ => (hp n).2.2.2.2.1)
    have ht : Tendsto (fun n => (p n).eval 4) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro n
      rw [he n (Nat.zero_le n), hp₀, eval_one]
    exact tendsto_nhds_unique (hlim _) ht

private noncomputable def entireSeries (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (c k : ℂ) * z ^ k

private theorem summable_entire (c : ℕ → ℝ)
    (hc : ∀ k, ‖c k‖ ≤ 2 / (k.factorial : ℝ)) (z : ℂ) :
    Summable (fun k : ℕ => (c k : ℂ) * z ^ k) := by
  apply ((Real.summable_pow_div_factorial ‖z‖).mul_left 2).of_norm_bounded
  intro k
  rw [norm_mul, Complex.norm_real, norm_pow]
  calc
    _ ≤ (2 / (k.factorial : ℝ)) * ‖z‖ ^ k :=
      mul_le_mul_of_nonneg_right (hc k) (by positivity)
    _ = _ := by ring

private theorem analytic_entire (c : ℕ → ℝ)
    (hc : ∀ k, ‖c k‖ ≤ 2 / (k.factorial : ℝ)) (z : ℂ) :
    AnalyticAt ℂ (entireSeries c) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (c k : ℂ))
  have hrad : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply p.le_radius_of_summable_norm
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq] using
      (summable_entire c hc ((r : ℝ) : ℂ)).norm
  have hpos : 0 < p.radius := by rw [hrad]; exact ENNReal.zero_lt_top
  have hz : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [hrad]
    exact Metric.mem_eball.mpr (edist_lt_top _ _)
  have hs := (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hz
  have heq : p.sum = entireSeries c := by
    funext y
    change FormalMultilinearSeries.ofScalarsSum (fun k => (c k : ℂ)) y = _
    simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, entireSeries]
  rwa [heq] at hs

private theorem entire_real (c : ℕ → ℝ) (hc : ∀ k, ‖c k‖ ≤ 2 / (k.factorial : ℝ))
    (t : ℝ) :
    entireSeries c (t : ℂ) = ((∑' k : ℕ, c k * t ^ k : ℝ) : ℂ) := by
  have hs : Summable (fun k : ℕ => c k * t ^ k) := by
    apply ((Real.summable_pow_div_factorial ‖t‖).mul_left 2).of_norm_bounded
    intro k
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (2 / (k.factorial : ℝ)) * ‖t‖ ^ k :=
        mul_le_mul_of_nonneg_right (hc k) (by positivity)
      _ = _ := by ring
  have h := Complex.ofRealCLM.hasSum hs.hasSum
  simpa only [entireSeries, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_pow] using h.tsum_eq

private noncomputable def ratio (s : ℂ) : ℂ := Complex.exp (-s * (Real.log 2 : ℂ))

private theorem ratio_cpow (s : ℂ) : ratio s = (2 : ℂ) ^ (-s) := by
  have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa using (Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)).symm
  rw [ratio, Complex.cpow_def_of_ne_zero (by norm_num), hlog]
  congr 1
  ring

private theorem term_ratio (s : ℂ) (k : ℕ) :
    ((2 ^ k : ℕ) : ℂ) ^ (-s) = ratio s ^ k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast : ((2 ^ k : ℕ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ratio, ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem ratio_even (n : ℕ) :
    ratio (2 * (n : ℂ)) = (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [ratio_cpow, show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl,
    Complex.cpow_neg, Complex.cpow_natCast, pow_mul, ← inv_pow]
  norm_num

private theorem ratio_neg_two : ratio (-2) = 4 := by
  rw [ratio_cpow, neg_neg, Complex.cpow_ofNat]
  norm_num

private theorem counterexample :
    ∃ (a : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ n, IsAlgebraic ℚ (a n)) ∧
      (∀ z, AnalyticAt ℂ F z) ∧
      (∀ s, LSeriesHasSum a s (F s)) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ q : ℚ,
        F (2 * (n : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * n)) ∧
      F (-2) = 1 := by
  classical
  let x (j : ℕ) : ℝ := (1 / 4) ^ (j + 1)
  let w (j : ℕ) : ℝ := Real.pi ^ (2 * (j + 1))
  have hx : Function.Injective x := (pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num)).comp Nat.succ_injective
  have hx₀ (j : ℕ) : x j ≠ 0 := by dsimp [x]; positivity
  have hx₄ (j : ℕ) : x j ≠ 4 := by
    have h : x j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hw (j : ℕ) : w j ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  obtain ⟨c, hrat, hbound, hval, hfour⟩ := interpolation x w hx hx₀ hx₄ hw
  let F (s : ℂ) := entireSeries c (ratio s)
  let e (k : ℕ) : ℕ := 2 ^ k
  have he : Function.Injective e := Nat.pow_right_injective (by decide)
  let a (m : ℕ) : ℂ := if h : ∃ k, e k = m then (c h.choose : ℂ) else 0
  have ha (k : ℕ) : a (e k) = (c k : ℂ) := by
    have h : ∃ j, e j = e k := ⟨k, rfl⟩
    have hj : h.choose = k := he h.choose_spec
    simp only [a, dif_pos h, hj]
  have ha₀ (m : ℕ) (hm : m ∉ Set.range e) : a m = 0 := by
    dsimp only [a]
    rw [dif_neg]
    exact hm
  refine ⟨a, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hm
      obtain ⟨q, hq⟩ := hrat j
      rw [ha, hq, Complex.ofReal_ratCast]
      exact isAlgebraic_algebraMap q
    · rw [ha₀ m hm]
      exact isAlgebraic_zero
  · intro z
    have hr : AnalyticAt ℂ ratio z := (analyticAt_id.neg.mul analyticAt_const).cexp
    exact (analytic_entire c hbound (ratio z)).comp hr
  · intro s
    change HasSum (LSeries.term a s) (F s)
    rw [← he.hasSum_iff (fun m hm => by
      rcases eq_or_ne m 0 with rfl | hm₀
      · exact LSeries.term_zero _ _
      · rw [LSeries.term_of_ne_zero hm₀, ha₀ m hm, zero_div])]
    apply (summable_entire c hbound (ratio s)).hasSum.congr_fun
    intro k
    simp only [Function.comp_apply, LSeries.term_of_ne_zero (show e k ≠ 0 by
      dsimp [e]; positivity), ha, div_eq_mul_inv, ← Complex.cpow_neg]
    dsimp only [e]
    rw [term_ratio]
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨q, hq⟩ := hval j
    refine ⟨q, ?_⟩
    change entireSeries c (ratio _) = _
    rw [ratio_even, ← show x j = (1 / 4 : ℝ) ^ (j + 1) from rfl, entire_real c hbound, hq]
    simp [w]
  · change entireSeries c (ratio (-2)) = 1
    rw [ratio_neg_two]
    change entireSeries c ((4 : ℝ) : ℂ) = 1
    rw [entire_real c hbound, hfour, Complex.ofReal_one]

end OMA.MO504373

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504373.main) := by
  intro h
  obtain ⟨a, F, ha, hF, hdir, hpos, hneg⟩ := OMA.MO504373.counterexample
  have hc (z : ℂ) : Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
    (hF z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero := h a F ha (fun z _ => (hF z).meromorphicAt)
    ⟨0, fun s _ => ⟨(hdir s).LSeriesSummable, (hdir s).LSeries_eq.symm⟩⟩
    ⟨1, le_rfl, fun n hn => by
      obtain ⟨q, hq⟩ := hpos n hn
      refine ⟨(q : ℂ), isAlgebraic_algebraMap q, ?_⟩
      simpa only [mul_one, ← hq] using hc (2 * (n : ℂ))⟩
    (fun z _ => ⟨F z, hc z⟩) 1 le_rfl
  have htwo : -(2 * ((1 : ℕ) : ℂ)) = (-2 : ℂ) := by norm_num
  rw [htwo] at hzero
  have heq := tendsto_nhds_unique (hc (-2)) hzero
  rw [hneg] at heq
  exact one_ne_zero heq
