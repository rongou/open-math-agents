import OMAStatements.S_mo_130207

/-!
mo-130207: concentration of sums of powers of independent random variables

Part 1. For `Yᵢ = |Xᵢ|ᵖ / Kᵖ` the tail hypothesis gives `P(|Yᵢ| ≥ s) ≤ e · exp(-2^{-q} s^{q/p})`, a
stretched-exponential tail with exponent `q/p ≤ 1`. The sub-Weibull Bernstein inequality
`sum_stretched_exp_tail_general` (copied from our toolkit `lean-lib/Concentration.lean`, with the probability
space allowed in any universe) bounds `P(|∑ (Yᵢ - E Yᵢ)| ≥ t/Kᵖ)` by `C' exp(-c' min(t²/(n K^{2p}), (t/Kᵖ)^{q/p}))`,
and `prefactor_two` trades the constant `C'` for `2` at the cost of a smaller `c`.

Part 2. For `t ≥ 1` put `b = √(√t + 2)`. Every `x ∈ [b, b + 1]` has `x⁴ - 3 ≥ t + 4√t + 1 > t`, and a
standard Gaussian gives `[b, b + 1]` probability at least `e^{-(b+1)²/2}/√(2π) ≥ e^{-3} e^{-√t}/√(2π)`.
-/

namespace Concentration

open MeasureTheory ProbabilityTheory Real Finset

/-! A. Real inequalities -/

/-- `u ^ k ≤ (k / e) ^ k * exp u` for `u ≥ 0`, `k > 0` (from `exp v ≥ e v`). -/
theorem rpow_le_mul_exp {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    u ^ k ≤ (k / exp 1) ^ k * exp u := by
  set v := u / k with hv
  have hv0 : 0 ≤ v := div_nonneg hu hk.le
  have he : 0 < exp 1 := Real.exp_pos 1
  have hev : exp 1 * v ≤ exp v := by
    have h1 := Real.add_one_le_exp (v - 1)
    have h2 : exp (v - 1) = exp v / exp 1 := by rw [Real.exp_sub]
    rw [h2, le_div_iff₀ he] at h1
    linarith
  have hu' : u = k * v := by rw [hv]; field_simp
  have hexp : exp u = (exp v) ^ k := by
    rw [← Real.exp_mul, hu', mul_comm]
  have hbase : k * v ≤ k / exp 1 * exp v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left hev hk.le]
  calc u ^ k = (k * v) ^ k := by rw [hu']
    _ ≤ (k / exp 1 * exp v) ^ k := Real.rpow_le_rpow (by positivity) hbase hk.le
    _ = (k / exp 1) ^ k * (exp v) ^ k := Real.mul_rpow (by positivity) (by positivity)
    _ = (k / exp 1) ^ k * exp u := by rw [hexp]

/-- Subadditivity of `x ↦ x ^ p` on finite sums of nonnegative reals, `0 < p ≤ 1`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hjn : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs
    calc (a j + ∑ i ∈ s, a i) ^ p ≤ a j ^ p + (∑ i ∈ s, a i) ^ p :=
          Real.rpow_add_le_add_rpow hjn hsum hp0.le hp1
      _ ≤ a j ^ p + ∑ i ∈ s, a i ^ p := by linarith [ih hs]

/-- `exp u ≤ 1 + u + u ^ 2` for `|u| ≤ 1`. -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) : exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hu
  have := (abs_le.mp h).2
  linarith

/-- `y ^ (1/p) * exp (-b y) ≤ (1 / (p e b)) ^ (1/p)` for `y ≥ 0`, `b, p > 0`. -/
theorem rpow_inv_mul_exp_neg_le {y b p : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (hp : 0 < p) :
    y ^ (1 / p) * exp (-b * y) ≤ (1 / (p * exp 1 * b)) ^ (1 / p) := by
  have hk : 0 < 1 / p := by positivity
  have h := rpow_le_mul_exp (mul_nonneg hb.le hy) hk
  rw [Real.mul_rpow hb.le hy] at h
  have hb' : 0 < b ^ (1 / p) := Real.rpow_pos_of_pos hb _
  have key : (1 / (p * exp 1 * b)) ^ (1 / p) = (1 / p / exp 1) ^ (1 / p) / b ^ (1 / p) := by
    rw [← Real.div_rpow (by positivity) hb.le]
    congr 1
    field_simp
  rw [key, le_div_iff₀ hb']
  have he : exp (-b * y) * exp (b * y) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < exp (-b * y) := Real.exp_pos _
  calc y ^ (1 / p) * exp (-b * y) * b ^ (1 / p)
        = exp (-b * y) * (b ^ (1 / p) * y ^ (1 / p)) := by ring
    _ ≤ exp (-b * y) * ((1 / p / exp 1) ^ (1 / p) * exp (b * y)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = (1 / p / exp 1) ^ (1 / p) := by
        rw [mul_comm ((1 / p / exp 1) ^ (1 / p)), ← mul_assoc, he, one_mul]

/-! B. Bernstein's inequality for bounded independent centred variables -/

/-- Bernstein's lemma: a centred variable with `|Y| ≤ K` has `E exp(sY) ≤ exp(s² E Y²)` for
`|s| K ≤ 1`. -/
theorem mgf_le_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {K : ℝ}
    (hb : ∀ ω, |Y ω| ≤ K) (hmean : ∫ ω, Y ω ∂μ = 0) {s : ℝ} (hs : |s| * K ≤ 1) :
    mgf Y μ s ≤ exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
  have hYi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hY2i : Integrable (fun ω => Y ω ^ 2) μ := by
    refine Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have hsY : ∀ ω, |s * Y ω| ≤ |s| * K := fun ω => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg s)
  have hpt : ∀ ω, exp (s * Y ω) ≤ 1 + s * Y ω + s ^ 2 * Y ω ^ 2 := by
    intro ω
    have h1 : |s * Y ω| ≤ 1 := (hsY ω).trans hs
    calc exp (s * Y ω) ≤ 1 + s * Y ω + (s * Y ω) ^ 2 := exp_le_one_add_add_sq h1
      _ = 1 + s * Y ω + s ^ 2 * Y ω ^ 2 := by ring
  have hexpi : Integrable (fun ω => exp (s * Y ω)) μ := by
    refine Integrable.of_bound ((hY.const_mul s).exp).aestronglyMeasurable (exp (|s| * K))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hsY ω))
  have hlin : Integrable (fun ω => 1 + s * Y ω) μ := (integrable_const 1).add (hYi.const_mul s)
  have hrhs : Integrable (fun ω => 1 + s * Y ω + s ^ 2 * Y ω ^ 2) μ :=
    hlin.add (hY2i.const_mul (s ^ 2))
  have hint : ∫ ω, (1 + s * Y ω + s ^ 2 * Y ω ^ 2) ∂μ =
      1 + s * ∫ ω, Y ω ∂μ + s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
    rw [integral_add hlin (hY2i.const_mul (s ^ 2)), integral_add (integrable_const 1)
      (hYi.const_mul s), integral_const_mul, integral_const_mul]
    simp
  unfold mgf
  calc ∫ ω, exp (s * Y ω) ∂μ ≤ ∫ ω, (1 + s * Y ω + s ^ 2 * Y ω ^ 2) ∂μ :=
        integral_mono hexpi hrhs hpt
    _ = 1 + s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by rw [hint, hmean]; ring
    _ ≤ exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
        linarith [Real.add_one_le_exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ)]

/-- **Bernstein's inequality** (upper tail): independent centred `Yᵢ` with `|Yᵢ| ≤ K` and
`∑ E Yᵢ² ≤ V` satisfy `P(∑ Yᵢ ≥ r) ≤ exp(-min(r²/(4V), r/(2K)))`. -/
theorem bernstein_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) {K V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hb : ∀ i ω, |Y i ω| ≤ K) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hvar : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ∑ i ∈ s, Y i ω} ≤ exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by
  set t := min (1 / K) (r / (2 * V)) with ht
  have ht0 : 0 ≤ t := le_min (by positivity) (by positivity)
  have htK : |t| * K ≤ 1 := by
    rw [abs_of_nonneg ht0]
    calc t * K ≤ (1 / K) * K := mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le
      _ = 1 := by field_simp
  have hint_i : ∀ i, Integrable (fun ω => exp (t * Y i ω)) μ := fun i => by
    refine Integrable.of_bound ((hY i).const_mul t).exp.aestronglyMeasurable (exp (|t| * K))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc t * Y i ω ≤ |t * Y i ω| := le_abs_self _
      _ = |t| * |Y i ω| := abs_mul _ _
      _ ≤ |t| * K := mul_le_mul_of_nonneg_left (hb i ω) (abs_nonneg _)
  have hint : Integrable (fun ω => exp (t * (∑ i ∈ s, Y i) ω)) μ :=
    hind.integrable_exp_mul_sum hY (fun i _ => hint_i i)
  have hch := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ s, Y i) r ht0 hint
  have hset : {ω | r ≤ ∑ i ∈ s, Y i ω} = {ω | r ≤ (∑ i ∈ s, Y i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  rw [hind.mgf_sum hY s]
  have hprod : ∏ i ∈ s, mgf (Y i) μ t ≤ ∏ i ∈ s, exp (t ^ 2 * ∫ ω, Y i ω ^ 2 ∂μ) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg)
      (fun i _ => mgf_le_of_bounded (hY i) (hb i) (hmean i) htK)
  rw [← Real.exp_sum] at hprod
  calc exp (-t * r) * ∏ i ∈ s, mgf (Y i) μ t
      ≤ exp (-t * r) * exp (∑ i ∈ s, t ^ 2 * ∫ ω, Y i ω ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-t * r + t ^ 2 * ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) := by
        rw [← Real.exp_add, Finset.mul_sum]
    _ ≤ exp (-t * r + t ^ 2 * V) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hvar (sq_nonneg t)
        linarith
    _ ≤ exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by
        apply Real.exp_le_exp.mpr
        rcases le_total (r / (2 * V)) (1 / K) with h | h
        · have htt : t = r / (2 * V) := min_eq_right h
          rw [htt]
          have e : -(r / (2 * V)) * r + (r / (2 * V)) ^ 2 * V = -(r ^ 2 / (4 * V)) := by
            field_simp
            ring
          rw [e]
          have := min_le_left (r ^ 2 / (4 * V)) (r / (2 * K))
          linarith
        · have htt : t = 1 / K := min_eq_left h
          rw [htt]
          have h2 : 2 * V ≤ r * K := by
            rw [div_le_div_iff₀ hK (by positivity)] at h
            linarith
          have hK2 : 0 < K ^ 2 := by positivity
          have e1 : -(1 / K) * r + (1 / K) ^ 2 * V = -(r / K) + V / K ^ 2 := by
            field_simp
          have e2 : V / K ^ 2 ≤ r / (2 * K) := by
            rw [div_le_div_iff₀ hK2 (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left h2 hK.le]
          have e3 : r / (2 * K) = r / K - r / (2 * K) := by
            field_simp
            ring
          have := min_le_right (r ^ 2 / (4 * V)) (r / (2 * K))
          rw [e1]
          linarith

/-- **Bernstein's inequality** (two-sided). -/
theorem bernstein_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) {K V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hb : ∀ i ω, |Y i ω| ≤ K) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hvar : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |∑ i ∈ s, Y i ω|} ≤ 2 * exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by
  have hpos := bernstein_upper s hY hind hK hV hb hmean hvar hr
  have hnegY : ∀ i, Measurable (fun ω => -Y i ω) := fun i => (hY i).neg
  have hnegind : iIndepFun (fun i ω => -Y i ω) μ :=
    hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hnegb : ∀ i ω, |-Y i ω| ≤ K := by
    intro i ω
    simpa only [abs_neg] using hb i ω
  have hnegmean : ∀ i, ∫ ω, -Y i ω ∂μ = 0 := by
    intro i
    rw [integral_neg, hmean i, neg_zero]
  have hnegvar : ∑ i ∈ s, ∫ ω, (-Y i ω) ^ 2 ∂μ ≤ V := by
    simpa only [neg_sq] using hvar
  have hneg := bernstein_upper s hnegY hnegind hK hV hnegb hnegmean hnegvar hr
  have hsub : {ω | r ≤ |∑ i ∈ s, Y i ω|} ⊆
      {ω | r ≤ ∑ i ∈ s, Y i ω} ∪ {ω | r ≤ ∑ i ∈ s, -Y i ω} := by
    intro ω hω
    change r ≤ |∑ i ∈ s, Y i ω| at hω
    change r ≤ ∑ i ∈ s, Y i ω ∨ r ≤ ∑ i ∈ s, -Y i ω
    rcases le_abs'.mp hω with h | h
    · right
      simp only [Finset.sum_neg_distrib]
      linarith
    · exact Or.inl h
  calc
    μ.real {ω | r ≤ |∑ i ∈ s, Y i ω|} ≤
        μ.real ({ω | r ≤ ∑ i ∈ s, Y i ω} ∪ {ω | r ≤ ∑ i ∈ s, -Y i ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ ∑ i ∈ s, Y i ω} +
        μ.real {ω | r ≤ ∑ i ∈ s, -Y i ω} := measureReal_union_le _ _
    _ ≤ exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) +
        exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := add_le_add hpos hneg
    _ = 2 * exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by ring

/-! C. Chernoff bound from per-variable exponential moments -/

/-- If `E exp(λ Yᵢ) ≤ 1 + δ` for independent `Yᵢ`, then `P(∑ Yᵢ ≥ T) ≤ exp(-λT + nδ)`. -/
theorem chernoff_of_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hint : ∀ i, Integrable (fun ω => exp (lam * Y i ω)) μ)
    (hmgf : ∀ i, ∫ ω, exp (lam * Y i ω) ∂μ ≤ 1 + δ) (T : ℝ) :
    μ.real {ω | T ≤ ∑ i, Y i ω} ≤ exp (-lam * T + n * δ) := by
  have hsum : Integrable (fun ω => exp (lam * ∑ i, Y i ω)) μ := by
    simpa only [Finset.sum_apply] using
      (hind.integrable_exp_mul_sum hY
        (s := Finset.univ) (fun i _ => hint i))
  have hfactor : mgf (fun ω => ∑ i, Y i ω) μ lam = ∏ i, mgf (Y i) μ lam := by
    have hfun : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hfun]
    exact hind.mgf_sum hY Finset.univ
  have hprod : (∏ i, mgf (Y i) μ lam) ≤ ∏ _i : Fin n, exp δ := by
    apply Finset.prod_le_prod
    · intro i _
      exact integral_nonneg (fun ω => (exp_pos (lam * Y i ω)).le)
    · intro i _
      exact (hmgf i).trans (by simpa only [add_comm] using Real.add_one_le_exp δ)
  calc
    μ.real {ω | T ≤ ∑ i, Y i ω}
        ≤ exp (-lam * T) * mgf (fun ω => ∑ i, Y i ω) μ lam :=
      measure_ge_le_exp_mul_mgf T hlam hsum
    _ = exp (-lam * T) * ∏ i, mgf (Y i) μ lam := by rw [hfactor]
    _ ≤ exp (-lam * T) * ∏ _i : Fin n, exp δ :=
      mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-lam * T + n * δ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, ← Real.exp_add]

/-! D. Stretched-exponential tails: truncation and moments -/

/-- `x` truncated at level `M`: `x` if `|x| ≤ M`, else `0`. -/
noncomputable def trunc (M x : ℝ) : ℝ := if |x| ≤ M then x else 0

/-- The part of `x` beyond level `M`: `0` if `|x| ≤ M`, else `x`. -/
noncomputable def beyond (M x : ℝ) : ℝ := if |x| ≤ M then 0 else x

theorem trunc_add_beyond (M x : ℝ) : trunc M x + beyond M x = x := by
  unfold trunc beyond
  split_ifs <;> simp

theorem abs_trunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |trunc M x| ≤ M := by
  unfold trunc
  split_ifs with h
  · exact h
  · simpa using hM

theorem measurable_trunc (M : ℝ) : Measurable (trunc M) := by
  unfold trunc
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem measurable_beyond (M : ℝ) : Measurable (beyond M) := by
  unfold beyond
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_id

/-- Layer-cake bound: a tail `P(|X| ≥ t) ≤ C exp(-c tᵖ)` gives
`E[exp((c/2)|X|ᵖ); |X| > M] ≤ K exp(-(c/4) Mᵖ)` with `K` depending only on `p, C, c`. -/
theorem tail_lintegral (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      (∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-c * t ^ p)) →
      ∀ M : ℝ, 0 ≤ M →
        ∫⁻ ω, {ω | M < |X ω|}.indicator
            (fun ω => ENNReal.ofReal (exp (c / 2 * |X ω| ^ p))) ω ∂μ ≤
          ENNReal.ofReal (K * exp (-(c / 4) * M ^ p)) := by
  classical
  let D : ℝ := max C 1
  let q : ℕ → ℝ := fun k => exp ((k : ℝ) * (-(c / 2)))
  have hq : Summable q := Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hq0 : ∀ k, 0 ≤ q k := fun k => (exp_pos _).le
  have hS : 0 < ∑' k, q k := by
    have h := hq.le_tsum 0 (fun k _ => hq0 k)
    have hz : q 0 = 1 := by simp [q]
    linarith
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨D * exp (c / 2) * (∑' k, q k), by positivity, ?_⟩
  intro Ω _ μ _ X hX htail M hM
  let Y : Ω → ℝ := fun ω => |X ω| ^ p
  let m : ℝ := M ^ p
  have hm : 0 ≤ m := Real.rpow_nonneg hM p
  have hY : Measurable Y := by
    dsimp [Y]
    fun_prop
  have ht : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ Y ω} ≤ ENNReal.ofReal (D * exp (-c * t)) := by
    intro t ht0
    by_cases ht1 : t = 0
    · subst t
      have hd1 : (1 : ENNReal) ≤ ENNReal.ofReal D := by
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (show 1 ≤ D from le_max_right C 1)
      have hμ : μ {ω | 0 ≤ Y ω} ≤ 1 := by
        calc
          _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      simpa using hμ.trans hd1
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht1)
      have hr : 0 < t ^ p⁻¹ := Real.rpow_pos_of_pos htpos _
      have heq : (t ^ p⁻¹) ^ p = t := Real.rpow_inv_rpow ht0 hp0.ne'
      have hset : {ω | t ≤ Y ω} ⊆ {ω | t ^ p⁻¹ ≤ |X ω|} := by
        intro ω hω
        apply (Real.rpow_le_rpow_iff (le_of_lt hr) (abs_nonneg _) hp0).mp
        change t ≤ |X ω| ^ p at hω
        rwa [heq]
      calc
        μ {ω | t ≤ Y ω} ≤ μ {ω | t ^ p⁻¹ ≤ |X ω|} := measure_mono hset
        _ = ENNReal.ofReal (μ.real {ω | t ^ p⁻¹ ≤ |X ω|}) :=
          (ofReal_measureReal (μ := μ)).symm
        _ ≤ ENNReal.ofReal (C * exp (-c * t)) := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [heq] using htail (t ^ p⁻¹) hr
        _ ≤ ENNReal.ofReal (D * exp (-c * t)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_left C 1) (exp_pos _).le
  let F : ℕ → Ω → ENNReal := fun k =>
    {ω | m + (k : ℝ) ≤ Y ω}.indicator
      (fun _ => ENNReal.ofReal (exp (c / 2 * (m + (k : ℝ) + 1))))
  have hset : ∀ k : ℕ, MeasurableSet {ω | m + (k : ℝ) ≤ Y ω} :=
    fun k => measurableSet_le measurable_const hY
  have hF : ∀ k, Measurable (F k) := fun k =>
    measurable_const.indicator (hset k)
  have hpoint : ∀ ω,
      {ω | M < |X ω|}.indicator
        (fun ω => ENNReal.ofReal (exp (c / 2 * |X ω| ^ p))) ω ≤
          ∑' k, F k ω := by
    intro ω
    by_cases hω : M < |X ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | M < |X ω|} from hω)]
      have hmY : m ≤ Y ω := Real.rpow_le_rpow hM hω.le hp0.le
      let k : ℕ := Nat.floor (Y ω - m)
      have hk : (k : ℝ) ≤ Y ω - m := Nat.floor_le (sub_nonneg.mpr hmY)
      have hk' : Y ω - m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmem : ω ∈ {ω | m + (k : ℝ) ≤ Y ω} := by
        change m + (k : ℝ) ≤ Y ω
        linarith
      calc
        ENNReal.ofReal (exp (c / 2 * |X ω| ^ p)) ≤ F k ω := by
          dsimp [F]
          rw [Set.indicator_of_mem hmem]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          change c / 2 * Y ω ≤ c / 2 * (m + (k : ℝ) + 1)
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ ∑' j, F j ω := ENNReal.le_tsum k
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < |X ω|} from hω)]
      exact bot_le
  have hint : ∀ k : ℕ, ∫⁻ ω, F k ω ∂μ ≤
      ENNReal.ofReal (D * exp (c / 2) * exp (-(c / 2) * m) * q k) := by
    intro k
    rw [show (∫⁻ ω, F k ω ∂μ) =
        ENNReal.ofReal (exp (c / 2 * (m + (k : ℝ) + 1))) *
          μ {ω | m + (k : ℝ) ≤ Y ω} from
        lintegral_indicator_const (hset k) _]
    calc
      _ ≤ ENNReal.ofReal (exp (c / 2 * (m + (k : ℝ) + 1))) *
          ENNReal.ofReal (D * exp (-c * (m + (k : ℝ)))) :=
        mul_le_mul le_rfl (ht (m + (k : ℝ)) (by positivity)) bot_le bot_le
      _ = ENNReal.ofReal (D * exp (c / 2) * exp (-(c / 2) * m) * q k) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        congr 1
        dsimp [q]
        calc
          _ = D * exp (c / 2 * (m + (k : ℝ) + 1) + -c * (m + (k : ℝ))) := by
            rw [Real.exp_add]
            ring
          _ = _ := by
            rw [show c / 2 * (m + (k : ℝ) + 1) + -c * (m + (k : ℝ)) =
              c / 2 + -(c / 2) * m + (k : ℝ) * -(c / 2) from by ring]
            simp only [Real.exp_add]
            ring
  calc
    _ ≤ ∫⁻ ω, ∑' k, F k ω ∂μ := lintegral_mono hpoint
    _ = ∑' k, ∫⁻ ω, F k ω ∂μ := lintegral_tsum (fun k => (hF k).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal
        (D * exp (c / 2) * exp (-(c / 2) * m) * q k) := ENNReal.tsum_le_tsum hint
    _ = ENNReal.ofReal (D * exp (c / 2) * exp (-(c / 2) * m) * (∑' k, q k)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (hq.mul_left (D * exp (c / 2) * exp (-(c / 2) * m)))]
      congr 1
      exact tsum_mul_left
    _ ≤ ENNReal.ofReal
        (D * exp (c / 2) * (∑' k, q k) * exp (-(c / 4) * M ^ p)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = D * exp (c / 2) * (∑' k, q k) * exp (-(c / 2) * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp [m] at *; nlinarith)) (by positivity)

/-- Moments under a stretched-exponential tail, with constants depending only on `p, C, c`:
integrability, `E X² ≤ σ²`, and for every level `M ≥ 0` the exponential moment of
`|beyond M X|ᵖ` and the first moment of `beyond M X`. -/
theorem tail_moments (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C) (hc : 0 < c) :
    ∃ K σ2 : ℝ, 0 < K ∧ 0 < σ2 ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      (∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-c * t ^ p)) →
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ σ2 ∧
      ∀ M : ℝ, 0 ≤ M →
        Integrable (fun ω => exp (c / 2 * |beyond M (X ω)| ^ p)) μ ∧
        ∫ ω, exp (c / 2 * |beyond M (X ω)| ^ p) ∂μ ≤ 1 + K * exp (-(c / 4) * M ^ p) ∧
        ∫ ω, |beyond M (X ω)| ∂μ ≤ K * exp (-(c / 4) * M ^ p) := by
  obtain ⟨K0, hK0, hL⟩ := tail_lintegral p C c hp0 hp1 hC hc
  have hlam0 : 0 < c / 2 := by positivity
  set a1 : ℝ := (1 / p / exp 1) ^ (1 / p) / (c / 2) ^ (1 / p) with ha1
  set a2 : ℝ := (2 / p / exp 1) ^ (2 / p) / (c / 2) ^ (2 / p) with ha2
  have ha1pos : 0 < a1 := by positivity
  have ha2pos : 0 < a2 := by positivity
  have hx1 : ∀ x : ℝ, 0 ≤ x → x ≤ a1 * exp (c / 2 * x ^ p) := by
    intro x hx
    have hk : 0 < 1 / p := by positivity
    have h := rpow_le_mul_exp (mul_nonneg hlam0.le (Real.rpow_nonneg hx p)) hk
    rw [Real.mul_rpow hlam0.le (Real.rpow_nonneg hx p)] at h
    have hxx : (x ^ p) ^ (1 / p) = x := by rw [one_div, Real.rpow_rpow_inv hx hp0.ne']
    rw [hxx] at h
    have hl : 0 < (c / 2) ^ (1 / p) := Real.rpow_pos_of_pos hlam0 _
    rw [ha1, div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith [h]
  have hx2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ a2 * exp (c / 2 * x ^ p) := by
    intro x hx
    have hk : 0 < 2 / p := by positivity
    have h := rpow_le_mul_exp (mul_nonneg hlam0.le (Real.rpow_nonneg hx p)) hk
    rw [Real.mul_rpow hlam0.le (Real.rpow_nonneg hx p)] at h
    have hxx : (x ^ p) ^ (2 / p) = x ^ 2 := by
      rw [← Real.rpow_mul hx, show p * (2 / p) = (2 : ℝ) by field_simp, Real.rpow_two]
    rw [hxx] at h
    have hl : 0 < (c / 2) ^ (2 / p) := Real.rpow_pos_of_pos hlam0 _
    rw [ha2, div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith [h]
  refine ⟨K0 * (1 + a1), a2 * (1 + K0), by positivity, by positivity, ?_⟩
  intro Ω _ μ _ X hX htail
  have hL' := hL Ω μ X hX htail
  have hXa : Measurable fun ω => |X ω| := continuous_abs.measurable.comp hX
  set F : Ω → ℝ := fun ω => exp (c / 2 * |X ω| ^ p) with hF
  have hFm : Measurable F := ((hXa.pow_const p).const_mul (c / 2)).exp
  have hFpos : ∀ ω, 0 < F ω := fun ω => exp_pos _
  -- the truncated exponential moment at level M
  have hG : ∀ M ω, exp (c / 2 * |beyond M (X ω)| ^ p) =
      {ω | |X ω| ≤ M}.indicator (fun _ => (1 : ℝ)) ω + {ω | M < |X ω|}.indicator F ω := by
    intro M ω
    unfold beyond
    by_cases h : |X ω| ≤ M
    · have h' : ¬ M < |X ω| := not_lt.mpr h
      simp [h, h', Set.indicator, Real.zero_rpow hp0.ne']
    · have h' : M < |X ω| := lt_of_not_ge h
      simp [h, h', Set.indicator, hF]
  have hmeasle : ∀ M, MeasurableSet {ω | |X ω| ≤ M} := fun M => measurableSet_le hXa measurable_const
  have hmeaslt : ∀ M, MeasurableSet {ω | M < |X ω|} := fun M => measurableSet_lt measurable_const hXa
  -- integrability and integral of the part beyond M
  have hbeyond : ∀ M : ℝ, 0 ≤ M →
      Integrable ({ω | M < |X ω|}.indicator F) μ ∧
        ∫ ω, {ω | M < |X ω|}.indicator F ω ∂μ ≤ K0 * exp (-(c / 4) * M ^ p) := by
    intro M hM
    have hl := hL' M hM
    have heq : ∀ ω, {ω | M < |X ω|}.indicator (fun ω => ENNReal.ofReal (exp (c / 2 * |X ω| ^ p))) ω =
        ENNReal.ofReal ({ω | M < |X ω|}.indicator F ω) := by
      intro ω
      by_cases h : M < |X ω|
      · simp [Set.indicator, h, hF]
      · simp [Set.indicator, h]
    simp_rw [heq] at hl
    have hnn : 0 ≤ᵐ[μ] {ω | M < |X ω|}.indicator F :=
      ae_of_all _ fun ω => Set.indicator_nonneg (fun ω _ => (hFpos ω).le) ω
    have hm : AEStronglyMeasurable ({ω | M < |X ω|}.indicator F) μ :=
      (hFm.indicator (hmeaslt M)).aestronglyMeasurable
    have hfin : ∫⁻ ω, ENNReal.ofReal ({ω | M < |X ω|}.indicator F ω) ∂μ < ⊤ :=
      lt_of_le_of_lt hl ENNReal.ofReal_lt_top
    refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hfin⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hone : ∀ M, Integrable ({ω | |X ω| ≤ M}.indicator (fun _ => (1 : ℝ))) μ :=
    fun M => (integrable_const (1 : ℝ)).indicator (hmeasle M)
  have hGint : ∀ M : ℝ, 0 ≤ M →
      Integrable (fun ω => exp (c / 2 * |beyond M (X ω)| ^ p)) μ ∧
        ∫ ω, exp (c / 2 * |beyond M (X ω)| ^ p) ∂μ ≤ 1 + K0 * exp (-(c / 4) * M ^ p) := by
    intro M hM
    obtain ⟨hi, hb⟩ := hbeyond M hM
    have hfun : (fun ω => exp (c / 2 * |beyond M (X ω)| ^ p)) =
        fun ω => {ω | |X ω| ≤ M}.indicator (fun _ => (1 : ℝ)) ω + {ω | M < |X ω|}.indicator F ω :=
      funext (hG M)
    rw [hfun]
    refine ⟨(hone M).add hi, ?_⟩
    rw [integral_add (hone M) hi, integral_indicator_const _ (hmeasle M)]
    have h1 : μ.real {ω | |X ω| ≤ M} ≤ 1 := measureReal_le_one
    simp only [smul_eq_mul, mul_one]
    linarith
  -- F itself (level 0)
  have hF0 : ∀ ω, F ω = exp (c / 2 * |beyond 0 (X ω)| ^ p) := by
    intro ω
    unfold beyond
    by_cases h : |X ω| ≤ 0
    · have hx0 : |X ω| = 0 := le_antisymm h (abs_nonneg _)
      simp [h, hF, hx0, Real.zero_rpow hp0.ne']
    · simp [h, hF]
  obtain ⟨hFi0, hFb0⟩ := hGint 0 le_rfl
  have hFi : Integrable F μ := by
    have : F = fun ω => exp (c / 2 * |beyond 0 (X ω)| ^ p) := funext hF0
    rw [this]; exact hFi0
  have hFint : ∫ ω, F ω ∂μ ≤ 1 + K0 := by
    have : F = fun ω => exp (c / 2 * |beyond 0 (X ω)| ^ p) := funext hF0
    rw [this]
    have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
    rw [h0, mul_zero, exp_zero, mul_one] at hFb0
    exact hFb0
  have hXint : Integrable X μ := by
    refine Integrable.mono' (hFi.const_mul a1) hX.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hx1 _ (abs_nonneg _)
  have hX2bound : ∀ ω, X ω ^ 2 ≤ a2 * F ω := by
    intro ω
    have := hx2 |X ω| (abs_nonneg _)
    rwa [sq_abs] at this
  have hX2int : Integrable (fun ω => X ω ^ 2) μ := by
    refine Integrable.mono' (hFi.const_mul a2) (hX.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hX2bound ω
  refine ⟨hXint, hX2int, ?_, ?_⟩
  · calc ∫ ω, X ω ^ 2 ∂μ ≤ ∫ ω, a2 * F ω ∂μ := integral_mono hX2int (hFi.const_mul a2) hX2bound
      _ = a2 * ∫ ω, F ω ∂μ := integral_const_mul _ _
      _ ≤ a2 * (1 + K0) := mul_le_mul_of_nonneg_left hFint ha2pos.le
  · intro M hM
    obtain ⟨hGi, hGb⟩ := hGint M hM
    obtain ⟨hbi, hbb⟩ := hbeyond M hM
    have he : 0 < exp (-(c / 4) * M ^ p) := exp_pos _
    refine ⟨hGi, ?_, ?_⟩
    · have : K0 * exp (-(c / 4) * M ^ p) ≤ K0 * (1 + a1) * exp (-(c / 4) * M ^ p) := by
        have : K0 ≤ K0 * (1 + a1) := by nlinarith
        exact mul_le_mul_of_nonneg_right this he.le
      linarith
    · have hpt : ∀ ω, |beyond M (X ω)| ≤ a1 * {ω | M < |X ω|}.indicator F ω := by
        intro ω
        unfold beyond
        by_cases h : |X ω| ≤ M
        · have h' : ¬ M < |X ω| := not_lt.mpr h
          simp [h, h', Set.indicator]
        · have h' : M < |X ω| := lt_of_not_ge h
          simp only [h, if_false, Set.indicator, Set.mem_ofPred_eq, h', if_true]
          exact hx1 _ (abs_nonneg _)
      have hbm : Integrable (fun ω => |beyond M (X ω)|) μ := by
        refine Integrable.mono' (hbi.const_mul a1)
          ((continuous_abs.measurable.comp ((measurable_beyond M).comp hX)).aestronglyMeasurable)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        exact hpt ω
      calc ∫ ω, |beyond M (X ω)| ∂μ ≤ ∫ ω, a1 * {ω | M < |X ω|}.indicator F ω ∂μ :=
            integral_mono hbm (hbi.const_mul a1) hpt
        _ = a1 * ∫ ω, {ω | M < |X ω|}.indicator F ω ∂μ := integral_const_mul _ _
        _ ≤ a1 * (K0 * exp (-(c / 4) * M ^ p)) := mul_le_mul_of_nonneg_left hbb ha1pos.le
        _ ≤ K0 * (1 + a1) * exp (-(c / 4) * M ^ p) := by
            have : a1 * K0 ≤ K0 * (1 + a1) := by nlinarith
            nlinarith

/-! E. The bound at a fixed truncation level -/

/-- At a fixed level `M > 0`: the bounded parts by Bernstein, the parts beyond `M` by
subadditivity of `x ↦ xᵖ` and a Chernoff bound. -/
theorem fixed_level_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {p c M A σ2 δ e1 : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c)
    (hM : 0 < M) (hA : 0 < A) (hn : 1 ≤ n) (hσ : 0 < σ2) (hδ : 0 ≤ δ)
    (hint : ∀ i, Integrable (X i) μ) (hint2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2)
    (hexpint : ∀ i, Integrable (fun ω => exp (c / 2 * |beyond M (X i ω)| ^ p)) μ)
    (hexp : ∀ i, ∫ ω, exp (c / 2 * |beyond M (X i ω)| ^ p) ∂μ ≤ 1 + δ)
    (hshift : ∀ i, ∫ ω, |beyond M (X i ω)| ∂μ ≤ e1) (he1 : n * e1 ≤ A * n / 4) :
    μ.real {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * exp (-min ((A * n / 2) ^ 2 / (4 * (n * σ2))) ((A * n / 2) / (2 * (2 * M)))) +
        exp (-(c / 2) * (A * n / 4) ^ p + n * δ) := by
  have hWm : ∀ i, Measurable (fun ω => trunc M (X i ω)) := fun i => (measurable_trunc M).comp (hX i)
  have hZm : ∀ i, Measurable (fun ω => beyond M (X i ω)) := fun i => (measurable_beyond M).comp (hX i)
  have hWb : ∀ i ω, |trunc M (X i ω)| ≤ M := fun i ω => abs_trunc_le hM.le _
  have hWi : ∀ i, Integrable (fun ω => trunc M (X i ω)) μ := fun i =>
    Integrable.of_bound (hWm i).aestronglyMeasurable M
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb i ω)
  have hXWZ : ∀ i ω, X i ω = trunc M (X i ω) + beyond M (X i ω) :=
    fun i ω => (trunc_add_beyond M (X i ω)).symm
  have hZi : ∀ i, Integrable (fun ω => beyond M (X i ω)) μ := by
    intro i
    have e : (fun ω => beyond M (X i ω)) = fun ω => X i ω - trunc M (X i ω) := by
      funext ω
      have := hXWZ i ω
      linarith
    rw [e]
    exact (hint i).sub (hWi i)
  have hm : ∀ i, ∫ ω, X i ω ∂μ = (∫ ω, trunc M (X i ω) ∂μ) + ∫ ω, beyond M (X i ω) ∂μ := by
    intro i
    rw [← integral_add (hWi i) (hZi i)]
    congr 1
    funext ω
    exact hXWZ i ω
  have hwb : ∀ i, |∫ ω, trunc M (X i ω) ∂μ| ≤ M := by
    intro i
    calc |∫ ω, trunc M (X i ω) ∂μ| ≤ ∫ ω, |trunc M (X i ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂μ := integral_mono (hWi i).abs (integrable_const M) (fun ω => hWb i ω)
      _ = M := by simp
  have hzb : ∀ i, |∫ ω, beyond M (X i ω) ∂μ| ≤ e1 :=
    fun i => abs_integral_le_integral_abs.trans (hshift i)
  -- the bounded centred parts
  let Y : Fin n → Ω → ℝ := fun i ω => trunc M (X i ω) - ∫ ω', trunc M (X i ω') ∂μ
  have hYm : ∀ i, Measurable (Y i) := fun i => (hWm i).sub_const _
  have hYind : iIndepFun Y μ :=
    hind.comp (fun i x => trunc M x - ∫ ω', trunc M (X i ω') ∂μ)
      (fun i => (measurable_trunc M).sub_const _)
  have hYb : ∀ i ω, |Y i ω| ≤ 2 * M := fun i ω => by
    calc |Y i ω| = |trunc M (X i ω) - ∫ ω', trunc M (X i ω') ∂μ| := rfl
      _ ≤ |trunc M (X i ω)| + |∫ ω', trunc M (X i ω') ∂μ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hWb i ω) (hwb i)
      _ = 2 * M := by ring
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i => by
    show ∫ ω, (trunc M (X i ω) - ∫ ω', trunc M (X i ω') ∂μ) ∂μ = 0
    rw [integral_sub (hWi i) (integrable_const _)]
    simp
  have hYvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ2 := by
    intro i
    set w := ∫ ω', trunc M (X i ω') ∂μ with hw
    have hW2i : Integrable (fun ω => trunc M (X i ω) ^ 2) μ := by
      refine Integrable.of_bound ((hWm i).pow_const 2).aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb i ω) 2
    have hW2le : ∀ ω, trunc M (X i ω) ^ 2 ≤ X i ω ^ 2 := by
      intro ω
      unfold trunc
      split_ifs <;> nlinarith [sq_nonneg (X i ω)]
    have e : ∫ ω, Y i ω ^ 2 ∂μ = ∫ ω, trunc M (X i ω) ^ 2 ∂μ - w ^ 2 := by
      have hfun : (fun ω => Y i ω ^ 2) =
          fun ω => trunc M (X i ω) ^ 2 - 2 * w * trunc M (X i ω) + w ^ 2 := by
        funext ω
        show (trunc M (X i ω) - w) ^ 2 = _
        ring
      have i1 : Integrable (fun ω => trunc M (X i ω) ^ 2 - 2 * w * trunc M (X i ω)) μ :=
        hW2i.sub ((hWi i).const_mul _)
      rw [hfun, integral_add i1 (integrable_const _), integral_sub hW2i ((hWi i).const_mul _),
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul, ← hw]
      ring
    rw [e]
    have h1 : ∫ ω, trunc M (X i ω) ^ 2 ∂μ ≤ ∫ ω, X i ω ^ 2 ∂μ := integral_mono hW2i (hint2 i) hW2le
    nlinarith [sq_nonneg w, hvar i]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hVpos : 0 < (n : ℝ) * σ2 := by positivity
  have hsumvar : ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ n * σ2 := by
    calc ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ ∑ _i : Fin n, σ2 := Finset.sum_le_sum fun i _ => hYvar i
      _ = n * σ2 := by simp
  have hBern := bernstein_abs Finset.univ hYm hYind (by positivity : 0 < 2 * M) hVpos hYb hYmean
    hsumvar (r := A * n / 2) (by positivity)
  -- the parts beyond M
  let V : Fin n → Ω → ℝ := fun i ω => |beyond M (X i ω)| ^ p
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (continuous_abs.measurable.comp (hZm i)).pow_const p
  have hVind : iIndepFun V μ :=
    hind.comp (fun _ x => |beyond M x| ^ p)
      (fun _ => (continuous_abs.measurable.comp (measurable_beyond M)).pow_const p)
  have hCh := chernoff_of_mgf_le hVm hVind (by positivity : 0 ≤ c / 2) hδ hexpint hexp
    ((A * n / 4) ^ p)
  -- event inclusion
  have hsub : {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ⊆
      {ω | A * n / 2 ≤ |∑ i ∈ Finset.univ, Y i ω|} ∪ {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hdec : ∑ i, (X i ω - ∫ ω', X i ω' ∂μ) =
        ∑ i, Y i ω + ∑ i, (beyond M (X i ω) - ∫ ω', beyond M (X i ω') ∂μ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hm i]
      show X i ω - _ = (trunc M (X i ω) - ∫ ω', trunc M (X i ω') ∂μ) + _
      have := hXWZ i ω
      linarith
    have hZsum : |∑ i, (beyond M (X i ω) - ∫ ω', beyond M (X i ω') ∂μ)| ≤
        ∑ i, |beyond M (X i ω)| + A * n / 4 := by
      calc |∑ i, (beyond M (X i ω) - ∫ ω', beyond M (X i ω') ∂μ)|
          ≤ ∑ i, |beyond M (X i ω) - ∫ ω', beyond M (X i ω') ∂μ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (|beyond M (X i ω)| + |∫ ω', beyond M (X i ω') ∂μ|) :=
            Finset.sum_le_sum fun i _ => abs_sub _ _
        _ = ∑ i, |beyond M (X i ω)| + ∑ i, |∫ ω', beyond M (X i ω') ∂μ| :=
            Finset.sum_add_distrib
        _ ≤ ∑ i, |beyond M (X i ω)| + ∑ _i : Fin n, e1 := by
            gcongr with i
            exact hzb i
        _ = ∑ i, |beyond M (X i ω)| + n * e1 := by simp
        _ ≤ ∑ i, |beyond M (X i ω)| + A * n / 4 := by linarith
    have habs : A * n ≤ |∑ i, Y i ω| + |∑ i, (beyond M (X i ω) - ∫ ω', beyond M (X i ω') ∂μ)| := by
      rw [hdec] at hω
      exact hω.trans (abs_add_le _ _)
    have hbig : A * n / 4 < ∑ i, |beyond M (X i ω)| := by linarith
    have hpos : 0 < A * n / 4 := by positivity
    have hpow : (A * n / 4) ^ p ≤ (∑ i, |beyond M (X i ω)|) ^ p :=
      Real.rpow_le_rpow hpos.le hbig.le hp0.le
    have hsubadd := rpow_sum_le_sum_rpow Finset.univ (fun i => |beyond M (X i ω)|)
      (fun i _ => abs_nonneg _) hp0 hp1
    have : (A * n / 4) ^ p ≤ ∑ i, V i ω := hpow.trans hsubadd
    linarith
  calc μ.real {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|}
      ≤ μ.real ({ω | A * n / 2 ≤ |∑ i ∈ Finset.univ, Y i ω|} ∪
          {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | A * n / 2 ≤ |∑ i ∈ Finset.univ, Y i ω|} +
          μ.real {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω} := measureReal_union_le _ _
    _ ≤ _ := add_le_add hBern hCh

/-! F. Choosing the level: no `ε` loss -/


namespace CodexW22275

theorem choose_scale (p c K e : ℝ) (hp : 0 < p) (hc : 0 < c)
    (hK : 0 < K) (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r →
      r ^ 2 * (K * exp (-(c / 4) * (D * r) ^ p)) ≤ e := by
  let H : ℝ := (1 / ((p / 2) * exp 1 * (c / 4))) ^ (1 / (p / 2))
  have hH : 0 < H := by dsimp [H]; positivity
  let D : ℝ := max 1 (K * H / e)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  have hKD : K * H ≤ e * D := by
    have h := le_max_right 1 (K * H / e)
    have h' := (div_le_iff₀ he).mp h
    dsimp [D]
    nlinarith
  have hKD2 : K * H ≤ e * D ^ 2 := by
    have hsq : D ≤ D ^ 2 := by nlinarith
    exact hKD.trans (mul_le_mul_of_nonneg_left hsq he.le)
  refine ⟨D, hD, ?_⟩
  intro r hr
  have hDr : 0 < D * r := mul_pos hD hr
  have hb := rpow_inv_mul_exp_neg_le
    (y := (D * r) ^ p) (b := c / 4) (p := p / 2)
    (Real.rpow_nonneg hDr.le _) (by positivity) (by positivity)
  have hpow : ((D * r) ^ p) ^ (1 / (p / 2)) = (D * r) ^ 2 := by
    rw [← Real.rpow_mul hDr.le]
    have h : p * (1 / (p / 2)) = (2 : ℝ) := by field_simp
    rw [h, Real.rpow_two]
  rw [hpow] at hb
  apply le_of_mul_le_mul_left (a := D ^ 2) _ (sq_pos_of_pos hD)
  calc
    D ^ 2 * (r ^ 2 * (K * exp (-(c / 4) * (D * r) ^ p))) =
        K * ((D * r) ^ 2 * exp (-(c / 4) * (D * r) ^ p)) := by ring
    _ ≤ K * H := mul_le_mul_of_nonneg_left hb hK.le
    _ ≤ e * D ^ 2 := hKD2
    _ = D ^ 2 * e := by ring

end CodexW22275

/-- **Bernstein's inequality for stretched-exponential tails** (sub-Weibull, `0 < p ≤ 1`): for all
`t ≥ 0`, `P(|∑ (Xᵢ - E Xᵢ)| ≥ t) ≤ C' exp(-c' min(t²/n, tᵖ))`, with `C', c'` depending only on `p, C, c`. -/
theorem sum_stretched_exp_tail_general (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C)
    (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i, ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X i ω|} ≤ C * exp (-c * t ^ p)) →
        ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
          C' * exp (-c' * min (t ^ 2 / n) (t ^ p)) := by
  obtain ⟨K, σ2, hK, hσ, hmom⟩ := tail_moments p C c hp0 hp1 hC hc
  let q : ℝ := (1 / 4 : ℝ) ^ p
  have hq : 0 < q := by dsimp [q]; positivity
  let e : ℝ := min (1 / 4) ((c / 4) * q)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  obtain ⟨D, hD, hscale⟩ := CodexW22275.choose_scale p c K e hp0 hc hK he
  let a : ℝ := min (1 / (16 * σ2)) (1 / (8 * D))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  let b : ℝ := (c / 4) * q
  have hb : 0 < b := by dsimp [b]; positivity
  let d : ℝ := min a b
  have hd : 0 < d := lt_min ha hb
  let B : ℝ := max 3 (exp d)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨B, d, hB, hd, ?_⟩
  intro Ω _ μ _ n X hX hind htail t ht
  let L : ℝ := min (t ^ 2 / n) (t ^ p)
  have hL : 0 ≤ L := le_min (by positivity) (Real.rpow_nonneg ht _)
  change μ.real {ω | t ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤ B * exp (-d * L)
  by_cases hsmall : L ≤ 1
  · calc
      _ ≤ 1 := measureReal_le_one
      _ = exp d * exp (-d) := by rw [← Real.exp_add]; simp
      _ ≤ B * exp (-d * L) := by
        apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
          (exp_pos _).le hB.le
        nlinarith
  have hL1 : 1 < L := lt_of_not_ge hsmall
  have htp1 : 1 < t ^ p := hL1.trans_le (min_le_right _ _)
  have ht1 : 1 ≤ t := by
    by_contra h
    have htlt : t < 1 := lt_of_not_ge h
    have hpow := Real.rpow_le_rpow ht htlt.le hp0.le
    rw [Real.one_rpow] at hpow
    linarith
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht1
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos htpos _
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have hLn : L ≤ t ^ 2 / (n : ℝ) := min_le_left _ _
    simp only [hn0, Nat.cast_zero, div_zero] at hLn
    linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r : ℝ := max ((n : ℝ) / t) (t / t ^ p)
  have hr : 0 < r := lt_of_lt_of_le (div_pos htpos htp) (le_max_right _ _)
  let M : ℝ := D * r
  have hM : 0 < M := mul_pos hD hr
  let δ : ℝ := K * exp (-(c / 4) * M ^ p)
  have hδ : 0 < δ := mul_pos hK (exp_pos _)
  have hrδ : r ^ 2 * δ ≤ e := hscale r hr
  have hnr : (n : ℝ) ≤ t ^ p * r ^ 2 := by
    have hnr1 : (n : ℝ) ≤ r * t := (div_le_iff₀ htpos).mp (le_max_left _ _)
    have htr : t ≤ r * t ^ p := (div_le_iff₀ htp).mp (le_max_right _ _)
    calc
      (n : ℝ) ≤ r * t := hnr1
      _ ≤ r * (r * t ^ p) := mul_le_mul_of_nonneg_left htr hr.le
      _ = t ^ p * r ^ 2 := by ring
  have hnδ : (n : ℝ) * δ ≤ e * t ^ p := by
    calc
      (n : ℝ) * δ ≤ (t ^ p * r ^ 2) * δ := mul_le_mul_of_nonneg_right hnr hδ.le
      _ = t ^ p * (r ^ 2 * δ) := by ring
      _ ≤ t ^ p * e := mul_le_mul_of_nonneg_left hrδ htp.le
      _ = e * t ^ p := by ring
  have hequarter : e ≤ 1 / 4 := min_le_left _ _
  have heb : e ≤ b := min_le_right _ _
  have htple : t ^ p ≤ t := Real.rpow_le_self_of_one_le ht1 hp1
  have hshift : (n : ℝ) * δ ≤ t / 4 := by
    calc
      (n : ℝ) * δ ≤ e * t ^ p := hnδ
      _ ≤ (1 / 4) * t ^ p := mul_le_mul_of_nonneg_right hequarter htp.le
      _ ≤ (1 / 4) * t := mul_le_mul_of_nonneg_left htple (by norm_num)
      _ = t / 4 := by ring
  have hAn : t / (n : ℝ) * n = t := div_mul_cancel₀ t hnpos.ne'
  have hbase := fixed_level_bound hX hind hp0 hp1 hc hM (div_pos htpos hnpos) hn hσ hδ.le
    (fun i => (hmom Ω μ (X i) (hX i) (htail i)).1)
    (fun i => (hmom Ω μ (X i) (hX i) (htail i)).2.1)
    (fun i => (hmom Ω μ (X i) (hX i) (htail i)).2.2.1)
    (fun i => ((hmom Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).1)
    (fun i => ((hmom Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).2.1)
    (fun i => ((hmom Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).2.2)
    (by rw [hAn]; exact hshift)
  rw [hAn] at hbase
  have haσ : a ≤ 1 / (16 * σ2) := min_le_left _ _
  have haD : a ≤ 1 / (8 * D) := min_le_right _ _
  have hdA : d ≤ a := min_le_left _ _
  have hdB : d ≤ b := min_le_right _ _
  have hLn : L ≤ t ^ 2 / (n : ℝ) := min_le_left _ _
  have hLt : L ≤ t ^ p := min_le_right _ _
  have hbern1 : a * L ≤ (t / 2) ^ 2 / (4 * ((n : ℝ) * σ2)) := by
    calc
      a * L ≤ (1 / (16 * σ2)) * (t ^ 2 / (n : ℝ)) :=
        mul_le_mul haσ hLn hL (by positivity)
      _ = (t / 2) ^ 2 / (4 * ((n : ℝ) * σ2)) := by ring
  have hLr : L * r ≤ t := by
    have hleft : L * ((n : ℝ) / t) ≤ t := by
      have h := (le_div_iff₀ hnpos).mp hLn
      rw [← mul_div_assoc, div_le_iff₀ htpos]
      nlinarith
    have hright : L * (t / t ^ p) ≤ t := by
      have h := mul_le_mul_of_nonneg_right hLt htpos.le
      rw [← mul_div_assoc, div_le_iff₀ htp]
      nlinarith
    rcases le_total ((n : ℝ) / t) (t / t ^ p) with h | h
    · simpa only [r, max_eq_right h] using hright
    · simpa only [r, max_eq_left h] using hleft
  have hbern2 : a * L ≤ (t / 2) / (2 * (2 * M)) := by
    have hDa : a * (8 * D) ≤ 1 := (le_div_iff₀ (by positivity)).mp haD
    have hmult : a * L * (8 * M) ≤ t := by
      calc
        a * L * (8 * M) = (a * (8 * D)) * (L * r) := by dsimp [M]; ring
        _ ≤ 1 * t := mul_le_mul hDa hLr (mul_nonneg hL hr.le) (by norm_num)
        _ = t := one_mul _
    calc
      a * L ≤ t / (8 * M) := (le_div_iff₀ (by positivity)).mpr hmult
      _ = (t / 2) / (2 * (2 * M)) := by ring
  have hbern : d * L ≤ min ((t / 2) ^ 2 / (4 * ((n : ℝ) * σ2)))
      ((t / 2) / (2 * (2 * M))) :=
    (mul_le_mul_of_nonneg_right hdA hL).trans (le_min hbern1 hbern2)
  have hquarter : (t / 4) ^ p = q * t ^ p := by
    have heq : t / 4 = (1 / 4 : ℝ) * t := by ring
    rw [heq, Real.mul_rpow (by norm_num) ht]
  have hlarge : -(c / 2) * (t / 4) ^ p + (n : ℝ) * δ ≤ -d * L := by
    have hnb : (n : ℝ) * δ ≤ b * t ^ p :=
      hnδ.trans (mul_le_mul_of_nonneg_right heb htp.le)
    have hbd : d * L ≤ b * t ^ p := mul_le_mul hdB hLt hL hb.le
    rw [hquarter]
    dsimp [b] at hnb hbd
    nlinarith only [hnb, hbd]
  calc
    _ ≤ 2 * exp (-min ((t / 2) ^ 2 / (4 * ((n : ℝ) * σ2)))
        ((t / 2) / (2 * (2 * M)))) + exp (-(c / 2) * (t / 4) ^ p + n * δ) := hbase
    _ ≤ 2 * exp (-d * L) + exp (-d * L) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (by linarith)
      · exact Real.exp_le_exp.mpr hlarge
    _ = 3 * exp (-d * L) := by ring
    _ ≤ B * exp (-d * L) := mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le

end Concentration

namespace Pow130207

open MeasureTheory ProbabilityTheory Real Concentration

/-- A bound `P ≤ C' e^{-c' m}` with any `C' > 0` gives `P ≤ 2 e^{-c'' m}` for probabilities `P ≤ 1`, with a
smaller `c'' > 0`. -/
theorem prefactor_two {C' c' : ℝ} (hC' : 0 < C') (hc' : 0 < c') :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ m P : ℝ, 0 ≤ m → P ≤ 1 → P ≤ C' * Real.exp (-c' * m) →
      P ≤ 2 * Real.exp (-c'' * m) := by
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let A : ℝ := max (Real.log C' - L) 0
  have hA : 0 ≤ A := le_max_right _ _
  have hlog : Real.log C' - L ≤ A := le_max_left _ _
  have hden : 0 < L + A := add_pos_of_pos_of_nonneg hL hA
  let d : ℝ := c' * L / (L + A)
  have hd : 0 < d := div_pos (mul_pos hc' hL) hden
  have hrel : d * (L + A) = c' * L := div_mul_cancel₀ _ hden.ne'
  have hgap : c' - d = d * A / L := by
    apply (eq_div_iff hL.ne').mpr
    nlinarith only [hrel]
  refine ⟨d, hd, ?_⟩
  intro m P hm hP hbound
  by_cases hsmall : d * m ≤ L
  · apply hP.trans
    calc
      (1 : ℝ) = 2 * Real.exp (-L) := by
        dsimp [L]
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ 2 * Real.exp (-d * m) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        linarith
  · have hlarge : L ≤ d * m := (lt_of_not_ge hsmall).le
    have hAm : A ≤ (c' - d) * m := by
      calc
        A = (A / L) * L := by field_simp
        _ ≤ (A / L) * (d * m) :=
          mul_le_mul_of_nonneg_left hlarge (div_nonneg hA hL.le)
        _ = (c' - d) * m := by rw [hgap]; ring
    apply hbound.trans
    calc
      C' * Real.exp (-c' * m) = Real.exp (Real.log C' + (-c' * m)) := by
        rw [Real.exp_add, Real.exp_log hC']
      _ ≤ Real.exp (L + (-d * m)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hlog, hAm]
      _ = 2 * Real.exp (-d * m) := by
        rw [Real.exp_add]
        dsimp [L]
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The tail of `|Z|ᵖ / Kᵖ` from the tail of `Z`. -/
theorem tail_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {K : ℝ} (hK : 0 < K) {q p : ℕ} (hp : 0 < p)
    (htail : ∀ u : ℝ, 0 < u → (μ {ω | u < |Z ω|}).toReal ≤ Real.exp (1 - (u / K) ^ q)) :
    ∀ s : ℝ, 0 < s → μ.real {ω | s ≤ |(|Z ω| ^ p / K ^ p)|} ≤
      Real.exp 1 * Real.exp (-((1 : ℝ) / 2) ^ q * s ^ ((q : ℝ) / (p : ℝ))) := by
  intro s hs
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hr : 0 < s ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos hs _
  let u : ℝ := K * s ^ (1 / (p : ℝ)) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hsub : {ω | s ≤ |(|Z ω| ^ p / K ^ p)|} ⊆ {ω | u < |Z ω|} := by
    intro ω hω
    change s ≤ |(|Z ω| ^ p / K ^ p)| at hω
    have hx : 0 ≤ |Z ω| / K := div_nonneg (abs_nonneg _) hK.le
    have hpow : s ≤ (|Z ω| / K) ^ p := by
      rw [abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg hK.le _)),
        ← div_pow] at hω
      exact hω
    have hroot : s ^ (1 / (p : ℝ)) ≤ |Z ω| / K := by
      have h := Real.rpow_le_rpow hs.le hpow (by positivity : 0 ≤ 1 / (p : ℝ))
      simpa only [one_div, Real.pow_rpow_inv_natCast hx hp.ne'] using h
    have hbound : K * s ^ (1 / (p : ℝ)) ≤ |Z ω| := by
      have h := (le_div_iff₀ hK).mp hroot
      simpa only [mul_comm] using h
    change u < |Z ω|
    dsimp [u]
    nlinarith [mul_pos hK hr]
  have heq : (u / K) ^ q = ((1 : ℝ) / 2) ^ q * s ^ ((q : ℝ) / (p : ℝ)) := by
    have huK : u / K = (1 / 2 : ℝ) * s ^ (1 / (p : ℝ)) := by
      dsimp [u]
      field_simp
    rw [huK, mul_pow, ← Real.rpow_natCast (s ^ (1 / (p : ℝ))) q,
      ← Real.rpow_mul hs.le]
    congr 2
    ring
  calc
    μ.real {ω | s ≤ |(|Z ω| ^ p / K ^ p)|} ≤ μ.real {ω | u < |Z ω|} :=
      measureReal_mono hsub
    _ ≤ Real.exp (1 - (u / K) ^ q) := htail u hu
    _ = Real.exp 1 * Real.exp (-((1 : ℝ) / 2) ^ q * s ^ ((q : ℝ) / (p : ℝ))) := by
      rw [heq, ← Real.exp_add]
      congr 1
      ring

/-- Part 1 of the statement. -/
theorem part1 : ∀ (q p : ℕ), (q = 1 ∨ q = 2) → 2 ≤ p →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (n : ℕ) (X : Fin n → Ω → ℝ) (K : ℝ),
          0 < n → 0 < K → (∀ i, Measurable (X i)) → iIndepFun X μ →
          (∀ i, ∀ u : ℝ, 0 < u →
            (μ {ω | u < |X i ω|}).toReal ≤ Real.exp (1 - (u / K) ^ q)) →
          ∀ t : ℝ, 0 < t →
            (μ {ω | t < |OMA.S_mo_130207.centeredPowerSum μ X p ω|}).toReal ≤
              2 * Real.exp (-c * min
                (t ^ 2 / ((n : ℝ) * K ^ (2 * p)))
                ((t / K ^ p) ^ ((q : ℝ) / (p : ℝ)))) := by
  intro q p hq hp
  have hp0 : 0 < p := by omega
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hq0 : 0 < q := by rcases hq with h | h <;> omega
  have hqp : q ≤ p := by rcases hq with h | h <;> omega
  have hr0 : 0 < (q : ℝ) / (p : ℝ) := by positivity
  have hr1 : (q : ℝ) / (p : ℝ) ≤ 1 := by
    apply (div_le_one hpr).mpr
    exact_mod_cast hqp
  obtain ⟨C', c', hC', hc', hbound⟩ :=
    Concentration.sum_stretched_exp_tail_general ((q : ℝ) / (p : ℝ))
      (Real.exp 1) (((1 : ℝ) / 2) ^ q) hr0 hr1 (Real.exp_pos _) (by positivity)
  obtain ⟨c, hc, htwo⟩ := prefactor_two hC' hc'
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n X K hn hK hX hind htail t ht
  have hKp : 0 < K ^ p := pow_pos hK p
  let Y : Fin n → Ω → ℝ := fun i ω => |X i ω| ^ p / K ^ p
  have hY : ∀ i, Measurable (Y i) := fun i =>
    ((hX i).abs.pow_const p).div_const _
  have hYind : iIndepFun Y μ :=
    hind.comp (fun _ (x : ℝ) => |x| ^ p / K ^ p)
      (fun _ => (measurable_id.abs.pow_const p).div_const _)
  have hYtail : ∀ i, ∀ s : ℝ, 0 < s →
      μ.real {ω | s ≤ |Y i ω|} ≤
        Real.exp 1 * Real.exp (-((1 : ℝ) / 2) ^ q * s ^ ((q : ℝ) / (p : ℝ))) :=
    fun i => tail_pow hK hp0 (htail i)
  have hb := hbound Ω μ n Y hY hYind hYtail (t / K ^ p) (by positivity)
  have hscale : ∀ ω, OMA.S_mo_130207.centeredPowerSum μ X p ω =
      K ^ p * ∑ i, (Y i ω - ∫ x, Y i x ∂μ) := by
    intro ω
    unfold OMA.S_mo_130207.centeredPowerSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [Y]
    rw [integral_div]
    field_simp
  have hsub : {ω | t < |OMA.S_mo_130207.centeredPowerSum μ X p ω|} ⊆
      {ω | t / K ^ p ≤ |∑ i, (Y i ω - ∫ x, Y i x ∂μ)|} := by
    intro ω hω
    change t < |OMA.S_mo_130207.centeredPowerSum μ X p ω| at hω
    change t / K ^ p ≤ |∑ i, (Y i ω - ∫ x, Y i x ∂μ)|
    rw [hscale ω, abs_mul, abs_of_pos hKp] at hω
    apply (div_le_iff₀ hKp).mpr
    simpa only [mul_comm] using hω.le
  have heq : (t / K ^ p) ^ 2 / (n : ℝ) =
      t ^ 2 / ((n : ℝ) * K ^ (2 * p)) := by
    rw [div_pow, ← pow_mul, Nat.mul_comm p 2]
    ring
  rw [heq] at hb
  apply htwo
    (min (t ^ 2 / ((n : ℝ) * K ^ (2 * p)))
      ((t / K ^ p) ^ ((q : ℝ) / (p : ℝ))))
    ((μ {ω | t < |OMA.S_mo_130207.centeredPowerSum μ X p ω|}).toReal)
  · exact le_min (by positivity) (Real.rpow_nonneg (by positivity) _)
  · exact measureReal_le_one
  · exact (measureReal_mono hsub).trans hb

/-- A standard Gaussian gives `[t, t + 1]` probability at least the density at `t + 1`. -/
lemma interval_mass (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(t + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      ≤ (gaussianReal 0 1).real (Set.Icc t (t + 1)) := by
  have hnn : 0 ≤ ∫ x in Set.Icc t (t + 1), gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg _ _ x)
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal hnn]
  have hpt : ∀ x ∈ Set.Icc t (t + 1),
      Real.exp (-(t + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h1 := hx.1
    have h2 := hx.2
    nlinarith
  calc Real.exp (-(t + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      = ∫ x in Set.Icc t (t + 1), Real.exp (-(t + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith)]
        simp
    _ ≤ ∫ x in Set.Icc t (t + 1), gaussianPDFReal 0 1 x :=
        setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpt

/-- Part 2 of the statement: the fourth power of a standard Gaussian has a square-root exponent. -/
theorem part2 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 1 ≤ t →
        c * Real.exp (-C * Real.sqrt t) ≤
          ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal := by
  refine ⟨Real.exp (-3) / Real.sqrt (2 * Real.pi), 1, by positivity, one_pos, ?_⟩
  intro t ht
  set r := Real.sqrt t with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg t
  have hr2 : r ^ 2 = t := Real.sq_sqrt (by linarith)
  set b := Real.sqrt (r + 2) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = r + 2 := Real.sq_sqrt (by linarith)
  have hmass := interval_mass b hb0
  have hsub : Set.Icc b (b + 1) ⊆ {x : ℝ | t < x ^ 4 - 3} := by
    intro x hx
    have hx1 : b ≤ x := hx.1
    have hx0 : 0 ≤ x := le_trans hb0 hx1
    have hx2 : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb0 hx1 2
    have hx4 : (b ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg b) hx2 2
    show t < x ^ 4 - 3
    have e1 : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [hb2] at hx4
    nlinarith
  have hmono : (gaussianReal 0 1).real (Set.Icc b (b + 1)) ≤
      ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal := measureReal_mono hsub
  refine le_trans ?_ (hmass.trans hmono)
  rw [mul_comm, ← mul_div_assoc, mul_comm (Real.exp _), ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (b - 1)]

end Pow130207

theorem OMA.solution : type_of% @OMA.S_mo_130207.main := by
  exact ⟨Pow130207.part1, Pow130207.part2⟩
