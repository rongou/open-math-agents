import OMAStatements.S_mo_127364

/-!
# mo-127364: sums with stretched-exponential tails, no `ε` loss

For independent `Xᵢ` with `P(|Xᵢ| ≥ t) ≤ C exp(-c tᵖ)`, `0 < p ≤ 1`, we prove the two-regime bound
`P(|∑ (Xᵢ - E Xᵢ)| ≥ t) ≤ C' exp(-c' min(t²/n, tᵖ))` for every `t ≥ 0` (`q1`) and
take `t = A n`, where `min(A² n, Aᵖ nᵖ) ≥ min(A², Aᵖ) nᵖ`.

Route: truncate at a level `M`. The bounded parts obey Bernstein's inequality (`q7`,
exponent `≍ min(t²/n, t/M)`). The parts q17 `M` are controlled through `(∑ |Zᵢ|)ᵖ ≤ ∑ |Zᵢ|ᵖ` and a
Chernoff bound for `∑ |Zᵢ|ᵖ`, whose exponential moments `E exp((c/2)|Zᵢ|ᵖ) ≤ 1 + K exp(-(c/4) Mᵖ)` come
from the tail bound by a layer-cake sum (`q10`, `q11`). The level is
`M = Θ^(1/p) max(n/t, t^(1-p))`, which makes `t/M ≍ min(t²/n, tᵖ)`.
-/

namespace CC

open MeasureTheory ProbabilityTheory Real Finset

/-! ## A. Real inequalities -/

/-- `u ^ k ≤ (k / e) ^ k * exp u` for `u ≥ 0`, `k > 0` (from `exp v ≥ e v`). -/
theorem q18 {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    u ^ k ≤ (k / exp 1) ^ k * exp u := by
  set v := u / k with hv
  have hv0 : 0 ≤ v := div_nonneg hu hk.le
  have he : 0 < exp 1 := exp_pos 1
  have hev : exp 1 * v ≤ exp v := by
    have h1 := add_one_le_exp (v - 1)
    have h2 : exp (v - 1) = exp v / exp 1 := by rw [exp_sub]
    rw [h2, le_div_iff₀ he] at h1
    linarith
  have hu' : u = k * v := by rw [hv]; field_simp
  have hexp : exp u = (exp v) ^ k := by
    rw [← exp_mul, hu', mul_comm]
  have z6 : k * v ≤ k / exp 1 * exp v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left hev hk.le]
  calc u ^ k = (k * v) ^ k := by rw [hu']
    _ ≤ (k / exp 1 * exp v) ^ k := rpow_le_rpow (by positivity) z6 hk.le
    _ = (k / exp 1) ^ k * (exp v) ^ k := mul_rpow (by positivity) (by positivity)
    _ = (k / exp 1) ^ k * exp u := by rw [hexp]

/-- Subadditivity of `x ↦ x ^ p` on finite sums of nonnegative reals, `0 < p ≤ 1`. -/
theorem q13 {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow hp0.ne']
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hjn : 0 ≤ a j := ha j (mem_insert_self j s)
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, a i := sum_nonneg hs
    calc (a j + ∑ i ∈ s, a i) ^ p ≤ a j ^ p + (∑ i ∈ s, a i) ^ p :=
          rpow_add_le_add_rpow hjn hsum hp0.le hp1
      _ ≤ a j ^ p + ∑ i ∈ s, a i ^ p := by linarith [ih hs]

/-- `exp u ≤ 1 + u + u ^ 2` for `|u| ≤ 1`. -/
theorem q5 {u : ℝ} (hu : |u| ≤ 1) : exp u ≤ 1 + u + u ^ 2 := by
  have h := abs_exp_sub_one_sub_id_le hu
  have := (abs_le.mp h).2
  linarith

/-- `y ^ (1/p) * exp (-b y) ≤ (1 / (p e b)) ^ (1/p)` for `y ≥ 0`, `b, p > 0`. -/
theorem q4 {y b p : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (hp : 0 < p) :
    y ^ (1 / p) * exp (-b * y) ≤ (1 / (p * exp 1 * b)) ^ (1 / p) := by
  have hk : 0 < 1 / p := by positivity
  have h := q18 (mul_nonneg hb.le hy) hk
  rw [mul_rpow hb.le hy] at h
  have hb' : 0 < b ^ (1 / p) := rpow_pos_of_pos hb _
  have key : (1 / (p * exp 1 * b)) ^ (1 / p) = (1 / p / exp 1) ^ (1 / p) / b ^ (1 / p) := by
    rw [← div_rpow (by positivity) hb.le]
    congr 1
    field_simp
  rw [key, le_div_iff₀ hb']
  have he : exp (-b * y) * exp (b * y) = 1 := by rw [← exp_add]; simp
  have z11 : 0 < exp (-b * y) := exp_pos _
  calc y ^ (1 / p) * exp (-b * y) * b ^ (1 / p)
        = exp (-b * y) * (b ^ (1 / p) * y ^ (1 / p)) := by ring
    _ ≤ exp (-b * y) * ((1 / p / exp 1) ^ (1 / p) * exp (b * y)) :=
        mul_le_mul_of_nonneg_left h z11.le
    _ = (1 / p / exp 1) ^ (1 / p) := by
        rw [mul_comm ((1 / p / exp 1) ^ (1 / p)), ← mul_assoc, he, one_mul]

/-! ## B. Bernstein's inequality for bounded independent centred variables -/

/-- Bernstein's lemma: a centred variable with `|Y| ≤ K` has `E exp(sY) ≤ exp(s² E Y²)` for
`|s| K ≤ 1`. -/
theorem q8 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {K : ℝ}
    (hb : ∀ ω, |Y ω| ≤ K) (hmean : ∫ ω, Y ω ∂μ = 0) {s : ℝ} (hs : |s| * K ≤ 1) :
    mgf Y μ s ≤ exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
  have hYi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [norm_eq_abs]; exact hb ω)
  have hY2i : Integrable (fun ω => Y ω ^ 2) μ := by
    refine Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have hsY : ∀ ω, |s * Y ω| ≤ |s| * K := fun ω => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg s)
  have hpt : ∀ ω, exp (s * Y ω) ≤ 1 + s * Y ω + s ^ 2 * Y ω ^ 2 := by
    intro ω
    have h1 : |s * Y ω| ≤ 1 := (hsY ω).trans hs
    calc exp (s * Y ω) ≤ 1 + s * Y ω + (s * Y ω) ^ 2 := q5 h1
      _ = 1 + s * Y ω + s ^ 2 * Y ω ^ 2 := by ring
  have hexpi : Integrable (fun ω => exp (s * Y ω)) μ := by
    refine Integrable.of_bound ((hY.const_mul s).exp).aestronglyMeasurable (exp (|s| * K))
      (ae_of_all _ fun ω => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hsY ω))
  have hlin : Integrable (fun ω => 1 + s * Y ω) μ := (integrable_const 1).add (hYi.const_mul s)
  have hrhs : Integrable (fun ω => 1 + s * Y ω + s ^ 2 * Y ω ^ 2) μ :=
    hlin.add (hY2i.const_mul (s ^ 2))
  have z4 : ∫ ω, (1 + s * Y ω + s ^ 2 * Y ω ^ 2) ∂μ =
      1 + s * ∫ ω, Y ω ∂μ + s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
    rw [integral_add hlin (hY2i.const_mul (s ^ 2)), integral_add (integrable_const 1)
      (hYi.const_mul s), integral_const_mul, integral_const_mul]
    simp
  unfold mgf
  calc ∫ ω, exp (s * Y ω) ∂μ ≤ ∫ ω, (1 + s * Y ω + s ^ 2 * Y ω ^ 2) ∂μ :=
        integral_mono hexpi hrhs hpt
    _ = 1 + s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by rw [z4, hmean]; ring
    _ ≤ exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
        linarith [add_one_le_exp (s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ)]

/-- **Bernstein's inequality** (upper tail): independent centred `Yᵢ` with `|Yᵢ| ≤ K` and
`∑ E Yᵢ² ≤ V` satisfy `P(∑ Yᵢ ≥ r) ≤ exp(-min(r²/(4V), r/(2K)))`. -/
theorem q6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    calc t * Y i ω ≤ |t * Y i ω| := le_abs_self _
      _ = |t| * |Y i ω| := abs_mul _ _
      _ ≤ |t| * K := mul_le_mul_of_nonneg_left (hb i ω) (abs_nonneg _)
  have z4 : Integrable (fun ω => exp (t * (∑ i ∈ s, Y i) ω)) μ :=
    hind.integrable_exp_mul_sum hY (fun i _ => hint_i i)
  have hch := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ s, Y i) r ht0 z4
  have z8 : {ω | r ≤ ∑ i ∈ s, Y i ω} = {ω | r ≤ (∑ i ∈ s, Y i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [z8]
  refine hch.trans ?_
  rw [hind.mgf_sum hY s]
  have z7 : ∏ i ∈ s, mgf (Y i) μ t ≤ ∏ i ∈ s, exp (t ^ 2 * ∫ ω, Y i ω ^ 2 ∂μ) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg)
      (fun i _ => q8 (hY i) (hb i) (hmean i) htK)
  rw [← exp_sum] at z7
  calc exp (-t * r) * ∏ i ∈ s, mgf (Y i) μ t
      ≤ exp (-t * r) * exp (∑ i ∈ s, t ^ 2 * ∫ ω, Y i ω ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left z7 (exp_pos _).le
    _ = exp (-t * r + t ^ 2 * ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) := by
        rw [← exp_add, mul_sum]
    _ ≤ exp (-t * r + t ^ 2 * V) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hvar (sq_nonneg t)
        linarith
    _ ≤ exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by
        apply exp_le_exp.mpr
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
theorem q7 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) {K V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hb : ∀ i ω, |Y i ω| ≤ K) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hvar : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |∑ i ∈ s, Y i ω|} ≤ 2 * exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by
  have z11 := q6 s hY hind hK hV hb hmean hvar hr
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
  have hneg := q6 s hnegY hnegind hK hV hnegb hnegmean hnegvar hr
  have hsub : {ω | r ≤ |∑ i ∈ s, Y i ω|} ⊆
      {ω | r ≤ ∑ i ∈ s, Y i ω} ∪ {ω | r ≤ ∑ i ∈ s, -Y i ω} := by
    intro ω hω
    change r ≤ |∑ i ∈ s, Y i ω| at hω
    change r ≤ ∑ i ∈ s, Y i ω ∨ r ≤ ∑ i ∈ s, -Y i ω
    rcases le_abs'.mp hω with h | h
    · right
      simp only [sum_neg_distrib]
      linarith
    · exact Or.inl h
  calc
    μ.real {ω | r ≤ |∑ i ∈ s, Y i ω|} ≤
        μ.real ({ω | r ≤ ∑ i ∈ s, Y i ω} ∪ {ω | r ≤ ∑ i ∈ s, -Y i ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ ∑ i ∈ s, Y i ω} +
        μ.real {ω | r ≤ ∑ i ∈ s, -Y i ω} := measureReal_union_le _ _
    _ ≤ exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) +
        exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := add_le_add z11 hneg
    _ = 2 * exp (-min (r ^ 2 / (4 * V)) (r / (2 * K))) := by ring

/-! ## C. Chernoff bound from per-variable exponential moments -/

/-- If `E exp(λ Yᵢ) ≤ 1 + δ` for independent `Yᵢ`, then `P(∑ Yᵢ ≥ T) ≤ exp(-λT + nδ)`. -/
theorem q9 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (z4 : ∀ i, Integrable (fun ω => exp (lam * Y i ω)) μ)
    (hmgf : ∀ i, ∫ ω, exp (lam * Y i ω) ∂μ ≤ 1 + δ) (T : ℝ) :
    μ.real {ω | T ≤ ∑ i, Y i ω} ≤ exp (-lam * T + n * δ) := by
  have hsum : Integrable (fun ω => exp (lam * ∑ i, Y i ω)) μ := by
    simpa only [Finset.sum_apply] using
      (hind.integrable_exp_mul_sum hY
        (s := univ) (fun i _ => z4 i))
  have hfactor : mgf (fun ω => ∑ i, Y i ω) μ lam = ∏ i, mgf (Y i) μ lam := by
    have z10 : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by
      funext ω
      simp only [Finset.sum_apply]
    rw [z10]
    exact hind.mgf_sum hY univ
  have z7 : (∏ i, mgf (Y i) μ lam) ≤ ∏ _i : Fin n, exp δ := by
    apply Finset.prod_le_prod
    · intro i _
      exact integral_nonneg (fun ω => (exp_pos (lam * Y i ω)).le)
    · intro i _
      exact (hmgf i).trans (by simpa only [add_comm] using add_one_le_exp δ)
  calc
    μ.real {ω | T ≤ ∑ i, Y i ω}
        ≤ exp (-lam * T) * mgf (fun ω => ∑ i, Y i ω) μ lam :=
      measure_ge_le_exp_mul_mgf T hlam hsum
    _ = exp (-lam * T) * ∏ i, mgf (Y i) μ lam := by rw [hfactor]
    _ ≤ exp (-lam * T) * ∏ _i : Fin n, exp δ :=
      mul_le_mul_of_nonneg_left z7 (exp_pos _).le
    _ = exp (-lam * T + n * δ) := by
      simp only [prod_const, card_univ, Fintype.card_fin,
        ← exp_nat_mul, ← exp_add]

/-! ## D. Stretched-exponential tails: truncation and moments -/

/-- `x` truncated at level `M`: `x` if `|x| ≤ M`, else `0`. -/
noncomputable def q16 (M x : ℝ) : ℝ := if |x| ≤ M then x else 0

/-- The part of `x` q17 level `M`: `0` if `|x| ≤ M`, else `x`. -/
noncomputable def q17 (M x : ℝ) : ℝ := if |x| ≤ M then 0 else x

theorem q14 (M x : ℝ) : q16 M x + q17 M x = x := by
  unfold q16 q17
  split_ifs <;> simp

theorem q15 {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |q16 M x| ≤ M := by
  unfold q16
  split_ifs with h
  · exact h
  · simpa using hM

theorem q3 (M : ℝ) : Measurable (q16 M) := by
  unfold q16
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem q2 (M : ℝ) : Measurable (q17 M) := by
  unfold q17
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_id

/-- Layer-cake bound: a tail `P(|X| ≥ t) ≤ C exp(-c tᵖ)` gives
`E[exp((c/2)|X|ᵖ); |X| > M] ≤ K exp(-(c/4) Mᵖ)` with `K` depending only on `p, C, c`. -/
theorem q10 (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      (∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-c * t ^ p)) →
      ∀ M : ℝ, 0 ≤ M →
        ∫⁻ ω, {ω | M < |X ω|}.indicator
            (fun ω => ENNReal.ofReal (exp (c / 2 * |X ω| ^ p))) ω ∂μ ≤
          ENNReal.ofReal (K * exp (-(c / 4) * M ^ p)) := by
  classical
  let D : ℝ := max C 1
  let q : ℕ → ℝ := fun k => exp ((k : ℝ) * (-(c / 2)))
  have hq : Summable q := summable_exp_nat_mul_iff.mpr (by linarith)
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
  have hm : 0 ≤ m := rpow_nonneg hM p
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
    · have z1 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht1)
      have hr : 0 < t ^ p⁻¹ := rpow_pos_of_pos z1 _
      have heq : (t ^ p⁻¹) ^ p = t := rpow_inv_rpow ht0 hp0.ne'
      have z8 : {ω | t ≤ Y ω} ⊆ {ω | t ^ p⁻¹ ≤ |X ω|} := by
        intro ω hω
        apply (rpow_le_rpow_iff (le_of_lt hr) (abs_nonneg _) hp0).mp
        change t ≤ |X ω| ^ p at hω
        rwa [heq]
      calc
        μ {ω | t ≤ Y ω} ≤ μ {ω | t ^ p⁻¹ ≤ |X ω|} := measure_mono z8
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
  have z8 : ∀ k : ℕ, MeasurableSet {ω | m + (k : ℝ) ≤ Y ω} :=
    fun k => measurableSet_le measurable_const hY
  have hF : ∀ k, Measurable (F k) := fun k =>
    measurable_const.indicator (z8 k)
  have hpoint : ∀ ω,
      {ω | M < |X ω|}.indicator
        (fun ω => ENNReal.ofReal (exp (c / 2 * |X ω| ^ p))) ω ≤
          ∑' k, F k ω := by
    intro ω
    by_cases hω : M < |X ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | M < |X ω|} from hω)]
      have hmY : m ≤ Y ω := rpow_le_rpow hM hω.le hp0.le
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
          apply exp_le_exp.mpr
          change c / 2 * Y ω ≤ c / 2 * (m + (k : ℝ) + 1)
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ ∑' j, F j ω := ENNReal.le_tsum k
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < |X ω|} from hω)]
      exact bot_le
  have z4 : ∀ k : ℕ, ∫⁻ ω, F k ω ∂μ ≤
      ENNReal.ofReal (D * exp (c / 2) * exp (-(c / 2) * m) * q k) := by
    intro k
    rw [show (∫⁻ ω, F k ω ∂μ) =
        ENNReal.ofReal (exp (c / 2 * (m + (k : ℝ) + 1))) *
          μ {ω | m + (k : ℝ) ≤ Y ω} from
        lintegral_indicator_const (z8 k) _]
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
            rw [exp_add]
            ring
          _ = _ := by
            rw [show c / 2 * (m + (k : ℝ) + 1) + -c * (m + (k : ℝ)) =
              c / 2 + -(c / 2) * m + (k : ℝ) * -(c / 2) from by ring]
            simp only [exp_add]
            ring
  calc
    _ ≤ ∫⁻ ω, ∑' k, F k ω ∂μ := lintegral_mono hpoint
    _ = ∑' k, ∫⁻ ω, F k ω ∂μ := lintegral_tsum (fun k => (hF k).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal
        (D * exp (c / 2) * exp (-(c / 2) * m) * q k) := ENNReal.tsum_le_tsum z4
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
          (exp_le_exp.mpr (by dsimp [m] at *; nlinarith)) (by positivity)

/-- Moments under a stretched-exponential tail, with constants depending only on `p, C, c`:
integrability, `E X² ≤ σ²`, and for every level `M ≥ 0` the exponential moment of
`|q17 M X|ᵖ` and the first moment of `q17 M X`. -/
theorem q11 (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C) (hc : 0 < c) :
    ∃ K σ2 : ℝ, 0 < K ∧ 0 < σ2 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      (∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-c * t ^ p)) →
      Integrable X μ ∧ Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ σ2 ∧
      ∀ M : ℝ, 0 ≤ M →
        Integrable (fun ω => exp (c / 2 * |q17 M (X ω)| ^ p)) μ ∧
        ∫ ω, exp (c / 2 * |q17 M (X ω)| ^ p) ∂μ ≤ 1 + K * exp (-(c / 4) * M ^ p) ∧
        ∫ ω, |q17 M (X ω)| ∂μ ≤ K * exp (-(c / 4) * M ^ p) := by
  obtain ⟨K0, hK0, hL⟩ := q10 p C c hp0 hp1 hC hc
  have z2 : 0 < c / 2 := by positivity
  set a1 : ℝ := (1 / p / exp 1) ^ (1 / p) / (c / 2) ^ (1 / p) with ha1
  set a2 : ℝ := (2 / p / exp 1) ^ (2 / p) / (c / 2) ^ (2 / p) with ha2
  have ha1pos : 0 < a1 := by positivity
  have ha2pos : 0 < a2 := by positivity
  have hx1 : ∀ x : ℝ, 0 ≤ x → x ≤ a1 * exp (c / 2 * x ^ p) := by
    intro x hx
    have hk : 0 < 1 / p := by positivity
    have h := q18 (mul_nonneg z2.le (rpow_nonneg hx p)) hk
    rw [mul_rpow z2.le (rpow_nonneg hx p)] at h
    have hxx : (x ^ p) ^ (1 / p) = x := by rw [one_div, rpow_rpow_inv hx hp0.ne']
    rw [hxx] at h
    have hl : 0 < (c / 2) ^ (1 / p) := rpow_pos_of_pos z2 _
    rw [ha1, div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith [h]
  have hx2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ a2 * exp (c / 2 * x ^ p) := by
    intro x hx
    have hk : 0 < 2 / p := by positivity
    have h := q18 (mul_nonneg z2.le (rpow_nonneg hx p)) hk
    rw [mul_rpow z2.le (rpow_nonneg hx p)] at h
    have hxx : (x ^ p) ^ (2 / p) = x ^ 2 := by
      rw [← rpow_mul hx, show p * (2 / p) = (2 : ℝ) by field_simp, rpow_two]
    rw [hxx] at h
    have hl : 0 < (c / 2) ^ (2 / p) := rpow_pos_of_pos z2 _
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
  have hG : ∀ M ω, exp (c / 2 * |q17 M (X ω)| ^ p) =
      {ω | |X ω| ≤ M}.indicator (fun _ => (1 : ℝ)) ω + {ω | M < |X ω|}.indicator F ω := by
    intro M ω
    unfold q17
    by_cases h : |X ω| ≤ M
    · have h' : ¬ M < |X ω| := not_lt.mpr h
      simp [h, h', Set.indicator, zero_rpow hp0.ne']
    · have h' : M < |X ω| := lt_of_not_ge h
      simp [h, h', Set.indicator, hF]
  have hmeasle : ∀ M, MeasurableSet {ω | |X ω| ≤ M} := fun M => measurableSet_le hXa measurable_const
  have hmeaslt : ∀ M, MeasurableSet {ω | M < |X ω|} := fun M => measurableSet_lt measurable_const hXa
  -- integrability and integral of the part q17 M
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
      Integrable (fun ω => exp (c / 2 * |q17 M (X ω)| ^ p)) μ ∧
        ∫ ω, exp (c / 2 * |q17 M (X ω)| ^ p) ∂μ ≤ 1 + K0 * exp (-(c / 4) * M ^ p) := by
    intro M hM
    obtain ⟨hi, hb⟩ := hbeyond M hM
    have z10 : (fun ω => exp (c / 2 * |q17 M (X ω)| ^ p)) =
        fun ω => {ω | |X ω| ≤ M}.indicator (fun _ => (1 : ℝ)) ω + {ω | M < |X ω|}.indicator F ω :=
      funext (hG M)
    rw [z10]
    refine ⟨(hone M).add hi, ?_⟩
    rw [integral_add (hone M) hi, integral_indicator_const _ (hmeasle M)]
    have h1 : μ.real {ω | |X ω| ≤ M} ≤ 1 := measureReal_le_one
    simp only [smul_eq_mul, mul_one]
    linarith
  -- F itself (level 0)
  have hF0 : ∀ ω, F ω = exp (c / 2 * |q17 0 (X ω)| ^ p) := by
    intro ω
    unfold q17
    by_cases h : |X ω| ≤ 0
    · have hx0 : |X ω| = 0 := le_antisymm h (abs_nonneg _)
      simp [h, hF, hx0, zero_rpow hp0.ne']
    · simp [h, hF]
  obtain ⟨hFi0, hFb0⟩ := hGint 0 le_rfl
  have hFi : Integrable F μ := by
    have : F = fun ω => exp (c / 2 * |q17 0 (X ω)| ^ p) := funext hF0
    rw [this]; exact hFi0
  have hFint : ∫ ω, F ω ∂μ ≤ 1 + K0 := by
    have : F = fun ω => exp (c / 2 * |q17 0 (X ω)| ^ p) := funext hF0
    rw [this]
    have h0 : (0 : ℝ) ^ p = 0 := zero_rpow hp0.ne'
    rw [h0, mul_zero, exp_zero, mul_one] at hFb0
    exact hFb0
  have hXint : Integrable X μ := by
    refine Integrable.mono' (hFi.const_mul a1) hX.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_eq_abs]
    exact hx1 _ (abs_nonneg _)
  have hX2bound : ∀ ω, X ω ^ 2 ≤ a2 * F ω := by
    intro ω
    have := hx2 |X ω| (abs_nonneg _)
    rwa [sq_abs] at this
  have hX2int : Integrable (fun ω => X ω ^ 2) μ := by
    refine Integrable.mono' (hFi.const_mul a2) (hX.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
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
    · have hpt : ∀ ω, |q17 M (X ω)| ≤ a1 * {ω | M < |X ω|}.indicator F ω := by
        intro ω
        unfold q17
        by_cases h : |X ω| ≤ M
        · have h' : ¬ M < |X ω| := not_lt.mpr h
          simp [h, h', Set.indicator]
        · have h' : M < |X ω| := lt_of_not_ge h
          simp only [h, if_false, Set.indicator, Set.mem_ofPred_eq, h', if_true]
          exact hx1 _ (abs_nonneg _)
      have hbm : Integrable (fun ω => |q17 M (X ω)|) μ := by
        refine Integrable.mono' (hbi.const_mul a1)
          ((continuous_abs.measurable.comp ((q2 M).comp hX)).aestronglyMeasurable)
          (ae_of_all _ fun ω => ?_)
        rw [norm_eq_abs, abs_abs]
        exact hpt ω
      calc ∫ ω, |q17 M (X ω)| ∂μ ≤ ∫ ω, a1 * {ω | M < |X ω|}.indicator F ω ∂μ :=
            integral_mono hbm (hbi.const_mul a1) hpt
        _ = a1 * ∫ ω, {ω | M < |X ω|}.indicator F ω ∂μ := integral_const_mul _ _
        _ ≤ a1 * (K0 * exp (-(c / 4) * M ^ p)) := mul_le_mul_of_nonneg_left hbb ha1pos.le
        _ ≤ K0 * (1 + a1) * exp (-(c / 4) * M ^ p) := by
            have : a1 * K0 ≤ K0 * (1 + a1) := by nlinarith
            nlinarith

/-! ## E. The bound at a fixed truncation level -/

/-- At a fixed level `M > 0`: the bounded parts by Bernstein, the parts q17 `M` by
subadditivity of `x ↦ xᵖ` and a Chernoff bound. -/
theorem q12 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {p c M A σ2 δ e1 : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c)
    (hM : 0 < M) (hA : 0 < A) (hn : 1 ≤ n) (hσ : 0 < σ2) (hδ : 0 ≤ δ)
    (z4 : ∀ i, Integrable (X i) μ) (hint2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2)
    (hexpint : ∀ i, Integrable (fun ω => exp (c / 2 * |q17 M (X i ω)| ^ p)) μ)
    (hexp : ∀ i, ∫ ω, exp (c / 2 * |q17 M (X i ω)| ^ p) ∂μ ≤ 1 + δ)
    (z5 : ∀ i, ∫ ω, |q17 M (X i ω)| ∂μ ≤ e1) (he1 : n * e1 ≤ A * n / 4) :
    μ.real {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * exp (-min ((A * n / 2) ^ 2 / (4 * (n * σ2))) ((A * n / 2) / (2 * (2 * M)))) +
        exp (-(c / 2) * (A * n / 4) ^ p + n * δ) := by
  have hWm : ∀ i, Measurable (fun ω => q16 M (X i ω)) := fun i => (q3 M).comp (hX i)
  have hZm : ∀ i, Measurable (fun ω => q17 M (X i ω)) := fun i => (q2 M).comp (hX i)
  have hWb : ∀ i ω, |q16 M (X i ω)| ≤ M := fun i ω => q15 hM.le _
  have hWi : ∀ i, Integrable (fun ω => q16 M (X i ω)) μ := fun i =>
    Integrable.of_bound (hWm i).aestronglyMeasurable M
      (ae_of_all _ fun ω => by rw [norm_eq_abs]; exact hWb i ω)
  have hXWZ : ∀ i ω, X i ω = q16 M (X i ω) + q17 M (X i ω) :=
    fun i ω => (q14 M (X i ω)).symm
  have hZi : ∀ i, Integrable (fun ω => q17 M (X i ω)) μ := by
    intro i
    have e : (fun ω => q17 M (X i ω)) = fun ω => X i ω - q16 M (X i ω) := by
      funext ω
      have := hXWZ i ω
      linarith
    rw [e]
    exact (z4 i).sub (hWi i)
  have hm : ∀ i, ∫ ω, X i ω ∂μ = (∫ ω, q16 M (X i ω) ∂μ) + ∫ ω, q17 M (X i ω) ∂μ := by
    intro i
    rw [← integral_add (hWi i) (hZi i)]
    congr 1
    funext ω
    exact hXWZ i ω
  have hwb : ∀ i, |∫ ω, q16 M (X i ω) ∂μ| ≤ M := by
    intro i
    calc |∫ ω, q16 M (X i ω) ∂μ| ≤ ∫ ω, |q16 M (X i ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂μ := integral_mono (hWi i).abs (integrable_const M) (fun ω => hWb i ω)
      _ = M := by simp
  have hzb : ∀ i, |∫ ω, q17 M (X i ω) ∂μ| ≤ e1 :=
    fun i => abs_integral_le_integral_abs.trans (z5 i)
  -- the bounded centred parts
  let Y : Fin n → Ω → ℝ := fun i ω => q16 M (X i ω) - ∫ ω', q16 M (X i ω') ∂μ
  have hYm : ∀ i, Measurable (Y i) := fun i => (hWm i).sub_const _
  have hYind : iIndepFun Y μ :=
    hind.comp (fun i x => q16 M x - ∫ ω', q16 M (X i ω') ∂μ)
      (fun i => (q3 M).sub_const _)
  have hYb : ∀ i ω, |Y i ω| ≤ 2 * M := fun i ω => by
    calc |Y i ω| = |q16 M (X i ω) - ∫ ω', q16 M (X i ω') ∂μ| := rfl
      _ ≤ |q16 M (X i ω)| + |∫ ω', q16 M (X i ω') ∂μ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hWb i ω) (hwb i)
      _ = 2 * M := by ring
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i => by
    show ∫ ω, (q16 M (X i ω) - ∫ ω', q16 M (X i ω') ∂μ) ∂μ = 0
    rw [integral_sub (hWi i) (integrable_const _)]
    simp
  have hYvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ2 := by
    intro i
    set w := ∫ ω', q16 M (X i ω') ∂μ with hw
    have hW2i : Integrable (fun ω => q16 M (X i ω) ^ 2) μ := by
      refine Integrable.of_bound ((hWm i).pow_const 2).aestronglyMeasurable (M ^ 2)
        (ae_of_all _ fun ω => ?_)
      rw [norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb i ω) 2
    have hW2le : ∀ ω, q16 M (X i ω) ^ 2 ≤ X i ω ^ 2 := by
      intro ω
      unfold q16
      split_ifs <;> nlinarith [sq_nonneg (X i ω)]
    have e : ∫ ω, Y i ω ^ 2 ∂μ = ∫ ω, q16 M (X i ω) ^ 2 ∂μ - w ^ 2 := by
      have z10 : (fun ω => Y i ω ^ 2) =
          fun ω => q16 M (X i ω) ^ 2 - 2 * w * q16 M (X i ω) + w ^ 2 := by
        funext ω
        show (q16 M (X i ω) - w) ^ 2 = _
        ring
      have i1 : Integrable (fun ω => q16 M (X i ω) ^ 2 - 2 * w * q16 M (X i ω)) μ :=
        hW2i.sub ((hWi i).const_mul _)
      rw [z10, integral_add i1 (integrable_const _), integral_sub hW2i ((hWi i).const_mul _),
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul, ← hw]
      ring
    rw [e]
    have h1 : ∫ ω, q16 M (X i ω) ^ 2 ∂μ ≤ ∫ ω, X i ω ^ 2 ∂μ := integral_mono hW2i (hint2 i) hW2le
    nlinarith [sq_nonneg w, hvar i]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hVpos : 0 < (n : ℝ) * σ2 := by positivity
  have hsumvar : ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ n * σ2 := by
    calc ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ ∑ _i : Fin n, σ2 := sum_le_sum fun i _ => hYvar i
      _ = n * σ2 := by simp
  have hBern := q7 univ hYm hYind (by positivity : 0 < 2 * M) hVpos hYb hYmean
    hsumvar (r := A * n / 2) (by positivity)
  -- the parts q17 M
  let V : Fin n → Ω → ℝ := fun i ω => |q17 M (X i ω)| ^ p
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (continuous_abs.measurable.comp (hZm i)).pow_const p
  have hVind : iIndepFun V μ :=
    hind.comp (fun _ x => |q17 M x| ^ p)
      (fun _ => (continuous_abs.measurable.comp (q2 M)).pow_const p)
  have hCh := q9 hVm hVind (by positivity : 0 ≤ c / 2) hδ hexpint hexp
    ((A * n / 4) ^ p)
  -- event inclusion
  have hsub : {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ⊆
      {ω | A * n / 2 ≤ |∑ i ∈ univ, Y i ω|} ∪ {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hdec : ∑ i, (X i ω - ∫ ω', X i ω' ∂μ) =
        ∑ i, Y i ω + ∑ i, (q17 M (X i ω) - ∫ ω', q17 M (X i ω') ∂μ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hm i]
      show X i ω - _ = (q16 M (X i ω) - ∫ ω', q16 M (X i ω') ∂μ) + _
      have := hXWZ i ω
      linarith
    have hZsum : |∑ i, (q17 M (X i ω) - ∫ ω', q17 M (X i ω') ∂μ)| ≤
        ∑ i, |q17 M (X i ω)| + A * n / 4 := by
      calc |∑ i, (q17 M (X i ω) - ∫ ω', q17 M (X i ω') ∂μ)|
          ≤ ∑ i, |q17 M (X i ω) - ∫ ω', q17 M (X i ω') ∂μ| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (|q17 M (X i ω)| + |∫ ω', q17 M (X i ω') ∂μ|) :=
            sum_le_sum fun i _ => abs_sub _ _
        _ = ∑ i, |q17 M (X i ω)| + ∑ i, |∫ ω', q17 M (X i ω') ∂μ| :=
            sum_add_distrib
        _ ≤ ∑ i, |q17 M (X i ω)| + ∑ _i : Fin n, e1 := by
            gcongr with i
            exact hzb i
        _ = ∑ i, |q17 M (X i ω)| + n * e1 := by simp
        _ ≤ ∑ i, |q17 M (X i ω)| + A * n / 4 := by linarith
    have habs : A * n ≤ |∑ i, Y i ω| + |∑ i, (q17 M (X i ω) - ∫ ω', q17 M (X i ω') ∂μ)| := by
      rw [hdec] at hω
      exact hω.trans (abs_add_le _ _)
    have hbig : A * n / 4 < ∑ i, |q17 M (X i ω)| := by linarith
    have z11 : 0 < A * n / 4 := by positivity
    have z12 : (A * n / 4) ^ p ≤ (∑ i, |q17 M (X i ω)|) ^ p :=
      rpow_le_rpow z11.le hbig.le hp0.le
    have hsubadd := q13 univ (fun i => |q17 M (X i ω)|)
      (fun i _ => abs_nonneg _) hp0 hp1
    have : (A * n / 4) ^ p ≤ ∑ i, V i ω := z12.trans hsubadd
    linarith
  calc μ.real {ω | A * n ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|}
      ≤ μ.real ({ω | A * n / 2 ≤ |∑ i ∈ univ, Y i ω|} ∪
          {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | A * n / 2 ≤ |∑ i ∈ univ, Y i ω|} +
          μ.real {ω | (A * n / 4) ^ p ≤ ∑ i, V i ω} := measureReal_union_le _ _
    _ ≤ _ := add_le_add hBern hCh

/-! ## F. Choosing the level: no `ε` loss -/


namespace CQ

theorem q19 (p c K e : ℝ) (hp : 0 < p) (hc : 0 < c)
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
  have hb := q4
    (y := (D * r) ^ p) (b := c / 4) (p := p / 2)
    (rpow_nonneg hDr.le _) (by positivity) (by positivity)
  have z12 : ((D * r) ^ p) ^ (1 / (p / 2)) = (D * r) ^ 2 := by
    rw [← rpow_mul hDr.le]
    have h : p * (1 / (p / 2)) = (2 : ℝ) := by field_simp
    rw [h, rpow_two]
  rw [z12] at hb
  apply le_of_mul_le_mul_left (a := D ^ 2) _ (sq_pos_of_pos hD)
  calc
    D ^ 2 * (r ^ 2 * (K * exp (-(c / 4) * (D * r) ^ p))) =
        K * ((D * r) ^ 2 * exp (-(c / 4) * (D * r) ^ p)) := by ring
    _ ≤ K * H := mul_le_mul_of_nonneg_left hb hK.le
    _ ≤ e * D ^ 2 := hKD2
    _ = D ^ 2 * e := by ring

end CQ

/-- **Bernstein's inequality for stretched-exponential tails** (sub-Weibull, `0 < p ≤ 1`): for all
`t ≥ 0`, `P(|∑ (Xᵢ - E Xᵢ)| ≥ t) ≤ C' exp(-c' min(t²/n, tᵖ))`, with `C', c'` depending only on `p, C, c`. -/
theorem q1 (p C c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C)
    (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i, ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ |X i ω|} ≤ C * exp (-c * t ^ p)) →
        ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
          C' * exp (-c' * min (t ^ 2 / n) (t ^ p)) := by
  obtain ⟨K, σ2, hK, hσ, z9⟩ := q11 p C c hp0 hp1 hC hc
  let q : ℝ := (1 / 4 : ℝ) ^ p
  have hq : 0 < q := by dsimp [q]; positivity
  let e : ℝ := min (1 / 4) ((c / 4) * q)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  obtain ⟨D, hD, hscale⟩ := CQ.q19 p c K e hp0 hc hK he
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
  have hL : 0 ≤ L := le_min (by positivity) (rpow_nonneg ht _)
  change μ.real {ω | t ≤ |∑ i, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤ B * exp (-d * L)
  by_cases hsmall : L ≤ 1
  · calc
      _ ≤ 1 := measureReal_le_one
      _ = exp d * exp (-d) := by rw [← exp_add]; simp
      _ ≤ B * exp (-d * L) := by
        apply mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ?_)
          (exp_pos _).le hB.le
        nlinarith
  have hL1 : 1 < L := lt_of_not_ge hsmall
  have htp1 : 1 < t ^ p := hL1.trans_le (min_le_right _ _)
  have ht1 : 1 ≤ t := by
    by_contra h
    have htlt : t < 1 := lt_of_not_ge h
    have z12 := rpow_le_rpow ht htlt.le hp0.le
    rw [one_rpow] at z12
    linarith
  have z1 : 0 < t := lt_of_lt_of_le (by norm_num) ht1
  have htp : 0 < t ^ p := rpow_pos_of_pos z1 _
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have hLn : L ≤ t ^ 2 / (n : ℝ) := min_le_left _ _
    simp only [hn0, Nat.cast_zero, div_zero] at hLn
    linarith
  have z3 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r : ℝ := max ((n : ℝ) / t) (t / t ^ p)
  have hr : 0 < r := lt_of_lt_of_le (div_pos z1 htp) (le_max_right _ _)
  let M : ℝ := D * r
  have hM : 0 < M := mul_pos hD hr
  let δ : ℝ := K * exp (-(c / 4) * M ^ p)
  have hδ : 0 < δ := mul_pos hK (exp_pos _)
  have hrδ : r ^ 2 * δ ≤ e := hscale r hr
  have hnr : (n : ℝ) ≤ t ^ p * r ^ 2 := by
    have hnr1 : (n : ℝ) ≤ r * t := (div_le_iff₀ z1).mp (le_max_left _ _)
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
  have htple : t ^ p ≤ t := rpow_le_self_of_one_le ht1 hp1
  have z5 : (n : ℝ) * δ ≤ t / 4 := by
    calc
      (n : ℝ) * δ ≤ e * t ^ p := hnδ
      _ ≤ (1 / 4) * t ^ p := mul_le_mul_of_nonneg_right hequarter htp.le
      _ ≤ (1 / 4) * t := mul_le_mul_of_nonneg_left htple (by norm_num)
      _ = t / 4 := by ring
  have hAn : t / (n : ℝ) * n = t := div_mul_cancel₀ t z3.ne'
  have z6 := q12 hX hind hp0 hp1 hc hM (div_pos z1 z3) hn hσ hδ.le
    (fun i => (z9 Ω μ (X i) (hX i) (htail i)).1)
    (fun i => (z9 Ω μ (X i) (hX i) (htail i)).2.1)
    (fun i => (z9 Ω μ (X i) (hX i) (htail i)).2.2.1)
    (fun i => ((z9 Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).1)
    (fun i => ((z9 Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).2.1)
    (fun i => ((z9 Ω μ (X i) (hX i) (htail i)).2.2.2 M hM.le).2.2)
    (by rw [hAn]; exact z5)
  rw [hAn] at z6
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
      have h := (le_div_iff₀ z3).mp hLn
      rw [← mul_div_assoc, div_le_iff₀ z1]
      nlinarith
    have hright : L * (t / t ^ p) ≤ t := by
      have h := mul_le_mul_of_nonneg_right hLt z1.le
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
    rw [heq, mul_rpow (by norm_num) ht]
  have hlarge : -(c / 2) * (t / 4) ^ p + (n : ℝ) * δ ≤ -d * L := by
    have hnb : (n : ℝ) * δ ≤ b * t ^ p :=
      hnδ.trans (mul_le_mul_of_nonneg_right heb htp.le)
    have hbd : d * L ≤ b * t ^ p := mul_le_mul hdB hLt hL hb.le
    rw [hquarter]
    dsimp [b] at hnb hbd
    nlinarith only [hnb, hbd]
  calc
    _ ≤ 2 * exp (-min ((t / 2) ^ 2 / (4 * ((n : ℝ) * σ2)))
        ((t / 2) / (2 * (2 * M)))) + exp (-(c / 2) * (t / 4) ^ p + n * δ) := z6
    _ ≤ 2 * exp (-d * L) + exp (-d * L) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact exp_le_exp.mpr (by linarith)
      · exact exp_le_exp.mpr hlarge
    _ = 3 * exp (-d * L) := by ring
    _ ≤ B * exp (-d * L) := mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le

end CC

open CC Real in
theorem OMA.solution : type_of% @OMA.S_mo_127364.main := by
  intro p C c A hp0 hp1 hC hc hA
  obtain ⟨C', c', hC', hc', h⟩ := q1 p C c hp0 hp1 hC hc
  have hm : 0 < min (A ^ 2) (A ^ p) := lt_min (by positivity) (rpow_pos_of_pos hA p)
  refine ⟨C', c' * min (A ^ 2) (A ^ p), hC', mul_pos hc' hm, ?_⟩
  intro Ω _ μ _ n X hX hind htail
  have hb := h Ω μ n X hX hind htail (A * n) (by positivity)
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC'.le
  apply exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [zero_rpow hp0.ne']
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have z3 : (0 : ℝ) < n := by linarith
    have hnp : (n : ℝ) ^ p ≤ n := by
      calc (n : ℝ) ^ p ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hn1 hp1
        _ = n := rpow_one _
    have key : min (A ^ 2) (A ^ p) * (n : ℝ) ^ p ≤ min ((A * n) ^ 2 / n) ((A * n) ^ p) := by
      apply le_min
      · calc min (A ^ 2) (A ^ p) * (n : ℝ) ^ p ≤ A ^ 2 * (n : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ A ^ 2 * n := mul_le_mul_of_nonneg_left hnp (by positivity)
          _ = (A * n) ^ 2 / n := by field_simp
      · calc min (A ^ 2) (A ^ p) * (n : ℝ) ^ p ≤ A ^ p * (n : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (A * n) ^ p := (mul_rpow hA.le z3.le).symm
    have := mul_le_mul_of_nonneg_left key hc'.le
    linarith
