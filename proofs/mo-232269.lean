import OMAStatements.S_mo_232269

/-
Crux (downward propagation in the compactified reverse mapping telescope).
Let f : Circle → Circle send z to exp (π * (1 - re z)). For each n : ℕ, take
a cylinder Circle × I, with its upper end at vertex n + 1 and with its lower
end attached to vertex n by f. Add a point at infinity whose neighborhoods
contain all sufficiently high cylinders. Write v n : Circle → Y for the
inclusion of vertex n in this compactification. For every n : ℕ, every
p : Circle, every subset U of Y such that v (n + 1) (Circle) ⊆ U and
v n p ∉ U, every a ∈ U, and every continuous K : U × I → U, it is impossible
that K (x, 0) = x and K (x, 1) = a for every x ∈ U.
-/

open Set Filter Topology
open scoped unitInterval OnePoint
noncomputable section

namespace OMA.CofibrationCounterexample

private def angle (z : Circle) : ℝ := Real.pi * (1 - (z : ℂ).re)

private def bond (z : Circle) : Circle := Circle.exp (angle z)

private theorem continuous_angle : Continuous angle := by
  unfold angle
  fun_prop

private theorem continuous_bond : Continuous bond :=
  Circle.exp.continuous.comp continuous_angle

private theorem bond_one : bond 1 = 1 := by
  simp [bond, angle, Circle.exp_zero]

private theorem bond_surjective : Function.Surjective bond := by
  intro z
  let a := (z : ℂ).arg
  let b := if a < 0 then a + 2 * Real.pi else a
  have ha₁ : -Real.pi < a := Complex.neg_pi_lt_arg _
  have ha₂ : a ≤ Real.pi := Complex.arg_le_pi _
  have hb : 0 ≤ b ∧ b ≤ 2 * Real.pi := by
    dsimp [b]
    split_ifs <;> constructor <;> linarith [Real.pi_pos]
  let x := 1 - b / Real.pi
  have hx : ‖x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    dsimp [x]
    constructor
    · have h := (div_le_iff₀ Real.pi_pos).2 hb.2
      linarith
    · have h := div_nonneg hb.1 Real.pi_pos.le
      linarith
  let w : Circle := ⟨(x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, one_pow]
    exact Complex.normSq_ofReal_add_I_mul_sqrt_one_sub hx⟩
  have hw : (w : ℂ).re = x := by
    simp [w, Complex.mul_re]
  refine ⟨w, ?_⟩
  have hangle : angle w = b := by
    rw [angle, hw]
    dsimp [x]
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [bond, hangle]
  have hz : Circle.exp a = z := Circle.exp_arg z
  dsimp [b]
  split_ifs
  · rw [Circle.exp_add_two_pi, hz]
  · exact hz

private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_succ (n : ℕ) : weight (n + 1) = weight n / 2 := by
  simp [weight, pow_succ, div_eq_mul_inv]

private theorem weight_strictAnti : StrictAnti weight := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [weight_succ]
  linarith [weight_pos n]

private theorem tendsto_weight : Tendsto weight atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private abbrev Band := Circle × I
private abbrev Parameters := OnePoint ℕ × Band
private abbrev Ambient := ℝ × (ℕ → ℂ)

private def fromBands {D Z : Type*} (a : Z) (f : ℕ → D → Z) :
    OnePoint ℕ × D → Z :=
  fun q ↦ q.1.elim a (fun n ↦ f n q.2)

private theorem continuousOn_fromBands {D Z : Type*} [TopologicalSpace D]
    [TopologicalSpace Z] {a : Z} {f : ℕ → D → Z} {s : Set (OnePoint ℕ × D)}
    (hc : ∀ n, ContinuousOn (f n) {d | ((n : OnePoint ℕ), d) ∈ s})
    (ht : ∀ V ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, ∀ d, f n d ∈ V) :
    ContinuousOn (fromBands a f) s := by
  rintro ⟨k, d⟩
  refine OnePoint.rec ?_ (fun n ↦ ?_) k
  · intro _
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_prod_eq]
    change Tendsto (fromBands a f) (𝓝 (∞ : OnePoint ℕ) ×ˢ 𝓝 d) (𝓝 a)
    apply tendsto_def.mpr
    intro V hV
    have hlarge : {k : OnePoint ℕ | ∀ e : D, fromBands a f (k, e) ∈ V} ∈ 𝓝 ∞ := by
      rw [OnePoint.nhds_infty_eq, mem_sup, mem_pure]
      refine ⟨?_, fun e ↦ mem_of_mem_nhds hV⟩
      rw [Filter.mem_map, coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
        Nat.cofinite_eq_atTop]
      exact ht V hV
    exact mem_of_superset (Filter.prod_mem_prod hlarge (univ_mem : univ ∈ 𝓝 d))
      (fun q hq ↦ hq.1 q.2)
  · intro hd
    rw [ContinuousWithinAt, nhdsWithin, nhds_prod_eq, OnePoint.nhds_coe_eq,
      nhds_discrete, Filter.map_pure]
    apply tendsto_def.mpr
    intro V hV
    have he : (f n) ⁻¹' V ∈ 𝓝[{e | ((n : OnePoint ℕ), e) ∈ s}] d := hc n d hd hV
    rw [nhdsWithin, Filter.mem_inf_principal] at he
    rw [Filter.mem_inf_principal]
    exact mem_of_superset (Filter.prod_mem_prod
      (by simp : {(n : OnePoint ℕ)} ∈ pure (n : OnePoint ℕ)) he) (by
        rintro ⟨j, e⟩ ⟨hj, he⟩
        have hje : j = (n : OnePoint ℕ) := hj
        subst j
        exact he)

private theorem continuous_fromBands {D Z : Type*} [TopologicalSpace D]
    [TopologicalSpace Z] {a : Z} {f : ℕ → D → Z}
    (hc : ∀ n, Continuous (f n))
    (ht : ∀ V ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, ∀ d, f n d ∈ V) :
    Continuous (fromBands a f) :=
  continuousOn_univ.mp (continuousOn_fromBands (fun n ↦ (hc n).continuousOn) ht)

private def band (n : ℕ) (q : Band) : Ambient :=
  let r : ℝ := q.2
  ((1 - r) * weight n + r * weight (n + 1),
    fun j ↦ if j = n then (1 - (r : ℂ)) * (bond q.1 : ℂ)
      else if j = n + 1 then (r : ℂ) * (q.1 : ℂ) else 0)

private theorem continuous_band (n : ℕ) : Continuous (band n) := by
  have h₁ : Continuous fun q : Band ↦ (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h₂ : Continuous fun q : Band ↦ (q.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h₃ : Continuous fun q : Band ↦ (bond q.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_bond.comp continuous_fst)
  refine Continuous.prodMk ?_ (continuous_pi fun j ↦ ?_)
  · change Continuous fun q : Band ↦
      (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1)
    fun_prop
  · change Continuous (fun q : Band ↦ if j = n then
      (1 - ((q.2 : ℝ) : ℂ)) * (bond q.1 : ℂ) else if j = n + 1 then
      ((q.2 : ℝ) : ℂ) * (q.1 : ℂ) else 0)
    split_ifs <;> fun_prop

private def parametrization : Parameters → Ambient := fromBands (0, 0) band

private theorem height_band_lower (n : ℕ) (q : Band) :
    weight (n + 1) ≤ (band n q).1 := by
  change weight (n + 1) ≤ (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1)
  have h := weight_strictAnti (Nat.lt_succ_self n)
  nlinarith [mul_nonneg (sub_nonneg.mpr q.2.2.2) (sub_nonneg.mpr h.le)]

private theorem height_band_upper (n : ℕ) (q : Band) :
    (band n q).1 ≤ weight n := by
  change (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1) ≤ weight n
  have h := weight_strictAnti (Nat.lt_succ_self n)
  nlinarith [mul_nonneg q.2.2.1 (sub_nonneg.mpr h.le)]

private theorem continuous_parametrization : Continuous parametrization := by
  have h₁ : Continuous fun q : Parameters ↦ (parametrization q).1 := by
    have h : (fun q : Parameters ↦ (parametrization q).1) =
        fromBands (0 : ℝ) (fun n q ↦ (band n q).1) := by
      funext q
      rcases q with ⟨k, q⟩
      induction k using OnePoint.rec <;> rfl
    rw [h]
    refine continuous_fromBands (fun n ↦ (continuous_band n).fst) ?_
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    filter_upwards [tendsto_weight.eventually (gt_mem_nhds hε)] with n hn q
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg]
    · exact (height_band_upper n q).trans_lt hn
    · exact (weight_pos _).le.trans (height_band_lower n q)
  have h₂ : Continuous fun q : Parameters ↦ (parametrization q).2 := by
    apply continuous_pi
    intro j
    have h : (fun q : Parameters ↦ (parametrization q).2 j) =
        fromBands (0 : ℂ) (fun n q ↦ (band n q).2 j) := by
      funext q
      rcases q with ⟨k, q⟩
      induction k using OnePoint.rec <;> rfl
    rw [h]
    refine continuous_fromBands (fun n ↦ (continuous_pi_iff.mp (continuous_band n).snd) j) ?_
    intro V hV
    filter_upwards [eventually_gt_atTop j] with n hn q
    have hnj : j ≠ n := ne_of_lt hn
    have hns : j ≠ n + 1 := by omega
    simpa [band, hnj, hns] using mem_of_mem_nhds hV
  exact h₁.prodMk h₂

private abbrev Telescope := Set.range parametrization

private def param (q : Parameters) : Telescope := ⟨parametrization q, ⟨q, rfl⟩⟩

private theorem continuous_param : Continuous param :=
  continuous_parametrization.subtype_mk _

private theorem param_surjective : Function.Surjective param := by
  rintro ⟨p, q, rfl⟩
  exact ⟨q, rfl⟩

private theorem param_quotient : IsQuotientMap param :=
  IsQuotientMap.of_surjective_continuous param_surjective continuous_param

private def pointAt (n : ℕ) (z : Circle) (r : I) : Telescope := param (n, (z, r))

private def infinity : Telescope := param (∞, (1, 0))

private def vertex (n : ℕ) (z : Circle) : Telescope :=
  ⟨(weight n, fun j ↦ if j = n then (z : ℂ) else 0), by
    cases n with
    | zero =>
      obtain ⟨w, hw⟩ := bond_surjective z
      refine ⟨(((0 : ℕ) : OnePoint ℕ), (w, 0)), ?_⟩
      simp [parametrization, fromBands, band, hw]
    | succ n =>
      refine ⟨(n, (z, 1)), ?_⟩
      apply Prod.ext
      · simp [parametrization, fromBands, band]
      · funext j
        by_cases h : j = n + 1
        · subst j
          simp [parametrization, fromBands, band, Nat.succ_ne_self]
        · simp [parametrization, fromBands, band, h, Nat.succ_eq_add_one]⟩

private theorem continuous_pointAt (n : ℕ) :
    Continuous (fun q : Band ↦ pointAt n q.1 q.2) :=
  continuous_param.comp (continuous_const.prodMk continuous_id)

private theorem pointAt_zero (n : ℕ) (z : Circle) :
    pointAt n z 0 = vertex n (bond z) := by
  apply Subtype.ext
  simp [pointAt, param, parametrization, fromBands, band, vertex]

private theorem pointAt_one (n : ℕ) (z : Circle) :
    pointAt n z 1 = vertex (n + 1) z := by
  apply Subtype.ext
  apply Prod.ext
  · simp [pointAt, param, parametrization, fromBands, band, vertex]
  · funext j
    by_cases h : j = n + 1
    · subst j
      simp [pointAt, param, parametrization, fromBands, band, vertex, Nat.succ_ne_self]
    · simp [pointAt, param, parametrization, fromBands, band, vertex, h]

private theorem continuous_vertex (n : ℕ) : Continuous (vertex n) := by
  apply continuous_induced_rng.mpr
  refine continuous_const.prodMk (continuous_pi fun j ↦ ?_)
  change Continuous (fun z : Circle ↦ if j = n then (z : ℂ) else 0)
  split_ifs <;> fun_prop

private theorem vertex_injective (n : ℕ) : Function.Injective (vertex n) := by
  intro z w h
  apply Circle.ext
  simpa [vertex] using congrArg (fun x : Telescope ↦ x.val.2 n) h

private theorem pointAt_ne_infinity (n : ℕ) (q : Band) :
    pointAt n q.1 q.2 ≠ infinity := by
  intro h
  have hh : (band n q).1 = 0 := congrArg (fun x : Telescope ↦ x.val.1) h
  have hp := (weight_pos _).trans_le (height_band_lower n q)
  linarith

private theorem height_eq_upper {n : ℕ} {q : Band}
    (h : (band n q).1 = weight n) : q.2 = 0 := by
  apply Subtype.ext
  change (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1) = weight n at h
  change (q.2 : ℝ) = 0
  by_contra! hne
  have hp : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 (Ne.symm hne)
  have hgap := weight_strictAnti (Nat.lt_succ_self n)
  nlinarith [mul_pos hp (sub_pos.mpr hgap)]

private theorem height_eq_lower {n : ℕ} {q : Band}
    (h : (band n q).1 = weight (n + 1)) : q.2 = 1 := by
  apply Subtype.ext
  change (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1) = weight (n + 1) at h
  change (q.2 : ℝ) = 1
  by_contra! hne
  have hp : 0 < 1 - (q.2 : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne q.2.2.2 hne)
  have hgap := weight_strictAnti (Nat.lt_succ_self n)
  nlinarith [mul_pos hp (sub_pos.mpr hgap)]

private theorem band_eq_of_lt {n m : ℕ} {q r : Band} (hlt : n < m)
    (h : pointAt n q.1 q.2 = pointAt m r.1 r.2) :
    m = n + 1 ∧ q.2 = 1 ∧ r.2 = 0 ∧ q.1 = bond r.1 := by
  have hh : (band n q).1 = (band m r).1 := congrArg (fun x : Telescope ↦ x.val.1) h
  have hlo := height_band_lower n q
  have hup := height_band_upper m r
  have hm : m = n + 1 := by
    by_contra! hne
    have hm' : n + 1 < m := by omega
    have := weight_strictAnti hm'
    linarith
  subst m
  have heq₁ := height_eq_lower (q := q) (by linarith)
  have heq₂ := height_eq_upper (q := r) (by linarith)
  refine ⟨rfl, heq₁, heq₂, vertex_injective (n + 1) ?_⟩
  simpa only [heq₁, heq₂, pointAt_one, pointAt_zero] using h

private theorem band_eq_same {n : ℕ} {q r : Band}
    (h : pointAt n q.1 q.2 = pointAt n r.1 r.2) :
    q = r ∨ (q.2 = 0 ∧ r.2 = 0 ∧ bond q.1 = bond r.1) := by
  have hh : (band n q).1 = (band n r).1 := congrArg (fun x : Telescope ↦ x.val.1) h
  change (1 - (q.2 : ℝ)) * weight n + (q.2 : ℝ) * weight (n + 1) =
    (1 - (r.2 : ℝ)) * weight n + (r.2 : ℝ) * weight (n + 1) at hh
  have he : q.2 = r.2 := by
    apply Subtype.ext
    have hf : ((q.2 : ℝ) - (r.2 : ℝ)) * (weight (n + 1) - weight n) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
      (sub_ne_zero.mpr (weight_strictAnti (Nat.lt_succ_self n)).ne))
  by_cases hz : q.2 = 0
  · have hzr := he.symm.trans hz
    right
    refine ⟨hz, hzr, vertex_injective n ?_⟩
    simpa only [hz, hzr, pointAt_zero] using h
  · left
    apply Prod.ext _ he
    apply Circle.ext
    have hc : (band n q).2 (n + 1) = (band n r).2 (n + 1) :=
      congrArg (fun x : Telescope ↦ x.val.2 (n + 1)) h
    have hq : (q.2 : ℝ) ≠ 0 := fun hh ↦ hz (Subtype.ext hh)
    have hqc : ((q.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    apply mul_left_cancel₀ hqc
    simpa [band, Nat.succ_ne_self, ← he] using hc

private theorem band_values_agree {Z : Type*} {a : Z} {s : Set Telescope}
    {f : ℕ → Band → Z} {v : ℕ → Circle → Z}
    (hzero : ∀ n z, pointAt n z 0 ∈ s → f n (z, 0) = v n (bond z))
    (hone : ∀ n z, pointAt n z 1 ∈ s → f n (z, 1) = v (n + 1) z)
    {p q : Parameters} (hp : param p ∈ s) (he : param p = param q) :
    fromBands a f p = fromBands a f q := by
  rcases p with ⟨k, p⟩
  rcases q with ⟨l, q⟩
  revert hp he
  refine OnePoint.rec ?_ (fun n ↦ ?_) k
  · refine OnePoint.rec (fun _ _ ↦ rfl) (fun m _ h ↦ ?_) l
    exact (pointAt_ne_infinity m q h.symm).elim
  · refine OnePoint.rec (fun _ h ↦ ?_) (fun m hp h ↦ ?_) l
    · exact (pointAt_ne_infinity n p h).elim
    · change pointAt n p.1 p.2 = pointAt m q.1 q.2 at h
      change f n p = f m q
      have hq : pointAt m q.1 q.2 ∈ s := by rw [← h]; exact hp
      change pointAt n p.1 p.2 ∈ s at hp
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · obtain ⟨rfl, hp₁, hq₀, hz⟩ := band_eq_of_lt hlt h
        rcases p with ⟨z, t⟩
        rcases q with ⟨w, r⟩
        dsimp at hp₁ hq₀ hz
        subst t
        subst r
        rw [hone n z hp, hzero (n + 1) w hq, hz]
      · rcases band_eq_same h with rfl | ⟨hp₀, hq₀, hz⟩
        · rfl
        · rcases p with ⟨z, t⟩
          rcases q with ⟨w, r⟩
          dsimp at hp₀ hq₀ hz
          subst t
          subst r
          rw [hzero n z hp, hzero n w hq, hz]
      · obtain ⟨rfl, hq₁, hp₀, hz⟩ := band_eq_of_lt hgt h.symm
        rcases p with ⟨z, t⟩
        rcases q with ⟨w, r⟩
        dsimp at hp₀ hq₁ hz
        subst t
        subst r
        rw [hzero (m + 1) z hp, hone m w hq, hz]

private theorem descend_on {Z : Type*} [TopologicalSpace Z] {s : Set Telescope}
    (hs : IsOpen s) {f : Parameters → Z} (hf : ContinuousOn f (param ⁻¹' s))
    (he : ∀ ⦃p q⦄, param p ∈ s → param p = param q → f p = f q) :
    ∃ F : C(s, Z), ∀ (p : Parameters) (hp : param p ∈ s), F ⟨param p, hp⟩ = f p := by
  classical
  let q := s.restrictPreimage param
  have hq : IsQuotientMap q := param_quotient.restrictPreimage_isOpen hs
  let F : s → Z := fun x ↦ f ((hq.surjective x).choose.val)
  have hF (p : Parameters) (hp : param p ∈ s) : F ⟨param p, hp⟩ = f p := by
    apply (he hp ?_).symm
    exact (congrArg Subtype.val (hq.surjective ⟨param p, hp⟩).choose_spec).symm
  refine ⟨⟨F, hq.continuous_iff.mpr ?_⟩, hF⟩
  have heq : F ∘ q = fun x : (param ⁻¹' s) ↦ f x := by
    funext x
    exact hF x x.2
  rw [heq]
  exact continuousOn_iff_continuous_restrict.mp hf

private def bondNull (z : Circle) (r : I) : Circle :=
  Circle.exp ((1 - (r : ℝ)) * angle z)

private theorem continuous_bondNull : Continuous (fun q : Band ↦ bondNull q.1 q.2) := by
  have h : Continuous (fun q : Band ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  unfold bondNull
  exact Circle.exp.continuous.comp ((continuous_const.sub h).mul
    (continuous_angle.comp continuous_fst))

private theorem bondNull_zero (z : Circle) : bondNull z 0 = bond z := by
  simp [bondNull, bond]

private theorem bondNull_one (z : Circle) : bondNull z 1 = 1 := by
  simp [bondNull, Circle.exp_zero]

private def ratio (z₀ : Circle) (q : Band) : ℂ :=
  let a : ℝ := 1 - (q.2 : ℝ)
  let v := ((q.1 / z₀ : Circle) : ℂ)
  ((a : ℂ) - v) / (1 - (a : ℂ) * v)

private theorem ratio_den_ne {z₀ : Circle} {q : Band}
    (h : q.2 ≠ 0 ∨ q.1 ≠ z₀) :
    1 - (((1 - (q.2 : ℝ)) : ℝ) : ℂ) * ((q.1 / z₀ : Circle) : ℂ) ≠ 0 := by
  intro he
  have hm := (sub_eq_zero.mp he).symm
  have hn := congrArg norm hm
  have ha : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.2.2
  have hr' : (q.2 : ℝ) = 0 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha, norm_one] at hn
    linarith
  have hr : q.2 = 0 := Subtype.ext hr'
  have hz : q.1 = z₀ := by
    have hh : ((q.1 / z₀ : Circle) : ℂ) = 1 := by simpa [hr] using hm
    exact div_eq_one.mp (Circle.coe_eq_one.mp hh)
  exact h.elim (fun hh ↦ hh hr) (fun hh ↦ hh hz)

private theorem ratio_norm {z₀ : Circle} {q : Band}
    (h : q.2 ≠ 0 ∨ q.1 ≠ z₀) : ‖ratio z₀ q‖ = 1 := by
  let a : ℝ := 1 - (q.2 : ℝ)
  let v : Circle := q.1 / z₀
  let d : ℂ := 1 - (a : ℂ) * (v : ℂ)
  have hd : d ≠ 0 := ratio_den_ne h
  have hv : (v : ℂ) * ((starRingEnd ℂ) (v : ℂ)) = 1 := by
    rw [← Circle.coe_inv_eq_conj]
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hnum : (a : ℂ) - (v : ℂ) = -(v : ℂ) * (starRingEnd ℂ) d := by
    dsimp [d]
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
    linear_combination -(a : ℂ) * hv
  change ‖((a : ℂ) - (v : ℂ)) / d‖ = 1
  rw [hnum, norm_div, norm_mul, norm_neg, Circle.norm_coe, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hd)]

private theorem ratio_zero {z₀ z : Circle} (h : z ≠ z₀) :
    ratio z₀ (z, 0) = 1 := by
  have hd := ratio_den_ne (z₀ := z₀) (q := (z, 0)) (Or.inr h)
  simpa [ratio] using div_self hd

private theorem ratio_one (z₀ z : Circle) :
    ratio z₀ (z, 1) = -((z / z₀ : Circle) : ℂ) := by
  simp [ratio]

private def certificateBand (k : ℕ) (z₀ : Circle) (n : ℕ) (q : Band) : ℂ :=
  if n < k then 1
  else if n = k then ratio z₀ q
  else if n = k + 1 then -((bondNull q.1 q.2 / z₀ : Circle) : ℂ)
  else -((1 / z₀ : Circle) : ℂ)

private def vertexCertificate (k : ℕ) (z₀ : Circle) (n : ℕ) (z : Circle) : ℂ :=
  if n ≤ k then 1
  else if n = k + 1 then -((z / z₀ : Circle) : ℂ)
  else -((1 / z₀ : Circle) : ℂ)

private theorem certificateBand_zero (k : ℕ) (z₀ : Circle) (n : ℕ) (z : Circle)
    (h : n = k → z ≠ z₀) :
    certificateBand k z₀ n (z, 0) = vertexCertificate k z₀ n (bond z) := by
  rcases lt_trichotomy n k with hn | rfl | hn
  · simp [certificateBand, vertexCertificate, hn, hn.le]
  · simp [certificateBand, vertexCertificate, ratio_zero (h rfl)]
  · simp [certificateBand, vertexCertificate, not_lt.mpr hn.le, hn.ne',
      not_le.mpr hn, bondNull_zero]

private theorem certificateBand_one (k : ℕ) (z₀ : Circle) (n : ℕ) (z : Circle) :
    certificateBand k z₀ n (z, 1) = vertexCertificate k z₀ (n + 1) z := by
  rcases lt_trichotomy n k with hn | rfl | hn
  · have hl : n + 1 ≤ k := by omega
    simp [certificateBand, vertexCertificate, hn, hl]
  · simp [certificateBand, vertexCertificate, ratio_one]
  · have hl : ¬ n + 1 ≤ k := by omega
    have he : n + 1 ≠ k + 1 := by omega
    simp [certificateBand, vertexCertificate, not_lt.mpr hn.le, hn.ne',
      hl, he, bondNull_one]

private theorem not_circle_contraction (K : C(I × Circle, Circle)) (a : Circle)
    (h₀ : ∀ z, K (0, z) = a) (h₁ : ∀ z, K (1, z) = z) : False := by
  obtain ⟨x, hx⟩ := Circle.exp_surjective a
  let c : C(Circle, ℝ) := ContinuousMap.const _ x
  have hc (z : Circle) : K (0, z) = Circle.exp (c z) := (h₀ z).trans hx.symm
  let L := Circle.isCoveringMap_exp.liftHomotopy K c hc
  let S : C(Circle, ℝ) :=
    ⟨fun z ↦ L (1, z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hS (z : Circle) : Circle.exp (S z) = z :=
    (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K c hc) (1, z)).trans (h₁ z)
  let w : C(I, ℝ) := ⟨fun r ↦ 2 * Real.pi * (r : ℝ), continuous_const.mul continuous_subtype_val⟩
  let e : C(I, Circle) := Circle.exp.comp w
  have he₀ : e 0 = 1 := by simp [e, w, Circle.exp_zero]
  have he₁ : e 1 = 1 := by simpa [e, w] using Circle.exp_two_pi_mul_int 1
  let A := S.comp e
  let B : C(I, ℝ) := ⟨fun r ↦ w r + S 1, w.continuous.add continuous_const⟩
  have hstart : e 0 = Circle.exp (S 1) := he₀.trans (hS 1).symm
  have hA : A = Circle.isCoveringMap_exp.liftPath e (S 1) hstart := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' hstart).mpr
    exact ⟨funext fun r ↦ hS (e r), by simp [A, he₀]⟩
  have hB : B = Circle.isCoveringMap_exp.liftPath e (S 1) hstart := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' hstart).mpr
    constructor
    · funext r
      change Circle.exp (w r + S 1) = Circle.exp (w r)
      rw [Circle.exp_add, hS, mul_one]
    · simp [B, w]
  have hend := congrArg (fun F : C(I, ℝ) ↦ F 1) (hA.trans hB.symm)
  simp [A, B, he₁, w] at hend

private theorem puncture_certificate (n : ℕ) (p : Circle) :
    ∃ z₀ : Circle, ∃ F : C(↥(({vertex n p} : Set Telescope)ᶜ), Circle),
      ∀ (z : Circle) (h : vertex (n + 1) z ∈ ({vertex n p} : Set Telescope)ᶜ),
        F ⟨vertex (n + 1) z, h⟩ = -(z / z₀) := by
  obtain ⟨z₀, hz₀⟩ := bond_surjective p
  let U := ({vertex n p} : Set Telescope)ᶜ
  let a := -((1 / z₀ : Circle) : ℂ)
  let f := fromBands a (certificateBand n z₀)
  have hnot (q : Band) (h : pointAt n q.1 q.2 ∈ U) :
      q.2 ≠ 0 ∨ q.1 ≠ z₀ := by
    by_contra! h'
    exact h (by simp [h'.1, h'.2, pointAt_zero, hz₀])
  have hf : ContinuousOn f (param ⁻¹' U) := by
    apply continuousOn_fromBands
    · intro m
      change ContinuousOn (fun q : Band ↦ certificateBand n z₀ m q) _
      by_cases hm : m < n
      · simpa [certificateBand, hm] using
          (continuousOn_const : ContinuousOn (fun _ : Band ↦ (1 : ℂ)) _)
      · by_cases he : m = n
        · subst m
          simp only [certificateBand, lt_self_iff_false, if_false, if_true]
          have ha : Continuous (fun q : Band ↦ (((1 - (q.2 : ℝ)) : ℝ) : ℂ)) := by
            have h : Continuous (fun q : Band ↦ (q.2 : ℝ)) :=
              continuous_subtype_val.comp continuous_snd
            fun_prop
          have hv : Continuous (fun q : Band ↦ ((q.1 / z₀ : Circle) : ℂ)) :=
            continuous_subtype_val.comp (continuous_fst.div_const z₀)
          exact (ha.sub hv).continuousOn.div₀
            (continuous_const.sub (ha.mul hv)).continuousOn (fun q h ↦ ratio_den_ne (hnot q h))
        · by_cases hnext : m = n + 1
          · simp only [certificateBand, if_neg hm, if_neg he, if_pos hnext]
            exact (continuous_subtype_val.comp (continuous_bondNull.div_const z₀)).neg.continuousOn
          · simp [certificateBand, hm, he, hnext, continuousOn_const]
    · intro V hV
      filter_upwards [eventually_gt_atTop (n + 1)] with m hm q
      have h₁ : ¬ m < n := by omega
      have h₂ : m ≠ n := by omega
      have h₃ : m ≠ n + 1 := by omega
      simpa [certificateBand, h₁, h₂, h₃, a] using mem_of_mem_nhds hV
  obtain ⟨F, hF⟩ := descend_on (s := U) isClosed_singleton.isOpen_compl hf
    (fun {_ _} hp he ↦ band_values_agree (a := a) (s := U) (f := certificateBand n z₀)
      (v := vertexCertificate n z₀)
      (fun m z h ↦ certificateBand_zero n z₀ m z (by
        rintro rfl rfl
        exact h (by simp [pointAt_zero, hz₀])))
      (fun m z _ ↦ certificateBand_one n z₀ m z) hp he)
  have hnorm (x : U) : ‖F x‖ = 1 := by
    obtain ⟨⟨m, q⟩, hm⟩ := param_surjective x.1
    have hmem : param (m, q) ∈ U := hm.symm ▸ x.2
    have heq : F x = f (m, q) := by
      rw [← hF (m, q) hmem]
      congr 1
      exact Subtype.ext hm.symm
    rw [heq]
    refine OnePoint.rec ?_ (fun m ↦ ?_) m hmem
    · intro _
      change ‖a‖ = 1
      simp [a, Circle.norm_coe]
    · intro h
      change ‖certificateBand n z₀ m q‖ = 1
      unfold certificateBand
      split_ifs with h₁ h₂ h₃
      · exact norm_one
      · subst m
        exact ratio_norm (hnot q h)
      · rw [norm_neg, Circle.norm_coe]
      · rw [norm_neg, Circle.norm_coe]
  let G : C(U, Circle) :=
    ⟨fun x ↦ ⟨F x, mem_sphere_zero_iff_norm.mpr (hnorm x)⟩, F.continuous.subtype_mk _⟩
  refine ⟨z₀, G, fun z h ↦ Circle.ext ?_⟩
  have hh : param ((n : OnePoint ℕ), (z, (1 : I))) ∈ U := by
    change pointAt n z 1 ∈ U
    rwa [pointAt_one]
  change F ⟨vertex (n + 1) z, h⟩ = _
  have H : (⟨vertex (n + 1) z, h⟩ : U) =
      ⟨param ((n : OnePoint ℕ), (z, (1 : I))), hh⟩ :=
    Subtype.ext (pointAt_one n z).symm
  rw [H, hF]
  change certificateBand n z₀ n (z, 1) = _
  rw [certificateBand_one]
  simp [vertexCertificate]

private theorem propagate_downward {U : Set Telescope} (K : C(U × I, U))
    (a : U) (h₀ : ∀ x, K (x, 0) = x) (h₁ : ∀ x, K (x, 1) = a)
    {n : ℕ} (h : ∀ z, vertex (n + 1) z ∈ U) :
    ∀ p, vertex n p ∈ U := by
  intro p
  by_contra hp
  obtain ⟨z₀, F, hF⟩ := puncture_certificate n p
  let W := ({vertex n p} : Set Telescope)ᶜ
  let j : C(U, W) := ⟨fun x ↦ ⟨x, fun he ↦ hp (he ▸ x.2)⟩,
    continuous_subtype_val.subtype_mk _⟩
  let v : C(Circle, U) := ⟨fun z ↦ ⟨vertex (n + 1) z, h z⟩,
    (continuous_vertex (n + 1)).subtype_mk _⟩
  let g : C(I × Circle, U) :=
    K.comp ⟨fun q ↦ (v q.2, unitInterval.symm q.1),
      (v.continuous.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst)⟩
  let L : C(I × Circle, Circle) :=
    ⟨fun q ↦ -(F (j (g q))) * z₀,
      ((F.continuous.comp (j.continuous.comp g.continuous)).neg.mul continuous_const)⟩
  have hg₀ (z : Circle) : g (0, z) = a := by
    change K (v z, unitInterval.symm 0) = a
    simpa only [unitInterval.symm_zero] using h₁ (v z)
  have hg₁ (z : Circle) : g (1, z) = v z := by
    change K (v z, unitInterval.symm 1) = v z
    simpa only [unitInterval.symm_one] using h₀ (v z)
  apply not_circle_contraction L (-(F (j a)) * z₀)
  · intro z
    change -(F (j (g (0, z)))) * z₀ = _
    rw [hg₀]
  · intro z
    change -(F (j (g (1, z)))) * z₀ = z
    rw [hg₁]
    have hz := hF z (j (v z)).2
    change F (j (v z)) = _ at hz
    rw [hz, neg_neg, div_mul_cancel]

private theorem eventually_pointAt_mem {U : Set Telescope} (hU : U ∈ 𝓝 infinity) :
    ∀ᶠ n : ℕ in atTop, ∀ q : Band, pointAt n q.1 q.2 ∈ U := by
  have hlim : Tendsto (fun q : ℕ × Band ↦ band q.1 q.2)
      (atTop ×ˢ (⊤ : Filter Band)) (𝓝 (0, 0)) := by
    apply Filter.Tendsto.prodMk_nhds
    · apply tendsto_def.mpr
      intro V hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
      have hweight : {n | weight n < ε} ∈ atTop :=
        tendsto_weight.eventually (gt_mem_nhds hε)
      refine mem_of_superset (Filter.prod_mem_prod hweight (by simp : univ ∈ (⊤ : Filter Band))) ?_
      rintro ⟨n, q⟩ h
      apply hball
      change (band n q).1 ∈ Metric.ball 0 ε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg ((weight_pos _).le.trans (height_band_lower n q))]
      exact (height_band_upper n q).trans_lt h.1
    · apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_def.mpr
      intro V hV
      refine mem_of_superset (Filter.prod_mem_prod (eventually_gt_atTop j)
        (by simp : univ ∈ (⊤ : Filter Band))) ?_
      rintro ⟨n, q⟩ h
      have h₁ : j < n := h.1
      have h₂ : j ≠ n + 1 := by omega
      change (band n q).2 j ∈ V
      simpa [band, h₁.ne, h₂] using mem_of_mem_nhds hV
  have hp : Tendsto (fun q : ℕ × Band ↦ pointAt q.1 q.2.1 q.2.2)
      (atTop ×ˢ (⊤ : Filter Band)) (𝓝 infinity) := by
    rw [nhds_subtype_eq_comap, tendsto_comap_iff]
    exact hlim
  have hh : {q : ℕ × Band | pointAt q.1 q.2.1 q.2.2 ∈ U} ∈
      atTop ×ˢ (⊤ : Filter Band) := hp.eventually hU
  obtain ⟨L, hL, W, hW, hsub⟩ := Filter.mem_prod_iff.mp hh
  filter_upwards [hL] with n hn q
  show (n, q) ∈ {q : ℕ × Band | pointAt q.1 q.2.1 q.2.2 ∈ U}
  exact hsub (show (n, q) ∈ L ×ˢ W from ⟨hn, Filter.mem_top_iff_forall.mp hW q⟩)

private def height (x : Telescope) : ℝ := x.val.1
private def valid : Set Telescope := {x | height x < 1}
private abbrev ExampleSpace := ↥valid

private theorem continuous_height : Continuous height := continuous_subtype_val.fst

private theorem open_valid : IsOpen valid := isOpen_lt continuous_height continuous_const

private def base : ExampleSpace := ⟨infinity, by norm_num [valid, height, infinity, param,
  parametrization, fromBands]⟩

private theorem no_contraction (U : Set Telescope) (ho : IsOpen U) (hinf : infinity ∈ U)
    (hproper : U ⊆ valid) (K : C(U × I, U))
    (a : U) (h₀ : ∀ x, K (x, 0) = x) (h₁ : ∀ x, K (x, 1) = a) : False := by
  have ha := eventually_pointAt_mem (ho.mem_nhds hinf)
  obtain ⟨n, hn⟩ := ha.exists
  have hvertex : ∀ z, vertex (n + 1) z ∈ U := fun z ↦ pointAt_one n z ▸ hn (z, 1)
  have hd : ∀ m : ℕ, (∀ z, vertex m z ∈ U) → ∀ z, vertex 0 z ∈ U := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih =>
      intro h
      exact ih (propagate_downward K a h₀ h₁ h)
  have he := hproper (hd (n + 1) hvertex 1)
  norm_num [valid, height, vertex, weight] at he

private theorem no_strong_data (φ : C(ExampleSpace, I)) (H : C(ExampleSpace × I, ExampleSpace))
    (h : OMA.S_mo_232269.IsNDRData ({base} : Set ExampleSpace) φ H)
    (hs : ∀ x t, φ x < 1 → φ (H (x, t)) < 1) : False := by
  rcases h with ⟨hφ, hzero, _, hend⟩
  let V : Set ExampleSpace := {x | φ x < 1}
  let U : Set Telescope := Subtype.val '' V
  have hoV : IsOpen V := isOpen_lt φ.continuous continuous_const
  have hoU : IsOpen U := open_valid.isOpenMap_subtype_val V hoV
  have hbase : φ base = 0 := by
    have h : base ∈ ({base} : Set ExampleSpace) := rfl
    rwa [hφ] at h
  have hbaseV : base ∈ V := by
    change φ base < 1
    simpa [hbase] using unitInterval.zero_lt_one
  let j : C(U, ExampleSpace) :=
    let hjv : ∀ (u : U), (u : Telescope) ∈ valid := fun u ↦ by
      obtain ⟨x, _, he⟩ := u.2
      exact he ▸ x.2
    ⟨fun u ↦ ⟨u, hjv u⟩, continuous_subtype_val.subtype_mk hjv⟩
  have hj (u : U) : j u ∈ V := by
    obtain ⟨x, hx, he⟩ := u.2
    rwa [show j u = x from Subtype.ext he.symm]
  let M : C(U × I, ExampleSpace) := H.comp ⟨fun q ↦ (j q.1, q.2),
    (j.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let K : C(U × I, U) :=
    ⟨fun q ↦ ⟨M q, ⟨M q, hs (j q.1) q.2 (hj q.1), rfl⟩⟩,
      (continuous_subtype_val.comp M.continuous).subtype_mk _⟩
  let a : U := ⟨base, ⟨base, hbaseV, rfl⟩⟩
  refine no_contraction U hoU a.2 (fun _ ⟨x, _, he⟩ ↦ he ▸ x.2) K a ?_ ?_
  · intro x
    apply Subtype.ext
    change (H (j x, 0)).val = (j x).val
    rw [hzero]
  · intro x
    apply Subtype.ext
    change (H (j x, 1)).val = base.val
    rw [mem_singleton_iff.mp (hend (j x) (hj x))]

private theorem height_infinity : height infinity = 0 := rfl

private theorem height_nonneg (x : Telescope) : 0 ≤ height x := by
  obtain ⟨⟨n, q⟩, rfl⟩ := param_surjective x
  induction n using OnePoint.rec with
  | infty => exact le_rfl
  | coe n => exact (weight_pos _).le.trans (height_band_lower n q)

private theorem height_eq_zero (x : Telescope) : height x = 0 ↔ x = infinity := by
  refine ⟨?_, fun h ↦ h.symm ▸ height_infinity⟩
  obtain ⟨⟨n, q⟩, rfl⟩ := param_surjective x
  induction n using OnePoint.rec with
  | infty => exact fun _ ↦ rfl
  | coe n =>
    exact fun h ↦ ((weight_pos _).trans_le (height_band_lower n q)).ne' h |>.elim

private def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

private theorem continuous_clip : Continuous clip := continuous_projIcc

private theorem clip_zero : clip 0 = 0 := projIcc_eq_zero.mpr le_rfl

private theorem clip_one : clip 1 = 1 := projIcc_eq_one.mpr le_rfl

private theorem clip_coe (t : I) : clip (t : ℝ) = t :=
  Set.projIcc_of_mem _ t.2

private abbrev Tail := {x : ExampleSpace // height x.val ≤ 1 / 4}

private def tailBase : Tail := ⟨base, by change height infinity ≤ _; rw [height_infinity]; norm_num⟩

private theorem clip_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (clip r : ℝ) = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩)

/- First move each band through the nullhomotopy of its lower attaching map. -/
private def delay (n : ℕ) (q : Band × I) : Telescope :=
  let r : ℝ := q.1.2
  let s : ℝ := q.2
  if r ≤ s / 2 then
    vertex n (bondNull q.1.1 (clip (min (4 * r) (2 * s - 4 * r))))
  else
    pointAt n q.1.1 (clip ((r - s / 2) / (1 - s / 2)))

private theorem continuous_delay (n : ℕ) : Continuous (delay n) := by
  have hr : Continuous (fun q : Band × I ↦ (q.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous (fun q : Band × I ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hz : Continuous (fun q : Band × I ↦ q.1.1) := continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : Band × I ↦ (q.2 : ℝ) / 2) := hs.div_const _
  have hden : ∀ q : Band × I, 1 - (q.2 : ℝ) / 2 ≠ 0 := fun q ↦ by
    have := q.2.2.2
    linarith
  unfold delay
  dsimp only
  refine ((continuous_vertex n).comp (continuous_bondNull.comp
    (hz.prodMk (continuous_clip.comp ((continuous_const.mul hr).min
      ((continuous_const.mul hs).sub (continuous_const.mul hr))))))).if_le
    ((continuous_pointAt n).comp (hz.prodMk (continuous_clip.comp
      ((hr.sub ht).div (continuous_const.sub ht) hden)))) hr ht ?_
  intro q h
  change (q.1.2 : ℝ) = (q.2 : ℝ) / 2 at h
  change vertex n (bondNull q.1.1 (clip
    (min (4 * (q.1.2 : ℝ)) (2 * (q.2 : ℝ) - 4 * (q.1.2 : ℝ))))) =
    pointAt n q.1.1 (clip (((q.1.2 : ℝ) - (q.2 : ℝ) / 2) / (1 - (q.2 : ℝ) / 2)))
  rw [h]
  have hs0 : 0 ≤ (q.2 : ℝ) := q.2.2.1
  have ha : 2 * (q.2 : ℝ) - 4 * ((q.2 : ℝ) / 2) = 0 := by ring
  rw [ha, min_eq_right (by positivity), sub_self, zero_div, clip_zero,
    bondNull_zero, pointAt_zero]

private theorem delay_zero (n : ℕ) (z : Circle) (s : I) :
    delay n ((z, 0), s) = vertex n (bond z) := by
  have hs : 0 ≤ (s : ℝ) := s.2.1
  simp [delay, show (0 : ℝ) ≤ (s : ℝ) / 2 by positivity, clip_zero, bondNull_zero,
    min_eq_left (show 0 ≤ 2 * (s : ℝ) by positivity)]

private theorem delay_one (n : ℕ) (z : Circle) (s : I) :
    delay n ((z, 1), s) = vertex (n + 1) z := by
  have hs := s.2.2
  simp [delay, show ¬ (1 : ℝ) ≤ (s : ℝ) / 2 by linarith,
    div_self (show 1 - (s : ℝ) / 2 ≠ 0 by linarith), clip_one, pointAt_one]

private theorem delay_start (n : ℕ) (q : Band) : delay n (q, 0) = pointAt n q.1 q.2 := by
  rcases q with ⟨z, r⟩
  by_cases hr : r = 0
  · subst r
    simp [delay_zero, pointAt_zero]
  · have hp : 0 < (r : ℝ) :=
      lt_of_le_of_ne r.2.1 (fun h ↦ hr (Subtype.ext h.symm))
    simp [delay, not_le.mpr hp, clip_coe]

private def normalizeCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)])⟩

private theorem normalizeCircle_coe {w : ℂ} (hw : w ≠ 0) :
    (normalizeCircle w : ℂ) = w / (‖w‖ : ℂ) := by
  simp [normalizeCircle, hw]

private theorem continuousOn_normalizeCircle :
    ContinuousOn normalizeCircle {w : ℂ | w ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_induced_rng.mpr
  change Continuous (fun w : {w : ℂ | w ≠ 0} ↦ (normalizeCircle w : ℂ))
  have he : (fun w : {w : ℂ | w ≠ 0} ↦ (normalizeCircle w : ℂ)) =
      fun w : {w : ℂ | w ≠ 0} ↦ (w : ℂ) / (‖(w : ℂ)‖ : ℂ) := by
    funext w
    exact normalizeCircle_coe w.2
  rw [he]
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp
    continuous_subtype_val.norm) (fun w ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.2))

private theorem norm_radial (a : ℝ) (z : Circle) (ha : 0 ≤ a) :
    ‖(a : ℂ) * (z : ℂ)‖ = a := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

private theorem normalizeCircle_radial (a : ℝ) (z : Circle) (ha : 0 < a) :
    normalizeCircle ((a : ℂ) * (z : ℂ)) = z := by
  have hn := norm_radial a z ha.le
  have hne : (a : ℂ) * (z : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact ha.ne'
  apply Circle.ext
  rw [normalizeCircle_coe hne, hn, mul_comm, mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr ha.ne')]

/- Fill the upper circle by the band and the nullhomotopy of its attaching map. -/
private def diskMap (n : ℕ) (w : ℂ) : Telescope :=
  if ‖w‖ ≤ 1 / 3 then vertex n (Circle.exp (3 * Real.pi * (‖w‖ - w.re)))
  else pointAt n (normalizeCircle w) (clip ((3 * ‖w‖ - 1) / 2))

private theorem continuous_diskMap (n : ℕ) : Continuous (diskMap n) := by
  have hb : Continuous (fun w : ℂ ↦ clip ((3 * ‖w‖ - 1) / 2)) :=
    continuous_clip.comp (((continuous_const.mul continuous_norm).sub continuous_const).div_const _)
  have ha : ContinuousOn normalizeCircle {w : ℂ | 1 / 3 ≤ ‖w‖} := by
    apply continuousOn_normalizeCircle.mono
    intro w hw hzero
    change w = 0 at hzero
    subst w
    change (1 / 3 : ℝ) ≤ ‖(0 : ℂ)‖ at hw
    norm_num at hw
  unfold diskMap
  refine continuous_if_le continuous_norm continuous_const ?_ ?_ ?_
  · refine ((continuous_vertex n).comp (Circle.exp.continuous.comp ?_)).continuousOn
    exact continuous_const.mul (continuous_norm.sub Complex.continuous_re)
  · have hpair : ContinuousOn
        (fun w : ℂ ↦ (normalizeCircle w, clip ((3 * ‖w‖ - 1) / 2)))
        {w : ℂ | 1 / 3 ≤ ‖w‖} := ha.prodMk hb.continuousOn
    change ContinuousOn ((fun q : Band ↦ pointAt n q.1 q.2) ∘
      (fun w : ℂ ↦ (normalizeCircle w, clip ((3 * ‖w‖ - 1) / 2)))) _
    exact (continuous_pointAt n).comp_continuousOn hpair
  · intro w hw
    rw [show (3 * ‖w‖ - 1) / 2 = 0 by linarith, clip_zero, pointAt_zero]
    have hp : 0 < ‖w‖ := by linarith
    have hne := norm_pos_iff.mp hp
    apply congrArg (vertex n)
    unfold bond angle
    apply congrArg Circle.exp
    rw [normalizeCircle_coe hne, Complex.div_ofReal_re, hw]
    ring

private theorem diskMap_zero (n : ℕ) : diskMap n 0 = vertex n 1 := by
  norm_num [diskMap, Circle.exp_zero]

private theorem diskMap_unit (n : ℕ) (z : Circle) : diskMap n z = vertex (n + 1) z := by
  have hn : normalizeCircle (z : ℂ) = z := by simpa using normalizeCircle_radial 1 z zero_lt_one
  norm_num [diskMap, Circle.norm_coe, hn, clip_one, pointAt_one]

private def straighten (w : ℂ) (s : I) : ℂ :=
  ((1 - (s : ℝ) : ℝ) : ℂ) * w + ((s : ℝ) : ℂ) * (‖w‖ : ℂ)

private theorem continuous_straighten :
    Continuous (fun q : ℂ × I ↦ straighten q.1 q.2) := by
  have hs : Continuous (fun q : ℂ × I ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  unfold straighten
  fun_prop

private theorem straighten_start (w : ℂ) : straighten w 0 = w := by simp [straighten]

private theorem straighten_finish (w : ℂ) : straighten w 1 = (‖w‖ : ℂ) := by simp [straighten]

private theorem straighten_zero (s : I) : straighten 0 s = 0 := by simp [straighten]

private theorem straighten_one (s : I) : straighten 1 s = 1 := by
  simp [straighten, Complex.ofReal_sub]

private def deform (n : ℕ) (q : Band × I) : Telescope :=
  let r : ℝ := q.1.2
  if r ≤ 1 / 4 then
    diskMap (n - 1) (straighten (bondNull q.1.1 (clip (4 * r))) q.2)
  else
    diskMap n (straighten ((((4 * r - 1) / 3 : ℝ) : ℂ) * (q.1.1 : ℂ)) q.2)

private theorem continuous_deform (n : ℕ) (hn : 0 < n) : Continuous (deform n) := by
  have hr : Continuous (fun q : Band × I ↦ (q.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hz : Continuous (fun q : Band × I ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hzr : Continuous (fun q : Band × I ↦ (q.1.1 : ℂ)) := continuous_subtype_val.comp hz
  have h₁ : Continuous (fun q : Band × I ↦ (bondNull q.1.1 (clip (4 * (q.1.2 : ℝ))) : ℂ)) :=
    continuous_subtype_val.comp (continuous_bondNull.comp
      (hz.prodMk (continuous_clip.comp (continuous_const.mul hr))))
  have h₂ : Continuous (fun q : Band × I ↦
      ((((4 * (q.1.2 : ℝ) - 1) / 3 : ℝ) : ℂ) * (q.1.1 : ℂ))) :=
    (Complex.continuous_ofReal.comp (((continuous_const.mul hr).sub continuous_const).div_const
      _)).mul hzr
  unfold deform
  dsimp only
  refine ((continuous_diskMap _).comp (continuous_straighten.comp (h₁.prodMk continuous_snd))).if_le
    ((continuous_diskMap _).comp (continuous_straighten.comp (h₂.prodMk continuous_snd)))
    hr continuous_const ?_
  intro q h
  change (q.1.2 : ℝ) = 1 / 4 at h
  change diskMap (n - 1) (straighten (bondNull q.1.1 (clip (4 * (q.1.2 : ℝ)))) q.2) =
    diskMap n (straighten ((((4 * (q.1.2 : ℝ) - 1) / 3 : ℝ) : ℂ) * (q.1.1 : ℂ)) q.2)
  rw [h, show 4 * (1 / 4 : ℝ) = 1 by norm_num, clip_one, bondNull_one, Circle.coe_one,
    straighten_one, ← Circle.coe_one, diskMap_unit, show n - 1 + 1 = n by omega]
  rw [show (1 - 1 : ℝ) / 3 = 0 by ring, Complex.ofReal_zero, zero_mul,
    straighten_zero, diskMap_zero]

private theorem deform_zero (n : ℕ) (z : Circle) (s : I) :
    deform n ((z, 0), s) = diskMap (n - 1) (straighten (bond z) s) := by
  norm_num [deform, clip_zero, bondNull_zero]

private theorem deform_one (n : ℕ) (z : Circle) (s : I) :
    deform n ((z, 1), s) = diskMap n (straighten z s) := by
  norm_num [deform]

private theorem pointAt_height_le (n : ℕ) (q : Band) :
    height (pointAt n q.1 q.2) ≤ weight n := height_band_upper n q

private theorem pointAt_valid (n : ℕ) (hn : 0 < n) (q : Band) :
    pointAt n q.1 q.2 ∈ valid :=
  (pointAt_height_le n q).trans_lt (weight_strictAnti hn)

private def tailPoint (n : ℕ) (q : Band) : Tail :=
  ⟨⟨pointAt (n + 2) q.1 q.2, pointAt_valid _ (by omega) q⟩,
    (pointAt_height_le _ q).trans (by
      change weight (n + 2) ≤ 1 / 4
      rw [show (1 / 4 : ℝ) = weight 2 by norm_num [weight]]
      exact weight_strictAnti.antitone (by omega))⟩

private def tailParam : Parameters → Tail := fromBands tailBase tailPoint

private theorem continuous_tailParam : Continuous tailParam := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  have he : (fun q ↦ ((tailParam q).val.val)) =
      fromBands infinity (fun n (q : Band) ↦ pointAt (n + 2) q.1 q.2) := by
    funext q
    rcases q with ⟨n, q⟩
    induction n using OnePoint.rec <;> rfl
  change Continuous (fun q ↦ (tailParam q).val.val)
  rw [he]
  refine continuous_fromBands (fun n ↦ continuous_pointAt (n + 2)) ?_
  intro V hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pointAt_mem hV)
  filter_upwards [eventually_ge_atTop N] with n hn q
  exact hN _ (by omega) q

private theorem tailParam_surjective : Function.Surjective tailParam := by
  intro x
  obtain ⟨⟨n, q⟩, hx⟩ := param_surjective x.val.val
  induction n using OnePoint.rec with
  | infty =>
    refine ⟨(∞, q), ?_⟩
    exact Subtype.ext (Subtype.ext hx)
  | coe n =>
    change pointAt n q.1 q.2 = x.val.val at hx
    have hheight : height (pointAt n q.1 q.2) ≤ weight 2 := by
      rw [hx]
      rw [show weight 2 = (1 / 4 : ℝ) by norm_num [weight]]
      exact x.2
    by_cases hn : 2 ≤ n
    · refine ⟨((n - 2 : ℕ), q), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change pointAt (n - 2 + 2) q.1 q.2 = x.val.val
      rwa [Nat.sub_add_cancel hn]
    · have hl := height_band_lower n q
      change weight (n + 1) ≤ height (pointAt n q.1 q.2) at hl
      have hno : n ≠ 0 := by
        rintro rfl
        exact (not_le_of_gt (weight_strictAnti (by decide : 1 < 2))) (hl.trans hheight)
      have he : n = 1 := by omega
      subst n
      have hr : q.2 = 1 := height_eq_lower (le_antisymm hheight hl)
      obtain ⟨w, hw⟩ := bond_surjective q.1
      refine ⟨((0 : ℕ), (w, 0)), Subtype.ext (Subtype.ext ?_)⟩
      change pointAt 2 w 0 = x.val.val
      rw [← hx, hr, pointAt_zero, pointAt_one, hw]

private theorem tail_values_agree {Z : Type*} {a : Z}
    {f : ℕ → Band → Z} {v : ℕ → Circle → Z}
    (hzero : ∀ n z, f n (z, 0) = v n (bond z))
    (hone : ∀ n z, f n (z, 1) = v (n + 1) z)
    {p q : Parameters} (he : tailParam p = tailParam q) :
    fromBands a (fun n ↦ f (n + 2)) p = fromBands a (fun n ↦ f (n + 2)) q := by
  let liftParam : Parameters → Parameters := fun p ↦
    (p.1.elim ∞ (fun n ↦ ((n + 2 : ℕ) : OnePoint ℕ)), p.2)
  have hv (p : Parameters) : (tailParam p).val.val = param (liftParam p) := by
    rcases p with ⟨n, z⟩
    induction n using OnePoint.rec <;> rfl
  have hF (p : Parameters) : fromBands a (fun n ↦ f (n + 2)) p = fromBands a f (liftParam p) := by
    rcases p with ⟨n, z⟩
    induction n using OnePoint.rec <;> rfl
  rw [hF, hF]
  apply band_values_agree (s := univ) (v := v) (fun n z _ ↦ hzero n z)
    (fun n z _ ↦ hone n z) trivial
  rw [← hv, ← hv, he]

private theorem descend_tail {Z : Type*} [TopologicalSpace Z] {a : Z}
    {f : ℕ → Band × I → Z} {v : ℕ → Circle → I → Z}
    (hc : ∀ n, Continuous (f (n + 2)))
    (ht : ∀ V ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, ∀ q, f (n + 2) q ∈ V)
    (hzero : ∀ n z t, f n ((z, 0), t) = v n (bond z) t)
    (hone : ∀ n z t, f n ((z, 1), t) = v (n + 1) z t) :
    ∃ F : C(Tail × I, Z), (∀ t, F (tailBase, t) = a) ∧
      (∀ n q t, F (tailPoint n q, t) = f (n + 2) (q, t)) := by
  classical
  let p : Parameters × I → Tail × I := Prod.map tailParam id
  have hp : IsQuotientMap p := IsQuotientMap.of_surjective_continuous
    (tailParam_surjective.prodMap Function.surjective_id)
    (continuous_tailParam.prodMap continuous_id)
  let g : Parameters × I → Z := fun q ↦ fromBands a (fun n ↦ f (n + 2))
    (q.1.1, (q.1.2, q.2))
  have hg : Continuous g := (continuous_fromBands hc ht).comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have he (x y : Parameters × I) (h : p x = p y) : g x = g y := by
    rcases x with ⟨x, s⟩
    rcases y with ⟨y, t⟩
    have hst : s = t := congrArg Prod.snd h
    subst t
    exact tail_values_agree (f := fun n q ↦ f n (q, s)) (v := fun n z ↦ v n z s)
      (fun n z ↦ hzero n z s) (fun n z ↦ hone n z s) (congrArg Prod.fst h)
  let F : Tail × I → Z := fun x ↦ g (hp.surjective x).choose
  have hF (x : Parameters × I) : F (p x) = g x :=
    he _ _ (hp.surjective (p x)).choose_spec
  have hFc : Continuous F := hp.continuous_iff.mpr (show Continuous (F ∘ p) from by
    have heq : F ∘ p = g := funext hF
    rwa [heq])
  refine ⟨⟨F, hFc⟩, fun t ↦ ?_, fun n q t ↦ ?_⟩
  · exact hF ((∞, (1, 0)), t)
  · exact hF (((n : OnePoint ℕ), q), t)

/- The points with circle coordinate 1 form an arc through the vertices to infinity. -/
private def spineParam : OnePoint ℕ × I → Telescope :=
  fromBands infinity (fun n r ↦ pointAt n 1 r)

private abbrev Spine := Set.range spineParam

private theorem continuous_spineParam : Continuous spineParam := by
  refine continuous_fromBands (fun n ↦
    (continuous_pointAt n).comp (continuous_const.prodMk continuous_id)) ?_
  intro V hV
  filter_upwards [eventually_pointAt_mem hV] with n hn r
  exact hn (1, r)

private theorem height_le_one (x : Telescope) : height x ≤ 1 := by
  obtain ⟨⟨n, q⟩, rfl⟩ := param_surjective x
  induction n using OnePoint.rec with
  | infty => exact zero_le_one
  | coe n =>
    exact (height_band_upper n q).trans (weight_strictAnti.antitone (Nat.zero_le n))

private def spineHeight (x : Spine) : I :=
  ⟨height x.val, height_nonneg _, height_le_one _⟩

private theorem spineHeight_bijective : Function.Bijective spineHeight := by
  constructor
  · rintro ⟨x, ⟨⟨n, r⟩, rfl⟩⟩ ⟨y, ⟨⟨m, s⟩, rfl⟩⟩ h
    apply Subtype.ext
    have hh : height (spineParam (n, r)) = height (spineParam (m, s)) :=
      congrArg Subtype.val h
    induction n using OnePoint.rec with
    | infty => exact ((height_eq_zero _).mp hh.symm).symm
    | coe n =>
      induction m using OnePoint.rec with
      | infty => exact (height_eq_zero _).mp hh
      | coe m =>
        change (band n (1, r)).1 = (band m (1, s)).1 at hh
        change pointAt n 1 r = pointAt m 1 s
        have hadj (a b : ℕ) (t u : I) (hlt : a < b)
            (he : (band a (1, t)).1 = (band b (1, u)).1) :
            pointAt a 1 t = pointAt b 1 u := by
          have hl := height_band_lower a (1, t)
          have hu := height_band_upper b (1, u)
          have hle : weight (a + 1) ≤ weight b := hl.trans (he.le.trans hu)
          have hab : b = a + 1 := by
            by_contra! hn
            exact (not_le_of_gt (weight_strictAnti (show a + 1 < b by omega))) hle
          subst b
          have ht := height_eq_lower (q := (1, t)) (by linarith)
          have hu' := height_eq_upper (q := (1, u)) (by linarith)
          change t = 1 at ht
          change u = 0 at hu'
          rw [ht, hu', pointAt_one, pointAt_zero, bond_one]
        rcases lt_trichotomy n m with hn | rfl | hm
        · exact hadj n m r s hn hh
        · have hgap := (weight_strictAnti (Nat.lt_succ_self n)).ne
          change (1 - (r : ℝ)) * weight n + (r : ℝ) * weight (n + 1) =
            (1 - (s : ℝ)) * weight n + (s : ℝ) * weight (n + 1) at hh
          have hr : ((r : ℝ) - (s : ℝ)) * (weight (n + 1) - weight n) = 0 := by nlinarith
          have ht : r = s := Subtype.ext (sub_eq_zero.mp
            ((mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hgap)))
          rw [ht]
        · exact (hadj m n s r hm hh.symm).symm
  · intro t
    by_cases ht : t = 0
    · subst t
      exact ⟨⟨infinity, ⟨(∞, 0), rfl⟩⟩, rfl⟩
    · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
        (fun h ↦ ht (Subtype.ext h.symm))
      have hex : ∃ n, weight (n + 1) ≤ (t : ℝ) := by
        obtain ⟨n, hn⟩ := (tendsto_weight.eventually (gt_mem_nhds hpos)).exists
        exact ⟨n, (weight_strictAnti (Nat.lt_succ_self n)).le.trans hn.le⟩
      let n := Nat.find hex
      have hn : weight (n + 1) ≤ (t : ℝ) := Nat.find_spec hex
      have hn' : (t : ℝ) ≤ weight n := by
        cases h : n with
        | zero => simpa [h, weight] using t.2.2
        | succ k =>
          have hk : k < Nat.find hex := by change k < n; omega
          exact (lt_of_not_ge (Nat.find_min hex hk)).le
      have hdiff := sub_pos.mpr (weight_strictAnti (Nat.lt_succ_self n))
      let r : I := ⟨(weight n - (t : ℝ)) / (weight n - weight (n + 1)),
        div_nonneg (sub_nonneg.mpr hn') hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩
      refine ⟨⟨pointAt n 1 r, ⟨(n, r), rfl⟩⟩, Subtype.ext ?_⟩
      change (1 - (r : ℝ)) * weight n + (r : ℝ) * weight (n + 1) = (t : ℝ)
      dsimp [r]
      field_simp
      <;> ring

private def spineHomeo : Spine ≃ₜ I := by
  letI : CompactSpace Spine := isCompact_iff_compactSpace.mp
    (isCompact_range continuous_spineParam)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective spineHeight spineHeight_bijective)
    ((continuous_height.comp continuous_subtype_val).subtype_mk _)

private theorem spineHomeo_height (x : Spine) : (spineHomeo x : ℝ) = height x.val := rfl

private def spineContract (x : Spine) (t : I) : Telescope :=
  (spineHomeo.symm (clip ((1 - (t : ℝ)) * height x.val))).val

private theorem continuous_spineContract :
    Continuous (fun q : Spine × I ↦ spineContract q.1 q.2) := by
  have ht : Continuous (fun q : Spine × I ↦ (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun q : Spine × I ↦ height q.1.val) :=
    continuous_height.comp (continuous_subtype_val.comp continuous_fst)
  exact continuous_subtype_val.comp (spineHomeo.symm.continuous.comp
    (continuous_clip.comp ((continuous_const.sub ht).mul hx)))

private theorem spineContract_start (x : Spine) : spineContract x 0 = x.val := by
  unfold spineContract
  simp only [Set.Icc.coe_zero, sub_zero, one_mul]
  change (spineHomeo.symm (clip (spineHomeo x : ℝ))).val = x.val
  rw [clip_coe, spineHomeo.symm_apply_apply]

private theorem spineContract_height_le (x : Spine) (t : I) :
    height (spineContract x t) ≤ height x.val := by
  unfold spineContract
  rw [← spineHomeo_height, spineHomeo.apply_symm_apply]
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hle : (1 - (t : ℝ)) * height x.val ≤ height x.val := by
    rw [sub_mul, one_mul]
    exact sub_le_self _ (mul_nonneg t.2.1 (height_nonneg _))
  rwa [clip_mem (mul_nonneg ht (height_nonneg _)) (hle.trans (height_le_one _))]

private theorem spineContract_finish (x : Spine) : spineContract x 1 = infinity := by
  apply (height_eq_zero _).mp
  unfold spineContract
  rw [← spineHomeo_height, spineHomeo.apply_symm_apply]
  simp [clip_zero]

private theorem spineContract_fixed (x : Spine) (hx : x.val = infinity) (t : I) :
    spineContract x t = infinity :=
  (height_eq_zero _).mp (le_antisymm ((spineContract_height_le x t).trans_eq
    (hx.symm ▸ height_infinity)) (height_nonneg _))

private theorem deform_start (n : ℕ) (hn : 0 < n) (z : Circle) (r : I) :
    deform n ((z, r), 0) = delay n ((z, r), 1) := by
  have hr := r.2.1
  have hr' := r.2.2
  simp only [deform, delay, Set.Icc.coe_one, straighten_start]
  by_cases h : (r : ℝ) ≤ 1 / 4
  · rw [if_pos h, if_pos (by linarith : (r : ℝ) ≤ 1 / 2),
      diskMap_unit, show n - 1 + 1 = n by omega]
    rw [min_eq_left (by linarith)]
  · rw [if_neg h]
    let a : ℝ := (4 * (r : ℝ) - 1) / 3
    have ha : 0 < a := by dsimp [a]; linarith
    change diskMap n ((a : ℂ) * (z : ℂ)) = _
    rw [diskMap, norm_radial a z ha.le]
    by_cases h' : (r : ℝ) ≤ 1 / 2
    · have hale : a ≤ 1 / 3 := by dsimp [a]; linarith
      rw [if_pos hale, if_pos h', min_eq_right (by linarith)]
      have hmin0 : 0 ≤ 2 * 1 - 4 * (r : ℝ) := by linarith
      have hmin1 : 2 * 1 - 4 * (r : ℝ) ≤ 1 := by linarith
      unfold bondNull angle
      rw [clip_mem hmin0 hmin1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 2
      dsimp [a]
      ring
    · have hale : ¬ a ≤ 1 / 3 := by dsimp [a]; linarith
      rw [if_neg hale, if_neg h', normalizeCircle_radial a z ha]
      congr 2
      dsimp [a]
      ring

private theorem vertex_given_band (n : ℕ) (z : Circle) :
    ∃ q : Band, pointAt n q.1 q.2 = vertex n z := by
  obtain ⟨w, hw⟩ := bond_surjective z
  exact ⟨(w, 0), (pointAt_zero n w).trans (congrArg (vertex n) hw)⟩

private theorem delay_given_band (n : ℕ) (q : Band × I) :
    ∃ p : Band, pointAt n p.1 p.2 = delay n q := by
  unfold delay
  dsimp only
  split
  · exact vertex_given_band _ _
  · exact ⟨(q.1.1, clip (((q.1.2 : ℝ) - (q.2 : ℝ) / 2) /
      (1 - (q.2 : ℝ) / 2))), rfl⟩

private theorem diskMap_given_band (n : ℕ) (w : ℂ) :
    ∃ p : Band, pointAt n p.1 p.2 = diskMap n w := by
  unfold diskMap
  split
  · exact vertex_given_band _ _
  · exact ⟨(normalizeCircle w, clip ((3 * ‖w‖ - 1) / 2)), rfl⟩

private theorem deform_given_band (n : ℕ) (q : Band × I) :
    (∃ p : Band, pointAt (n - 1) p.1 p.2 = deform n q) ∨
      (∃ p : Band, pointAt n p.1 p.2 = deform n q) := by
  unfold deform
  dsimp only
  split
  · exact Or.inl (diskMap_given_band _ _)
  · exact Or.inr (diskMap_given_band _ _)

private theorem diskMap_real_in_spine (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    diskMap n (a : ℂ) ∈ (Set.range spineParam) := by
  have h := norm_radial a (1 : Circle) ha
  simp only [Circle.coe_one, mul_one] at h
  rw [diskMap, h, Complex.ofReal_re, sub_self, mul_zero, Circle.exp_zero]
  split_ifs with hl
  · exact ⟨(n, 0), (pointAt_zero n 1).trans (congrArg (vertex n) bond_one)⟩
  · have hp : 0 < a := by linarith
    have hz : normalizeCircle (a : ℂ) = 1 := by simpa using normalizeCircle_radial a 1 hp
    rw [hz]
    exact ⟨(n, _), rfl⟩

private theorem deform_finish (n : ℕ) (q : Band) :
    deform n (q, 1) ∈ (Set.range spineParam) := by
  unfold deform
  dsimp only
  split <;> rw [straighten_finish] <;> exact diskMap_real_in_spine _ _ (norm_nonneg _)

private def spliceFun {D Z : Type*} (F G : D × I → Z) (q : D × I) : Z :=
  if (q.2 : ℝ) ≤ 1 / 2 then F (q.1, clip (2 * (q.2 : ℝ)))
  else G (q.1, clip (2 * (q.2 : ℝ) - 1))

private theorem continuous_spliceFun {D Z : Type*} [TopologicalSpace D]
    [TopologicalSpace Z] {F G : D × I → Z}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, F (x, 1) = G (x, 0)) :
    Continuous (spliceFun F G) := by
  have ht : Continuous (fun q : D × I ↦ (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  unfold spliceFun
  refine (hF.comp (continuous_fst.prodMk (continuous_clip.comp (continuous_const.mul ht)))).if_le
    (hG.comp (continuous_fst.prodMk (continuous_clip.comp
      ((continuous_const.mul ht).sub continuous_const)))) ht continuous_const ?_
  intro q hq
  change (q.2 : ℝ) = 1 / 2 at hq
  change F (q.1, clip (2 * (q.2 : ℝ))) = G (q.1, clip (2 * (q.2 : ℝ) - 1))
  rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, clip_zero, clip_one, h]

private theorem spliceFun_zero {D Z : Type*} (F G : D × I → Z) (x : D) :
    spliceFun F G (x, 0) = F (x, 0) := by norm_num [spliceFun, clip_zero]

private theorem spliceFun_one {D Z : Type*} (F G : D × I → Z) (x : D) :
    spliceFun F G (x, 1) = G (x, 1) := by norm_num [spliceFun, clip_one]

private theorem spliceFun_fixed {D Z : Type*} (F G : D × I → Z) {x : D} {y : Z}
    (hF : ∀ s, F (x, s) = y) (hG : ∀ s, G (x, s) = y) (t : I) :
    spliceFun F G (x, t) = y := by
  unfold spliceFun
  split
  · exact hF _
  · exact hG _

private theorem local_contraction :
    ∃ L : C(Tail × I, ExampleSpace), (∀ x : Tail, L (x, 0) = x.val) ∧
      (∀ t, L (tailBase, t) = base) ∧ (∀ x, L (x, 1) = base) := by
  obtain ⟨F, hF, hFb⟩ := descend_tail (a := infinity) (f := delay)
    (v := fun n z _ ↦ vertex n z) (fun n ↦ continuous_delay (n + 2)) (by
      intro V hV
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pointAt_mem hV)
      filter_upwards [eventually_ge_atTop N] with n hn q
      obtain ⟨p, hp⟩ := delay_given_band (n + 2) q
      rw [← hp]
      exact hN _ (by omega) p) delay_zero delay_one
  obtain ⟨G, hG, hGb⟩ := descend_tail (a := infinity) (f := deform)
    (v := fun n z t ↦ diskMap (n - 1) (straighten z t))
    (fun n ↦ continuous_deform (n + 2) (by omega)) (by
      intro V hV
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pointAt_mem hV)
      filter_upwards [eventually_ge_atTop N] with n hn q
      rcases deform_given_band (n + 2) q with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [← hp]
        exact hN _ (by omega) p
      · rw [← hp]
        exact hN _ (by omega) p) deform_zero (by
          intro n z t
          simpa only [Nat.add_sub_cancel] using deform_one n z t)
  have hind (P : Tail → Prop) (hbase : P tailBase) (hband : ∀ n q, P (tailPoint n q))
      (x : Tail) : P x := by
    obtain ⟨⟨n, q⟩, rfl⟩ := tailParam_surjective x
    induction n using OnePoint.rec with
    | infty => exact hbase
    | coe n => exact hband n q
  have hfvalid (q : Tail × I) : F q ∈ valid := by
    rcases q with ⟨x, t⟩
    refine hind (fun x ↦ F (x, t) ∈ valid) (by rw [hF]; exact base.2) ?_ x
    intro n p
    rw [hFb]
    obtain ⟨q, hq⟩ := delay_given_band (n + 2) (p, t)
    rw [← hq]
    exact pointAt_valid _ (by omega) q
  have hgvalid (q : Tail × I) : G q ∈ valid := by
    rcases q with ⟨x, t⟩
    refine hind (fun x ↦ G (x, t) ∈ valid) (by rw [hG]; exact base.2) ?_ x
    intro n p
    rw [hGb]
    rcases deform_given_band (n + 2) (p, t) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [← hq]
      exact pointAt_valid _ (by omega) q
    · rw [← hq]
      exact pointAt_valid _ (by omega) q
  have hjmem (x : Tail) : G (x, 1) ∈ (Set.range spineParam) := by
    refine hind (fun x ↦ G (x, 1) ∈ (Set.range spineParam)) ?_ ?_ x
    · rw [hG]; exact ⟨(∞, 0), rfl⟩
    · intro n q
      rw [hGb]
      exact deform_finish _ q
  let j : Tail → Spine := fun x ↦ ⟨G (x, 1), hjmem x⟩
  have hj : Continuous j := (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let J : Tail × I → Telescope := fun q ↦ spineContract (j q.1) q.2
  have hJ : Continuous J := continuous_spineContract.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  have hJvalid (q : Tail × I) : J q ∈ valid :=
    (spineContract_height_le (j q.1) q.2).trans_lt (hgvalid (q.1, 1))
  have hFG (x : Tail) : F (x, 1) = G (x, 0) := by
    refine hind (fun x ↦ F (x, 1) = G (x, 0)) (by rw [hF, hG]) ?_ x
    intro n q
    rw [hFb, hGb, deform_start _ (by omega)]
  have hGJ (x : Tail) : G (x, 1) = J (x, 0) := (spineContract_start (j x)).symm
  let K := spliceFun (spliceFun F G) J
  have hK : Continuous K := continuous_spliceFun
    (continuous_spliceFun F.continuous G.continuous hFG) hJ (by
      intro x; rw [spliceFun_one]; exact hGJ x)
  have hKv (q : Tail × I) : K q ∈ valid := by
    dsimp only [K, spliceFun]
    split
    · split
      · exact hfvalid _
      · exact hgvalid _
    · exact hJvalid _
  refine ⟨⟨fun q ↦ ⟨K q, hKv q⟩, hK.subtype_mk hKv⟩, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change K (x, 0) = x.val.val
    dsimp only [K]
    rw [spliceFun_zero, spliceFun_zero]
    refine hind (fun x ↦ F (x, 0) = x.val.val) (hF 0) ?_ x
    intro n q
    rw [hFb, delay_start]
    rfl
  · intro t
    apply Subtype.ext
    change K (tailBase, t) = infinity
    apply spliceFun_fixed _ _ (fun s ↦ spliceFun_fixed _ _ hF hG s) _ t
    exact fun s ↦ spineContract_fixed (j tailBase) (hG 1) s
  · intro x
    apply Subtype.ext
    change K (x, 1) = infinity
    dsimp only [K]
    rw [spliceFun_one]
    exact spineContract_finish _

private theorem example_has_ndr :
    ∃ (φ : C(ExampleSpace, I)) (H : C(ExampleSpace × I, ExampleSpace)),
      OMA.S_mo_232269.IsNDRData ({base} : Set ExampleSpace) φ H := by
  obtain ⟨L, hL₀, hLf, hL₁⟩ := local_contraction
  let h : ExampleSpace → ℝ := fun x ↦ height x.val
  have hh : Continuous h := continuous_height.comp continuous_subtype_val
  let φ : C(ExampleSpace, I) := ⟨fun x ↦ clip (8 * h x),
    continuous_clip.comp (continuous_const.mul hh)⟩
  let τ : ExampleSpace × I → I := fun q ↦ clip ((2 - 8 * h q.1) * (q.2 : ℝ))
  have hτ : Continuous τ := by
    refine continuous_clip.comp ?_
    exact (continuous_const.sub (continuous_const.mul (hh.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)
  let K : ExampleSpace × I → ExampleSpace := fun q ↦
    if hq : h q.1 ≤ 1 / 4 then L (⟨q.1, hq⟩, τ q) else q.1
  let S : Set (ExampleSpace × I) := {q | h q.1 ≤ 1 / 4}
  let T : Set (ExampleSpace × I) := {q | 1 / 4 ≤ h q.1}
  have hS : ContinuousOn K S := by
    rw [continuousOn_iff_continuous_restrict]
    let j : S → Tail := fun q ↦ ⟨q.val.1, q.2⟩
    have hj : Continuous j :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have he : (fun q : S ↦ K q.val) = fun q : S ↦ L (j q, τ q.val) := by
      funext q
      dsimp [K]
      have hq : h q.val.1 ≤ 1 / 4 := q.2
      rw [dif_pos hq]
    change Continuous (fun q : S ↦ K q.val)
    rw [he]
    exact L.continuous.comp (hj.prodMk (hτ.comp continuous_subtype_val))
  have hT : ContinuousOn K T := by
    apply continuous_fst.continuousOn.congr
    intro q hq
    change 1 / 4 ≤ h q.1 at hq
    by_cases hle : h q.1 ≤ 1 / 4
    · have he := le_antisymm hle hq
      have ht : τ q = 0 := by dsimp [τ]; rw [he]; norm_num [clip_zero]
      simp only [K, dif_pos hle, ht, hL₀]
    · simp only [K, dif_neg hle]
  have hST : S ∪ T = univ :=
    eq_univ_of_forall fun q ↦ le_total (h q.1) (1 / 4)
  have hK : Continuous K := continuousOn_univ.mp (hST ▸
    hS.union_of_isClosed hT (isClosed_le (hh.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const (hh.comp continuous_fst)))
  refine ⟨φ, ⟨K, hK⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    change x = base ↔ clip (8 * h x) = 0
    rw [clip, projIcc_eq_zero]
    constructor
    · rintro rfl
      change 8 * height infinity ≤ 0
      rw [height_infinity, mul_zero]
    · intro hx
      apply Subtype.ext
      have hx' : height x.val = 0 := by
        have hn := height_nonneg x.val
        change 8 * height x.val ≤ 0 at hx
        linarith
      exact (height_eq_zero _).mp hx'
  · intro x
    change K (x, 0) = x
    have ht : τ (x, 0) = 0 := by simp [τ, clip_zero]
    by_cases hx : h x ≤ 1 / 4 <;> simp [K, hx, ht, hL₀]
  · intro a ha t
    obtain rfl := mem_singleton_iff.mp ha
    change K (base, t) = base
    rw [show K (base, t) = L (tailBase, τ (base, t)) from dif_pos tailBase.2]
    exact hLf _
  · intro x hx
    change clip (8 * h x) < 1 at hx
    have hu : 8 * h x < 1 := by
      by_contra! hc
      exact hx.ne (projIcc_eq_one.mpr hc)
    have hle : h x ≤ 1 / 4 := by linarith
    have ht : τ (x, 1) = 1 := by
      apply projIcc_eq_one.mpr
      change 1 ≤ (2 - 8 * h x) * 1
      linarith
    change K (x, 1) = base
    simp only [K, dif_pos hle, ht, hL₁]

private theorem transfer_ndr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {a : Y}
    {φ : C(Y, I)} {H : C(Y × I, Y)}
    (h : OMA.S_mo_232269.IsNDRData ({a} : Set Y) φ H) :
    OMA.S_mo_232269.IsNDRData ({e.symm a} : Set X) (φ.comp ⟨e, e.continuous⟩)
      ((⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp
        (H.comp ((⟨e, e.continuous⟩ : C(X, Y)).prodMap (ContinuousMap.id I)))) := by
  rcases h with ⟨hφ, h₀, hfix, h₁⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    change x = e.symm a ↔ e x ∈ φ ⁻¹' ({0} : Set I)
    rw [← hφ]
    exact e.eq_symm_apply
  · intro x
    change e.symm (H (e x, 0)) = x
    rw [h₀, e.symm_apply_apply]
  · intro x hx t
    change e.symm (H (e x, t)) = x
    rw [hfix (e x) (by simpa using congrArg e (mem_singleton_iff.mp hx)), e.symm_apply_apply]
  · intro x hx
    change e.symm (H (e x, 1)) = e.symm a
    exact congrArg e.symm (h₁ (e x) hx)

end OMA.CofibrationCounterexample

open OMA.CofibrationCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232269.main) := by
  intro h
  letI : CompactSpace Telescope := isCompact_iff_compactSpace.mp
    (isCompact_range continuous_parametrization)
  letI : LocallyCompactSpace ExampleSpace := open_valid.locallyCompactSpace
  let e : ULift ExampleSpace ≃ₜ ExampleSpace := Homeomorph.ulift
  letI := e.isOpenEmbedding.locallyCompactSpace
  obtain ⟨φ, H, hdata⟩ := example_has_ndr
  obtain ⟨ψ, K, hK, hs⟩ := h _ {e.symm base}
    ⟨_, _, transfer_ndr e hdata⟩
  have ht := transfer_ndr e.symm hK
  simp only [Homeomorph.symm_symm, e.apply_symm_apply] at ht
  apply no_strong_data _ _ ht
  intro x t hx
  change ψ (e.symm (e (K (e.symm x, t)))) < 1
  rw [e.symm_apply_apply]
  exact hs (e.symm x) t hx
