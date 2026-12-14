import OMAStatements.S_mo_294274

/-!
# Disproof of MathOverflow #294274

We construct a second-countable, metrizable, abelian topological group `G` and an SID Borel
probability measure `μ` on `G` that is not SSID.

Take `G ⊆ ℕ → ℤ` to be the subgroup of integer sequences whose Cesàro averages converge to a
rational number, equipped with the subspace topology from the product topology on `ℕ → ℤ`.
Let `μ` be the infinite product of `Poisson(1)` measures (which concentrates on `G` by the
strong law of large numbers). Using characteristic functions on finite coordinate projections,
the unique `n`-th convolution root of `μ` is the infinite product of `Poisson(1/n)` measures,
which also concentrates on `G` and is infinitely divisible; hence `μ` is SID.

On the other hand, if `(ν_t)_{t ≥ 0}` is any (not necessarily continuous) one-parameter
convolution semigroup on `G` with `ν_1 = μ`, then:
1. Every 1D coordinate marginal `α_{k, s}` has a finite minimum support point `m_k(s) ∈ ℤ`
   which is additive in `s ≥ 0`, hence divisible by every positive integer, hence `0`.
   Thus `α_{k, s}` is supported on `ℤ_{\ge 0}` with `α_{k, s} {0} > 0`.
2. Factoring `α_{k, s} ∗ α_{k, N - s} = Po(ℤ, N)` gives exponential tail bounds on `α_{k, s}`,
   yielding finite second moments for every coordinate `X_k` under `ν_s`.
3. Non-negativity and additivity of expectation and variance in `s ≥ 0` give
   `𝔼_{ν_{√2}}[X_k] = √2`, `Var_{ν_{√2}}[X_k] = √2`, and `Var_{ν_{√2}}[X_j + X_k] = 2√2` (`j ≠ k`),
   so `Cov_{ν_{√2}}(X_j, X_k) = 0`.
4. Hence the Cesàro averages `S_M` have variance `√2 / M` under `ν_{√2}`. By Chebyshev and
   Borel-Cantelli along `M_r = (r + 1)^4`, `S_{M_r} → √2` almost surely under `ν_{√2}`,
   contradicting that every `x ∈ G` has rational Cesàro limit.
-/

namespace OMA.P294274

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

/-! ### Section 1: The topological group `G` of integer sequences with rational Cesàro limit -/

noncomputable def cesaro (x : ℕ → ℤ) (M : ℕ) : ℝ :=
  (∑ k ∈ Finset.range M, (x k : ℝ)) / (M : ℝ)

def hasRatCesaro (x : ℕ → ℤ) : Prop :=
  ∃ q : ℚ, Tendsto (cesaro x) atTop (𝓝 (q : ℝ))

def seqSet : Set (ℕ → ℤ) := {x | hasRatCesaro x}

lemma cesaro_zero (M : ℕ) : cesaro 0 M = 0 := by
  simp [cesaro]

lemma cesaro_add (x y : ℕ → ℤ) (M : ℕ) :
    cesaro (x + y) M = cesaro x M + cesaro y M := by
  simp only [cesaro, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_div]

lemma cesaro_neg (x : ℕ → ℤ) (M : ℕ) :
    cesaro (-x) M = -cesaro x M := by
  simp only [cesaro, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib, neg_div]

lemma hasRatCesaro_zero : hasRatCesaro 0 :=
  ⟨0, by simpa only [Rat.cast_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun M => (cesaro_zero M).symm⟩

lemma hasRatCesaro_add {x y : ℕ → ℤ} (hx : hasRatCesaro x) (hy : hasRatCesaro y) :
    hasRatCesaro (x + y) := by
  rcases hx with ⟨qx, hqx⟩
  rcases hy with ⟨qy, hqy⟩
  refine ⟨qx + qy, ?_⟩
  rw [show cesaro (x + y) = fun M => cesaro x M + cesaro y M from funext (cesaro_add x y),
    Rat.cast_add]
  exact hqx.add hqy

lemma hasRatCesaro_neg {x : ℕ → ℤ} (hx : hasRatCesaro x) :
    hasRatCesaro (-x) := by
  rcases hx with ⟨qx, hqx⟩
  refine ⟨-qx, ?_⟩
  rw [show cesaro (-x) = fun M => -cesaro x M from funext (cesaro_neg x), Rat.cast_neg]
  exact hqx.neg

lemma measurable_cesaro (M : ℕ) : Measurable (fun x : ℕ → ℤ => cesaro x M) := by
  unfold cesaro
  fun_prop

lemma measurableSet_seqSet : MeasurableSet seqSet := by
  have h_eq : seqSet = ⋃ q : ℚ, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ M : ℕ, ⋂ (_ : N ≤ M),
      {x : ℕ → ℤ | |cesaro x M - (q : ℝ)| ≤ 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [seqSet, Set.mem_ofPred_eq, hasRatCesaro, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, fun m => ?_⟩
      rw [Metric.tendsto_atTop] at hq
      obtain ⟨N, hN⟩ := hq (1 / ((m : ℝ) + 1)) (by positivity)
      refine ⟨N, fun M hM => ?_⟩
      exact (hN M hM).le
    · rintro ⟨q, hq⟩
      refine ⟨q, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hq m
      refine ⟨N, fun M hM => lt_of_le_of_lt (hN M hM) hm⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun M =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_cesaro M |>.sub measurable_const |>.abs) measurable_const

/-- The subgroup `G` written multiplicatively. -/
abbrev G : Type := {x : ℕ → ℤ // hasRatCesaro x}

instance : SecondCountableTopology G :=
  (⟨rfl⟩ : Topology.IsInducing (Subtype.val : G → ℕ → ℤ)).secondCountableTopology

instance : CommGroup G where
  mul x y := ⟨x.1 + y.1, hasRatCesaro_add x.2 y.2⟩
  mul_assoc x y z := by ext; exact add_assoc _ _ _
  one := ⟨0, hasRatCesaro_zero⟩
  one_mul x := by ext; exact zero_add _
  mul_one x := by ext; exact add_zero _
  inv x := ⟨-x.1, hasRatCesaro_neg x.2⟩
  inv_mul_cancel x := by ext; exact neg_add_cancel _
  mul_comm x y := by ext; exact add_comm _ _

instance : IsTopologicalGroup G where
  continuous_mul := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).neg

lemma measurableEmbedding_val : MeasurableEmbedding (Subtype.val : G → (ℕ → ℤ)) :=
  MeasurableEmbedding.subtype_coe measurableSet_seqSet

@[simp] lemma val_one : ((1 : G) : ℕ → ℤ) = 0 := rfl
@[simp] lemma val_mul (x y : G) : ((x * y : G) : ℕ → ℤ) = x.1 + y.1 := rfl
@[simp] lemma val_inv (x : G) : ((x⁻¹ : G) : ℕ → ℤ) = -x.1 := rfl

/-! ### Section 2: Infinite-product Poisson measures on `G` -/

noncomputable def poInf (r : ℝ≥0) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ => Po(ℤ, r))

instance (r : ℝ≥0) : IsProbabilityMeasure (poInf r) := by
  unfold poInf; infer_instance

lemma hasSum_poisson_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ)) (r : ℝ) := by
  have h1 := ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left (Real.exp (-r) * (r : ℝ)))
  have hexp : NormedSpace.exp (r : ℝ) = Real.exp (r : ℝ) := by
    rw [← Real.exp_eq_exp_ℝ]
  have heq : Real.exp (-r) * (r : ℝ) * NormedSpace.exp (r : ℝ) = (r : ℝ) := by
    rw [hexp, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [heq] at h1
  have hshift : HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    · simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
      refine h1.congr_fun fun n => ?_
      simp [Nat.factorial_succ, pow_succ]
      field_simp
  exact hshift.congr_fun fun n => by cases n <;> simp

lemma poInf_strong_law (r : ℝ≥0) :
    ∀ᵐ x ∂(poInf r), Tendsto (cesaro x) atTop (𝓝 (r : ℝ)) := by
  let X : ℕ → (ℕ → ℤ) → ℝ := fun k x => (x k : ℝ)
  have hmeas_X : ∀ k, Measurable (X k) := fun k => by fun_prop
  have hlaw : ∀ k, HasLaw (X k) Po(ℝ, r) (poInf r) := by
    intro k
    refine ⟨(hmeas_X k).aemeasurable, ?_⟩
    have heval : (poInf r).map (fun x : ℕ → ℤ => x k) = Po(ℤ, r) :=
      Measure.infinitePi_map_eval _ k
    change (poInf r).map (Int.cast ∘ fun x : ℕ → ℤ => x k) = Po(ℝ, r)
    rw [← Measure.map_map (by fun_prop) (by fun_prop), heval,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  have hint : Integrable (X 0) (poInf r) := by
    have heval : (poInf r).map (fun x : ℕ → ℤ => x 0) = Po(ℤ, r) :=
      Measure.infinitePi_map_eval _ 0
    have hintZ : Integrable (fun z : ℤ => (z : ℝ)) Po(ℤ, r) := by
      rw [integrable_map_cast_poissonMeasure_iff, integrable_poissonMeasure_iff]
      simpa using (hasSum_poisson_mean r).summable
    rw [← heval] at hintZ
    exact (integrable_map_measure (measurable_from_top.aestronglyMeasurable)
      (measurable_pi_apply (X := fun _ : ℕ => ℤ) 0).aemeasurable).1 hintZ
  have hindep : Pairwise fun i j => X i ⟂ᵢ[poInf r] X j := by
    have h : iIndepFun X (poInf r) :=
      iIndepFun_infinitePi (m𝓧 := fun _ => inferInstance)
        (P := fun _ : ℕ => Po(ℤ, r))
        (X := fun _ (z : ℤ) => (z : ℝ)) (fun _ => by fun_prop)
    exact fun i j hij => h.indepFun hij
  have hE : (poInf r)[X 0] = (r : ℝ) := by
    have heval : (poInf r).map (fun x : ℕ → ℤ => x 0) = Po(ℤ, r) :=
      Measure.infinitePi_map_eval _ 0
    change ∫ x, (fun z : ℤ => (z : ℝ)) (x 0) ∂(poInf r) = (r : ℝ)
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (Measurable.of_discrete.aestronglyMeasurable), heval,
      integral_map_cast_poissonMeasure]
    simp only [smul_eq_mul]
    exact (hasSum_poisson_mean r).tsum_eq
  have hsl := strong_law_ae_real X hint hindep (fun i => (hlaw i).identDistrib (hlaw 0))
  rw [hE] at hsl
  filter_upwards [hsl] with x hx
  change Tendsto (fun M => cesaro x M) atTop (𝓝 (r : ℝ))
  simpa [cesaro, X] using hx

noncomputable def nnq (q : ℚ) (hq : 0 ≤ q) : ℝ≥0 :=
  ⟨(q : ℝ), Rat.cast_nonneg.2 hq⟩

@[simp] lemma coe_nnq (q : ℚ) (hq : 0 ≤ q) : ((nnq q hq : ℝ≥0) : ℝ) = (q : ℝ) := rfl

lemma poInf_mem_seqSet_ae (q : ℚ) (hq : 0 ≤ q) :
    ∀ᵐ x ∂(poInf (nnq q hq)), x ∈ seqSet := by
  filter_upwards [poInf_strong_law (nnq q hq)] with x hx
  exact ⟨q, hx⟩

noncomputable def mu (q : ℚ) (hq : 0 ≤ q) : Measure G :=
  (poInf (nnq q hq)).comap Subtype.val

lemma map_mu (q : ℚ) (hq : 0 ≤ q) :
    (mu q hq).map Subtype.val = poInf (nnq q hq) := by
  unfold mu
  rw [measurableEmbedding_val.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (by simpa [seqSet] using poInf_mem_seqSet_ae q hq)

instance (q : ℚ) (hq : 0 ≤ q) : IsProbabilityMeasure (mu q hq) :=
  ⟨by
    change (mu q hq) (Subtype.val ⁻¹' Set.univ) = 1
    rw [← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, map_mu, measure_univ]⟩

/-! ### Section 3: Convolution, `addConvPow`, and proof that `mu 1` is SID -/

noncomputable def addConvPow {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (μ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | 1 => μ
  | n + 1 => (addConvPow μ n) ∗ μ

lemma map_mconv_of_add {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (φ : G → E) (hφm : Measurable φ) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
    (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ₘ ν).map φ = (μ.map φ) ∗ (ν.map φ) := by
  unfold Measure.mconv Measure.conv
  rw [Measure.map_map hφm (by fun_prop)]
  have hcomp : (φ ∘ fun p : G × G => p.1 * p.2) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map φ φ := by
    ext p; exact hφ p.1 p.2
  rw [hcomp, ← Measure.map_map (by fun_prop) (hφm.prodMap hφm),
    Measure.map_prod_map _ _ hφm hφm]

lemma isProbabilityMeasure_convPow (μ : Measure G) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (OMA.S_mo_294274.convPow μ n) := by
  induction n with
  | zero => simpa [OMA.S_mo_294274.convPow] using (inferInstance : IsProbabilityMeasure (Measure.dirac (1 : G)))
  | succ k ih =>
    cases k with
    | zero => simpa [OMA.S_mo_294274.convPow]
    | succ m =>
      have := ih
      change IsProbabilityMeasure ((OMA.S_mo_294274.convPow μ (m + 1)) ∗ₘ μ)
      infer_instance

lemma isProbabilityMeasure_addConvPow {E : Type*} [AddMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (addConvPow μ n) := by
  induction n with
  | zero =>
    simpa [addConvPow] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : E)))
  | succ k ih =>
    cases k with
    | zero => simpa [addConvPow]
    | succ m =>
      have := ih
      change IsProbabilityMeasure ((addConvPow μ (m + 1)) ∗ μ)
      infer_instance

lemma map_convPow_of_add {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (φ : G → E) (hφm : Measurable φ) (hφ0 : φ 1 = 0) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
    (μ : Measure G) [IsProbabilityMeasure μ] (n : ℕ) :
    (OMA.S_mo_294274.convPow μ n).map φ = addConvPow (μ.map φ) n := by
  induction n with
  | zero =>
    simp [OMA.S_mo_294274.convPow, addConvPow, Measure.map_dirac' hφm, hφ0]
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have := isProbabilityMeasure_convPow μ (m + 1)
      change ((OMA.S_mo_294274.convPow μ (m + 1)) ∗ₘ μ).map φ =
        (addConvPow (μ.map φ) (m + 1)) ∗ (μ.map φ)
      rw [map_mconv_of_add φ hφm hφ, ih]

lemma charFunDual_addConvPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (L : StrongDual ℝ E) (n : ℕ) (hn : 0 < n) :
    charFunDual (addConvPow μ n) L = (charFunDual μ L) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [addConvPow]
    | succ m =>
      have := isProbabilityMeasure_addConvPow μ (m + 1)
      change charFunDual ((addConvPow μ (m + 1)) ∗ μ) L = (charFunDual μ L) ^ (m + 1 + 1)
      rw [charFunDual_conv, ih (Nat.succ_pos m), ← pow_succ]

def toRealVec (s : Finset ℕ) : (s → ℤ) →+ (s → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma measurable_toRealVec (s : Finset ℕ) : Measurable (toRealVec s) := by
  unfold toRealVec
  fun_prop

lemma measurableEmbedding_toRealVec (s : Finset ℕ) : MeasurableEmbedding (toRealVec s) where
  injective _x _y h := funext fun i => Int.cast_injective (congr_fun h i)
  measurable := measurable_toRealVec s
  measurableSet_image' u _ :=
    ((Set.to_countable u).image (toRealVec s)).measurableSet

lemma charFunDual_poInf_proj (r : ℝ≥0) (s : Finset ℕ) (L : StrongDual ℝ (s → ℝ)) :
    charFunDual (((poInf r).map s.restrict).map (toRealVec s)) L =
      Complex.exp (r * ∑ i : s, (Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1)) := by
  have hpi : ((poInf r).map s.restrict).map (toRealVec s) =
      Measure.pi (fun _ : s => Po(ℝ, r)) := by
    rw [poInf, Measure.infinitePi_map_restrict]
    refine (Measure.pi_eq fun t ht => ?_).symm
    rw [Measure.map_apply (measurable_toRealVec s) (MeasurableSet.univ_pi ht)]
    have hpre : toRealVec s ⁻¹' Set.univ.pi t = Set.univ.pi (fun i : s => Int.cast ⁻¹' t i) := by
      ext x; simp [toRealVec]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply (by fun_prop) (ht i), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hpi, charFunDual_pi]
  have hterm : ∀ i : s, charFunDual Po(ℝ, r) (L.comp (.single ℝ (fun _ : s => ℝ) i)) =
      Complex.exp ((r : ℂ) * (Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1)) := by
    intro i
    have h_eq : charFunDual Po(ℝ, r) (L.comp (.single ℝ (fun _ : s => ℝ) i)) =
        charFun Po(ℝ, r) (L (Pi.single i 1)) := by
      simp only [charFunDual_apply, charFun_apply, RCLike.inner_apply, conj_trivial]
      congr 1; ext x
      have hsingle : (Pi.single i x : s → ℝ) = x • Pi.single i (1 : ℝ) := by
        ext j; by_cases hj : j = i <;> simp [hj]
      simp [hsingle, mul_comm x]
    rw [h_eq, charFun_map_cast_poissonMeasure]
  simp_rw [hterm, ← Complex.exp_sum, ← Finset.mul_sum]

lemma poInf_conv (r₁ r₂ : ℝ≥0) : (poInf r₁) ∗ (poInf r₂) = poInf (r₁ + r₂) := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hrestrict : ((poInf r₁) ∗ (poInf r₂)).map s.restrict = (poInf (r₁ + r₂)).map s.restrict := by
    apply (measurableEmbedding_toRealVec s).map_injective
    apply Measure.ext_of_charFunDual
    ext L
    let sL : (ℕ → ℤ) →+ (s → ℝ) :=
      { toFun := fun x i => (x i.1 : ℝ)
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp }
    have hsLm : Measurable sL := by
      change Measurable (fun (x : ℕ → ℤ) (i : s) => (x i.1 : ℝ))
      fun_prop
    have h1 : (((poInf r₁) ∗ (poInf r₂)).map s.restrict).map (toRealVec s) =
        ((poInf r₁).map sL) ∗ ((poInf r₂).map sL) := by
      rw [Measure.map_map (measurable_toRealVec s) (Finset.measurable_restrict s)]
      exact Measure.map_conv_addMonoidHom sL hsLm
    have h2 : ∀ r : ℝ≥0, (poInf r).map sL = ((poInf r).map s.restrict).map (toRealVec s) := by
      intro r
      rw [Measure.map_map (measurable_toRealVec s) (Finset.measurable_restrict s)]
      rfl
    rw [h1, charFunDual_conv, h2 r₁, h2 r₂, charFunDual_poInf_proj, charFunDual_poInf_proj,
      charFunDual_poInf_proj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpre : Set.pi s t = s.restrict ⁻¹' Set.univ.pi (fun i : s => t i.1) := by
    ext x; simp
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s)
    (MeasurableSet.univ_pi fun i => ht i.1), hrestrict,
    Measure.map_apply (Finset.measurable_restrict s) (MeasurableSet.univ_pi fun i => ht i.1),
    ← hpre, poInf, Measure.infinitePi_pi _ (fun i _ => ht i)]

lemma addConvPow_poInf (r : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    addConvPow (poInf r) n = poInf (n * r) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [addConvPow]
    | succ m =>
      change (addConvPow (poInf r) (m + 1)) ∗ (poInf r) = poInf (((m + 1 + 1 : ℕ) : ℝ≥0) * r)
      rw [ih (Nat.succ_pos m), poInf_conv]
      congr 1
      push_cast
      ring

lemma root_of_poInf_one {ν : Measure G} [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (hpow : OMA.S_mo_294274.convPow ν n = mu 1 zero_le_one) :
    ν = mu (1 / (n : ℚ)) (by positivity) := by
  apply measurableEmbedding_val.map_injective
  rw [map_mu]
  apply Measure.eq_infinitePi
  intro s t ht
  let r : ℝ≥0 := nnq (1 / (n : ℚ)) (by positivity)
  have hrestrict : (ν.map Subtype.val).map s.restrict =
      Measure.pi (fun _ : s => Po(ℤ, r)) := by
    apply (measurableEmbedding_toRealVec s).map_injective
    apply Measure.ext_of_charFunDual
    ext L
    let φ : G → (s → ℝ) := fun x => toRealVec s (s.restrict x.1)
    have hφm : Measurable φ :=
      (measurable_toRealVec s).comp ((Finset.measurable_restrict s).comp measurable_subtype_coe)
    have : IsProbabilityMeasure (ν.map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
    have hφ0 : φ 1 = 0 := by ext; simp [φ, toRealVec]
    have hφadd : ∀ x y, φ (x * y) = φ x + φ y := fun x y => by ext; simp [φ, toRealVec]
    have hmap_eq : ((ν.map Subtype.val).map s.restrict).map (toRealVec s) = ν.map φ := by
      rw [Measure.map_map (measurable_toRealVec s) (Finset.measurable_restrict s),
        Measure.map_map ((measurable_toRealVec s).comp (Finset.measurable_restrict s)) measurable_subtype_coe]
      rfl
    rw [hmap_eq]
    have hpow_map : (OMA.S_mo_294274.convPow ν n).map φ = (mu 1 zero_le_one).map φ := by
      rw [hpow]
    rw [map_convPow_of_add φ hφm hφ0 hφadd] at hpow_map
    have hmu_map : (mu 1 zero_le_one).map φ =
        ((poInf 1).map s.restrict).map (toRealVec s) := by
      have h1 : (mu 1 zero_le_one).map φ =
          ((mu 1 zero_le_one).map Subtype.val).map (toRealVec s ∘ s.restrict) := by
        rw [Measure.map_map ((measurable_toRealVec s).comp (Finset.measurable_restrict s))
          measurable_subtype_coe]
        rfl
      have hnnq1 : nnq 1 zero_le_one = 1 := Subtype.ext (by simp [nnq])
      rw [h1, map_mu, hnnq1, ← Measure.map_map (measurable_toRealVec s) (Finset.measurable_restrict s)]
    have hr_val : (r : ℂ) = (1 : ℂ) / (n : ℂ) := by
      rw [coe_nnq]
      push_cast
      rfl
    have hpi_eq : (Measure.pi (fun _ : s => Po(ℤ, r))).map (toRealVec s) =
        ((poInf r).map s.restrict).map (toRealVec s) := by
      rw [poInf, Measure.infinitePi_map_restrict]
    rw [hpi_eq, charFunDual_poInf_proj]
    let g : StrongDual ℝ (s → ℝ) → ℂ := fun L' =>
      Complex.exp ((1 / (n : ℂ)) * ∑ i : s, (Complex.exp ((L' (Pi.single i 1) : ℂ) * Complex.I) - 1))
    have hg_ne : ∀ L', g L' ≠ 0 := fun L' => Complex.exp_ne_zero _
    let q : ℝ → ℂ := fun t => charFunDual (ν.map φ) (t • L) / g (t • L)
    have hq_cont : Continuous q := by
      have hc1 : Continuous (fun t : ℝ => charFunDual (ν.map φ) (t • L)) := by
        simp_rw [charFunDual_apply]
        refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ))
          (fun t => by fun_prop) (fun t => ae_of_all _ fun x => ?_)
          (integrable_const (1 : ℝ)) (ae_of_all _ fun x => ?_)
        · rw [Complex.norm_exp_ofReal_mul_I]
        · have hlin : Continuous (fun t : ℝ => ((t • L) x : ℂ)) := by
            simp only [smul_apply, smul_eq_mul]
            fun_prop
          exact Complex.continuous_exp.comp (hlin.mul continuous_const)
      have hc2 : Continuous (fun t : ℝ => g (t • L)) := by
        unfold g
        refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
        refine (Complex.continuous_exp.comp ?_).sub continuous_const
        have hlin : Continuous (fun t : ℝ => (((t • L) (Pi.single i 1) : ℝ) : ℂ)) := by
          simp only [smul_apply, smul_eq_mul]
          fun_prop
        exact hlin.mul continuous_const
      exact hc1.div hc2 (fun t => hg_ne (t • L))
    have hq_pow : ∀ t : ℝ, (q t) ^ n = 1 := by
      intro t
      have hpow_t : (charFunDual (ν.map φ) (t • L)) ^ n =
          Complex.exp ((1 : ℝ≥0) * ∑ i : s, (Complex.exp (((t • L) (Pi.single i 1) : ℂ) * Complex.I) - 1)) := by
        rw [← charFunDual_addConvPow (ν.map φ) (t • L) n hn, hpow_map, hmu_map, charFunDual_poInf_proj]
      have hg_pow : (g (t • L)) ^ n =
          Complex.exp ((1 : ℝ≥0) * ∑ i : s, (Complex.exp (((t • L) (Pi.single i 1) : ℂ) * Complex.I) - 1)) := by
        unfold g
        rw [← Complex.exp_nat_mul]
        congr 1
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        rw [← mul_assoc, mul_one_div_cancel hn0, NNReal.coe_one, Complex.ofReal_one]
      rw [div_pow, hpow_t, hg_pow, div_self (Complex.exp_ne_zero _)]
    have hfin : ({z : ℂ | z ^ n = 1} : Set ℂ).Finite := by
      have hp_ne : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := by
        simpa using Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ)
      have : {z : ℂ | z ^ n = 1} = (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset := by
        ext z
        simp [Polynomial.mem_roots hp_ne, sub_eq_zero]
      rw [this]
      exact Finset.finite_toSet _
    have hconst : q 1 = q 0 := by
      by_contra hne
      have hconn : IsPreconnected (q '' Set.univ) :=
        isPreconnected_univ.image q hq_cont.continuousOn
      have hsub_fin : (q '' Set.univ).Finite := by
        refine hfin.subset ?_
        rintro z ⟨t, -, rfl⟩
        exact hq_pow t
      have hnt : (q '' Set.univ).Nontrivial :=
        ⟨q 1, ⟨1, Set.mem_univ _, rfl⟩, q 0, ⟨0, Set.mem_univ _, rfl⟩, hne⟩
      exact hsub_fin.not_infinite (hconn.infinite_of_nontrivial hnt)
    have hq0 : q 0 = 1 := by
      simp [q, g, charFunDual_apply]
    have hq1 : q 1 = charFunDual (ν.map φ) L / g L := by
      simp [q]
    rw [hq0, hq1] at hconst
    have h_eq : charFunDual (ν.map φ) L = g L :=
      (div_eq_one_iff_eq (hg_ne L)).1 hconst
    rw [h_eq]
    simp [g, hr_val]
  have hpre : Set.pi s t = s.restrict ⁻¹' Set.univ.pi (fun i : s => t i.1) := by
    ext x; simp
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s)
    (MeasurableSet.univ_pi fun i => ht i.1), hrestrict, Measure.pi_pi]
  rw [Finset.univ_eq_attach, Finset.prod_attach s (fun i => Po(ℤ, r) (t i))]

lemma convPow_mu (q : ℚ) (hq : 0 ≤ q) (m : ℕ) (hm : 0 < m) :
    OMA.S_mo_294274.convPow (mu q hq) m = mu (m * q) (by positivity) := by
  apply measurableEmbedding_val.map_injective
  have hφm : Measurable (Subtype.val : G → (ℕ → ℤ)) := measurable_subtype_coe
  rw [map_convPow_of_add Subtype.val hφm val_one val_mul, map_mu, map_mu,
    addConvPow_poInf (nnq q hq) m hm]
  congr 1
  ext
  simp only [nnq]
  push_cast
  rfl

lemma mu_one_isInfDiv : OMA.S_mo_294274.IsInfinitelyDivisible G (mu 1 zero_le_one) := by
  refine ⟨inferInstance, fun n hn => ?_⟩
  refine ⟨mu (1 / (n : ℚ)) (by positivity), inferInstance, ?_⟩
  rw [convPow_mu _ _ n hn]
  congr 1
  simp [hn.ne']

lemma mu_one_isSID : OMA.S_mo_294274.IsSID G (mu 1 zero_le_one) := by
  refine ⟨mu_one_isInfDiv, fun n hn ν hν hpow => ?_⟩
  have h_eq := root_of_poInf_one hn hpow
  rw [h_eq]
  refine ⟨inferInstance, fun m hm => ?_⟩
  refine ⟨mu (1 / ((m * n : ℕ) : ℚ)) (by positivity), inferInstance, ?_⟩
  rw [convPow_mu _ _ m hm]
  congr 1
  push_cast
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp [hn0, hm0]

/-! ### Section 4: Refutation of `IsSSID G (mu 1)` -/

lemma additive_nonneg_eq_mul (h : ℝ → ℝ)
    (h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ h s)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → h (s + t) = h s + h t) :
    ∀ s : ℝ, 0 ≤ s → h s = s * h 1 := by
  have h_nat : ∀ n : ℕ, h n = (n : ℝ) * h 1 := by
    intro n
    induction n with
    | zero =>
      have := hadd 0 0 le_rfl le_rfl
      simp only [add_zero, Nat.cast_zero, zero_mul] at this ⊢
      linarith
    | succ k ih =>
      push_cast
      rw [hadd k 1 (Nat.cast_nonneg k) zero_le_one, ih]
      ring
  have h_rat : ∀ q : ℚ, 0 ≤ q → h (q : ℝ) = (q : ℝ) * h 1 := by
    intro q hq
    have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq
    let a : ℕ := q.num.natAbs
    have ha : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum
    have hden : 0 < q.den := q.pos
    have hq_eq : (q : ℝ) = (a : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, ← ha]
      push_cast; rfl
    have hmul : (q.den : ℝ) * h (q : ℝ) = h ((q.den : ℝ) * (q : ℝ)) := by
      have : ∀ m : ℕ, h (m * (q : ℝ)) = (m : ℝ) * h (q : ℝ) := by
        intro m
        induction m with
        | zero =>
          simp only [CharP.cast_eq_zero, zero_mul]
          simpa using h_nat 0
        | succ m ihm =>
          push_cast
          rw [add_mul, one_mul, hadd _ _ (mul_nonneg (Nat.cast_nonneg m) (Rat.cast_nonneg.2 hq))
            (Rat.cast_nonneg.2 hq), ihm]
          ring
      exact (this q.den).symm
    have hden_mul : (q.den : ℝ) * (q : ℝ) = (a : ℝ) := by
      rw [hq_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hden.ne')]
    rw [hden_mul, h_nat a] at hmul
    have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hden.ne'
    calc h (q : ℝ) = ((q.den : ℝ) * h (q : ℝ)) / (q.den : ℝ) := by rw [mul_div_cancel_left₀ _ hden0]
      _ = (a : ℝ) * h 1 / (q.den : ℝ) := by rw [hmul]
      _ = ((a : ℝ) / (q.den : ℝ)) * h 1 := by ring
      _ = (q : ℝ) * h 1 := by rw [hq_eq]
  intro s hs
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → h x ≤ h y := by
    intro x y hx hxy
    have h1 := hadd x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at h1
    linarith [h0 (y - x) (sub_nonneg.2 hxy)]
  have h1_nonneg : 0 ≤ h 1 := h0 1 zero_le_one
  by_cases h1 : h 1 = 0
  · rw [h1, mul_zero]
    obtain ⟨n, hn⟩ := exists_nat_ge s
    have hle := hmono s n hs hn
    rw [h_nat n, h1, mul_zero] at hle
    exact le_antisymm hle (h0 s hs)
  have h1pos : 0 < h 1 := lt_of_le_of_ne h1_nonneg (Ne.symm h1)
  refine le_antisymm ?_ ?_
  · rw [← not_lt]
    intro hlt
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn ((lt_div_iff₀ h1pos).2 hlt)
    have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.1 (hs.trans hsq.le)
    have hle := hmono s q hs hsq.le
    rw [h_rat q hq_nonneg] at hle
    have := (lt_div_iff₀ h1pos).1 hqt
    linarith
  · rw [← not_lt]
    intro hlt
    have hdiv : h s / h 1 < s := (div_lt_iff₀ h1pos).2 hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (max_lt (lt_of_le_of_lt (div_nonneg (h0 s hs) h1pos.le) hdiv) hdiv)
    have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.1 (le_trans (le_max_left _ _) hq1.le)
    have hle := hmono q s (Rat.cast_nonneg.2 hq_nonneg) hq2.le
    rw [h_rat q hq_nonneg] at hle
    have hlt2 := lt_of_le_of_lt (le_max_right _ _) hq1
    have := (div_lt_iff₀ h1pos).1 hlt2
    linarith

lemma int_measure_exists_pos_singleton (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    ∃ a : ℤ, 0 < μ {a} := by
  have hcover : ⋃ z : ℤ, ({z} : Set ℤ) = Set.univ := by
    ext z; simp
  have hne : μ ≠ 0 := by
    intro h
    have h0 : μ Set.univ = 0 := by rw [h]; simp
    rw [measure_univ] at h0
    exact one_ne_zero h0
  simpa using exists_pos_measure_of_cover (μ := μ) (U := fun z : ℤ => ({z} : Set ℤ)) hcover hne

lemma conv_singleton_ge_mul (μ ν : Measure ℤ) [SFinite μ] [SFinite ν] (a b : ℤ) :
    μ {a} * ν {b} ≤ (μ ∗ ν) {a + b} := by
  unfold Measure.conv
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  calc μ {a} * ν {b}
      = (μ.prod ν) ({a} ×ˢ {b}) := (Measure.prod_prod _ _).symm
    _ ≤ (μ.prod ν) ((fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' {a + b}) :=
        measure_mono (by rintro ⟨x, y⟩ ⟨rfl, rfl⟩; simp)

lemma conv_eq_zero_of_lt (μ ν : Measure ℤ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a₀ b₀ c : ℤ} (hμ : ∀ a : ℤ, a < a₀ → μ {a} = 0) (hν : ∀ b : ℤ, b < b₀ → ν {b} = 0)
    (hc : c < a₀ + b₀) :
    (μ ∗ ν) {c} = 0 := by
  unfold Measure.conv
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have hsub : (fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' {c} ⊆
      ({a : ℤ | a < a₀} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {b : ℤ | b < b₀}) := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxy
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
      true_and, not_or, not_lt] at hnot
    omega
  have hbelow : ∀ (ρ : Measure ℤ) (a₀ : ℤ), (∀ a : ℤ, a < a₀ → ρ {a} = 0) →
      ρ {a : ℤ | a < a₀} = 0 := by
    intro ρ a₀ hρ
    have : {a : ℤ | a < a₀} = ⋃ a : {a : ℤ // a < a₀}, {a.1} := by ext a; simp
    rw [this, measure_iUnion]
    · simp only [ENNReal.tsum_eq_zero, Subtype.forall]
      exact hρ
    · exact fun x y hxy => Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hxy)
    · exact fun _ => measurableSet_singleton _
  have hμ0 := hbelow μ a₀ hμ
  have hν0 := hbelow ν b₀ hν
  refine le_antisymm ?_ zero_le
  calc (μ.prod ν) ((fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' {c})
      ≤ (μ.prod ν) (({a : ℤ | a < a₀} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {b : ℤ | b < b₀})) :=
        measure_mono hsub
    _ ≤ (μ.prod ν) ({a : ℤ | a < a₀} ×ˢ Set.univ) +
          (μ.prod ν) (Set.univ ×ˢ {b : ℤ | b < b₀}) := measure_union_le _ _
    _ = μ {a : ℤ | a < a₀} * ν Set.univ + μ Set.univ * ν {b : ℤ | b < b₀} := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = 0 := by simp [hμ0, hν0]

lemma poInf_coord_eq (r : ℝ≥0) (k : ℕ) :
    (poInf r).map (fun x : ℕ → ℤ => x k) = Po(ℤ, r) :=
  Measure.infinitePi_map_eval _ k

lemma addConvPow_po_int (N : ℕ) (hN : 0 < N) :
    addConvPow Po(ℤ, 1) N = Po(ℤ, (N : ℝ≥0)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [addConvPow]
    | succ m =>
      change addConvPow Po(ℤ, 1) (m + 1) ∗ Po(ℤ, 1) = Po(ℤ, ((m + 1 + 1 : ℕ) : ℝ≥0))
      rw [ih (Nat.succ_pos m), map_cast_poissonMeasure_conv]
      congr 1
      push_cast
      ring

lemma poisson_int_neg_eq_zero (r : ℝ≥0) (z : ℤ) (hz : z < 0) : Po(ℤ, r) {z} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {z} = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hpre, measure_empty]

lemma poisson_int_nat_eq (r : ℝ≥0) (n : ℕ) : Po(ℤ, r) {(n : ℤ)} = Po(r) {n} := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {(n : ℤ)} = {n} := by
    ext m; simp
  rw [hpre]

lemma lintegral_sum_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (c : α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.sum fun a => c a • Measure.dirac a) = ∑' a, c a * f a := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma nat_sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 ^ n := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h1.le
  calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr
    _ = 4 ^ n := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]

lemma lintegral_sq_poisson (r : ℝ≥0) :
    ∫⁻ n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 ∂Po(r) < ⊤ := by
  rw [poissonMeasure, lintegral_sum_smul_dirac]
  have h4 : Summable (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (4 : ℝ) ^ n) := by
    have := (Real.summable_pow_div_factorial (4 * (r : ℝ))).mul_left (Real.exp (-r))
    refine this.congr fun n => ?_
    rw [mul_pow]
    ring
  have hsum : Summable (fun n : ℕ =>
      Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h4
    exact mul_le_mul_of_nonneg_left (nat_sq_le_four_pow n) (by positivity)
  have h_eq : (fun n : ℕ => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * ‖(n : ℝ)‖ₑ ^ 2) =
      fun n : ℕ => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ) ^ 2) := by
    ext n
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg n), ← ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [h_eq]
  exact hsum.tsum_ofReal_lt_top

lemma hasSum_po1_sq :
    HasSum (fun n : ℕ => Real.exp (-1) / (Nat.factorial n : ℝ) * (n : ℝ) ^ 2) 2 := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).mul_left (Real.exp (-1))
  rw [← Real.exp_eq_exp_ℝ, show Real.exp (-1) * Real.exp (1 : ℝ) = 1 from by rw [← Real.exp_add]; simp] at h1
  have hs2 : HasSum (fun n : ℕ =>
      Real.exp (-1) / (Nat.factorial n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) 1 := by
    have hshift : HasSum (fun n : ℕ =>
        if n < 2 then (0 : ℝ) else Real.exp (-1) / (Nat.factorial n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) 1 := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, sub_zero]
      refine h1.congr_fun fun n => ?_
      rw [if_neg (by omega : ¬ n + 2 < 2), Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hnf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    exact hshift.congr_fun fun n => by rcases n with _ | _ | n <;> simp
  have hs3 := hs2.add (by simpa using hasSum_poisson_mean 1)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hs3
  exact hs3.congr_fun fun n => by ring

noncomputable def coordMeas (f : ℝ → Measure G) (k : ℕ) (s : ℝ) : Measure ℤ :=
  (f s).map (fun x : G => x.1 k)

noncomputable def coordRV (k : ℕ) (x : G) : ℝ := (x.1 k : ℝ)

lemma measurable_coordRV (k : ℕ) : Measurable (coordRV k) :=
  measurable_from_top.comp ((continuous_apply k).comp continuous_subtype_val).measurable

lemma coordMeas_prob (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : IsProbabilityMeasure (coordMeas f k s) := by
  have := hf_semi.1 s hs
  exact Measure.isProbabilityMeasure_map
    ((continuous_apply k).comp continuous_subtype_val).measurable.aemeasurable

lemma coordMeas_conv (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (k : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    coordMeas f k (s + t) = coordMeas f k s ∗ coordMeas f k t := by
  have := hf_semi.1 s hs
  have := hf_semi.1 t ht
  unfold coordMeas
  rw [hf_semi.2 s t hs ht]
  exact map_mconv_of_add (fun x : G => x.1 k)
    ((continuous_apply k).comp continuous_subtype_val).measurable (fun x y => rfl) _ _

lemma coordMeas_one (f : ℝ → Measure G) (hf1 : f 1 = mu 1 zero_le_one) (k : ℕ) :
    coordMeas f k 1 = Po(ℤ, 1) := by
  unfold coordMeas
  rw [hf1]
  have hcomp : (fun x : G => x.1 k) = (fun x : ℕ → ℤ => x k) ∘ Subtype.val := rfl
  have hr1 : nnq 1 zero_le_one = 1 := by ext; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_subtype_coe, map_mu, hr1]
  exact poInf_coord_eq 1 k

lemma coordMeas_nat (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (hf1 : f 1 = mu 1 zero_le_one) (k N : ℕ) (hN : 0 < N) :
    coordMeas f k N = Po(ℤ, (N : ℝ≥0)) := by
  rw [← addConvPow_po_int N hN, ← coordMeas_one f hf1 k]
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [addConvPow]
    | succ p =>
      rw [Nat.cast_add_one (p + 1), coordMeas_conv f hf_semi k ↑(p + 1) 1 (by positivity) zero_le_one,
        ih (Nat.succ_pos p)]
      rfl

lemma coordMeas_support (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (hf1 : f 1 = mu 1 zero_le_one) (k : ℕ) :
    ∀ s : ℝ, 0 ≤ s → (∀ z : ℤ, z < 0 → coordMeas f k s {z} = 0) ∧ 0 < coordMeas f k s {0} := by
  have hmin_exists : ∀ s : ℝ, 0 ≤ s →
      ∃ m : ℤ, 0 < coordMeas f k s {m} ∧ ∀ z : ℤ, z < m → coordMeas f k s {z} = 0 := by
    intro s hs
    have := coordMeas_prob f hf_semi k s hs
    let N : ℕ := Nat.ceil s + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hs_le : s ≤ N := (Nat.le_ceil s).trans (by exact_mod_cast Nat.le_succ _)
    have hNs : 0 ≤ (N : ℝ) - s := sub_nonneg.2 hs_le
    have := coordMeas_prob f hf_semi k ((N : ℝ) - s) hNs
    obtain ⟨b, hb⟩ := int_measure_exists_pos_singleton (coordMeas f k ((N : ℝ) - s))
    have hconvN : coordMeas f k s ∗ coordMeas f k ((N : ℝ) - s) = Po(ℤ, (N : ℝ≥0)) := by
      rw [← coordMeas_conv f hf_semi k s ((N : ℝ) - s) hs hNs, add_sub_cancel,
        coordMeas_nat f hf_semi hf1 k N hN_pos]
    have hbdd : ∀ a : ℤ, 0 < coordMeas f k s {a} → -b ≤ a := by
      intro a ha
      by_contra hlt
      push Not at hlt
      have hab : a + b < 0 := by omega
      have hpos : 0 < Po(ℤ, (N : ℝ≥0)) {a + b} := by
        rw [← hconvN]
        exact lt_of_lt_of_le (ENNReal.mul_pos ha.ne' hb.ne') (conv_singleton_ge_mul _ _ a b)
      rw [poisson_int_neg_eq_zero _ _ hab] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨a₀, ha₀⟩ := int_measure_exists_pos_singleton (coordMeas f k s)
    obtain ⟨m, hm1, hm2⟩ := Int.exists_least_of_bdd (P := fun a : ℤ => 0 < coordMeas f k s {a})
      ⟨-b, fun a ha => hbdd a ha⟩ ⟨a₀, ha₀⟩
    refine ⟨m, hm1, fun z hz => ?_⟩
    by_contra hne
    have hz_pos : 0 < coordMeas f k s {z} := pos_iff_ne_zero.2 hne
    exact (not_le.2 hz) (hm2 z hz_pos)
  let m : ℝ → ℤ := fun s => if hs : 0 ≤ s then Classical.choose (hmin_exists s hs) else 0
  have hm_spec : ∀ s : ℝ, (hs : 0 ≤ s) →
      0 < coordMeas f k s {m s} ∧ ∀ z : ℤ, z < m s → coordMeas f k s {z} = 0 := by
    intro s hs
    simpa [m, hs] using Classical.choose_spec (hmin_exists s hs)
  have hm_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → m (s + t) = m s + m t := by
    intro s t hs ht
    have := coordMeas_prob f hf_semi k s hs
    have := coordMeas_prob f hf_semi k t ht
    have := coordMeas_prob f hf_semi k (s + t) (add_nonneg hs ht)
    obtain ⟨hs1, hs2⟩ := hm_spec s hs
    obtain ⟨ht1, ht2⟩ := hm_spec t ht
    obtain ⟨hst1, hst2⟩ := hm_spec (s + t) (add_nonneg hs ht)
    have hpos : 0 < coordMeas f k (s + t) {m s + m t} := by
      rw [coordMeas_conv f hf_semi k s t hs ht]
      exact lt_of_lt_of_le (ENNReal.mul_pos hs1.ne' ht1.ne') (conv_singleton_ge_mul _ _ (m s) (m t))
    have hle1 : m (s + t) ≤ m s + m t := by
      by_contra hlt
      push Not at hlt
      rw [hst2 (m s + m t) hlt] at hpos
      exact lt_irrefl 0 hpos
    have hle2 : m s + m t ≤ m (s + t) := by
      by_contra hlt
      push Not at hlt
      have hzero : coordMeas f k (s + t) {m (s + t)} = 0 := by
        rw [coordMeas_conv f hf_semi k s t hs ht]
        exact conv_eq_zero_of_lt _ _ hs2 ht2 hlt
      rw [hzero] at hst1
      exact lt_irrefl 0 hst1
    exact le_antisymm hle1 hle2
  have hm_nat_mul : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → m (n * u) = n * m u := by
    intro n u hu
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul]
      have := hm_add 0 0 le_rfl le_rfl
      simp only [add_zero] at this
      omega
    | succ p ih =>
      push_cast
      rw [add_mul, one_mul, hm_add _ _ (mul_nonneg (Nat.cast_nonneg p) hu) hu, ih]
      ring
  have hm_zero : ∀ s : ℝ, 0 ≤ s → m s = 0 := by
    intro s hs
    have hdvd : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ m s := by
      intro n hn
      have hdiv : 0 ≤ s / n := div_nonneg hs (Nat.cast_nonneg n)
      have hmul := hm_nat_mul n (s / n) hdiv
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')] at hmul
      exact ⟨m (s / n), hmul⟩
    by_contra hne
    have hlt := hdvd (m s).natAbs.succ (Nat.succ_pos _)
    have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hlt)
    simp at hle
  intro s hs
  obtain ⟨h1, h2⟩ := hm_spec s hs
  rw [hm_zero s hs] at h1 h2
  exact ⟨h2, h1⟩

lemma coordRV_memLp (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (hf1 : f 1 = mu 1 zero_le_one) (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    MemLp (coordRV k) 2 (f s) := by
  have := hf_semi.1 s hs
  have := coordMeas_prob f hf_semi k s hs
  let N : ℕ := Nat.ceil s + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hs_le : s ≤ N := (Nat.le_ceil s).trans (by exact_mod_cast Nat.le_succ _)
  have hNs : 0 ≤ (N : ℝ) - s := sub_nonneg.2 hs_le
  have := coordMeas_prob f hf_semi k ((N : ℝ) - s) hNs
  have h0pos : 0 < coordMeas f k ((N : ℝ) - s) {0} :=
    (coordMeas_support f hf_semi hf1 k ((N : ℝ) - s) hNs).2
  have h0ne : coordMeas f k ((N : ℝ) - s) {0} ≠ 0 := h0pos.ne'
  have h0lt : coordMeas f k ((N : ℝ) - s) {0} < ⊤ := measure_lt_top _ _
  have hconvN : coordMeas f k s ∗ coordMeas f k ((N : ℝ) - s) = Po(ℤ, (N : ℝ≥0)) := by
    rw [← coordMeas_conv f hf_semi k s ((N : ℝ) - s) hs hNs, add_sub_cancel,
      coordMeas_nat f hf_semi hf1 k N hN_pos]
  have hle_po : ∀ n : ℕ, coordMeas f k s {(n : ℤ)} * coordMeas f k ((N : ℝ) - s) {0} ≤ Po(N) {n} := by
    intro n
    rw [← poisson_int_nat_eq (N : ℝ≥0) n, ← hconvN]
    exact conv_singleton_ge_mul _ _ n 0
  have hbound : ∀ n : ℕ, coordMeas f k s {(n : ℤ)} ≤ (coordMeas f k ((N : ℝ) - s) {0})⁻¹ * Po(N) {n} := by
    intro n
    have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl h0ne) (Or.inl h0lt.ne)).2 (hle_po n)
    rw [ENNReal.div_eq_inv_mul] at hdiv
    exact hdiv
  refine ⟨(measurable_coordRV k).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h_lint : ∫⁻ x : G, ‖coordRV k x‖ₑ ^ 2 ∂(f s) = ∫⁻ z : ℤ, ‖(z : ℝ)‖ₑ ^ 2 ∂(coordMeas f k s) := by
    have hm1 : Measurable (fun z : ℤ => ‖(z : ℝ)‖ₑ ^ 2) :=
      (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).enorm.pow_const 2
    have hm2 : Measurable (fun x : G => x.1 k) :=
      ((continuous_apply k).comp continuous_subtype_val).measurable
    unfold coordRV coordMeas
    rw [← lintegral_map hm1 hm2]
  rw [h_lint]
  have h_sum : ∫⁻ z : ℤ, ‖(z : ℝ)‖ₑ ^ 2 ∂(coordMeas f k s) =
      ∑' z : ℤ, ‖(z : ℝ)‖ₑ ^ 2 * coordMeas f k s {z} := by
    simp_rw [mul_comm (‖(_ : ℝ)‖ₑ ^ 2)]
    rw [← lintegral_sum_smul_dirac (fun z => coordMeas f k s {z}) (fun z => ‖(z : ℝ)‖ₑ ^ 2)]
    congr 1
    ext U hU
    rw [Measure.sum_apply _ hU]
    calc coordMeas f k s U = coordMeas f k s (⋃ z : {z : ℤ // z ∈ U}, {z.1}) := by
          congr 1; ext z; simp
      _ = ∑' z : {z : ℤ // z ∈ U}, coordMeas f k s {z.1} := by
          rw [measure_iUnion]
          · exact fun x y hxy => Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hxy)
          · exact fun _ => measurableSet_singleton _
      _ = ∑' z : ℤ, (coordMeas f k s {z} • Measure.dirac z) U := by
          rw [_root_.tsum_subtype U (fun z => coordMeas f k s {z})]
          refine tsum_congr fun z => ?_
          by_cases hz : z ∈ U <;> simp [hz]
  rw [h_sum]
  have h_nat_sum : ∑' z : ℤ, ‖(z : ℝ)‖ₑ ^ 2 * coordMeas f k s {z} =
      ∑' n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 * coordMeas f k s {(n : ℤ)} := by
    have hsub : (∑' z : ℤ, ‖(z : ℝ)‖ₑ ^ 2 * coordMeas f k s {z}) =
        ∑' z : Set.range (Nat.cast : ℕ → ℤ), ‖(z.1 : ℝ)‖ₑ ^ 2 * coordMeas f k s {z.1} := by
      symm
      rw [_root_.tsum_subtype (Set.range (Nat.cast : ℕ → ℤ))
        (fun z : ℤ => ‖(z : ℝ)‖ₑ ^ 2 * coordMeas f k s {z})]
      refine tsum_congr fun z => ?_
      by_cases hz : z ∈ Set.range (Nat.cast : ℕ → ℤ)
      · rw [Set.indicator_of_mem hz]
      · have hz_neg : z < 0 := by
          by_contra hge
          push Not at hge
          exact hz ⟨z.toNat, Int.toNat_of_nonneg hge⟩
        rw [Set.indicator_of_notMem hz, (coordMeas_support f hf_semi hf1 k s hs).1 z hz_neg, mul_zero]
    rw [hsub]
    exact (Equiv.tsum_eq (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective)
      (fun z : Set.range (Nat.cast : ℕ → ℤ) => ‖(z.1 : ℝ)‖ₑ ^ 2 * coordMeas f k s {z.1})).symm
  rw [h_nat_sum]
  calc ∑' n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 * coordMeas f k s {(n : ℤ)}
      ≤ ∑' n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 * ((coordMeas f k ((N : ℝ) - s) {0})⁻¹ * Po(N) {n}) :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hbound n) _
    _ = (coordMeas f k ((N : ℝ) - s) {0})⁻¹ * ∑' n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 * Po(N) {n} := by
        simp_rw [← mul_assoc, mul_comm (‖(_ : ℝ)‖ₑ ^ 2) ((coordMeas f k ((N : ℝ) - s) {0})⁻¹),
          mul_assoc]
        exact ENNReal.tsum_mul_left
    _ = (coordMeas f k ((N : ℝ) - s) {0})⁻¹ * ∫⁻ n : ℕ, ‖(n : ℝ)‖ₑ ^ 2 ∂Po(N) := by
        congr 1
        rw [poissonMeasure, lintegral_sum_smul_dirac]
        refine tsum_congr fun n => ?_
        rw [Measure.sum_smul_dirac_singleton, mul_comm]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 h0pos) (lintegral_sq_poisson N)

lemma semigroup_add_exp (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (φ : G → ℝ) (hφm : Measurable φ) (hφadd : ∀ x y, φ (x * y) = φ x + φ y)
    (hφint : ∀ s : ℝ, 0 ≤ s → Integrable φ (f s))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (f (s + t))[φ] = (f s)[φ] + (f t)[φ] := by
  have := hf_semi.1 s hs
  have := hf_semi.1 t ht
  have := hf_semi.1 (s + t) (add_nonneg hs ht)
  have hmap : (f (s + t)).map φ = ((f s).map φ) ∗ ((f t).map φ) := by
    rw [hf_semi.2 s t hs ht]
    exact map_mconv_of_add φ hφm hφadd _ _
  let P : Measure (ℝ × ℝ) := ((f s).map φ).prod ((f t).map φ)
  have : IsProbabilityMeasure ((f s).map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have : IsProbabilityMeasure ((f t).map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have hPf : IsProbabilityMeasure P := inferInstance
  have h_law_st : ((f (s + t)).map φ) = P.map (fun p : ℝ × ℝ => p.1 + p.2) := by
    rw [hmap]; rfl
  have h_int_fs : Integrable id ((f s).map φ) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hφm.aemeasurable).2 (hφint s hs)
  have h_int_ft : Integrable id ((f t).map φ) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hφm.aemeasurable).2 (hφint t ht)
  have h_int_1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) P := by
    change Integrable (id ∘ Prod.fst : ℝ × ℝ → ℝ) P
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable]
    simpa [P, Measure.map_fst_prod] using h_int_fs
  have h_int_2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) P := by
    change Integrable (id ∘ Prod.snd : ℝ × ℝ → ℝ) P
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable]
    simpa [P, Measure.map_snd_prod] using h_int_ft
  have h_eq_s : (f s)[φ] = ∫ u : ℝ, u ∂((f s).map φ) :=
    (integral_map hφm.aemeasurable measurable_id.aestronglyMeasurable).symm
  have h_eq_t : (f t)[φ] = ∫ v : ℝ, v ∂((f t).map φ) :=
    (integral_map hφm.aemeasurable measurable_id.aestronglyMeasurable).symm
  calc (f (s + t))[φ]
      = ∫ u : ℝ, u ∂((f (s + t)).map φ) :=
        (integral_map hφm.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ p : ℝ × ℝ, (p.1 + p.2) ∂P := by
        rw [h_law_st, integral_map (by fun_prop) (by fun_prop)]
    _ = (∫ p : ℝ × ℝ, p.1 ∂P) + (∫ p : ℝ × ℝ, p.2 ∂P) := integral_add h_int_1 h_int_2
    _ = (∫ u : ℝ, u ∂((f s).map φ)) + (∫ v : ℝ, v ∂((f t).map φ)) := by
        congr 1
        · have h1 : P.map Prod.fst = (f s).map φ := by simp [P, Measure.map_fst_prod]
          rw [← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
        · have h2 : P.map Prod.snd = (f t).map φ := by simp [P, Measure.map_snd_prod]
          rw [← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]
    _ = (f s)[φ] + (f t)[φ] := by rw [← h_eq_s, ← h_eq_t]

lemma semigroup_add_var (f : ℝ → Measure G)
    (hf_semi : OMA.S_mo_294274.IsOneParamConvSemigroup G f)
    (φ : G → ℝ) (hφm : Measurable φ) (hφadd : ∀ x y, φ (x * y) = φ x + φ y)
    (hφlp : ∀ s : ℝ, 0 ≤ s → MemLp φ 2 (f s))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Var[φ; f (s + t)] = Var[φ; f s] + Var[φ; f t] := by
  have := hf_semi.1 s hs
  have := hf_semi.1 t ht
  have := hf_semi.1 (s + t) (add_nonneg hs ht)
  have hmap : (f (s + t)).map φ = ((f s).map φ) ∗ ((f t).map φ) := by
    rw [hf_semi.2 s t hs ht]
    exact map_mconv_of_add φ hφm hφadd _ _
  let P : Measure (ℝ × ℝ) := ((f s).map φ).prod ((f t).map φ)
  have : IsProbabilityMeasure ((f s).map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have : IsProbabilityMeasure ((f t).map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have h_var_eq : ∀ u : ℝ, 0 ≤ u → Var[φ; f u] = Var[id; (f u).map φ] := by
    intro u hu
    have hu_prob := hf_semi.1 u hu
    exact IdentDistrib.variance_eq ⟨hφm.aemeasurable, measurable_id.aemeasurable,
      Measure.map_id.symm⟩
  have h_lp1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := by
    change MemLp (id ∘ Prod.fst : ℝ × ℝ → ℝ) 2 P
    rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_fst.aemeasurable]
    simpa [P, Measure.map_fst_prod] using
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hφm.aemeasurable).2 (hφlp s hs)
  have h_lp2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := by
    change MemLp (id ∘ Prod.snd : ℝ × ℝ → ℝ) 2 P
    rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_snd.aemeasurable]
    simpa [P, Measure.map_snd_prod] using
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hφm.aemeasurable).2 (hφlp t ht)
  have h_indep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  have h_sum_id : IdentDistrib (fun p : ℝ × ℝ => p.1 + p.2) id P ((f (s + t)).map φ) :=
    ⟨(measurable_fst.add measurable_snd).aemeasurable, measurable_id.aemeasurable, by
      rw [hmap, Measure.map_id]; rfl⟩
  have h_var_add : Var[fun p : ℝ × ℝ => p.1 + p.2; P] = Var[Prod.fst; P] + Var[Prod.snd; P] :=
    h_indep.variance_add h_lp1 h_lp2
  rw [h_var_eq (s + t) (add_nonneg hs ht), h_var_eq s hs, h_var_eq t ht,
    ← h_sum_id.variance_eq, h_var_add]
  congr 1
  · exact (IdentDistrib.variance_eq ⟨measurable_fst.aemeasurable, measurable_id.aemeasurable, by
      simp [P, Measure.map_fst_prod]⟩)
  · exact (IdentDistrib.variance_eq ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by
      simp [P, Measure.map_snd_prod]⟩)

lemma mu_one_not_isSSID : ¬ OMA.S_mo_294274.IsSSID G (mu 1 zero_le_one) := by
  intro hSSID
  obtain ⟨f, hf_semi, hf1⟩ := hSSID.2 1 one_pos (mu 1 zero_le_one) inferInstance rfl
  have hX_law_one : ∀ k : ℕ, HasLaw (coordRV k) Po(ℝ, 1) (f 1) := by
    intro k
    refine ⟨(measurable_coordRV k).aemeasurable, ?_⟩
    have hcoord : Measurable (fun x : G => x.1 k) :=
      ((continuous_apply k).comp continuous_subtype_val).measurable
    have h1 : (f 1).map (coordRV k) = (coordMeas f k 1).map Int.cast := by
      unfold coordMeas
      rw [Measure.map_map (by fun_prop) hcoord]
      rfl
    rw [h1, coordMeas_one f hf1 k, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  have hX_exp_one : ∀ k : ℕ, (f 1)[coordRV k] = 1 := by
    intro k
    rw [(hX_law_one k).integral_eq, integral_map (by fun_prop) (by fun_prop),
      integral_poissonMeasure 1]
    simpa using (hasSum_poisson_mean 1).tsum_eq
  have hX_var_one : ∀ k : ℕ, Var[coordRV k; f 1] = 1 := by
    intro k
    have := hf_semi.1 1 zero_le_one
    have hlp : MemLp (coordRV k) 2 (f 1) := coordRV_memLp f hf_semi hf1 k 1 zero_le_one
    rw [variance_eq_sub hlp, hX_exp_one k]
    have hsq_int : (f 1)[coordRV k ^ 2] = 2 := by
      have hlaw := hX_law_one k
      change ∫ x : G, (coordRV k x) ^ 2 ∂(f 1) = 2
      rw [← integral_map (measurable_coordRV k).aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun u : ℝ => u ^ 2) _),
        hlaw.map_eq, integral_map (by fun_prop) (by fun_prop),
        integral_poissonMeasure 1]
      simp only [smul_eq_mul, NNReal.coe_one, one_pow, mul_one]
      exact hasSum_po1_sq.tsum_eq
    change (f 1)[coordRV k ^ 2] - 1 ^ 2 = 1
    rw [hsq_int]
    norm_num
  have hX_indep_one : ∀ ⦃j k : ℕ⦄, j ≠ k → coordRV j ⟂ᵢ[f 1] coordRV k := by
    have h_ind := iIndepFun_infinitePi (𝓧 := fun _ : ℕ => ℝ) (P := fun _ : ℕ => Po(ℤ, 1))
      (X := fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_from_top)
    intro j k hjk
    have hind : (fun x : ℕ → ℤ => (x j : ℝ)) ⟂ᵢ[poInf 1] (fun x : ℕ → ℤ => (x k : ℝ)) :=
      h_ind.indepFun hjk
    rw [hf1]
    have hm_coord : ∀ i, Measurable (fun x : ℕ → ℤ => (x i : ℝ)) :=
      fun i => measurable_from_top.comp (measurable_pi_apply (X := fun _ : ℕ => ℤ) i)
    have h_prod := hind.map_prod_eq_prod_map_map
      (hm_coord j).aemeasurable (hm_coord k).aemeasurable
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_coordRV j).aemeasurable (measurable_coordRV k).aemeasurable]
    have hr1 : nnq 1 zero_le_one = 1 := by ext; simp
    have hmap_pair : (mu 1 zero_le_one).map (fun x : G => (coordRV j x, coordRV k x)) =
        (poInf 1).map (fun x : ℕ → ℤ => ((x j : ℝ), (x k : ℝ))) := by
      have hc : (fun x : G => (coordRV j x, coordRV k x)) =
          (fun x : ℕ → ℤ => ((x j : ℝ), (x k : ℝ))) ∘ Subtype.val := rfl
      rw [hc, ← Measure.map_map ((hm_coord j).prodMk (hm_coord k)) measurable_subtype_coe,
        map_mu, hr1]
    have hmap_coord : ∀ i, (mu 1 zero_le_one).map (coordRV i) =
        (poInf 1).map (fun x : ℕ → ℤ => (x i : ℝ)) := by
      intro i
      have hc : coordRV i = (fun x : ℕ → ℤ => (x i : ℝ)) ∘ Subtype.val := rfl
      rw [hc, ← Measure.map_map (hm_coord i) measurable_subtype_coe, map_mu, hr1]
    rw [hmap_pair, hmap_coord j, hmap_coord k, h_prod]
  let s₀ : ℝ := Real.sqrt 2
  have hs₀_nonneg : 0 ≤ s₀ := Real.sqrt_nonneg 2
  have h_exp_s₀ : ∀ k : ℕ, (f s₀)[coordRV k] = s₀ := by
    intro k
    have h_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ (f s)[coordRV k] := by
      intro s hs
      have := hf_semi.1 s hs
      refine integral_nonneg_of_ae ?_
      have hae : ∀ᵐ z : ℤ ∂(coordMeas f k s), 0 ≤ (z : ℝ) := by
        rw [ae_iff]
        have hsub : {z : ℤ | ¬ 0 ≤ (z : ℝ)} = ⋃ z : {z : ℤ // z < 0}, {z.1} := by
          ext z; simp
        rw [hsub, measure_iUnion]
        · simp only [ENNReal.tsum_eq_zero, Subtype.forall]
          exact fun a ha => (coordMeas_support f hf_semi hf1 k s hs).1 a ha
        · exact fun a b hab => Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hab)
        · exact fun _ => measurableSet_singleton _
      have hcoord : Measurable (fun x : G => x.1 k) :=
        ((continuous_apply k).comp continuous_subtype_val).measurable
      exact ae_of_ae_map hcoord.aemeasurable hae
    have h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (f (s + t))[coordRV k] = (f s)[coordRV k] + (f t)[coordRV k] :=
      semigroup_add_exp f hf_semi (coordRV k) (measurable_coordRV k) (fun x y => by simp [coordRV])
        (fun s hs => by have := hf_semi.1 s hs; exact (coordRV_memLp f hf_semi hf1 k s hs).integrable one_le_two)
    rw [additive_nonneg_eq_mul (fun s => (f s)[coordRV k]) h_nonneg h_add s₀ hs₀_nonneg, hX_exp_one k, mul_one]
  have h_var_s₀ : ∀ k : ℕ, Var[coordRV k; f s₀] = s₀ := by
    intro k
    have h_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ Var[coordRV k; f s] := fun s _ => variance_nonneg _ _
    have h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Var[coordRV k; f (s + t)] = Var[coordRV k; f s] + Var[coordRV k; f t] :=
      semigroup_add_var f hf_semi (coordRV k) (measurable_coordRV k) (fun x y => by simp [coordRV])
        (coordRV_memLp f hf_semi hf1 k)
    rw [additive_nonneg_eq_mul (fun s => Var[coordRV k; f s]) h_nonneg h_add s₀ hs₀_nonneg, hX_var_one k, mul_one]
  have h_var_sum_s₀ : ∀ j k : ℕ, j ≠ k → Var[coordRV j + coordRV k; f s₀] = 2 * s₀ := by
    intro j k hjk
    have h_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ Var[coordRV j + coordRV k; f s] := fun s _ => variance_nonneg _ _
    have h_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        Var[coordRV j + coordRV k; f (s + t)] = Var[coordRV j + coordRV k; f s] + Var[coordRV j + coordRV k; f t] :=
      semigroup_add_var f hf_semi (coordRV j + coordRV k) ((measurable_coordRV j).add (measurable_coordRV k))
        (fun x y => by simp [coordRV]; ring)
        (fun s hs => (coordRV_memLp f hf_semi hf1 j s hs).add (coordRV_memLp f hf_semi hf1 k s hs))
    have h1 : Var[coordRV j + coordRV k; f 1] = 2 := by
      rw [(hX_indep_one hjk).variance_add (coordRV_memLp f hf_semi hf1 j 1 zero_le_one)
          (coordRV_memLp f hf_semi hf1 k 1 zero_le_one),
        hX_var_one j, hX_var_one k]
      norm_num
    rw [additive_nonneg_eq_mul (fun s => Var[coordRV j + coordRV k; f s]) h_nonneg h_add s₀ hs₀_nonneg, h1]
    ring
  have h_cov_s₀ : ∀ j k : ℕ, j ≠ k → cov[coordRV j, coordRV k; f s₀] = 0 := by
    intro j k hjk
    have := hf_semi.1 s₀ hs₀_nonneg
    have h1 := variance_add (coordRV_memLp f hf_semi hf1 j s₀ hs₀_nonneg)
      (coordRV_memLp f hf_semi hf1 k s₀ hs₀_nonneg)
    rw [h_var_sum_s₀ j k hjk, h_var_s₀ j, h_var_s₀ k] at h1
    linarith
  let ν : Measure G := f s₀
  have := hf_semi.1 s₀ hs₀_nonneg
  let S : ℕ → G → ℝ := fun M x => cesaro x.1 M
  have hS_eq : ∀ M : ℕ, S M = fun x : G => (∑ k ∈ Finset.range M, coordRV k x) / (M : ℝ) := by
    intro M; ext x; rfl
  have hS_exp : ∀ M : ℕ, 0 < M → ν[S M] = s₀ := by
    intro M hM
    rw [hS_eq M]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_finsetSum _
      (fun k _ => (coordRV_memLp f hf_semi hf1 k s₀ hs₀_nonneg).integrable one_le_two)]
    simp_rw [h_exp_s₀]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    field_simp [hM0]
  have hS_var : ∀ M : ℕ, 0 < M → Var[S M; ν] = s₀ / (M : ℝ) := by
    intro M hM
    rw [hS_eq M]
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const]
    have hsum_fn : (fun x : G => ∑ k ∈ Finset.range M, coordRV k x) = ∑ k ∈ Finset.range M, coordRV k := by
      ext x; simp
    rw [hsum_fn, variance_sum' (fun k _ => coordRV_memLp f hf_semi hf1 k s₀ hs₀_nonneg)]
    have hsum : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cov[coordRV i, coordRV j; ν] = (M : ℝ) * s₀ := by
      calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cov[coordRV i, coordRV j; ν]
          = ∑ _i ∈ Finset.range M, s₀ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_eq_single i (fun j _ hji => h_cov_s₀ i j (Ne.symm hji)) (fun hi' => absurd hi hi')]
            rw [covariance_self, h_var_s₀ i]
            exact (measurable_coordRV i).aemeasurable
        _ = (M : ℝ) * s₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    field_simp [hM0]
  have hS_memLp : ∀ m : ℕ, MemLp (S m) 2 ν := by
    intro m
    have h0 := (memLp_finsetSum (Finset.range m) fun k _ =>
      coordRV_memLp f hf_semi hf1 k s₀ hs₀_nonneg).mul_const (m : ℝ)⁻¹
    simpa [hS_eq m, div_eq_mul_inv] using h0
  have hS_cheb : ∀ (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c),
      ν {x : G | c ≤ |S m x - s₀|} ≤ ENNReal.ofReal ((s₀ / (m : ℝ)) / c ^ 2) := by
    intro m hm c hc
    have hcheb := meas_ge_le_variance_div_sq (μ := ν) (hS_memLp m) hc
    rwa [hS_exp m hm, hS_var m hm] at hcheb
  let M : ℕ → ℕ := fun r => (r + 1) ^ 4
  let E : ℕ → Set G := fun r => {x : G | 1 / ((r : ℝ) + 1) ≤ |S (M r) x - s₀|}
  have hE_sum : ∑' r : ℕ, ν (E r) ≠ ⊤ := by
    have h_le : ∀ r : ℕ, ν (E r) ≤ ENNReal.ofReal (s₀ / ((r : ℝ) + 1) ^ 2) := by
      intro r
      have hMpos : 0 < M r := pow_pos (Nat.succ_pos r) 4
      have hcpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
      refine (hS_cheb (M r) hMpos (1 / ((r : ℝ) + 1)) hcpos).trans_eq ?_
      congr 1
      have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hMr : ((M r : ℕ) : ℝ) = ((r : ℝ) + 1) ^ 4 := by simp [M]
      rw [hMr]
      field_simp [hr0]
    have hsumm : Summable (fun r : ℕ => s₀ / ((r : ℝ) + 1) ^ 2) := by
      have hp : Summable (fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) :=
        ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective Nat.succ_injective).congr
          fun r => by simp [one_div]
      simpa [div_eq_mul_inv] using hp.mul_left s₀
    have htsum_lt : ∑' r : ℕ, ν (E r) < ⊤ := by
      calc ∑' r : ℕ, ν (E r)
          ≤ ∑' r : ℕ, ENNReal.ofReal (s₀ / ((r : ℝ) + 1) ^ 2) := ENNReal.tsum_le_tsum h_le
        _ < ⊤ := hsumm.tsum_ofReal_lt_top
    exact htsum_lt.ne
  have hae_not_mem : ∀ᵐ x ∂ν, ∀ᶠ r in atTop, x ∉ E r := ae_eventually_notMem hE_sum
  obtain ⟨x, hx⟩ := hae_not_mem.exists
  have htend_s₀ : Tendsto (fun r : ℕ => cesaro x.1 (M r)) atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop] at hx
    obtain ⟨R₂, hR₂⟩ := hx
    refine ⟨max R₁ R₂, fun r hr => ?_⟩
    have hr1 : R₁ ≤ r := le_trans (le_max_left _ _) hr
    have hr2 : R₂ ≤ r := le_trans (le_max_right _ _) hr
    have hnot := hR₂ r hr2
    simp only [E, Set.mem_ofPred_eq, not_le] at hnot
    have h_inv : 1 / ((r : ℝ) + 1) ≤ 1 / ((R₁ : ℝ) + 1) := by
      gcongr
    exact lt_of_lt_of_le (by simpa [S, Real.dist_eq] using hnot) (le_trans h_inv hR₁.le)
  obtain ⟨q, hq⟩ := x.2
  have hM_tend : Tendsto M atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun r hr => ?_⟩
    calc b ≤ r := hr
      _ ≤ r + 1 := Nat.le_succ r
      _ ≤ (r + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have htend_q : Tendsto (fun r : ℕ => cesaro x.1 (M r)) atTop (𝓝 (q : ℝ)) :=
    hq.comp hM_tend
  have h_eq : s₀ = (q : ℝ) := tendsto_nhds_unique htend_s₀ htend_q
  exact irrational_sqrt_two ⟨q, h_eq.symm⟩

end OMA.P294274

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294274.main) := by
  intro hmain
  exact OMA.P294274.mu_one_not_isSSID
    (hmain OMA.P294274.G (OMA.P294274.mu 1 zero_le_one) OMA.P294274.mu_one_isSID)
