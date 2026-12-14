import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# Descent of elliptic curves from a degree-one number field to ℚ preserving L-functions

Given a number field `K` with `[K : ℚ] = 1` and an elliptic curve `E` over `K`, we transport `E`
across the canonical isomorphism `ℚ ≃+* K` to an elliptic curve `E₀` over `ℚ` and prove that every
local polynomial and Euler factor agrees across the induced bijection on finite places.
-/

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H1.R1
-- Credit: @geopi1

namespace OMA.TransportProof

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open WeierstrassCurve UniformSpace Multiplicative
open scoped Classical Polynomial NumberField Topology

private noncomputable def ringEquivOfFinrankOne (K : Type) [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 1) : ℚ ≃+* K :=
  RingEquiv.ofBijective (algebraMap ℚ K) <| by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) :=
      (algebraMap ℚ K).injective
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank ℚ ℚ = Module.finrank ℚ K by rw [Module.finrank_self, hfin])).mp hinj
    exact ⟨hinj, hsurj⟩

private noncomputable def ringOfIntegersEquivOfRingEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) : 𝓞 K ≃+* 𝓞 L :=
  let eZ : K →ₐ[ℤ] L := { toRingHom := e, commutes' := fun _ => by simp }
  let eZ' : L →ₐ[ℤ] K := { toRingHom := e.symm, commutes' := fun _ => by simp }
  { toFun x := ⟨e (x : K), IsIntegral.map eZ x.2⟩
    invFun y := ⟨e.symm (y : L), IsIntegral.map eZ' y.2⟩
    left_inv x := Subtype.ext (e.symm_apply_apply _)
    right_inv y := Subtype.ext (e.apply_symm_apply _)
    map_mul' x y := Subtype.ext (e.map_mul _ _)
    map_add' x y := Subtype.ext (e.map_add _ _) }

private noncomputable def heightOneSpectrumEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] (e : A ≃+* B) :
    HeightOneSpectrum A ≃ HeightOneSpectrum B where
  toFun p :=
    { asIdeal := Ideal.map (e : A →+* B) p.asIdeal
      isPrime := Ideal.map_isPrime_of_equiv e
      ne_bot := by
        intro hbot
        apply p.ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : e x ∈ Ideal.map (e : A →+* B) p.asIdeal := Ideal.mem_map_of_mem _ hx
        rw [hbot, Ideal.mem_bot] at hx'
        exact Ideal.mem_bot.mpr (e.injective (hx'.trans (map_zero e).symm)) }
  invFun q :=
    { asIdeal := Ideal.map (e.symm : B →+* A) q.asIdeal
      isPrime := Ideal.map_isPrime_of_equiv e.symm
      ne_bot := by
        intro hbot
        apply q.ne_bot
        rw [eq_bot_iff]
        intro y hy
        have hy' : e.symm y ∈ Ideal.map (e.symm : B →+* A) q.asIdeal := Ideal.mem_map_of_mem _ hy
        rw [hbot, Ideal.mem_bot] at hy'
        exact Ideal.mem_bot.mpr (e.symm.injective (hy'.trans (map_zero e.symm).symm)) }
  left_inv p := by
    ext x
    change x ∈ Ideal.map (e.symm : B →+* A) (Ideal.map (e : A →+* B) p.asIdeal) ↔ x ∈ p.asIdeal
    rw [Ideal.map_map, show (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id A from
      RingHom.ext e.symm_apply_apply, Ideal.map_id]
  right_inv q := by
    ext y
    change y ∈ Ideal.map (e : A →+* B) (Ideal.map (e.symm : B →+* A) q.asIdeal) ↔ y ∈ q.asIdeal
    rw [Ideal.map_map, show (e : A →+* B).comp (e.symm : B →+* A) = RingHom.id B from
      RingHom.ext e.apply_symm_apply, Ideal.map_id]

private lemma mem_ideal_map_pow_iff {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (n : ℕ) (r : A) :
    e r ∈ (Ideal.map (e : A →+* B) I) ^ n ↔ r ∈ I ^ n := by
  rw [← Ideal.map_pow]
  constructor
  · intro h
    have h' : e.symm (e r) ∈ Ideal.map (e.symm : B →+* A) (Ideal.map (e : A →+* B) (I ^ n)) :=
      Ideal.mem_map_of_mem _ h
    rw [Ideal.map_map, show (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id A from
      RingHom.ext e.symm_apply_apply, Ideal.map_id, e.symm_apply_apply] at h'
    exact h'
  · intro h
    exact Ideal.mem_map_of_mem _ h

private lemma intValuation_heightOneSpectrumEquiv {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] (e : A ≃+* B) (p : HeightOneSpectrum A) (r : A) :
    (heightOneSpectrumEquiv e p).intValuation (e r) = p.intValuation r := by
  let q := heightOneSpectrumEquiv e p
  have hle : ∀ n : ℕ, q.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) ↔
      p.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [q.intValuation_le_pow_iff_mem, p.intValuation_le_pow_iff_mem]
    exact mem_ideal_map_pow_iff e p.asIdeal n r
  by_cases hr : r = 0
  · subst hr; simp
  · have her : e r ≠ 0 := by simp [hr]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, p.intValuation r = WithZero.exp (-(n : ℤ)) :=
      ⟨_, p.intValuation_if_neg hr⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q.intValuation (e r) = WithZero.exp (-(m : ℤ)) :=
      ⟨_, q.intValuation_if_neg her⟩
    have h1 : m ≤ n := by
      have := (hle m).mp hm.le
      rw [hn, WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at this
      exact this
    have h2 : n ≤ m := by
      have := (hle n).mpr hn.le
      rw [hm, WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at this
      exact this
    rw [hm, hn, Nat.le_antisymm h1 h2]

private lemma valuation_heightOneSpectrumEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    (heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p).valuation L (e x) =
      p.valuation K x := by
  let eO := ringOfIntegersEquivOfRingEquiv e
  let q := heightOneSpectrumEquiv eO p
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hr_eq : e (algebraMap (𝓞 K) K r) = algebraMap (𝓞 L) L (eO r) := rfl
  have hs_eq : e (algebraMap (𝓞 K) K s) = algebraMap (𝓞 L) L (eO s) := rfl
  rw [map_div₀, hr_eq, hs_eq, Valuation.map_div, Valuation.map_div,
    valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_heightOneSpectrumEquiv eO p r,
    intValuation_heightOneSpectrumEquiv eO p s]

private lemma continuous_withVal_congr {A B : Type*} [Field A] [Field B]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {vA : Valuation A Γ₀} {vB : Valuation B Γ₀}
    (f : A ≃+* B) (hf : ∀ x : A, vB (f x) = vA x) :
    Continuous (WithVal.congr vA vB f) := by
  let ew := WithVal.congr vA vB f
  have hew : ∀ x : WithVal vA, Valued.v (ew x) = Valued.v x := fun x => hf x.ofVal
  refine continuous_of_continuousAt_zero ew.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨r, s0, hr0, hs0, hrs⟩ := Valuation.exists_div_eq_of_unit (Valued.v : Valuation (WithVal vB) Γ₀) γ
  have hfr0 : Valued.v (ew.symm r) ≠ 0 := by
    have : Valued.v (ew (ew.symm r)) = Valued.v (ew.symm r) := hew (ew.symm r)
    rw [ew.apply_symm_apply] at this
    rw [← this]
    exact hr0.ne'
  have hfs0 : Valued.v (ew.symm s0) ≠ 0 := by
    have : Valued.v (ew (ew.symm s0)) = Valued.v (ew.symm s0) := hew (ew.symm s0)
    rw [ew.apply_symm_apply] at this
    rw [← this]
    exact hs0.ne'
  have hden0 : Valued.v.restrict (ew.symm s0) ≠ 0 := by
    simpa only [ne_eq, Valuation.restrict_eq_zero_iff] using hfs0
  have hnum0 : Valued.v.restrict (ew.symm r) ≠ 0 := by
    simpa only [ne_eq, Valuation.restrict_eq_zero_iff] using hfr0
  let δ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal vA) Γ₀)))ˣ :=
    Units.mk0 (Valued.v.restrict (ew.symm r) / Valued.v.restrict (ew.symm s0))
      (div_ne_zero hnum0 hden0)
  have hnb : { x : WithVal vA | Valued.v.restrict x < δ.1 } ∈ 𝓝 (0 : WithVal vA) :=
    Valued.mem_nhds_zero.mpr ⟨δ, subset_rfl⟩
  refine Filter.mem_of_superset hnb fun x hx => hγ ?_
  have hs0' : (0 : MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal vB) Γ₀))) <
      Valued.v.restrict s0 :=
    (Valuation.restrict_pos_iff _ _).mpr hs0
  have hfs0' : (0 : MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal vA) Γ₀))) <
      Valued.v.restrict (ew.symm s0) :=
    (Valuation.restrict_pos_iff _ _).mpr (zero_lt_iff.mpr hfs0)
  have hx' : Valued.v.restrict x * Valued.v.restrict (ew.symm s0) < Valued.v.restrict (ew.symm r) := by
    have := hx
    change Valued.v.restrict x < Valued.v.restrict (ew.symm r) / Valued.v.restrict (ew.symm s0) at this
    rwa [lt_div_iff₀ hfs0'] at this
  rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt, map_mul,
    Valuation.embedding_restrict, Valuation.embedding_restrict, Valuation.embedding_restrict,
    ← Valuation.map_mul] at hx'
  have hfr : Valued.v (ew.symm r) = Valued.v r := by
    have := hew (ew.symm r); rw [ew.apply_symm_apply] at this; exact this.symm
  have hfs : Valued.v (ew.symm s0) = Valued.v s0 := by
    have := hew (ew.symm s0); rw [ew.apply_symm_apply] at this; exact this.symm
  have hfx' : Valued.v (ew x) * Valued.v s0 < Valued.v r := by
    rw [Valuation.map_mul, hfs, hfr, ← hew x] at hx'
    exact hx'
  change Valued.v.restrict (ew x) < γ.1
  rw [← hrs, lt_div_iff₀ hs0', ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt, map_mul,
    Valuation.embedding_restrict, Valuation.embedding_restrict, Valuation.embedding_restrict]
  exact hfx'

private noncomputable def adicCompletionEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) :
    p.adicCompletion K ≃+*
      (heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p).adicCompletion L :=
  let eO := ringOfIntegersEquivOfRingEquiv e
  let q := heightOneSpectrumEquiv eO p
  let ew : WithVal (p.valuation K) ≃+* WithVal (q.valuation L) :=
    WithVal.congr (p.valuation K) (q.valuation L) e
  have hcont : Continuous ew :=
    continuous_withVal_congr e (fun x => valuation_heightOneSpectrumEquiv e p x)
  have hcont_symm : Continuous ew.symm := by
    change Continuous (WithVal.congr (q.valuation L) (p.valuation K) e.symm)
    refine continuous_withVal_congr e.symm (fun y => ?_)
    have h := valuation_heightOneSpectrumEquiv e p (e.symm y)
    rw [e.apply_symm_apply] at h
    exact h.symm
  let eC : (p.valuation K).Completion ≃+* (q.valuation L).Completion :=
    UniformSpace.Completion.mapRingEquiv ew hcont hcont_symm
  ((adicCompletion.equiv K p).trans eC).trans (adicCompletion.equiv L q).symm

private lemma adicCompletionEquiv_continuous {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) :
    Continuous (adicCompletionEquiv e p) := by
  let eO := ringOfIntegersEquivOfRingEquiv e
  let q := heightOneSpectrumEquiv eO p
  let ew : WithVal (p.valuation K) ≃+* WithVal (q.valuation L) :=
    WithVal.congr (p.valuation K) (q.valuation L) e
  have h1 : Continuous (adicCompletion.equiv K p) := adicCompletion.continuous_toCompletion K p
  have h2 : Continuous (UniformSpace.Completion.map (ew : WithVal (p.valuation K) → WithVal (q.valuation L))) :=
    UniformSpace.Completion.continuous_map
  have h3 : Continuous (adicCompletion.equiv L q).symm := adicCompletion.continuous_ofCompletion L q
  exact h3.comp (h2.comp h1)

private lemma adicCompletionEquiv_coe {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    adicCompletionEquiv e p (x : p.adicCompletion K) = (e x : _) := by
  let eO := ringOfIntegersEquivOfRingEquiv e
  let q := heightOneSpectrumEquiv eO p
  let hcont : Continuous (WithVal.congr (p.valuation K) (q.valuation L) e :
      WithVal (p.valuation K) →+* WithVal (q.valuation L)) :=
    continuous_withVal_congr e (fun z => valuation_heightOneSpectrumEquiv e p z)
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom
      (WithVal.congr (p.valuation K) (q.valuation L) e :
        WithVal (p.valuation K) →+* WithVal (q.valuation L)) hcont
      (((WithVal.equiv (p.valuation K)).symm x : WithVal (p.valuation K)) :
        (p.valuation K).Completion) =
    (((WithVal.equiv (q.valuation L)).symm (e x) : WithVal (q.valuation L)) :
      (q.valuation L).Completion)
  exact UniformSpace.Completion.mapRingHom_coe hcont ((WithVal.equiv (p.valuation K)).symm x)

private lemma adicCompletionEquiv_valued {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K))
    (x : p.adicCompletion K) :
    Valued.v (adicCompletionEquiv e p x) = Valued.v x := by
  let eK := adicCompletionEquiv e p
  by_cases hx : x = 0
  · subst hx; simp
  · have hvx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff (Valued.v : Valuation (p.adicCompletion K) _)).mpr hx
    have hex0 : eK x ≠ 0 := fun h0 => hx (eK.injective (h0.trans (map_zero eK).symm))
    have hvec0 : Valued.v (eK x) ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation _ _)).mpr hex0
    have hU : { y : p.adicCompletion K | Valued.v y = Valued.v x } ∈ 𝓝 x :=
      Valued.locally_const hvx0
    have hV0 : { z | Valued.v z = Valued.v (eK x) } ∈ 𝓝 (eK x) :=
      Valued.locally_const hvec0
    have hV : eK ⁻¹' { z | Valued.v z = Valued.v (eK x) } ∈ 𝓝 x :=
      (adicCompletionEquiv_continuous e p).continuousAt.preimage_mem_nhds hV0
    have hUV : { y : p.adicCompletion K | Valued.v y = Valued.v x } ∩
        (eK ⁻¹' { z | Valued.v z = Valued.v (eK x) }) ∈ 𝓝 x :=
      Filter.inter_mem hU hV
    have hcl : x ∈ closure (Set.range (algebraMap K (p.adicCompletion K))) := by
      rw [(denseRange_algebraMap (R := 𝓞 K) (K := K) p).closure_range]
      trivial
    obtain ⟨y, hy, k, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hUV
    have h1 : Valued.v (k : p.adicCompletion K) = Valued.v x := hy.1
    have h2 : Valued.v (eK (k : p.adicCompletion K)) = Valued.v (eK x) := hy.2
    rw [← h1, ← h2]
    change Valued.v (eK (k : p.adicCompletion K)) = Valued.v (k : p.adicCompletion K)
    rw [adicCompletionEquiv_coe, adicCompletion.valued_coe, adicCompletion.valued_coe]
    exact valuation_heightOneSpectrumEquiv e p k

private noncomputable def adicCompletionIntegersEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) :
    p.adicCompletionIntegers K ≃+*
      (heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p).adicCompletionIntegers L :=
  let q := heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p
  let eK := adicCompletionEquiv e p
  { toFun x := ⟨eK x.1, by
      rw [mem_adicCompletionIntegers, adicCompletionEquiv_valued]
      exact (mem_adicCompletionIntegers (𝓞 K) K p).mp x.2⟩
    invFun y := ⟨eK.symm y.1, by
      rw [mem_adicCompletionIntegers]
      have hy : Valued.v (eK (eK.symm y.1)) = Valued.v (eK.symm y.1) :=
        adicCompletionEquiv_valued e p (eK.symm y.1)
      rw [eK.apply_symm_apply] at hy
      rw [← hy]
      exact (mem_adicCompletionIntegers (𝓞 L) L q).mp y.2⟩
    left_inv x := Subtype.ext (eK.symm_apply_apply _)
    right_inv y := Subtype.ext (eK.apply_symm_apply _)
    map_mul' x y := Subtype.ext (eK.map_mul _ _)
    map_add' x y := Subtype.ext (eK.map_add _ _) }

private lemma withZero_lt_one_le_exp_neg_one {v : WithZero (Multiplicative ℤ)} (hv : v < 1) :
    v ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_le
  · obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hv0
    have ha : Multiplicative.toAdd a < 0 := by
      simpa only [WithZero.coe_lt_one, ← toAdd_lt, toAdd_one] using hv
    change (WithZero.coe a : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ)
    rw [← ofAdd_toAdd a, ← WithZero.exp, WithZero.exp_le_exp]
    omega

private lemma valuation_maximalIdeal_adicCompletion_eq {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (x : p.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (p.adicCompletionIntegers K)).valuation
      (p.adicCompletion K) x = Valued.v x := by
  let R := p.adicCompletionIntegers K
  let K0 := p.adicCompletion K
  let mR := IsDiscreteValuationRing.maximalIdeal R
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmR_span : mR.asIdeal = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hv_pi : Valued.v (π : K0) = WithZero.exp (-1 : ℤ) := by
    obtain ⟨ϖ0, hϖ0⟩ := p.valuation_exists_uniformizer K
    let ϖ : K0 := (ϖ0 : K0)
    have hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ) := by
      change Valued.v (ϖ0 : K0) = WithZero.exp (-1 : ℤ)
      rw [adicCompletion.valued_coe]
      exact hϖ0
    have hϖ_mem : ϖ ∈ R := by
      rw [mem_adicCompletionIntegers (𝓞 K) K p, hϖ]
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      decide
    let ϖR : R := ⟨ϖ, hϖ_mem⟩
    have hϖ_ideal : ϖR ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact ne_of_lt (by rw [show (ϖR : K0) = ϖ from rfl, hϖ, ← WithZero.exp_zero,
        WithZero.exp_lt_exp]; decide)
    have hmem : ϖR ∈ Ideal.span {π} := hmR_span ▸ hϖ_ideal
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hϖ_eq : (ϖ : K0) = (π : K0) * (c : K0) :=
      congrArg (fun r : R => (r : K0)) hc
    have hpi_not_unit : ¬ IsUnit π := hπ.not_isUnit
    have hpi_lt : Valued.v (π : K0) < 1 := by
      refine lt_of_le_of_ne ((mem_adicCompletionIntegers (𝓞 K) K p).mp π.2) ?_
      intro h1
      exact hpi_not_unit (adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h1)
    have hpi_le : Valued.v (π : K0) ≤ WithZero.exp (-1 : ℤ) :=
      withZero_lt_one_le_exp_neg_one hpi_lt
    have hc_le : Valued.v (c : K0) ≤ 1 := (mem_adicCompletionIntegers (𝓞 K) K p).mp c.2
    have hprod : Valued.v (π : K0) * Valued.v (c : K0) = WithZero.exp (-1 : ℤ) := by
      rw [← Valuation.map_mul, ← hϖ_eq, hϖ]
    apply le_antisymm hpi_le
    rw [← hprod]
    exact mul_le_of_le_one_right zero_le hc_le
  have hm_pi : mR.valuation K0 (algebraMap R K0 π) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_of_algebraMap, mR.intValuation_singleton hπ.ne_zero hmR_span]
  have hsub : ∀ r : R, mR.valuation K0 (algebraMap R K0 r) = Valued.v (r : K0) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
      have hu1 : mR.valuation K0 (algebraMap R K0 u) = 1 := by
        rw [valuation_of_algebraMap, intValuation_eq_one_iff]
        change (u : R) ∉ IsLocalRing.maximalIdeal R
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
        exact u.isUnit
      have hu2 : Valued.v ((u : R) : K0) = 1 :=
        adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
      rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, hu1, hm_pi, one_mul]
      rw [show (((u * π ^ n : R) : K0)) = ((u : R) : K0) * ((π : K0) ^ n) by
        push_cast; rfl]
      rw [Valuation.map_mul, Valuation.map_pow, hu2, hv_pi, one_mul]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
  change mR.valuation K0 (algebraMap R K0 a / algebraMap R K0 b) =
    Valued.v ((a : K0) / (b : K0))
  rw [Valuation.map_div, Valuation.map_div, hsub a, hsub b]

private lemma prime_natAbs_ge_two_of_heightOneSpectrum_rat (p : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ q : ℕ, 2 ≤ q ∧ Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) p.asIdeal =
      Ideal.span {(q : ℤ)} := by
  let eZ := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := Ideal.map (eZ : 𝓞 ℚ →+* ℤ) p.asIdeal
  have hIp : I.IsPrime := Ideal.map_isPrime_of_equiv eZ
  have hIne : I ≠ ⊥ := by
    intro hbot
    apply p.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hx' : eZ x ∈ I := Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hx'
    exact Ideal.mem_bot.mpr (eZ.injective (hx'.trans (map_zero eZ).symm))
  let d := Submodule.IsPrincipal.generator I
  have hI_span : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hIne
    rw [hI_span, hd0, Ideal.span_singleton_zero]
  have hd_not_unit : ¬ IsUnit d := by
    intro hdu
    apply hIp.ne_top
    rw [hI_span, Ideal.span_singleton_eq_top]
    exact hdu
  have hq : 2 ≤ d.natAbs := by
    have h0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_ne
    have h1 : d.natAbs ≠ 1 := by
      intro h
      rcases Int.natAbs_eq_iff.mp (by rw [h]; rfl : d.natAbs = (1 : ℤ).natAbs) with hd1 | hd1
      · exact hd_not_unit (hd1 ▸ isUnit_one)
      · exact hd_not_unit (hd1 ▸ isUnit_one.neg)
    omega
  refine ⟨d.natAbs, hq, ?_⟩
  change I = Ideal.span {(d.natAbs : ℤ)}
  rw [hI_span]
  ext z
  simp only [Ideal.mem_span_singleton, Int.natAbs_dvd]

private lemma exp_neg_one_le_intValuation_two_three (p : HeightOneSpectrum (𝓞 ℚ)) :
    WithZero.exp (-1 : ℤ) ≤ p.intValuation (algebraMap ℤ (𝓞 ℚ) 2) ∧
    WithZero.exp (-1 : ℤ) ≤ p.intValuation (algebraMap ℤ (𝓞 ℚ) 3) := by
  obtain ⟨q, hq, hI⟩ := prime_natAbs_ge_two_of_heightOneSpectrum_rat p
  let eZ := Rat.ringOfIntegersEquiv
  have hnot : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (algebraMap ℤ (𝓞 ℚ) k) ∉ p.asIdeal ^ 2 := by
    intro k hk1 hk3 hmem
    have hmem' : eZ (algebraMap ℤ (𝓞 ℚ) k) ∈ (Ideal.map (eZ : 𝓞 ℚ →+* ℤ) p.asIdeal) ^ 2 :=
      (mem_ideal_map_pow_iff eZ p.asIdeal 2 _).mpr hmem
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem'
    have hez : eZ (algebraMap ℤ (𝓞 ℚ) k) = (k : ℤ) := by
      have : eZ.symm (k : ℤ) = algebraMap ℤ (𝓞 ℚ) k := by
        ext
        simp
      rw [← this, eZ.apply_symm_apply]
    rw [hez] at hmem'
    have hdvd : q ^ 2 ∣ k := by exact_mod_cast hmem'
    have hle : q ^ 2 ≤ k := Nat.le_of_dvd (by omega) hdvd
    nlinarith
  have hle_lt : ∀ a : WithZero (Multiplicative ℤ),
      ¬ a ≤ WithZero.exp (-2 : ℤ) → WithZero.exp (-1 : ℤ) ≤ a := by
    intro a ha
    by_contra hlt
    rw [not_le] at hlt
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ha zero_le
    · obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
      have hu : Multiplicative.toAdd u < -1 := by
        change (WithZero.coe u : WithZero (Multiplicative ℤ)) < WithZero.exp (-1 : ℤ) at hlt
        rw [← ofAdd_toAdd u, ← WithZero.exp, WithZero.exp_lt_exp] at hlt
        exact hlt
      apply ha
      rw [← ofAdd_toAdd u, ← WithZero.exp, WithZero.exp_le_exp]
      omega
  constructor
  · apply hle_lt
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, p.intValuation_le_pow_iff_mem]
    exact hnot 2 (by decide) (by decide)
  · apply hle_lt
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, p.intValuation_le_pow_iff_mem]
    exact hnot 3 (by decide) (by decide)

private lemma two_three_val_props (K : Type) [Field K] [NumberField K]
    (e : ℚ ≃+* K) (p : HeightOneSpectrum (𝓞 ℚ)) :
    let q := heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p
    let v := (IsDiscreteValuationRing.maximalIdeal (q.adicCompletionIntegers K)).valuation
      (q.adicCompletion K)
    (v 2 = 1 ∨ v 3 = 1) ∧ WithZero.exp (-1 : ℤ) ≤ v 2 ∧ WithZero.exp (-1 : ℤ) ≤ v 3 := by
  intro q v
  let eK := adicCompletionEquiv e p
  have hv_eq : ∀ x : p.adicCompletion ℚ, v (eK x) = Valued.v x := by
    intro x
    rw [valuation_maximalIdeal_adicCompletion_eq q (eK x)]
    exact adicCompletionEquiv_valued e p x
  have hv2 : v 2 = p.intValuation (algebraMap ℤ (𝓞 ℚ) 2) := by
    rw [← map_ofNat eK 2, hv_eq, ← map_ofNat (algebraMap ℚ (p.adicCompletion ℚ)) 2,
      algebraMap_adicCompletion, Function.comp_apply, adicCompletion.valued_coe, map_ofNat]
    have h2' : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) 2) := by norm_cast
    rw [h2', valuation_of_algebraMap]
  have hv3 : v 3 = p.intValuation (algebraMap ℤ (𝓞 ℚ) 3) := by
    rw [← map_ofNat eK 3, hv_eq, ← map_ofNat (algebraMap ℚ (p.adicCompletion ℚ)) 3,
      algebraMap_adicCompletion, Function.comp_apply, adicCompletion.valued_coe, map_ofNat]
    have h3' : (3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) 3) := by norm_cast
    rw [h3', valuation_of_algebraMap]
  have hbd := exp_neg_one_le_intValuation_two_three p
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have h2lt : v 2 < 1 := lt_of_le_of_ne (by rw [hv2]; exact p.intValuation_le_one _) hnot.1
    have h3lt : v 3 < 1 := lt_of_le_of_ne (by rw [hv3]; exact p.intValuation_le_one _) hnot.2
    have h1 : v (3 - 2) ≤ max (v 3) (v 2) := by
      rw [sub_eq_add_neg]
      simpa only [Valuation.map_neg] using v.map_add 3 (-2)
    rw [show (3 : q.adicCompletion K) - 2 = 1 by norm_num, Valuation.map_one] at h1
    exact (max_lt h3lt h2lt).not_ge h1
  · rw [hv2]; exact hbd.1
  · rw [hv3]; exact hbd.2

private lemma withZero_pow_eq_one_iff {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0) :
    x ^ n = 1 ↔ x = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy x 1 with hlt | heq | hgt
    · exact absurd h (pow_lt_one₀ zero_le hlt hn).ne
    · exact heq
    · exact absurd h (one_lt_pow₀ hgt hn).ne'
  · rintro rfl; exact one_pow n

private lemma integralModel_val_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
    v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma silverman_minimal_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {M₁ M₂ : WeierstrassCurve K} [IsMinimal R M₁] [IsMinimal R M₂]
    (hΔ : M₂.Δ ≠ 0) (C : VariableChange K) (hC : M₁ = C • M₂)
    (h23 : let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
      (v 2 = 1 ∨ v 3 = 1) ∧ WithZero.exp (-1 : ℤ) ≤ v 2 ∧ WithZero.exp (-1 : ℤ) ≤ v 3) :
    let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
    v (C.u : K) = 1 ∧ v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1 := by
  intro v
  rcases integralModel_val_le_one (R := R) M₁ with ⟨ha1', ha2', ha3', ha4', ha6'⟩
  rcases integralModel_val_le_one (R := R) M₂ with ⟨ha1, ha2, ha3, ha4, ha6⟩
  have hval_Δ : v M₁.Δ = v M₂.Δ := by
    have h1 := (IsMinimal.val_Δ_maximal (R := R) (W := M₂)).2
      (by rw [← hC]; infer_instance : IsIntegral R (C • M₂))
    have h2 := (IsMinimal.val_Δ_maximal (R := R) (W := M₁)).2 (by
      have : C⁻¹ • M₁ = M₂ := by rw [hC, ← mul_smul, inv_mul_cancel, one_smul]
      rw [this]; infer_instance : IsIntegral R (C⁻¹ • M₁))
    have h1' : v M₂.Δ ≤ v M₁.Δ → v M₁.Δ ≤ v M₂.Δ := by
      dsimp only at h1
      simp only [one_smul, ← hC, ← Subtype.coe_le_coe] at h1
      rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h1
      exact h1
    have h2' : v M₁.Δ ≤ v M₂.Δ → v M₂.Δ ≤ v M₁.Δ := by
      have hM2 : C⁻¹ • M₁ = M₂ := by rw [hC, ← mul_smul, inv_mul_cancel, one_smul]
      dsimp only at h2
      simp only [one_smul, hM2, ← Subtype.coe_le_coe] at h2
      rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h2
      exact h2
    rcases le_total (v M₁.Δ) (v M₂.Δ) with hle | hle
    · exact le_antisymm hle (h2' hle)
    · exact le_antisymm (h1' hle) hle
  have hv_u : v (C.u : K) = 1 := by
    have hΔ_eq : M₁.Δ = (C.u : K)⁻¹ ^ 12 * M₂.Δ := by
      rw [hC, variableChange_Δ, Units.val_inv_eq_inv_val]
    have hv_Δ0 : v M₂.Δ ≠ 0 := fun h0 => hΔ ((Valuation.zero_iff v).mp h0)
    have hpow : (v (C.u : K)⁻¹) ^ 12 = 1 := by
      have := congrArg v hΔ_eq
      rw [hval_Δ, Valuation.map_mul, Valuation.map_pow] at this
      exact mul_right_cancel₀ hv_Δ0 (by simpa only [one_mul] using this.symm)
    have hinv1 : v (C.u : K)⁻¹ = 1 := (withZero_pow_eq_one_iff (by decide)).mp hpow
    rw [Valuation.map_inv, inv_eq_one] at hinv1
    exact hinv1
  have hsmul_a1 : (C.u : K) * M₁.a₁ - M₂.a₁ = 2 * C.s := by
    have := congrArg WeierstrassCurve.a₁ hC
    rw [variableChange_a₁] at this
    have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
    calc (C.u : K) * M₁.a₁ - M₂.a₁
        = (C.u : K) * ((C.u⁻¹ : K) * (M₂.a₁ + 2 * C.s)) - M₂.a₁ := by
            rw [this, Units.val_inv_eq_inv_val]
      _ = 2 * C.s := by field_simp [hu0]; ring
  have hsmul_a2 : (C.u : K) ^ 2 * M₁.a₂ - M₂.a₂ + C.s * M₂.a₁ + C.s ^ 2 = 3 * C.r := by
    have := congrArg WeierstrassCurve.a₂ hC
    rw [variableChange_a₂] at this
    have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
    calc (C.u : K) ^ 2 * M₁.a₂ - M₂.a₂ + C.s * M₂.a₁ + C.s ^ 2
        = (C.u : K) ^ 2 * ((C.u⁻¹ : K) ^ 2 * (M₂.a₂ - C.s * M₂.a₁ + 3 * C.r - C.s ^ 2))
            - M₂.a₂ + C.s * M₂.a₁ + C.s ^ 2 := by rw [this, Units.val_inv_eq_inv_val]
      _ = 3 * C.r := by field_simp [hu0]; ring
  have hsmul_a4 :
      (C.u : K) ^ 4 * M₁.a₄ - M₂.a₄ + C.s * M₂.a₃ - 2 * C.r * M₂.a₂ +
          (C.t + C.r * C.s) * M₂.a₁ + 2 * C.s * C.t = 3 * C.r ^ 2 := by
    have := congrArg WeierstrassCurve.a₄ hC
    rw [variableChange_a₄] at this
    have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
    calc (C.u : K) ^ 4 * M₁.a₄ - M₂.a₄ + C.s * M₂.a₃ - 2 * C.r * M₂.a₂ +
            (C.t + C.r * C.s) * M₂.a₁ + 2 * C.s * C.t
        = (C.u : K) ^ 4 * ((C.u⁻¹ : K) ^ 4 * (M₂.a₄ - C.s * M₂.a₃ + 2 * C.r * M₂.a₂ -
            (C.t + C.r * C.s) * M₂.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t)) - M₂.a₄ + C.s * M₂.a₃ -
            2 * C.r * M₂.a₂ + (C.t + C.r * C.s) * M₂.a₁ + 2 * C.s * C.t := by
              rw [this, Units.val_inv_eq_inv_val]
      _ = 3 * C.r ^ 2 := by field_simp [hu0]; ring
  have hsmul_a6 :
      C.r ^ 3 - C.t ^ 2 = ((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) - C.r * M₂.a₄ -
          C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁) := by
    have := congrArg WeierstrassCurve.a₆ hC
    rw [variableChange_a₆] at this
    have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
    calc C.r ^ 3 - C.t ^ 2
        = ((C.u : K) ^ 6 * ((C.u⁻¹ : K) ^ 6 * (M₂.a₆ + C.r * M₂.a₄ + C.r ^ 2 * M₂.a₂ +
            C.r ^ 3 - C.t * M₂.a₃ - C.t ^ 2 - C.r * C.t * M₂.a₁)) - M₂.a₆) -
            C.r * M₂.a₄ - C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁) := by
            field_simp [hu0]; ring
      _ = ((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) - C.r * M₂.a₄ -
            C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁) := by
              simp only [this, Units.val_inv_eq_inv_val]
  have hv_2s : v (2 * C.s) ≤ 1 := by
    rw [← hsmul_a1]
    refine (v.map_sub _ _).trans (max_le ?_ ha1)
    rw [Valuation.map_mul, hv_u, one_mul]
    exact ha1'
  have hv2_pos : 0 < v 2 := lt_of_lt_of_le (by simp) h23.2.1
  have hv_s_le : v C.s ≤ (v 2)⁻¹ := by
    rw [Valuation.map_mul] at hv_2s
    rw [inv_eq_one_div, le_div_iff₀ hv2_pos, mul_comm]
    exact hv_2s
  have hv_a6_diff : v ((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) ≤ 1 := by
    refine (v.map_sub _ _).trans (max_le ?_ ha6)
    rw [Valuation.map_mul, Valuation.map_pow, hv_u, one_pow, one_mul]
    exact ha6'
  have hv_a2_diff : v ((C.u : K) ^ 2 * M₁.a₂ - M₂.a₂) ≤ 1 := by
    refine (v.map_sub _ _).trans (max_le ?_ ha2)
    rw [Valuation.map_mul, Valuation.map_pow, hv_u, one_pow, one_mul]
    exact ha2'
  have hv_a4_diff : v ((C.u : K) ^ 4 * M₁.a₄ - M₂.a₄) ≤ 1 := by
    refine (v.map_sub _ _).trans (max_le ?_ ha4)
    rw [Valuation.map_mul, Valuation.map_pow, hv_u, one_pow, one_mul]
    exact ha4'
  have hv_r : v C.r ≤ 1 := by
    by_contra hr1
    rw [not_le] at hr1
    have hr2_lt : v C.r ^ 2 < v C.r ^ 3 := by
      rw [pow_succ _ 2]
      exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hr1) 2) hr1
    have hr1_lt : v C.r < v C.r ^ 3 :=
      (by rw [sq]; exact lt_mul_of_one_lt_right (zero_lt_one.trans hr1) hr1 : v C.r < v C.r ^ 2).trans hr2_lt
    have hpow_rt : v C.r ^ 3 = v C.t ^ 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hr_lt_t : v C.r < v C.t := by
          have hr2_lt_t2 : v C.r ^ 2 < v C.t ^ 2 := hr2_lt.trans hlt
          by_contra hle; rw [not_lt] at hle
          exact hr2_lt_t2.not_ge (pow_le_pow_left₀ zero_le hle 2)
        have htr_lt : v C.t * v C.r < v C.t ^ 2 := by
          rw [sq]; exact mul_lt_mul_of_pos_left hr_lt_t ((zero_lt_one.trans hr1).trans hr_lt_t)
        have ht2_gt1 : 1 < v C.t ^ 2 := (one_lt_pow₀ hr1 (by decide)).trans hlt
        have hrhs : v (((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) - C.r * M₂.a₄ -
            C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁)) < v C.t ^ 2 := by
          refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt (hv_a6_diff.trans_lt ht2_gt1) ?_)
              rw [Valuation.map_mul]
              exact (mul_le_of_le_one_right zero_le ha4).trans_lt (hr1_lt.trans hlt)
            · rw [Valuation.map_mul, Valuation.map_pow]
              exact (mul_le_of_le_one_right zero_le ha2).trans_lt (hr2_lt.trans hlt)
          · rw [Valuation.map_mul]
            have ha31 : v (M₂.a₃ + C.r * M₂.a₁) ≤ v C.r := by
              refine (v.map_add _ _).trans (max_le (ha3.trans hr1.le) ?_)
              rw [Valuation.map_mul]; exact mul_le_of_le_one_right zero_le ha1
            exact (mul_le_mul_of_nonneg_left ha31 zero_le).trans_lt htr_lt
        have hlhs : v (C.r ^ 3 - C.t ^ 2) = v C.t ^ 2 := by
          rw [← Valuation.map_pow]
          exact v.map_sub_eq_of_lt_right (by simpa only [Valuation.map_pow] using hlt)
        rw [hsmul_a6] at hlhs
        exact hrhs.ne hlhs
      · have htr_lt : v C.t * v C.r < v C.r ^ 3 := by
          by_contra hle; rw [not_lt] at hle
          have h2 : (v C.r ^ 3) ^ 2 ≤ (v C.t * v C.r) ^ 2 :=
            pow_le_pow_left₀ zero_le hle 2
          have h3 : (v C.t * v C.r) ^ 2 < v C.r ^ 6 := by
            rw [mul_pow]
            have h6 : v C.t ^ 2 * v C.r ^ 2 < v C.r ^ 3 * v C.r ^ 2 :=
              mul_lt_mul_of_pos_right hgt (pow_pos (zero_lt_one.trans hr1) 2)
            have h7 : v C.r ^ 3 * v C.r ^ 2 < v C.r ^ 6 := by
              rw [← pow_add]; exact pow_lt_pow_right₀ hr1 (by decide)
            exact h6.trans h7
          rw [← pow_mul] at h2
          exact (h2.trans_lt h3).false
        have hr3_gt1 : 1 < v C.r ^ 3 := one_lt_pow₀ hr1 (by decide)
        have hrhs : v (((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) - C.r * M₂.a₄ -
            C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁)) < v C.r ^ 3 := by
          refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt (hv_a6_diff.trans_lt hr3_gt1) ?_)
              rw [Valuation.map_mul]
              exact (mul_le_of_le_one_right zero_le ha4).trans_lt hr1_lt
            · rw [Valuation.map_mul, Valuation.map_pow]
              exact (mul_le_of_le_one_right zero_le ha2).trans_lt hr2_lt
          · rw [Valuation.map_mul]
            have ha31 : v (M₂.a₃ + C.r * M₂.a₁) ≤ v C.r := by
              refine (v.map_add _ _).trans (max_le (ha3.trans hr1.le) ?_)
              rw [Valuation.map_mul]; exact mul_le_of_le_one_right zero_le ha1
            exact (mul_le_mul_of_nonneg_left ha31 zero_le).trans_lt htr_lt
        have hlhs : v (C.r ^ 3 - C.t ^ 2) = v C.r ^ 3 := by
          rw [← Valuation.map_pow]
          exact v.map_sub_eq_of_lt_left (by simpa only [Valuation.map_pow] using hgt)
        rw [hsmul_a6] at hlhs
        exact hrhs.ne hlhs
    have hr0 : v C.r ≠ 0 := (zero_lt_one.trans hr1).ne'
    have ht0 : v C.t ≠ 0 := by
      intro ht0; rw [ht0, zero_pow (by decide)] at hpow_rt; exact hr0 (eq_zero_of_pow_eq_zero hpow_rt)
    obtain ⟨ur, hur⟩ := WithZero.ne_zero_iff_exists.mp hr0
    obtain ⟨ut, hut⟩ := WithZero.ne_zero_iff_exists.mp ht0
    let a : ℤ := Multiplicative.toAdd ur
    let b : ℤ := Multiplicative.toAdd ut
    have ha_pos : 0 < a := by
      rw [← hur, ← WithZero.coe_one, WithZero.coe_lt_coe, ← toAdd_lt, toAdd_one] at hr1
      exact hr1
    have hvr_exp : v C.r = WithZero.exp a := by
      rw [← hur]; exact (congrArg WithZero.coe (ofAdd_toAdd ur)).symm
    have hvt_exp : v C.t = WithZero.exp b := by
      rw [← hut]; exact (congrArg WithZero.coe (ofAdd_toAdd ut)).symm
    have hab : 3 * a = 2 * b := by
      rw [hvr_exp, hvt_exp, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at hpow_rt
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hpow_rt
      exact hpow_rt
    have ha_ge_2 : 2 ≤ a := by omega
    by_cases hv2_1 : v 2 = 1
    · have hvs1 : v C.s ≤ 1 := by simpa only [hv2_1, inv_one] using hv_s_le
      have hv_3r : v (3 * C.r) ≤ 1 := by
        rw [← hsmul_a2]
        refine (v.map_add _ _).trans (max_le ?_ (by rw [Valuation.map_pow]; exact pow_le_one' hvs1 2))
        refine (v.map_add _ _).trans (max_le hv_a2_diff ?_)
        rw [Valuation.map_mul]; exact mul_le_one' hvs1 ha1
      rw [Valuation.map_mul] at hv_3r
      have h3r_le : WithZero.exp (-1 : ℤ) * v C.r ≤ 1 :=
        (mul_le_mul_of_nonneg_right h23.2.2 zero_le).trans hv_3r
      rw [hvr_exp, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at h3r_le
      omega
    · have hv3_1 : v 3 = 1 := h23.1.resolve_left hv2_1
      have hv2_le1 : v 2 ≤ 1 := by
        simpa only [map_ofNat] using
          ((IsDiscreteValuationRing.maximalIdeal R).valuation_le_one (K := K) (2 : R))
      have hv2_lt1 : v 2 < 1 := lt_of_le_of_ne hv2_le1 hv2_1
      have hv2_eq : v 2 = WithZero.exp (-1 : ℤ) :=
        le_antisymm (withZero_lt_one_le_exp_neg_one hv2_lt1) h23.2.1
      have hvs_exp1 : v C.s ≤ WithZero.exp 1 := by
        simpa only [hv2_eq, ← WithZero.exp_neg, neg_neg] using hv_s_le
      have hvs2_le : v C.s ^ 2 ≤ WithZero.exp 2 := by
        refine (pow_le_pow_left₀ zero_le hvs_exp1 2).trans_eq ?_
        rw [← WithZero.exp_nsmul]; rfl
      have hv_3r : v (3 * C.r) = WithZero.exp a := by
        rw [Valuation.map_mul, hv3_1, one_mul, hvr_exp]
      have ha_le_2 : a ≤ 2 := by
        by_contra ha_gt; rw [not_le] at ha_gt
        have hlt_s2 : v C.s ^ 2 < WithZero.exp a :=
          hvs2_le.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have hlt_a2 : v ((C.u : K) ^ 2 * M₁.a₂ - M₂.a₂) < WithZero.exp a :=
          hv_a2_diff.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have hlt_sa1 : v (C.s * M₂.a₁) < WithZero.exp a := by
          have : v (C.s * M₂.a₁) ≤ WithZero.exp 1 := by
            rw [Valuation.map_mul]; exact (mul_le_of_le_one_right zero_le ha1).trans hvs_exp1
          exact this.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have hrhs : v ((C.u : K) ^ 2 * M₁.a₂ - M₂.a₂ + C.s * M₂.a₁ + C.s ^ 2) < WithZero.exp a := by
          refine (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt hlt_a2 hlt_sa1)) ?_)
          rw [Valuation.map_pow]; exact hlt_s2
        rw [hsmul_a2, hv_3r] at hrhs
        exact hrhs.false
      have ha_eq2 : a = 2 := by omega
      have hb_eq3 : b = 3 := by omega
      have hvr_2 : v C.r = WithZero.exp 2 := by rw [hvr_exp, ha_eq2]
      have hvt_3 : v C.t = WithZero.exp 3 := by rw [hvt_exp, hb_eq3]
      have hv_3r2 : v (3 * C.r ^ 2) = WithZero.exp 4 := by
        rw [Valuation.map_mul, hv3_1, one_mul, Valuation.map_pow, hvr_2, ← WithZero.exp_nsmul]; rfl
      have hle_t1 : v ((C.u : K) ^ 4 * M₁.a₄ - M₂.a₄) ≤ WithZero.exp 3 :=
        hv_a4_diff.trans (WithZero.exp_le_exp.mpr (by decide))
      have hle_t2 : v (C.s * M₂.a₃) ≤ WithZero.exp 3 := by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_right zero_le ha3).trans
          (hvs_exp1.trans (WithZero.exp_le_exp.mpr (by decide)))
      have hle_t3 : v (2 * C.r * M₂.a₂) ≤ WithZero.exp 3 := by
        rw [Valuation.map_mul, Valuation.map_mul, hv2_eq, hvr_2]
        refine (mul_le_of_le_one_right zero_le ha2).trans ?_
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; decide
      have hle_t4 : v ((C.t + C.r * C.s) * M₂.a₁) ≤ WithZero.exp 3 := by
        rw [Valuation.map_mul]
        refine (mul_le_of_le_one_right zero_le ha1).trans ((v.map_add _ _).trans (max_le hvt_3.le ?_))
        rw [Valuation.map_mul, hvr_2]
        exact (mul_le_mul_of_nonneg_left hvs_exp1 zero_le).trans
          (by rw [← WithZero.exp_add, WithZero.exp_le_exp]; decide)
      have hle_t5 : v (2 * C.s * C.t) ≤ WithZero.exp 3 := by
        rw [Valuation.map_mul, Valuation.map_mul, hv2_eq, hvt_3]
        have h2s : WithZero.exp (-1 : ℤ) * v C.s ≤ 1 := by
          have : WithZero.exp (-1 : ℤ) * v C.s ≤ WithZero.exp (-1 : ℤ) * WithZero.exp 1 :=
            mul_le_mul_of_nonneg_left hvs_exp1 zero_le
          simpa only [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] using this
        exact (mul_le_mul_of_nonneg_right h2s zero_le).trans (by rw [one_mul])
      have hle_lhs : v (3 * C.r ^ 2) ≤ WithZero.exp 3 := by
        rw [← hsmul_a4]
        refine (v.map_add _ _).trans (max_le ?_ hle_t5)
        refine (v.map_add _ _).trans (max_le ?_ hle_t4)
        refine (v.map_sub _ _).trans (max_le ?_ hle_t3)
        exact (v.map_add _ _).trans (max_le hle_t1 hle_t2)
      rw [hv_3r2, WithZero.exp_le_exp] at hle_lhs
      omega
  have hv_t : v C.t ≤ 1 := by
    by_contra ht1
    rw [not_le] at ht1
    have ht_lt_t2 : v C.t < v C.t ^ 2 := by
      rw [sq]; exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have ht2_gt1 : 1 < v C.t ^ 2 := one_lt_pow₀ ht1 (by decide)
    have hr3_le1 : v (C.r ^ 3) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hv_r 3
    have ha31 : v (M₂.a₃ + C.r * M₂.a₁) ≤ 1 := by
      refine (v.map_add _ _).trans (max_le ha3 ?_)
      rw [Valuation.map_mul]; exact mul_le_one' hv_r ha1
    have hrhs : v (((C.u : K) ^ 6 * M₁.a₆ - M₂.a₆) - C.r * M₂.a₄ -
        C.r ^ 2 * M₂.a₂ + C.t * (M₂.a₃ + C.r * M₂.a₁)) < v C.t ^ 2 := by
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt (hv_a6_diff.trans_lt ht2_gt1) ?_)
          rw [Valuation.map_mul]; exact (mul_le_one' hv_r ha4).trans_lt ht2_gt1
        · rw [Valuation.map_mul, Valuation.map_pow]
          exact (mul_le_one' (pow_le_one' hv_r 2) ha2).trans_lt ht2_gt1
      · rw [Valuation.map_mul]
        exact (mul_le_of_le_one_right zero_le ha31).trans_lt ht_lt_t2
    have hlhs : v (C.r ^ 3 - C.t ^ 2) = v C.t ^ 2 := by
      rw [← Valuation.map_pow]
      exact v.map_sub_eq_of_lt_right (by rw [Valuation.map_pow (x := C.t)]; exact hr3_le1.trans_lt ht2_gt1)
    rw [hsmul_a6] at hlhs
    exact hrhs.ne hlhs
  have hv_s : v C.s ≤ 1 := by
    by_contra hs1
    rw [not_le] at hs1
    have hs_lt_s2 : v C.s < v C.s ^ 2 := by
      rw [sq]; exact lt_mul_of_one_lt_right (zero_lt_one.trans hs1) hs1
    have hs2_gt1 : 1 < v C.s ^ 2 := one_lt_pow₀ hs1 (by decide)
    have hv_3r_le1 : v (3 * C.r) ≤ 1 := by
      rw [Valuation.map_mul]
      exact mul_le_one'
        (by simpa only [map_ofNat] using
          ((IsDiscreteValuationRing.maximalIdeal R).valuation_le_one (K := K) (3 : R)))
        hv_r
    have hlhs_lt : v ((C.u : K) ^ 2 * M₁.a₂ - M₂.a₂ + C.s * M₂.a₁) < v C.s ^ 2 := by
      refine (v.map_add _ _).trans_lt (max_lt (hv_a2_diff.trans_lt hs2_gt1) ?_)
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right zero_le ha1).trans_lt hs_lt_s2
    have hsm : v ((C.u : K) ^ 2 * M₁.a₂ - M₂.a₂ + C.s * M₂.a₁ + C.s ^ 2) = v C.s ^ 2 := by
      rw [← Valuation.map_pow]
      exact v.map_add_eq_of_lt_right (by rw [Valuation.map_pow]; exact hlhs_lt)
    rw [hsmul_a2] at hsm
    exact (hv_3r_le1.trans_lt hs2_gt1).ne hsm
  exact ⟨hv_u, hv_r, hv_s, hv_t⟩

private lemma splitQuad_variableChange {R : Type*} [CommRing R]
    (C : VariableChange R) (W : WeierstrassCurve R) :
    let Q : WeierstrassCurve R → R[X] := fun V =>
      Polynomial.C V.c₄ * Polynomial.X ^ 2 + Polynomial.C (V.a₁ * V.c₄) * Polynomial.X -
        Polynomial.C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
    Polynomial.C ((C.u : R) ^ 6) * Q (C • W) =
      (Q W).comp (Polynomial.C (C.u : R) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hu : (C.u : R) * (↑(C.u⁻¹) : R) = 1 := C.u.mul_inv
  have hL : Polynomial.C ((C.u : R) ^ 6) * Q (C • W) =
      Polynomial.C ((C.u : R) ^ 6 * (C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C.u : R) ^ 6 * ((C • W).a₁ * (C • W).c₄)) * Polynomial.X -
      Polynomial.C ((C.u : R) ^ 6 * (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ +
        (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, mul_sub, mul_add, ← mul_assoc, ← Polynomial.C_mul]
  have hR : (Q W).comp (Polynomial.C (C.u : R) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : R) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * W.c₄ * (C.u : R) * C.s + W.a₁ * W.c₄ * (C.u : R)) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_add, _root_.map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hc4 : (C.u : R) ^ 6 * (C • W).c₄ = W.c₄ * (C.u : R) ^ 2 := by
    rw [variableChange_c₄]
    linear_combination W.c₄ * (C.u : R) ^ 2 * pow_mul_pow_eq_one 4 hu
  have ha1c4 : (C.u : R) ^ 6 * ((C • W).a₁ * (C • W).c₄) =
      2 * W.c₄ * (C.u : R) * C.s + W.a₁ * W.c₄ * (C.u : R) := by
    rw [variableChange_a₁, variableChange_c₄]
    linear_combination (W.a₁ + 2 * C.s) * W.c₄ * (C.u : R) * pow_mul_pow_eq_one 5 hu
  have hconst : (C.u : R) ^ 6 * (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ +
        (C • W).a₂ * (C • W).c₄) =
      -(W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s - (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    rw [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂, variableChange_c₄]
    have hcb : 54 * (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3) -
        3 * (W.b₂ + 12 * C.r) * (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2) +
        (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * W.c₄ =
        -(W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s - (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
      simp only [b₂, b₄, b₆, c₄]
      ring
    calc (C.u : R) ^ 6 * (54 * ((↑(C.u⁻¹) : R) ^ 6 * (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ +
            4 * C.r ^ 3)) - 3 * ((↑(C.u⁻¹) : R) ^ 2 * (W.b₂ + 12 * C.r)) * ((↑(C.u⁻¹) : R) ^ 4 *
            (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2)) + ((↑(C.u⁻¹) : R) ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r -
            C.s ^ 2)) * ((↑(C.u⁻¹) : R) ^ 4 * W.c₄))
        = (C.u : R) ^ 6 * (↑(C.u⁻¹) : R) ^ 6 * (54 * (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ +
            4 * C.r ^ 3) - 3 * (W.b₂ + 12 * C.r) * (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2) +
            (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * W.c₄) := by ring
      _ = 1 * -(W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
            (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by rw [pow_mul_pow_eq_one 6 hu, hcb]
      _ = _ := one_mul _
  rw [hL, hR, hc4, ha1c4, hconst, map_neg]
  ring

private lemma splits_splitQuad_variableChange {F : Type*} [Field F]
    (C : VariableChange F) (W : WeierstrassCurve F) :
    let Q : WeierstrassCurve F → F[X] := fun V =>
      Polynomial.C V.c₄ * Polynomial.X ^ 2 + Polynomial.C (V.a₁ * V.c₄) * Polynomial.X -
        Polynomial.C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
    (Q (C • W)).Splits ↔ (Q W).Splits := by
  intro Q
  have hcomp : Polynomial.C ((C.u : F) ^ 6) * Q (C • W) =
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) :=
    splitQuad_variableChange C W
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu0
  let L : F[X] := Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s
  have hdeg : L.natDegree = 1 := by
    simp only [L, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hu0]
  have hlc : L.leadingCoeff = (C.u : F) := by
    rw [Polynomial.leadingCoeff, hdeg]
    dsimp only [L]
    simp
  let invL : Invertible L.leadingCoeff := by
    rw [hlc]
    exact invertibleOfNonzero hu0
  let L' : F[X] := Polynomial.C (↑(C.u⁻¹) : F) * Polynomial.X + Polynomial.C (-(↑(C.u⁻¹) : F) * C.s)
  have huinv0 : (↑(C.u⁻¹) : F) ≠ 0 := C.u⁻¹.ne_zero
  have hdeg' : L'.natDegree = 1 := by
    simp only [L', Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ huinv0]
  have hlc' : L'.leadingCoeff = (↑(C.u⁻¹) : F) := by
    rw [Polynomial.leadingCoeff, hdeg']
    dsimp only [L']
    simp
  let invL' : Invertible L'.leadingCoeff := by
    rw [hlc']
    exact invertibleOfNonzero huinv0
  have hLL' : L.comp L' = Polynomial.X := by
    simp only [L, L', Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hu : (C.u : F) * (↑(C.u⁻¹) : F) = 1 := C.u.mul_inv
    simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul, mul_neg, neg_mul, hu, _root_.map_one,
      one_mul]
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  constructor
  · intro h
    have hmul : (Polynomial.C ((C.u : F) ^ 6) * Q (C • W)).Splits := h.C_mul _
    rw [hcomp] at hmul
    have h' := hmul.comp_of_natDegree_le_one_of_invertible (g := L') (by omega) invL'
    rw [Polynomial.comp_assoc, hLL', Polynomial.comp_X] at h'
    exact h'
  · intro h
    have hcomp_s := h.comp_of_natDegree_le_one_of_invertible (g := L) (by omega) invL
    rw [← hcomp] at hcomp_s
    have h' := hcomp_s.C_mul (((C.u : F) ^ 6)⁻¹)
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu6, _root_.map_one, one_mul] at h'
    exact h'

private lemma nonsingular_variableChange_iff {R : Type*} [CommRing R]
    (C : VariableChange R) (W : WeierstrassCurve R) (x y : R) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t) := by
  let r1 := x * (C.u : R) ^ 2 + C.r
  let t1 := y * (C.u : R) ^ 3 + x * C.s * (C.u : R) ^ 2 + C.t
  have hmul : VariableChange.mk 1 x 0 y * C =
      VariableChange.mk C.u 0 C.s 0 * VariableChange.mk 1 r1 0 t1 := by
    ext <;> simp only [VariableChange.mul_def, r1, t1, Units.val_mul, Units.val_one] <;> ring
  rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange, ← mul_smul, hmul, mul_smul]
  let D : VariableChange R := ⟨C.u, 0, C.s, 0⟩
  let V : WeierstrassCurve R := VariableChange.mk 1 r1 0 t1 • W
  have hD : (D • V).toAffine.Nonsingular 0 0 ↔ V.toAffine.Nonsingular 0 0 := by
    simp only [WeierstrassCurve.Affine.nonsingular_zero]
    have ha6 : (D • V).a₆ = (↑(C.u⁻¹) : R) ^ 6 * V.a₆ := by
      change (↑(C.u⁻¹) : R) ^ 6 * (V.a₆ + 0 * V.a₄ + 0 ^ 2 * V.a₂ + 0 ^ 3 - 0 * V.a₃ -
        0 ^ 2 - 0 * 0 * V.a₁) = _
      ring
    have ha3 : (D • V).a₃ = (↑(C.u⁻¹) : R) ^ 3 * V.a₃ := by
      change (↑(C.u⁻¹) : R) ^ 3 * (V.a₃ + 0 * V.a₁ + 2 * 0) = _
      ring
    have ha4 : (D • V).a₄ = (↑(C.u⁻¹) : R) ^ 4 * (V.a₄ - C.s * V.a₃) := by
      change (↑(C.u⁻¹) : R) ^ 4 * (V.a₄ - C.s * V.a₃ + 2 * 0 * V.a₂ - (0 + 0 * C.s) * V.a₁ +
        3 * 0 ^ 2 - 2 * C.s * 0) = _
      ring
    have hunit_pow : ∀ k : ℕ, IsUnit ((↑(C.u⁻¹) : R) ^ k) := fun k => C.u⁻¹.isUnit.pow k
    have hzero : ∀ {k : ℕ} {z : R}, (↑(C.u⁻¹) : R) ^ k * z = 0 ↔ z = 0 := fun {k z} => by
      constructor
      · intro h
        obtain ⟨inv, hinv⟩ := (hunit_pow k).exists_left_inv
        calc z = inv * ((↑(C.u⁻¹) : R) ^ k * z) := by rw [← mul_assoc, hinv, one_mul]
          _ = 0 := by rw [h, mul_zero]
      · rintro rfl; exact mul_zero _
    rw [ha6, ha3, ha4, hzero]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (h3 | h4)
      · exact Or.inl (fun hh => h3 (by rw [hh, mul_zero]))
      · by_cases hv3 : V.a₃ = 0
        · refine Or.inr (fun hv4 => h4 ?_)
          rw [hv3, hv4, mul_zero, sub_zero, mul_zero]
        · exact Or.inl hv3
    · rintro (h3 | h4)
      · exact Or.inl (mt hzero.mp h3)
      · by_cases hv3 : V.a₃ = 0
        · refine Or.inr (mt hzero.mp ?_)
          rw [hv3, mul_zero, sub_zero]
          exact h4
        · exact Or.inl (mt hzero.mp hv3)
  rw [hD]
  have hr1' : r1 = (C.u : R) ^ 2 * x + C.r := by dsimp [r1]; ring
  have ht1' : t1 = (C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t := by dsimp [t1]; ring
  rw [← hr1', ← ht1']
  exact (WeierstrassCurve.Affine.nonsingular_iff_variableChange r1 t1).symm

private noncomputable def affinePointEquivOfVariableChange {R : Type*} [CommRing R]
    (C : VariableChange R) (W : WeierstrassCurve R) :
    (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
      .some ((C.u : R) ^ 2 * x + C.r) ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
        ((nonsingular_variableChange_iff C W x y).mp h)
  invFun
    | .zero => .zero
    | .some x y h =>
      .some ((C⁻¹.u : R) ^ 2 * x + C⁻¹.r) ((C⁻¹.u : R) ^ 3 * y + (C⁻¹.u : R) ^ 2 * C⁻¹.s * x + C⁻¹.t)
        (by
          have h' : (C⁻¹ • (C • W)).toAffine.Nonsingular x y := by
            simpa only [← mul_smul, inv_mul_cancel, one_smul] using h
          exact (nonsingular_variableChange_iff C⁻¹ (C • W) x y).mp h')
  left_inv p := by
    cases p with
    | zero => rfl
    | some x y h =>
      simp only [VariableChange.inv_def]
      have hu' : (↑(C.u⁻¹) : R) * (C.u : R) = 1 := C.u.inv_mul
      have h2 : (↑(C.u⁻¹) : R) ^ 2 * (C.u : R) ^ 2 = 1 := pow_mul_pow_eq_one 2 hu'
      have h3 : (↑(C.u⁻¹) : R) ^ 3 * (C.u : R) ^ 3 = 1 := pow_mul_pow_eq_one 3 hu'
      congr 1
      · linear_combination x * h2
      · linear_combination y * h3
  right_inv q := by
    cases q with
    | zero => rfl
    | some x y h =>
      simp only [VariableChange.inv_def]
      have hu : (C.u : R) * (↑(C.u⁻¹) : R) = 1 := C.u.mul_inv
      have h2 : (C.u : R) ^ 2 * (↑(C.u⁻¹) : R) ^ 2 = 1 := pow_mul_pow_eq_one 2 hu
      have h3 : (C.u : R) ^ 3 * (↑(C.u⁻¹) : R) ^ 3 = 1 := pow_mul_pow_eq_one 3 hu
      congr 1
      · linear_combination x * h2 - C.r * h2
      · linear_combination y * h3 - C.s * x * h3 + C.s * x * h2 + C.r * C.s * h3 - C.r * C.s * h2 -
          C.t * h3

private noncomputable def affinePointEquivOfRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (W : WeierstrassCurve R) :
    (W.map (e : R →+* S)).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
      .some (e.symm x) (e.symm y) (by
        have h' : ((W.map (e : R →+* S)).map (e.symm : S →+* R)).toAffine.Nonsingular
            (e.symm x) (e.symm y) :=
          ((W.map (e : R →+* S)).toAffine.map_nonsingular (f := (e.symm : S →+* R))
            e.symm.injective x y).mpr h
        rwa [map_map, show (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R from
          RingHom.ext e.symm_apply_apply, map_id] at h')
  invFun
    | .zero => .zero
    | .some x y h =>
      .some (e x) (e y) (((W.toAffine.map_nonsingular (f := (e : R →+* S)) e.injective x y)).mpr h)
  left_inv p := by
    cases p with
    | zero => rfl
    | some x y h => simp
  right_inv q := by
    cases q with
    | zero => rfl
    | some x y h => simp

private lemma integralModel_ext {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {W : WeierstrassCurve K} [W.IsIntegral R] (M : WeierstrassCurve R)
    (hM : M⁄K = W) : W.integralModel R = M := by
  have hinj := IsFractionRing.injective R K
  have h1 : (W.integralModel R)⁄K = M⁄K := by rw [baseChange_integralModel_eq, hM]
  simp only [WeierstrassCurve.baseChange] at h1
  ext
  · exact hinj (by simpa only [WeierstrassCurve.map_a₁] using congrArg WeierstrassCurve.a₁ h1)
  · exact hinj (by simpa only [WeierstrassCurve.map_a₂] using congrArg WeierstrassCurve.a₂ h1)
  · exact hinj (by simpa only [WeierstrassCurve.map_a₃] using congrArg WeierstrassCurve.a₃ h1)
  · exact hinj (by simpa only [WeierstrassCurve.map_a₄] using congrArg WeierstrassCurve.a₄ h1)
  · exact hinj (by simpa only [WeierstrassCurve.map_a₆] using congrArg WeierstrassCurve.a₆ h1)

private noncomputable def liftIntegralVariableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (C : VariableChange K)
    (hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1)
    (hr : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.r ≤ 1)
    (hs : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.s ≤ 1)
    (ht : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.t ≤ 1) :
    { C_R : VariableChange R // C_R.baseChange K = C } :=
  let mR := IsDiscreteValuationRing.maximalIdeal R
  have hu_inv : mR.valuation K (↑(C.u⁻¹) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, Valuation.map_inv, hu, inv_one]
  let ex_u0 := IsDiscreteValuationRing.exists_lift_of_le_one hu.le
  let ex_u0' := IsDiscreteValuationRing.exists_lift_of_le_one hu_inv.le
  let ex_r0 := IsDiscreteValuationRing.exists_lift_of_le_one hr
  let ex_s0 := IsDiscreteValuationRing.exists_lift_of_le_one hs
  let ex_t0 := IsDiscreteValuationRing.exists_lift_of_le_one ht
  let u0 := ex_u0.choose
  let u0' := ex_u0'.choose
  let r0 := ex_r0.choose
  let s0 := ex_s0.choose
  let t0 := ex_t0.choose
  have hu0 : algebraMap R K u0 = (C.u : K) := ex_u0.choose_spec
  have hu0' : algebraMap R K u0' = (↑(C.u⁻¹) : K) := ex_u0'.choose_spec
  have hu_mul : algebraMap R K (u0 * u0') = 1 := by
    rw [map_mul, hu0, hu0']; exact C.u.mul_inv
  have hu_one : u0 * u0' = 1 :=
    IsFractionRing.injective R K (hu_mul.trans (map_one _).symm)
  let uR : Rˣ := ⟨u0, u0', hu_one, by rw [mul_comm]; exact hu_one⟩
  ⟨⟨uR, r0, s0, t0⟩, by
    ext
    · exact hu0
    · exact ex_r0.choose_spec
    · exact ex_s0.choose_spec
    · exact ex_t0.choose_spec⟩

private lemma map_splitQuad_eq {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (V : WeierstrassCurve A) :
    Polynomial.map f
      (Polynomial.C V.c₄ * Polynomial.X ^ 2 + Polynomial.C (V.a₁ * V.c₄) * Polynomial.X -
        Polynomial.C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) =
    Polynomial.C (V.map f).c₄ * Polynomial.X ^ 2 +
      Polynomial.C ((V.map f).a₁ * (V.map f).c₄) * Polynomial.X -
      Polynomial.C (54 * (V.map f).b₆ - 3 * (V.map f).b₂ * (V.map f).b₄ +
        (V.map f).a₂ * (V.map f).c₄) := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, map_sub, map_add, map_mul,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_c₄]
  simp only [map_ofNat]

private lemma localPolynomial_eq_of_isMinimal_smul {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {M₁ M₂ : WeierstrassCurve K} [IsMinimal R M₁] [IsMinimal R M₂]
    (C_R : VariableChange R) (hM : M₁ = (C_R.baseChange K) • M₂) :
    (let q : ℤ := Nat.card (ResidueField R)
     let a : ℤ := q + 1 - (Nat.card (M₁.reduction R).toAffine.Point)
     if M₁.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if M₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if M₁.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) =
    (let q : ℤ := Nat.card (ResidueField R)
     let a : ℤ := q + 1 - (Nat.card (M₂.reduction R).toAffine.Point)
     if M₂.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if M₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if M₂.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hv_u : v ((C_R.baseChange K).u : K) = 1 := by
    change v (algebraMap R K (C_R.u : R)) = 1
    rw [valuation_of_algebraMap, intValuation_eq_one_iff]
    change (C_R.u : R) ∉ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact C_R.u.isUnit
  have hv_u_inv : v (↑((C_R.baseChange K).u⁻¹) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, Valuation.map_inv, hv_u, inv_one]
  have hΔ : v M₁.Δ = v M₂.Δ := by
    rw [hM, variableChange_Δ, Valuation.map_mul, Valuation.map_pow, hv_u_inv, one_pow, one_mul]
  have hc4 : v M₁.c₄ = v M₂.c₄ := by
    rw [hM, variableChange_c₄, Valuation.map_mul, Valuation.map_pow, hv_u_inv, one_pow, one_mul]
  have hgood : M₁.HasGoodReduction R ↔ M₂.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hΔ]
    exact ⟨fun ⟨_, h⟩ => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => ⟨inferInstance, h⟩⟩
  have hmult : M₁.HasMultiplicativeReduction R ↔ M₂.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hΔ, hc4]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨inferInstance, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨inferInstance, h1, h2⟩⟩
  have him : M₁.integralModel R = C_R • (M₂.integralModel R) := by
    refine integralModel_ext (C_R • (M₂.integralModel R)) ?_
    change (C_R • (M₂.integralModel R)).map (algebraMap R K) = M₁
    rw [← WeierstrassCurve.map_variableChange]
    change (C_R.baseChange K) • ((M₂.integralModel R)⁄K) = M₁
    rw [baseChange_integralModel_eq]
    exact hM.symm
  have hred : M₁.reduction R = (C_R.map (residue R)) • (M₂.reduction R) := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, him,
      ← WeierstrassCurve.map_variableChange]
  have hcard : Nat.card (M₁.reduction R).toAffine.Point = Nat.card (M₂.reduction R).toAffine.Point := by
    rw [hred]
    exact Nat.card_congr (affinePointEquivOfVariableChange (C_R.map (residue R)) (M₂.reduction R))
  have hsplit : M₁.HasSplitMultiplicativeReduction R ↔ M₂.HasSplitMultiplicativeReduction R := by
    constructor <;> intro h <;> rw [hasSplitMultiplicativeReduction_iff] at h ⊢
    · refine ⟨hmult.mp h.1, ?_⟩
      have hs := h.2
      rw [him, map_splitQuad_eq, ← WeierstrassCurve.map_variableChange] at hs
      rw [map_splitQuad_eq]
      exact (splits_splitQuad_variableChange (C_R.map (algebraMap R (ResidueField R)))
        ((M₂.integralModel R).map (algebraMap R (ResidueField R)))).mp hs
    · refine ⟨hmult.mpr h.1, ?_⟩
      have hs := h.2
      rw [him, map_splitQuad_eq, ← WeierstrassCurve.map_variableChange]
      rw [map_splitQuad_eq] at hs
      exact (splits_splitQuad_variableChange (C_R.map (algebraMap R (ResidueField R)))
        ((M₂.integralModel R).map (algebraMap R (ResidueField R)))).mpr hs
  dsimp only
  simp only [hcard, hgood, hsplit, hmult]

private lemma localPolynomial_transport (K : Type) [Field K] [NumberField K]
    (e : ℚ ≃+* K) (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic] (p : HeightOneSpectrum (𝓞 ℚ)) :
    let q := heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p
    ((W₀.map (e : ℚ →+* K)).baseChange (q.adicCompletion K)).localPolynomial
        (q.adicCompletionIntegers K) =
      (W₀.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ) := by
  intro q
  let eK := adicCompletionEquiv e p
  let eR := adicCompletionIntegersEquiv e p
  let R₀ := p.adicCompletionIntegers ℚ
  let K₀ := p.adicCompletion ℚ
  let R₁ := q.adicCompletionIntegers K
  let K₁ := q.adicCompletion K
  let V₀ : WeierstrassCurve K₀ := W₀.baseChange K₀
  let V₁ : WeierstrassCurve K₁ := (W₀.map (e : ℚ →+* K)).baseChange K₁
  have hV1 : V₁ = V₀.map (eK : K₀ →+* K₁) := by
    simp only [V₁, V₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    change algebraMap K K₁ (e x) = eK (algebraMap ℚ K₀ x)
    exact (adicCompletionEquiv_coe e p x).symm
  have hcomp : (algebraMap R₁ K₁).comp (eR : R₀ →+* R₁) = (eK : K₀ →+* K₁).comp (algebraMap R₀ K₀) :=
    RingHom.ext fun _ => rfl
  have hval : ∀ x : K₀,
      (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ (eK x) =
        (IsDiscreteValuationRing.maximalIdeal R₀).valuation K₀ x := by
    intro x
    rw [valuation_maximalIdeal_adicCompletion_eq q (eK x),
      valuation_maximalIdeal_adicCompletion_eq p x]
    exact adicCompletionEquiv_valued e p x
  have hint_iff : ∀ M : WeierstrassCurve K₀, M.IsIntegral R₀ ↔ (M.map (eK : K₀ →+* K₁)).IsIntegral R₁ := by
    intro M
    constructor
    · rintro ⟨Mint, hMint⟩
      refine ⟨Mint.map (eR : R₀ →+* R₁), ?_⟩
      rw [hMint, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp]
    · rintro ⟨Mint, hMint⟩
      refine ⟨Mint.map (eR.symm : R₁ →+* R₀), ?_⟩
      have hMint0 : (Mint.map (eR.symm : R₁ →+* R₀))⁄K₀ =
          ((M.map (eK : K₀ →+* K₁)).map (eK.symm : K₁ →+* K₀)) := by
        rw [hMint, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
          WeierstrassCurve.map_map, WeierstrassCurve.map_map]
        congr 1
      rw [WeierstrassCurve.map_map, show (eK.symm : K₁ →+* K₀).comp (eK : K₀ →+* K₁) =
        RingHom.id K₀ from RingHom.ext eK.symm_apply_apply, WeierstrassCurve.map_id] at hMint0
      exact hMint0.symm
  let M₀ := V₀.minimal R₀
  let M₀' := M₀.map (eK : K₀ →+* K₁)
  have hM₀'_int : M₀'.IsIntegral R₁ := (hint_iff M₀).mp inferInstance
  have hM₀'_min : M₀'.IsMinimal R₁ := by
    refine ⟨⟨by simpa only [one_smul] using hM₀'_int, ?_⟩⟩
    intro D hD hle
    let D₀ : VariableChange K₀ := D.map (eK.symm : K₁ →+* K₀)
    have hdm : (D • M₀') = (D₀ • M₀).map (eK : K₀ →+* K₁) := by
      dsimp only [M₀', D₀]
      rw [← WeierstrassCurve.map_variableChange, VariableChange.map_map,
        show (eK : K₀ →+* K₁).comp (eK.symm : K₁ →+* K₀) = RingHom.id K₁ from
          RingHom.ext eK.apply_symm_apply, VariableChange.map_id]
    have hD₀_int : (D₀ • M₀).IsIntegral R₀ := (hint_iff _).mpr (hdm ▸ hD)
    have hmax := (IsMinimal.val_Δ_maximal (R := R₀) (W := M₀)).2 hD₀_int
    dsimp only at hmax hle ⊢
    rw [one_smul] at hmax hle ⊢
    simp only [← Subtype.coe_le_coe] at hmax hle ⊢
    have : (D • M₀').IsIntegral R₁ := hD
    have : M₀'.IsIntegral R₁ := hM₀'_int
    have : (D₀ • M₀).IsIntegral R₀ := hD₀_int
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hmax
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hle ⊢
    rw [hdm, show M₀' = M₀.map (eK : K₀ →+* K₁) from rfl,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at hle ⊢
    simp only [RingHom.coe_coe, hval] at hle ⊢
    exact hmax hle
  let C00 := (V₀.exists_isMinimal R₀).choose
  have hC00 : M₀ = C00 • V₀ := rfl
  have hC₀ : M₀' = (C00.map (eK : K₀ →+* K₁)) • V₁ := by
    rw [hV1, WeierstrassCurve.map_variableChange, ← hC00]
  let C₀ := C00.map (eK : K₀ →+* K₁)
  let M₁ := V₁.minimal R₁
  let C11 := (V₁.exists_isMinimal R₁).choose
  have hC11 : M₁ = C11 • V₁ := rfl
  let C : VariableChange K₁ := C11 * C₀⁻¹
  have hMC : M₁ = C • M₀' := by
    rw [hC₀, hC11, mul_smul, ← mul_smul C₀⁻¹ C₀, inv_mul_cancel, one_smul]
  have hΔ : M₀'.Δ ≠ 0 := by
    have hW0_Δ : W₀.Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff W₀).mp inferInstance).ne_zero
    have hV0_Δ : V₀.Δ ≠ 0 := by
      have : V₀.Δ = algebraMap ℚ K₀ W₀.Δ := by simp only [V₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [this, map_ne_zero]; exact hW0_Δ
    have hM0_Δ : M₀.Δ ≠ 0 := by
      rw [hC00, variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 C00.u⁻¹.ne_zero) hV0_Δ
    rw [show M₀'.Δ = eK M₀.Δ from WeierstrassCurve.map_Δ _ _]
    exact fun h0 => hM0_Δ (eK.injective (h0.trans (map_zero eK).symm))
  have : IsMinimal R₁ M₀' := hM₀'_min
  have h23 := two_three_val_props K e p
  have hsilver := silverman_minimal_variableChange hΔ C hMC h23
  let CR_sub := liftIntegralVariableChange C hsilver.1 hsilver.2.1 hsilver.2.2.1 hsilver.2.2.2
  have hM₁_M₀' := localPolynomial_eq_of_isMinimal_smul (M₁ := M₁) (M₂ := M₀')
    CR_sub.1 (by rw [CR_sub.2]; exact hMC)
  let heκ : ResidueField R₀ ≃+* ResidueField R₁ := IsLocalRing.ResidueField.mapEquiv eR
  have him0 : M₀'.integralModel R₁ = (M₀.integralModel R₀).map (eR : R₀ →+* R₁) := by
    refine integralModel_ext ((M₀.integralModel R₀).map (eR : R₀ →+* R₁)) ?_
    change ((M₀.integralModel R₀).map (eR : R₀ →+* R₁))⁄K₁ = M₀.map (eK : K₀ →+* K₁)
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    conv_rhs => rw [← baseChange_integralModel_eq R₀ M₀]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomp]
  have hgood0 : M₀'.HasGoodReduction R₁ ↔ M₀.HasGoodReduction R₀ := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff,
      show M₀'.Δ = eK M₀.Δ from WeierstrassCurve.map_Δ _ _, hval]
    exact ⟨fun ⟨_, h⟩ => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => ⟨hM₀'_min, h⟩⟩
  have hmult0 : M₀'.HasMultiplicativeReduction R₁ ↔ M₀.HasMultiplicativeReduction R₀ := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff,
      show M₀'.Δ = eK M₀.Δ from WeierstrassCurve.map_Δ _ _,
      show M₀'.c₄ = eK M₀.c₄ from WeierstrassCurve.map_c₄ _ _, hval, hval]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨inferInstance, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨hM₀'_min, h1, h2⟩⟩
  have hred0 : M₀'.reduction R₁ = (M₀.reduction R₀).map (heκ : ResidueField R₀ →+* ResidueField R₁) := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, him0,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
  have hcard0 : Nat.card (M₀'.reduction R₁).toAffine.Point =
      Nat.card (M₀.reduction R₀).toAffine.Point := by
    rw [hred0]
    exact Nat.card_congr (affinePointEquivOfRingEquiv heκ (M₀.reduction R₀))
  have hcardκ : Nat.card (ResidueField R₁) = Nat.card (ResidueField R₀) :=
    Nat.card_congr heκ.symm.toEquiv
  have hsplit0 : M₀'.HasSplitMultiplicativeReduction R₁ ↔ M₀.HasSplitMultiplicativeReduction R₀ := by
    let I0 := M₀.integralModel R₀
    have hcomm : (algebraMap R₁ (ResidueField R₁)).comp (eR : R₀ →+* R₁) =
        (heκ : ResidueField R₀ →+* ResidueField R₁).comp (algebraMap R₀ (ResidueField R₀)) := by
      ext r
      exact (ResidueField.map_residue (eR : R₀ →+* R₁) r).symm
    have hpoly : Polynomial.map (algebraMap R₁ (ResidueField R₁))
          (Polynomial.C (I0.map (eR : R₀ →+* R₁)).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((I0.map (eR : R₀ →+* R₁)).a₁ * (I0.map (eR : R₀ →+* R₁)).c₄) *
              Polynomial.X -
            Polynomial.C (54 * (I0.map (eR : R₀ →+* R₁)).b₆ -
              3 * (I0.map (eR : R₀ →+* R₁)).b₂ * (I0.map (eR : R₀ →+* R₁)).b₄ +
              (I0.map (eR : R₀ →+* R₁)).a₂ * (I0.map (eR : R₀ →+* R₁)).c₄)) =
        Polynomial.map (heκ : ResidueField R₀ →+* ResidueField R₁)
          (Polynomial.map (algebraMap R₀ (ResidueField R₀))
            (Polynomial.C I0.c₄ * Polynomial.X ^ 2 + Polynomial.C (I0.a₁ * I0.c₄) * Polynomial.X -
              Polynomial.C (54 * I0.b₆ - 3 * I0.b₂ * I0.b₄ + I0.a₂ * I0.c₄))) := by
      rw [← map_splitQuad_eq (eR : R₀ →+* R₁) I0, Polynomial.map_map, Polynomial.map_map, hcomm]
    constructor <;> intro h <;> rw [hasSplitMultiplicativeReduction_iff] at h ⊢
    · refine ⟨hmult0.mp h.1, ?_⟩
      have hs := h.2
      rw [him0, hpoly] at hs
      have hs' := hs.map (heκ.symm : ResidueField R₁ →+* ResidueField R₀)
      rw [Polynomial.map_map, show (heκ.symm : ResidueField R₁ →+* ResidueField R₀).comp
        (heκ : ResidueField R₀ →+* ResidueField R₁) = RingHom.id _ from
          RingHom.ext heκ.symm_apply_apply, Polynomial.map_id] at hs'
      exact hs'
    · refine ⟨hmult0.mpr h.1, ?_⟩
      have hs := h.2
      rw [him0, hpoly]
      exact hs.map _
  unfold WeierstrassCurve.localPolynomial
  change (let M₁ := V₁.minimal R₁
      let q : ℤ := Nat.card (ResidueField R₁)
      let a : ℤ := q + 1 - (Nat.card (M₁.reduction R₁).toAffine.Point)
      if M₁.HasGoodReduction R₁ then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if M₁.HasSplitMultiplicativeReduction R₁ then 1 - Polynomial.X
      else if M₁.HasMultiplicativeReduction R₁ then 1 + Polynomial.X
      else 1) = _
  rw [hM₁_M₀']
  dsimp only
  rw [hcardκ, hcard0, hgood0, hsplit0, hmult0]

private lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K), IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) ≠ 1 ↔ _
  rw [adicCompletion.valued_coe]
  exact (v.valuation_le_one (K := K) x).lt_iff_ne.symm

private lemma local_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr ((RingEquiv.ofBijective
    (Ideal.quotientMap (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v)),
      fun y => ?_⟩).symm.toEquiv)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hk_exists : ∃ k : K, Valued.v (algebraMap K (v.adicCompletion K) k - x.1) < 1 := by
    have hU : { z : v.adicCompletion K | Valued.v (z - x.1) < 1 } ∈ 𝓝 x.1 := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      change Valued.v.restrict (z - x.1) < 1 at hz
      rwa [Valuation.restrict_lt_one_iff] at hz
    have hcl : x.1 ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
      rw [(denseRange_algebraMap (R := 𝓞 K) (K := K) v).closure_range]
      trivial
    obtain ⟨z, hzU, k, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hU
    exact ⟨k, hzU⟩
  obtain ⟨k, hk⟩ := hk_exists
  have hk_le : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation' (R := 𝓞 K) (v := v) k]
    have hx_le : Valued.v x.1 ≤ 1 := (mem_adicCompletionIntegers (𝓞 K) K v).mp x.2
    have hsum : algebraMap K (v.adicCompletion K) k =
        (algebraMap K (v.adicCompletion K) k - x.1) + x.1 := by ring
    change Valued.v (algebraMap K (v.adicCompletion K) k) ≤ 1
    rw [hsum]
    exact (Valued.v.map_add _ _).trans (max_le hk.le hx_le)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk_le 1
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hlt : Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x :
      v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - x.1) < 1
    have hsum : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - x.1 =
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) +
          (algebraMap K (v.adicCompletion K) k - x.1) := by
      rw [map_sub]
      ring
    rw [hsum]
    refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ hk)
    change Valued.v ((algebraMap (𝓞 K) K a - k : K) : v.adicCompletion K) < 1
    rw [adicCompletion.valued_coe]
    exact ha
  exact hlt.ne

private lemma local_card_northcott (K : Type) [Field K] [NumberField K] :
    Northcott fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (ResidueField (v.adicCompletionIntegers K)) := by
  refine ⟨fun n => ?_⟩
  have hfin : { I : Ideal (𝓞 K) | I.absNorm ≤ n }.Finite :=
    Ideal.finite_setOfPred_absNorm_le n
  refine (hfin.preimage fun v₁ _ v₂ _ h => HeightOneSpectrum.ext h).subset ?_
  intro v hv
  change v.asIdeal.absNorm ≤ n
  rw [← local_card_eq_absNorm v]
  exact hv

private lemma local_card_transport (K : Type) [Field K] [NumberField K]
    (e : ℚ ≃+* K) (p : HeightOneSpectrum (𝓞 ℚ)) :
    let q := heightOneSpectrumEquiv (ringOfIntegersEquivOfRingEquiv e) p
    Nat.card (ResidueField (q.adicCompletionIntegers K)) =
      Nat.card (ResidueField (p.adicCompletionIntegers ℚ)) := by
  intro q
  let eR := adicCompletionIntegersEquiv e p
  let R₀ := p.adicCompletionIntegers ℚ
  let R₁ := q.adicCompletionIntegers K
  have hcomap : (IsLocalRing.maximalIdeal R₁).comap (eR : R₀ →+* R₁) =
      IsLocalRing.maximalIdeal R₀ := by
    ext x
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
    exact ⟨fun h => by simpa [eR] using h.map (eR.symm : R₁ →+* R₀), fun h => h.map (eR : R₀ →+* R₁)⟩
  refine Nat.card_congr ((RingEquiv.ofBijective
    (Ideal.quotientMap (IsLocalRing.maximalIdeal R₁) (eR : R₀ →+* R₁) (le_of_eq hcomap.symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq hcomap), fun y => ?_⟩).symm.toEquiv)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ (eR.symm z), ?_⟩
  simp only [Ideal.quotientMap_mk, RingHom.coe_coe, eR.apply_symm_apply]

end OMA.TransportProof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro K _ _ _ E _ hfin
  let e : ℚ ≃+* K := OMA.TransportProof.ringEquivOfFinrankOne K hfin
  let W₀ : WeierstrassCurve ℚ := E.map (e.symm : K →+* ℚ)
  have hE : (E : WeierstrassCurve K) = W₀.map (e : ℚ →+* K) := by
    rw [WeierstrassCurve.map_map, show (e : ℚ →+* K).comp (e.symm : K →+* ℚ) = RingHom.id K from
      RingHom.ext e.apply_symm_apply, WeierstrassCurve.map_id]
  have hW₀_ell : W₀.IsElliptic := by
    have hΔ : IsUnit W₀.Δ := by
      rw [show W₀.Δ = e.symm E.Δ from WeierstrassCurve.map_Δ E (e.symm : K →+* ℚ)]
      exact E.isUnit_Δ.map (e.symm : K →+* ℚ)
    exact ⟨hΔ⟩
  refine ⟨W₀.toAffine, hW₀_ell, fun n => ?_⟩
  let eSpec := OMA.TransportProof.heightOneSpectrumEquiv
    (OMA.TransportProof.ringOfIntegersEquivOfRingEquiv e)
  let qℚ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℕ :=
    fun p => Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let fℚ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → PowerSeries ℤ :=
    fun p => (W₀.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  let qK : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ :=
    fun q => Nat.card (IsLocalRing.ResidueField (q.adicCompletionIntegers K))
  let fK : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → PowerSeries ℤ :=
    fun q => (E.baseChange (q.adicCompletion K)).localPowerSeries (q.adicCompletionIntegers K)
  have hNℚ : Northcott qℚ := OMA.TransportProof.local_card_northcott ℚ
  have hNK : Northcott qK := OMA.TransportProof.local_card_northcott K
  have hfℚ : ∀ p, (fℚ p).constantCoeff = 1 := fun p => by
    simp [fℚ, WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  have hfK : ∀ q, (fK q).constantCoeff = 1 := fun q => by
    simp [fK, WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  obtain ⟨sℚ, hsℚ⟩ := Filter.eventually_atTop.mp
    (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qℚ (hq := hNℚ) fℚ hfℚ n)
  obtain ⟨sK, hsK⟩ := Filter.eventually_atTop.mp
    (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qK (hq := hNK) fK hfK n)
  classical
  let s₀ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
    sℚ ∪ sK.map eSpec.symm.toEmbedding
  let s₁ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
    s₀.map eSpec.toEmbedding
  have hsℚ_sub : sℚ ⊆ s₀ := Finset.subset_union_left
  have hsK_sub : sK ⊆ s₁ := by
    intro q hq
    refine Finset.mem_map.mpr ⟨eSpec.symm q, Finset.subset_union_right ?_, eSpec.apply_symm_apply q⟩
    exact Finset.mem_map.mpr ⟨q, hq, rfl⟩
  have hterm : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ArithmeticFunction.ofPowerSeries (qK (eSpec p)) (fK (eSpec p)) =
        ArithmeticFunction.ofPowerSeries (qℚ p) (fℚ p) := by
    intro p
    have hq_eq : qK (eSpec p) = qℚ p := OMA.TransportProof.local_card_transport K e p
    have hf_eq : fK (eSpec p) = fℚ p := by
      dsimp only [fK, fℚ, WeierstrassCurve.localPowerSeries]
      rw [hE]
      exact congrArg (fun P : Polynomial ℤ => PowerSeries.invOfUnit (P : PowerSeries ℤ) 1)
        (OMA.TransportProof.localPolynomial_transport K e W₀ p)
    rw [hq_eq, hf_eq]
  have hL_E : E.LFunction n =
      (∏ q ∈ s₁, ArithmeticFunction.ofPowerSeries (qK q) (fK q)) n := by
    change (ArithmeticFunction.eulerProduct fun q => ArithmeticFunction.ofPowerSeries (qK q) (fK q)) n = _
    exact (hsK s₁ hsK_sub).symm
  have hL_W₀ : W₀.toAffine.LFunction n =
      (∏ p ∈ s₀, ArithmeticFunction.ofPowerSeries (qℚ p) (fℚ p)) n := by
    change (ArithmeticFunction.eulerProduct fun p => ArithmeticFunction.ofPowerSeries (qℚ p) (fℚ p)) n = _
    exact (hsℚ s₀ hsℚ_sub).symm
  rw [hL_E, hL_W₀]
  have hprod : ∏ q ∈ s₁, ArithmeticFunction.ofPowerSeries (qK q) (fK q) =
      ∏ p ∈ s₀, ArithmeticFunction.ofPowerSeries (qℚ p) (fℚ p) := by
    dsimp only [s₁]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun p _ => hterm p
  rw [hprod]
