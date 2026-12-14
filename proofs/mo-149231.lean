import OMAStatements.S_mo_149231

/-
Crux. For every universe u, there exists a commutative local domain A in Type u,
integrally closed in its algebraically closed fraction field, with elements x and y
and prime ideals p and q such that xy is nonzero, x belongs to p but not q,
y belongs to q but not p, and for every prime ideal r of A, if r is nonzero
then xy belongs to r.
-/

namespace HenselianDisproof

open Polynomial
open scoped NNReal nonZeroDivisors

noncomputable section

universe u v

private abbrev Ground := AlgebraicClosure ℚ
private abbrev BivPoly := Polynomial (Polynomial Ground)
private abbrev Frac := FractionRing BivPoly
private abbrev Parameter := Set.Icc (0 : ℝ) 1

private def groundAbs : AbsoluteValue Ground ℝ := by
  classical
  exact AbsoluteValue.trivial

private lemma groundAbs_apply (a : Ground) : groundAbs a = (by classical exact if a = 0 then 0 else 1) := by
  classical
  rfl

private lemma groundAbs_nonarch : IsNonarchimedean groundAbs := by
  classical
  intro a b
  by_cases ha : a = 0
  · subst a
    simp [groundAbs_apply]
  by_cases hb : b = 0
  · subst b
    simp [groundAbs_apply]
  by_cases h : a + b = 0 <;> simp [groundAbs_apply, ha, hb, h]

private def leftRadius (t : Parameter) : ℝ := (1 + t.1) / 2
private def rightRadius (t : Parameter) : ℝ := (2 - t.1) / 2

private lemma leftRadius_pos (t : Parameter) : 0 < leftRadius t := by
  have ht := t.2.1
  unfold leftRadius
  linarith

private lemma rightRadius_pos (t : Parameter) : 0 < rightRadius t := by
  have ht := t.2.2
  unfold rightRadius
  linarith

private def gaussAbs {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (r : ℝ) (hr : 0 < r) :
    AbsoluteValue (Polynomial R) ℝ :=
  letI := Polynomial.gaussNorm_isAbsoluteValue hv hr
  IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm v r)

private lemma gaussAbs_nonarch {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (r : ℝ) (hr : 0 < r) :
    IsNonarchimedean (gaussAbs v hv r hr) :=
  Polynomial.isNonarchimedean_gaussNorm v hv hr.le

private def innerAbs (t : Parameter) : AbsoluteValue (Polynomial Ground) ℝ :=
  gaussAbs groundAbs groundAbs_nonarch (leftRadius t) (leftRadius_pos t)

private def polyAbs (t : Parameter) : AbsoluteValue BivPoly ℝ :=
  gaussAbs (innerAbs t) (gaussAbs_nonarch groundAbs groundAbs_nonarch (leftRadius t) (leftRadius_pos t)) (rightRadius t) (rightRadius_pos t)

private def polyVal (t : Parameter) : Valuation BivPoly ℝ≥0 where
  toFun p := ⟨polyAbs t p, (polyAbs t).nonneg p⟩
  map_one' := NNReal.eq (map_one (polyAbs t))
  map_mul' a b := NNReal.eq (map_mul (polyAbs t) a b)
  map_zero' := NNReal.eq (map_zero (polyAbs t))
  map_add_le_max' := fun a b =>
    show polyAbs t (a + b) ≤ max (polyAbs t a) (polyAbs t b) from
      gaussAbs_nonarch _ _ _ _ a b

private lemma polyVal_ne_zero (t : Parameter) {a : BivPoly} (ha : a ≠ 0) :
    polyVal t a ≠ 0 := by
  intro h
  apply ha
  exact (polyAbs t).eq_zero.mp (congrArg ((↑) : ℝ≥0 → ℝ) h)

private lemma polyVal_denominator (t : Parameter) :
    nonZeroDivisors BivPoly ≤ (polyVal t).supp.primeCompl :=
  fun _ h => polyVal_ne_zero t (nonZeroDivisors.ne_zero h)

private def fracVal (t : Parameter) : Valuation Frac ℝ≥0 :=
  (polyVal t).extendToLocalization
    (polyVal_denominator t) Frac

private lemma continuous_gauss {X R : Type*} [TopologicalSpace X] [Semiring R]
    (v : X → AbsoluteValue R ℝ) (r : X → ℝ)
    (hv : ∀ a, Continuous fun x => v x a) (hr : Continuous r) (p : Polynomial R) :
    Continuous fun x => p.gaussNorm (v x) (r x) := by
  unfold Polynomial.gaussNorm
  split
  · exact Continuous.finset_sup'_apply _ fun i _ => (hv _).mul (hr.pow i)
  · exact continuous_const

private lemma continuous_polyAbs (p : BivPoly) : Continuous fun t => polyAbs t p := by
  exact continuous_gauss innerAbs rightRadius
    (fun a => continuous_gauss (fun _ => groundAbs) leftRadius
      (fun _ => continuous_const) (by unfold leftRadius; fun_prop) a)
    (by unfold rightRadius; fun_prop) p

private lemma continuous_fracVal (z : Frac) : Continuous fun t => (fracVal t z : ℝ) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors BivPoly) z
  change Continuous fun t => (fracVal t (IsLocalization.mk' Frac a b) : ℝ)
  simp_rw [fracVal, Valuation.extendToLocalization_mk', NNReal.coe_mul, NNReal.coe_inv]
  exact (continuous_polyAbs a).mul ((continuous_polyAbs b).inv₀ fun t =>
    (polyAbs t).eq_zero.not.mpr (nonZeroDivisors.ne_zero b.2))

private def xPoly : BivPoly := C (X : Polynomial Ground)
private def yPoly : BivPoly := X

private lemma polyAbs_x (t : Parameter) : polyAbs t xPoly = leftRadius t := by
  change (C (X : Polynomial Ground)).gaussNorm (innerAbs t) _ = _
  rw [gaussNorm_C]
  change (X : Polynomial Ground).gaussNorm groundAbs _ = _
  rw [← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

private lemma polyAbs_y (t : Parameter) : polyAbs t yPoly = rightRadius t := by
  change (X : BivPoly).gaussNorm (innerAbs t) _ = _
  rw [← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

private lemma polyAbs_constant (t : Parameter) (c : Ground) :
    polyAbs t (C (C c)) = groundAbs c := by
  change (C (C c)).gaussNorm (innerAbs t) _ = _
  rw [gaussNorm_C]
  exact gaussNorm_C groundAbs _ c

private abbrev Interior := Set.Ioo (0 : ℝ) 1

private def interiorParameter (t : Interior) : Parameter := ⟨t.1, t.2.1.le, t.2.2.le⟩

private def vInt (t : Interior) : Valuation Frac ℝ≥0 := fracVal (interiorParameter t)

private def constMap : Ground →+* Frac :=
  (algebraMap BivPoly Frac).comp (C.comp C)

private lemma fracVal_poly (t : Parameter) (p : BivPoly) :
    (fracVal t (algebraMap BivPoly Frac p) : ℝ) = polyAbs t p := by
  rw [fracVal, Valuation.extendToLocalization_apply_map_apply]
  rfl

private lemma fracVal_const (t : Parameter) (c : Ground) :
    (fracVal t (constMap c) : ℝ) = groundAbs c := by
  exact (fracVal_poly t (C (C c))).trans (polyAbs_constant t c)

private lemma const_norm (t : Interior) {c : Ground} (hc : c ≠ 0) :
    vInt t (constMap c) = 1 := by
  apply NNReal.eq
  rw [show (vInt t (constMap c) : ℝ) = groundAbs c from fracVal_const _ _, groundAbs_apply]
  simp [hc]

private lemma const_le (t : Interior) (c : Ground) : vInt t (constMap c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (const_norm t hc).le

private def closeTo (z : Frac) (c : Ground) : Prop :=
  ∀ t : Interior, vInt t (z - constMap c) < 1

private lemma closeTo_add {z w : Frac} {c e : Ground}
    (hz : closeTo z c) (hw : closeTo w e) : closeTo (z + w) (c + e) := by
  intro t
  rw [map_add, add_sub_add_comm]
  exact (vInt t).map_add_lt (hz t) (hw t)

private lemma closeTo_neg {z : Frac} {c : Ground} (hz : closeTo z c) : closeTo (-z) (-c) := by
  intro t
  rw [map_neg, neg_sub_neg, (vInt t).map_sub_swap]
  exact hz t

private lemma closeTo_norm_le {z : Frac} {c : Ground} (hz : closeTo z c) (t : Interior) :
    vInt t z ≤ 1 := by
  have h := (vInt t).map_add_le (hz t).le (const_le t c)
  simpa only [sub_add_cancel] using h

private lemma closeTo_mul {z w : Frac} {c e : Ground}
    (hz : closeTo z c) (hw : closeTo w e) : closeTo (z * w) (c * e) := by
  intro t
  rw [map_mul, show z * w - constMap c * constMap e =
    (z - constMap c) * w + constMap c * (w - constMap e) by ring]
  apply (vInt t).map_add_lt
  · rw [map_mul]
    calc
      _ ≤ vInt t (z - constMap c) := mul_le_of_le_one_right zero_le (closeTo_norm_le hw t)
      _ < 1 := hz t
  · rw [map_mul]
    calc
      _ ≤ vInt t (w - constMap e) := mul_le_of_le_one_left zero_le (const_le t c)
      _ < 1 := hw t

private def branchBase : Subring Frac where
  carrier := {z | ∃ c, closeTo z c}
  zero_mem' := ⟨0, fun t => by simp⟩
  one_mem' := ⟨1, fun t => by simp⟩
  add_mem' := fun ⟨c, hc⟩ ⟨e, he⟩ => ⟨c + e, closeTo_add hc he⟩
  mul_mem' := fun ⟨c, hc⟩ ⟨e, he⟩ => ⟨c * e, closeTo_mul hc he⟩
  neg_mem' := fun ⟨c, hc⟩ => ⟨-c, closeTo_neg hc⟩

private lemma closeTo_norm_eq {z : Frac} {c : Ground} (hz : closeTo z c) (hc : c ≠ 0)
    (t : Interior) : vInt t z = 1 := by
  have h := (vInt t).map_add_eq_of_lt_left ((hz t).trans_eq (const_norm t hc).symm)
  simpa only [add_sub_cancel, const_norm t hc] using h

private lemma branchBase_unit {a : branchBase} {c : Ground}
    (hc : c ≠ 0) (ha : closeTo a.1 c) : IsUnit a := by
  let t : Interior := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₁ : a.1 ≠ 0 := by
    intro h
    simpa [h] using closeTo_norm_eq ha hc t
  have h₂ : constMap c ≠ 0 := (map_ne_zero constMap).mpr hc
  have hinv : closeTo a.1⁻¹ c⁻¹ := by
    intro s
    rw [map_inv₀, show a.1⁻¹ - (constMap c)⁻¹ =
      -(a.1 - constMap c) * a.1⁻¹ * (constMap c)⁻¹ by field_simp; ring,
      map_mul, map_mul, (vInt s).map_neg, map_inv₀, map_inv₀, closeTo_norm_eq ha hc,
      const_norm s hc, inv_one, mul_one, mul_one]
    exact ha s
  refine ⟨⟨a, ⟨a.1⁻¹, c⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ h₁)
  · exact Subtype.ext (inv_mul_cancel₀ h₁)

private instance : IsLocalRing branchBase :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    obtain ⟨c, hc⟩ := a.2
    by_cases h : c = 0
    · right
      apply branchBase_unit (c := 1) one_ne_zero
      simpa [sub_eq_add_neg, h] using closeTo_add (z := 1) (c := 1)
        (fun t => by simp) (closeTo_neg hc)
    · exact Or.inl (branchBase_unit h hc)

private lemma branchBase_norm_le (a : branchBase) (t : Parameter) : fracVal t a.1 ≤ 1 := by
  have hclosed : IsClosed {s : Parameter | (fracVal s a.1 : ℝ) ≤ 1} :=
    isClosed_le (continuous_fracVal a.1) continuous_const
  have hs : Set.range interiorParameter ⊆ {s : Parameter | (fracVal s a.1 : ℝ) ≤ 1} := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := a.2
    exact closeTo_norm_le hc s
  apply (closure_minimal hs hclosed)
  rw [closure_subtype]
  have heq : ((↑) : Parameter → ℝ) '' Set.range interiorParameter = Set.Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact s.2
    · intro hx
      exact ⟨interiorParameter ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [heq, closure_Ioo zero_ne_one]
  exact t.2

private def endpointPrime (t : Parameter) : Ideal branchBase where
  carrier := {z | fracVal t z.1 < 1}
  zero_mem' := by simp
  add_mem' := fun ha hb => (fracVal t).map_add_lt ha hb
  smul_mem' a b hb := by
    change fracVal t (a.1 * b.1) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (branchBase_norm_le a t)).trans_lt hb

private instance endpointPrime_isPrime (t : Parameter) : (endpointPrime t).IsPrime := by
  constructor
  · intro h
    have hh : (1 : branchBase) ∈ endpointPrime t := by rw [h]; trivial
    change fracVal t 1 < 1 at hh
    simp at hh
  · intro a b hab
    change fracVal t (a.1 * b.1) < 1 at hab
    change fracVal t a.1 < 1 ∨ fracVal t b.1 < 1
    contrapose! hab
    rw [map_mul]
    exact one_le_mul_of_one_le_of_one_le hab.1 hab.2

private def embedX : Frac := algebraMap BivPoly Frac xPoly
private def embedY : Frac := algebraMap BivPoly Frac yPoly

private lemma normX (t : Parameter) : (fracVal t embedX : ℝ) = leftRadius t :=
  (fracVal_poly t xPoly).trans (polyAbs_x t)

private lemma normY (t : Parameter) : (fracVal t embedY : ℝ) = rightRadius t :=
  (fracVal_poly t yPoly).trans (polyAbs_y t)

private def branchX : branchBase := ⟨embedX, 0, fun t => by
  change (fracVal (interiorParameter t) (embedX - constMap 0) : ℝ) < 1
  rw [map_zero, sub_zero, normX]
  have ht := t.2.2
  unfold leftRadius interiorParameter
  dsimp
  linarith⟩

private def branchY : branchBase := ⟨embedY, 0, fun t => by
  change (fracVal (interiorParameter t) (embedY - constMap 0) : ℝ) < 1
  rw [map_zero, sub_zero, normY]
  have ht := t.2.1
  unfold rightRadius interiorParameter
  dsimp
  linarith⟩

private def paramZero : Parameter := ⟨0, by norm_num, by norm_num⟩
private def paramOne : Parameter := ⟨1, by norm_num, by norm_num⟩

private lemma branchX_mem : branchX ∈ endpointPrime paramZero := by
  change (fracVal paramZero embedX : ℝ) < 1
  rw [normX]
  norm_num [leftRadius, paramZero]

private lemma branchY_mem : branchY ∈ endpointPrime paramOne := by
  change (fracVal paramOne embedY : ℝ) < 1
  rw [normY]
  norm_num [rightRadius, paramOne]

private lemma branchX_notMem : branchX ∉ endpointPrime paramOne := by
  change ¬ (fracVal paramOne embedX : ℝ) < 1
  rw [normX]
  norm_num [leftRadius, paramOne]

private lemma branchY_notMem : branchY ∉ endpointPrime paramZero := by
  change ¬ (fracVal paramZero embedY : ℝ) < 1
  rw [normY]
  norm_num [rightRadius, paramZero]

private def branchD : branchBase := branchX * branchY

private lemma clear_branchD (z : Frac) : ∃ n : ℕ, z * branchD.1 ^ n ∈ branchBase := by
  haveI : CompactSpace Parameter := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Parameter))
    (continuous_fracVal z).continuousOn
  let M : ℝ := fracVal q z
  have hM : 0 ≤ M := NNReal.coe_nonneg _
  have hq' (x : Parameter) : (fracVal x z : ℝ) ≤ M := hq (Set.mem_univ x)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (M + 1) by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  refine ⟨n, 0, fun t => ?_⟩
  change (fracVal (interiorParameter t) (z * (embedX * embedY) ^ n - constMap 0) : ℝ) < 1
  let s := interiorParameter t
  have hsize : leftRadius s * rightRadius s ≤ 3 / 4 := by
    unfold leftRadius rightRadius
    nlinarith [sq_nonneg (s.1 - 1 / 2)]
  rw [map_zero, sub_zero, map_mul, map_pow, map_mul, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_mul, normX, normY]
  calc
    _ ≤ M * (3 / 4) ^ n := by
      exact mul_le_mul (hq' s)
        (pow_le_pow_left₀ (mul_nonneg (leftRadius_pos s).le (rightRadius_pos s).le) hsize n)
        (pow_nonneg (mul_nonneg (leftRadius_pos s).le (rightRadius_pos s).le) n) hM
    _ ≤ (M + 1) * (3 / 4) ^ n := by gcongr; linarith
    _ < 1 := by
      have hh : 0 < M + 1 := by positivity
      exact (lt_div_iff₀' hh).mp hn

private lemma branchD_ne_zero : branchD.1 ≠ 0 := by
  let t := paramZero
  have hpos : 0 < leftRadius t * rightRadius t := mul_pos (leftRadius_pos t) (rightRadius_pos t)
  intro h
  have h' : (fracVal t branchD.1 : ℝ) = leftRadius t * rightRadius t := by
    change (fracVal t (embedX * embedY) : ℝ) = _
    rw [map_mul, NNReal.coe_mul, normX, normY]
  rw [h, map_zero, NNReal.coe_zero] at h'
  exact hpos.ne' h'.symm

private instance : FaithfulSMul branchBase Frac :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

private instance : IsFractionRing branchBase Frac := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨n, hn⟩ := clear_branchD z
  exact ⟨⟨z * branchD.1 ^ n, hn⟩, branchD ^ n, (eq_div_iff (pow_ne_zero n branchD_ne_zero)).mpr rfl⟩

private instance : IsLocalization.Away branchD Frac where
  map_units := by
    rintro ⟨s, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n branchD_ne_zero)
  surj z := by
    obtain ⟨n, hn⟩ := clear_branchD z
    exact ⟨(⟨_, hn⟩, ⟨branchD ^ n, n, rfl⟩), rfl⟩
  exists_of_eq h := ⟨1, by simpa using Subtype.ext h⟩


private lemma valuation_residue_eq_iff {F : Type*} [Field F] (v : Valuation F ℝ≥0) (a b : v.integer) :
    IsLocalRing.residue (↥v.integer) a = IsLocalRing.residue (↥v.integer) b ↔ v (a.1 - b.1) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

private lemma near_constant_of_integral {F B k : Type*} [Field F] [CommRing B] [Algebra B F]
    [Field k] [IsAlgClosed k] (v : Valuation F ℝ≥0)
    (inc : B →+* v.integer) (const : k →+* v.integer) (center : B →+* k)
    (hinc : v.integer.subtype.comp inc = algebraMap B F)
    (hcenter : (IsLocalRing.residue (↥v.integer)).comp inc =
      ((IsLocalRing.residue (↥v.integer)).comp const).comp center)
    {z : F} (hz : IsIntegral B z) : ∃ c : k, v (z - (const c).1) < 1 := by
  classical
  obtain ⟨p, hp, hpz⟩ := hz
  have hval : IsIntegral (↥v.integer) z := by
    refine ⟨p.map inc, hp.map _, ?_⟩
    change (p.map inc).eval₂ v.integer.subtype z = 0
    rwa [Polynomial.eval₂_map, hinc]
  let a : v.integer := ⟨z, (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hval⟩
  have ha : p.eval₂ inc a = 0 := by
    apply (show Function.Injective v.integer.subtype from Subtype.val_injective)
    rw [Polynomial.hom_eval₂, map_zero, hinc]
    exact hpz
  let residue := IsLocalRing.residue (↥v.integer)
  let g := residue.comp const
  let q := p.map center
  have hq : q.Monic := hp.map _
  have hroot : q.eval₂ g (residue a) = 0 := by
    rw [Polynomial.eval₂_map, show g.comp center = residue.comp inc from hcenter.symm]
    rw [← Polynomial.hom_eval₂, ha, map_zero]
  have hsplit : q.Splits := IsAlgClosed.splits q
  rw [hsplit.eq_prod_roots_of_monic hq] at hroot
  change (eval₂RingHom g (residue a)) _ = 0 at hroot
  rw [map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
  obtain ⟨c, -, hc⟩ := hroot
  have heq : residue a = residue (const c) := by
    apply sub_eq_zero.mp
    simpa [g] using hc
  exact ⟨c, (valuation_residue_eq_iff v _ _).mp heq⟩

private lemma center_unique (t : Interior) {z : Frac} {c e : Ground}
    (hc : vInt t (z - constMap c) < 1) (he : vInt t (z - constMap e) < 1) : c = e := by
  have h := (vInt t).map_sub_lt he hc
  rw [show z - constMap e - (z - constMap c) = constMap (c - e) by rw [map_sub]; ring] at h
  by_contra hne
  rw [const_norm t (sub_ne_zero.mpr hne)] at h
  exact (lt_irrefl _ h)

private def midPoint : Interior := ⟨1 / 2, by norm_num, by norm_num⟩

private def center (a : branchBase) : Ground := a.2.choose

private lemma center_spec (a : branchBase) : closeTo a.1 (center a) := a.2.choose_spec

private def branchResidue : branchBase →+* Ground where
  toFun := center
  map_zero' := center_unique midPoint (center_spec 0 midPoint) (by simp)
  map_one' := center_unique midPoint (center_spec 1 midPoint) (by simp)
  map_add' a b := center_unique midPoint (center_spec (a + b) midPoint)
    (closeTo_add (center_spec a) (center_spec b) midPoint)
  map_mul' a b := center_unique midPoint (center_spec (a * b) midPoint)
    (closeTo_mul (center_spec a) (center_spec b) midPoint)

private def valuationInclusion (t : Interior) : branchBase →+* (vInt t).integer :=
  Subring.inclusion fun a ha => closeTo_norm_le ha.choose_spec t

private def valuationConstants (t : Interior) : Ground →+* (vInt t).integer :=
  constMap.codRestrict _ (const_le t)

private abbrev valuationResidue (t : Interior) :=
  IsLocalRing.residue (↥(vInt t).integer)

private lemma residue_eq_iff (t : Interior) (a b : (vInt t).integer) :
    valuationResidue t a = valuationResidue t b ↔ vInt t (a.1 - b.1) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

private lemma constant_residue (t : Interior) :
    (valuationResidue t).comp (valuationInclusion t) =
    ((valuationResidue t).comp (valuationConstants t)).comp branchResidue := by
  ext a
  apply (residue_eq_iff t _ _).mpr
  exact center_spec a t

private lemma integral_near_constant {z : Frac} (hz : IsIntegral branchBase z) (t : Interior) :
    ∃ c : Ground, vInt t (z - constMap c) < 1 :=
  near_constant_of_integral (vInt t) (valuationInclusion t) (valuationConstants t)
    branchResidue rfl (constant_residue t) hz

private lemma open_near_constant (z : Frac) (c : Ground) :
    IsOpen {t : Interior | vInt t (z - constMap c) < 1} := by
  change IsOpen {t : Interior | (fracVal (interiorParameter t) (z - constMap c) : ℝ) < 1}
  exact isOpen_lt ((continuous_fracVal _).comp
    (continuous_subtype_val.subtype_mk _)) continuous_const

private instance : IsIntegrallyClosed branchBase := by
  apply (Subring.isIntegrallyClosed_iff (S := branchBase) (A := Frac)).mpr
  intro z hz
  obtain ⟨c, hc⟩ := integral_near_constant hz midPoint
  refine ⟨c, fun t => ?_⟩
  let U : Set Interior := {s | vInt s (z - constMap c) < 1}
  have hcomp : Uᶜ = ⋃ e : {e : Ground // e ≠ c}, {s | vInt s (z - constMap e.1) < 1} := by
    ext s
    simp only [U, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hs
      obtain ⟨e, he⟩ := integral_near_constant hz s
      exact ⟨e, fun hh => hs (hh ▸ he), he⟩
    · rintro ⟨e, he, h⟩ hs
      exact he (center_unique s h hs)
  have hclosed : IsClosed U := ⟨hcomp.symm ▸ isOpen_iUnion
    (fun e : {e : Ground // e ≠ c} => open_near_constant z e.1)⟩
  haveI : PreconnectedSpace Interior := isPreconnected_iff_preconnectedSpace.mp
    (isConnected_Ioo (show (0 : ℝ) < 1 by norm_num)).2
  have hU : U = Set.univ := IsClopen.eq_univ ⟨hclosed, open_near_constant z c⟩ ⟨midPoint, hc⟩
  change t ∈ U
  rw [hU]
  trivial

private structure BranchRing where
  A : Type u
  [commRing : CommRing A]
  [domain : IsDomain A]
  [localRing : IsLocalRing A]
  [normal : IsIntegrallyClosed A]
  [closedFraction : IsAlgClosed (FractionRing A)]
  x : A
  y : A
  p : Ideal A
  q : Ideal A
  [primeP : p.IsPrime]
  [primeQ : q.IsPrime]
  nonzero : x * y ≠ 0
  x_mem : x ∈ p
  x_notMem : x ∉ q
  y_mem : y ∈ q
  y_notMem : y ∉ p
  all_primes (r : Ideal A) [r.IsPrime] : r ≠ ⊥ → x * y ∈ r

private lemma closed_fraction_of_fraction_model {A L : Type u} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L] [IsAlgClosed L] :
    IsAlgClosed (FractionRing A) :=
  IsAlgClosed.of_ringEquiv L (FractionRing A) (FractionRing.algEquiv A L).symm.toRingEquiv

set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 350000 in
private lemma branch_ring_of_localization {B K : Type u} [CommRing B] [IsDomain B]
    [IsLocalRing B] [IsIntegrallyClosed B] [Field K] [Algebra B K] [IsFractionRing B K]
    (x y : B) (hxy : x * y ≠ 0) [IsLocalization.Away (x * y) K]
    (p q : Ideal B) [p.IsPrime] [q.IsPrime] (hx : x ∈ p) (hx' : x ∉ q)
    (hy : y ∈ q) (hy' : y ∉ p) : Nonempty BranchRing.{u} := by
  let L := AlgebraicClosure K
  let C := integralClosure B L
  have hC : Function.Injective (algebraMap B C) :=
    fun a b hab => IsFractionRing.injective B K ((algebraMap K L).injective
      (congrArg Subtype.val hab))
  letI : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective _ _).mpr hC
  letI : Algebra.IsAlgebraic B L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  have hBL : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective B K)
  letI : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_algebraic B C
    (fun a ha => hBL (ha.trans (map_zero _).symm))
  letI : IsIntegrallyClosed C := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mpr inferInstance
  let m := IsLocalRing.maximalIdeal B
  obtain ⟨M, hM, hm⟩ := m.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hC]; exact bot_le)
  letI : M.IsPrime := hM
  letI : M.LiesOver m := ⟨hm.symm⟩
  obtain ⟨P, hPM, hP, hp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := m) M
    (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  obtain ⟨Q, hQM, hQ, hq⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := m) M
    (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  letI : P.IsPrime := hP
  letI : Q.IsPrime := hQ
  let A := Localization.AtPrime M
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A M.primeCompl_le_nonZeroDivisors
  let φ : B →+* A := (algebraMap C A).comp (algebraMap B C)
  let P' := P.map (algebraMap C A)
  let Q' := Q.map (algebraMap C A)
  letI : P'.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime M hPM
  letI : Q'.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime M hQM
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A
    M.primeCompl M.primeCompl_le_nonZeroDivisors
  letI : Algebra A L := (IsLocalization.lift (M := M.primeCompl)
    (g := algebraMap C L) (fun a => isUnit_iff_ne_zero.mpr
      ((IsFractionRing.injective C L).ne ((mem_nonZeroDivisors_iff_ne_zero.mp
        (M.primeCompl_le_nonZeroDivisors a.2)))))).toAlgebra
  letI : IsScalarTower C A L :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  letI : IsFractionRing A L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    M.primeCompl A L
  letI : IsAlgClosed (FractionRing A) := closed_fraction_of_fraction_model (A := A) (L := L)
  have hφ : Function.Injective φ := (IsLocalization.injective A M.primeCompl_le_nonZeroDivisors).comp hC
  have hp' (a : B) : φ a ∈ P' ↔ a ∈ p := by
    change a ∈ (P'.under C).under B ↔ _
    rw [Ideal.under_map_of_isLocalizationAtPrime M hPM, P.over_def p]
  have hq' (a : B) : φ a ∈ Q' ↔ a ∈ q := by
    change a ∈ (Q'.under C).under B ↔ _
    rw [Ideal.under_map_of_isLocalizationAtPrime M hQM, Q.over_def q]
  refine ⟨⟨A, φ x, φ y, P', Q', ?_, (hp' _).mpr hx, (hq' _).not.mpr hx',
    (hq' _).mpr hy, (hp' _).not.mpr hy', ?_⟩⟩
  · rw [← map_mul]
    simpa using hφ.ne hxy
  intro r hr hr'
  obtain ⟨a, ha, ha₀⟩ : ∃ a ∈ r, a ≠ 0 := by
    by_contra! h
    exact hr' (le_antisymm (fun a ha => Ideal.mem_bot.mpr (h a ha)) bot_le)
  let d := x * y
  have haL : algebraMap A L a ≠ 0 :=
    fun h => ha₀ ((IsFractionRing.injective A L) (h.trans (map_zero _).symm))
  obtain ⟨⟨_, n, rfl⟩, hz⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers d)
      ((algebraMap A L a)⁻¹) (Algebra.IsIntegral.isIntegral (R := K) _)
  let c : C := ⟨_, hz⟩
  have hc : a * algebraMap C A c = φ d ^ n := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply C A L]
    change algebraMap A L a * ((d ^ n : B) • (algebraMap A L a)⁻¹) = _
    rw [Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ haL, mul_one, map_pow]
    exact congrArg (fun z : L => z ^ n) ((IsScalarTower.algebraMap_apply B C L d).trans
      (IsScalarTower.algebraMap_apply C A L (algebraMap B C d)))
  rw [← map_mul]
  exact hr.mem_of_pow_mem n (hc ▸ r.mul_mem_right _ ha)

private lemma isAlgClosed_of_equiv {K : Type v} {L : Type u} [Field K] [Field L]
    [IsAlgClosed K] (e : K ≃+* L) : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have hdegree : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [degree_map]
    exact ne_of_gt (degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hdegree
  refine ⟨e x, e.symm.injective ?_⟩
  rw [map_zero, ← hx]
  clear hx hdegree hp hm
  induction p using Polynomial.induction_on <;> simp_all

private def lift_branch_ring (D : BranchRing.{v}) : BranchRing.{max u v} := by
  letI := D.commRing
  letI := D.domain
  letI := D.localRing
  letI := D.normal
  letI := D.closedFraction
  letI := D.primeP
  letI := D.primeQ
  let e : D.A ≃+* ULift.{u} D.A := ULift.ringEquiv.symm
  letI : IsDomain (ULift.{u} D.A) := e.symm.toMulEquiv.isDomain _
  letI : IsLocalHom e.toRingHom := ⟨fun a h => by
    simpa using h.map e.symm.toRingHom⟩
  letI : IsLocalRing (ULift.{u} D.A) := IsLocalRing.of_surjective e.toRingHom e.surjective
  letI : IsIntegrallyClosed (ULift.{u} D.A) := IsIntegrallyClosed.of_equiv e
  letI : IsAlgClosed (FractionRing (ULift.{u} D.A)) := isAlgClosed_of_equiv
    (IsFractionRing.ringEquivOfRingEquiv e : FractionRing D.A ≃+* FractionRing (ULift.{u} D.A))
  let P := D.p.comap e.symm.toRingHom
  let Q := D.q.comap e.symm.toRingHom
  have hp (a : D.A) : e a ∈ P ↔ a ∈ D.p := by simp [P, Ideal.mem_comap]
  have hq (a : D.A) : e a ∈ Q ↔ a ∈ D.q := by simp [Q, Ideal.mem_comap]
  refine ⟨_, e D.x, e D.y, P, Q, ?_, (hp _).mpr D.x_mem, (hq _).not.mpr D.x_notMem,
    (hq _).mpr D.y_mem, (hp _).not.mpr D.y_notMem, ?_⟩
  · rw [← map_mul, ← map_zero e]
    exact e.injective.ne D.nonzero
  intro r hr hnr
  let r' := r.comap e.toRingHom
  letI : r'.IsPrime := Ideal.comap_isPrime e.toRingHom r
  have hn : r' ≠ ⊥ := by
    intro h
    apply hnr
    apply le_antisymm _ bot_le
    intro a ha
    obtain ⟨b, rfl⟩ := e.surjective a
    have hb : b ∈ r' := ha
    rw [h, Ideal.mem_bot] at hb
    simpa [hb] using (show (0 : ULift.{u} D.A) ∈ (⊥ : Ideal (ULift.{u} D.A)) from zero_mem _)
  rw [← map_mul]
  exact D.all_primes r' hn

private lemma exists_branch_ring : Nonempty BranchRing.{u} := by
  letI : IsLocalization.Away (branchX * branchY) Frac :=
    inferInstanceAs (IsLocalization.Away branchD Frac)
  obtain ⟨D⟩ := branch_ring_of_localization (K := Frac) branchX branchY
    (fun h => branchD_ne_zero (congrArg (fun a : branchBase => a.1) h))
    (endpointPrime paramZero) (endpointPrime paramOne)
    branchX_mem branchX_notMem branchY_mem branchY_notMem
  exact ⟨lift_branch_ring D⟩

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace OMA.S_mo_149231

private lemma monic_splits_of_closed_fraction {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (FractionRing A)] {p : A[X]} (hp : p.Monic) :
    p.Splits := by
  refine Splits.of_splits_map_of_injective (IsFractionRing.injective A (FractionRing A))
    (IsAlgClosed.splits _) fun c hc => ?_
  have h := roots_mem_integralClosure hp hc
  exact IsIntegrallyClosed.algebraMap_eq_of_integral h

private lemma isClopen_agree_of_agree_maximal {B : Type*} [CommRing B]
    {s t : Set (PrimeSpectrum B)} (hs : IsClopen s) (ht : IsClopen t)
    (h : ∀ p : PrimeSpectrum B, p.asIdeal.IsMaximal → (p ∈ s ↔ p ∈ t)) : s = t := by
  ext p
  obtain ⟨M, hM, hpM⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum B := ⟨M, hM.isPrime⟩
  have hspec : p ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp hpM
  exact ⟨fun hp => hspec.mem_open ht.isOpen ((h q hM).mp (hspec.mem_closed hs.isClosed hp)),
    fun hp => hspec.mem_open hs.isOpen ((h q hM).mpr (hspec.mem_closed ht.isClosed hp))⟩

private lemma extend_idempotent_open {A B D : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing D]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits)
    (g : B →+* D) (hg : Function.Surjective g)
    (e : D) (he : IsIdempotentElem e) :
    ∃ s : Set (PrimeSpectrum B), IsClopen s ∧
      PrimeSpectrum.comap g ⁻¹' s = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum D)) := by
  classical
  obtain ⟨b, rfl⟩ := hg e
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  have hprod : (p.roots.map (fun a => b - algebraMap A B a)).prod = 0 := by
    conv at hpb => lhs; arg 3; rw [(hsplit p hp).eq_prod_roots_of_monic hp]
    change eval₂RingHom (algebraMap A B) b _ = 0 at hpb
    simpa [map_multiset_prod, Multiset.map_map, Function.comp_def] using hpb
  let m := IsLocalRing.maximalIdeal A
  let F : A → Set (PrimeSpectrum B) := fun a => PrimeSpectrum.zeroLocus {b - algebraMap A B a}
  let s := ⋃ a ∈ p.roots.toFinset.filter (fun a => a ∉ m), F a
  let t := ⋃ a ∈ p.roots.toFinset.filter (fun a => a ∈ m), F a
  have hF (a : A) (P : PrimeSpectrum B) : P ∈ F a ↔ b - algebraMap A B a ∈ P.asIdeal := by
    simp [F, PrimeSpectrum.mem_zeroLocus]
  have hroot (P : PrimeSpectrum B) : ∃ a ∈ p.roots, P ∈ F a := by
    have hmem := (P.isPrime.multiset_prod_mem_iff_exists_mem _).mp
      (show _ ∈ P.asIdeal from hprod ▸ P.asIdeal.zero_mem)
    obtain ⟨_, ha, hP⟩ := hmem
    obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨a, ha', (hF _ _).mpr hP⟩
  have hcomap (I : Ideal B) (hI : I.IsMaximal) : I.comap (algebraMap A B) = m := by
    letI := hI
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I)
  have hcuts (P : PrimeSpectrum B) (a a' : A) (ha : P ∈ F a) (ha' : P ∈ F a') :
      (a ∈ m ↔ a' ∈ m) := by
    obtain ⟨I, hI, hPI⟩ := P.asIdeal.exists_le_maximal P.isPrime.ne_top
    have hd := I.sub_mem (hPI ((hF _ _).mp ha)) (hPI ((hF _ _).mp ha'))
    rw [show (b - algebraMap A B a) - (b - algebraMap A B a') =
      algebraMap A B (a' - a) by rw [map_sub]; ring] at hd
    have hh : a' - a ∈ m := hcomap I hI ▸ (show a' - a ∈ I.comap _ from hd)
    exact ⟨fun ha => by simpa using m.add_mem hh ha,
      fun ha' => by simpa using m.sub_mem ha' hh⟩
  have ht : IsClosed t := isClosed_biUnion_finset fun _ _ => PrimeSpectrum.isClosed_zeroLocus _
  have hs : IsClosed s := isClosed_biUnion_finset fun _ _ => PrimeSpectrum.isClosed_zeroLocus _
  have hmem (P : PrimeSpectrum B) : P ∈ s ↔ ∃ a ∈ p.roots, a ∉ m ∧ P ∈ F a := by
    simp [s, and_assoc]
  have hmem' (P : PrimeSpectrum B) : P ∈ t ↔ ∃ a ∈ p.roots, a ∈ m ∧ P ∈ F a := by
    simp [t, and_assoc]
  have hst : sᶜ = t := by
    ext P
    change P ∉ s ↔ P ∈ t
    rw [hmem, hmem']
    constructor
    · intro hn
      obtain ⟨a, ha, hPa⟩ := hroot P
      exact ⟨a, ha, by_contra (fun h => hn ⟨a, ha, h, hPa⟩), hPa⟩
    · rintro ⟨a, _, ha, hPa⟩ ⟨a', _, ha', hPa'⟩
      exact ha' ((hcuts P a a' hPa hPa').mp ha)
  have hclopen : IsClopen s := ⟨hs, isClosed_compl_iff.mp (hst.symm ▸ ht)⟩
  have heclopen : IsClopen (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum D)) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add (g b) (1 - g b)
      (by rw [mul_sub, mul_one, he.eq, sub_self]) (by ring)
  refine ⟨s, hclopen, isClopen_agree_of_agree_maximal (hclopen.preimage
    (PrimeSpectrum.continuous_comap g)) heclopen ?_⟩
  intro P hP
  let I := P.asIdeal.comap g
  letI := hP
  have hI : I.IsMaximal := Ideal.comap_isMaximal_of_surjective g hg
  obtain ⟨a, ha, hPa⟩ := hroot (PrimeSpectrum.comap g P)
  have hei : b - algebraMap A B a ∈ I := (hF _ _).mp hPa
  have ha_iff : b ∈ I ↔ a ∈ m := by
    rw [← hcomap I hI]
    exact ⟨fun hb => by simpa using I.sub_mem hb hei,
      fun ha => by simpa using I.add_mem hei ha⟩
  change PrimeSpectrum.comap g P ∈ s ↔ b ∉ I
  rw [hmem, ha_iff.not]
  exact ⟨fun ⟨c, _, hc, hPc⟩ h => hc ((hcuts _ a c hPa hPc).mp h),
    fun h => ⟨a, ha, h, hPa⟩⟩

private lemma restrict_injective_of_closed_meets {S Z Y : Scheme.{u}} (i : Z ⟶ S) (f : Y ⟶ S)
    [IsFinite f]
    (hmeets : ∀ s : Set S, IsClosed s → s.Nonempty → (s ∩ Set.range i).Nonempty) :
    Function.Injective (OMA.S_mo_149231.restrictClopens i f) := by
  intro U V heq
  have hsub (U V : Clopens Y) (hUV : OMA.S_mo_149231.restrictClopens i f U =
      OMA.S_mo_149231.restrictClopens i f V) : (U : Set Y) ⊆ (V : Set Y) := by
    intro x hx
    by_contra hn
    have hc : IsClosed ((U : Set Y) \ (V : Set Y)) :=
      U.isClopen.isClosed.sdiff V.isClopen.isOpen
    obtain ⟨_, ⟨y, hy, rfl⟩, hyi⟩ :=
      hmeets _ (f.isClosedMap _ hc) ⟨f x, x, ⟨hx, hn⟩, rfl⟩
    have hyr : y ∈ Set.range (pullback.fst f i) := by
      rwa [Scheme.Pullback.range_fst]
    obtain ⟨p, rfl⟩ := hyr
    have hh : p ∈ OMA.S_mo_149231.restrictClopens i f U := hy.1
    rw [hUV] at hh
    exact hy.2 hh
  exact SetLike.coe_injective (Set.Subset.antisymm (hsub U V heq) (hsub V U heq.symm))

open PrimeSpectrum Topology in
private lemma branch_topology {A : Type*} [CommRing A] [IsDomain A] (x y : A)
    (hxy : x * y ≠ 0) (p q : PrimeSpectrum A) (hp : x ∈ p.asIdeal)
    (hp' : y ∉ p.asIdeal) (hq : y ∈ q.asIdeal) (hq' : x ∉ q.asIdeal)
    (hall : ∀ r : PrimeSpectrum A, r.asIdeal ≠ ⊥ → x * y ∈ r.asIdeal) :
    let U : Set (PrimeSpectrum A) := ↑(PrimeSpectrum.basicOpen (x + y))
    let T : Set (PrimeSpectrum A) := U ∩ PrimeSpectrum.zeroLocus {x * y}
    PreconnectedSpace U ∧
      (∀ s : Set U, IsClosed s → s.Nonempty →
        ∃ z ∈ s, z.1 ∈ T) ∧
      ∃ s : Set T, IsClopen s ∧ s.Nonempty ∧ sᶜ.Nonempty := by
  intro U T
  have hu : IsOpen U := (PrimeSpectrum.basicOpen _).isOpen
  have hpU : p ∈ U := by
    intro h
    exact hp' (by simpa using p.asIdeal.sub_mem h hp)
  have hqU : q ∈ U := by
    intro h
    exact hq' (by simpa using q.asIdeal.sub_mem h hq)
  have hpT : p ∈ T := ⟨hpU, by simpa using p.asIdeal.mul_mem_right y hp⟩
  have hqT : q ∈ T := ⟨hqU, by simpa using q.asIdeal.mul_mem_left x hq⟩
  refine ⟨isPreconnected_iff_preconnectedSpace.mp (PreirreducibleSpace.isPreirreducible_univ.open_subset hu (Set.subset_univ U)).isPreconnected, ?_, ?_⟩
  · intro s hs hne
    by_contra! h
    obtain ⟨r, hrs⟩ := hne
    have hbot (w : U) (hw : w ∈ s) : w.1.asIdeal = ⊥ := by
      by_contra hn
      exact h w hw ⟨w.2, by simpa using hall w.1 hn⟩
    have hrp : r.1 ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).mp (by
      change r.1.asIdeal ≤ p.asIdeal
      rw [hbot _ hrs]
      exact bot_le)
    have hspec : r ⤳ (⟨p, hpU⟩ : U) := (subtype_specializes_iff r ⟨p, hpU⟩).mpr hrp
    exact h ⟨p, hpU⟩ (hspec.mem_closed hs hrs) hpT
  · let s : Set T := Subtype.val ⁻¹' (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum A))
    let t : Set T := Subtype.val ⁻¹' (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum A))
    have hst : sᶜ = t := by
      ext r
      have hrxy : x * y ∈ r.1.asIdeal := by simpa using r.2.2
      change (¬ x ∉ r.1.asIdeal) ↔ y ∉ r.1.asIdeal
      rw [not_not]
      exact ⟨fun hx hy => r.2.1 (r.1.asIdeal.add_mem hx hy),
        fun hy => (r.1.isPrime.mem_or_mem hrxy).resolve_right hy⟩
    have htc : IsOpen (sᶜ) := by
      rw [hst]
      exact (PrimeSpectrum.basicOpen y).isOpen.preimage continuous_subtype_val
    refine ⟨s, ⟨by simpa only [compl_compl] using htc.isClosed_compl,
      (PrimeSpectrum.basicOpen x).isOpen.preimage continuous_subtype_val⟩,
      ⟨⟨q, hqT⟩, hq'⟩, ⟨⟨p, hpT⟩, ?_⟩⟩
    rwa [hst]


open PrimeSpectrum

private lemma scheme_hom_apply {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f x = g x := congrArg (fun t : X ⟶ Y => t x) h

private lemma range_iff_of_pullback {P X Y S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {c : X ⟶ S} {d : Y ⟶ S} (h : IsPullback a b c d) (y : Y) :
    d y ∈ Set.range c ↔ y ∈ Set.range b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback h x y hx
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨a p, scheme_hom_apply h.w p⟩


-- A finite affine chart admits a clopen extension from its closed subscheme.
private lemma extend_clopen_finite_spec {A : CommRingCat.{u}} [IsDomain A] [IsLocalRing A]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits) {Y W : Scheme.{u}}
    (f : Y ⟶ Spec A) [IsFinite f] (g : W ⟶ Y) [IsClosedImmersion g]
    (C : Set W) (hC : IsClopen C) :
    ∃ T : Set Y, IsClopen T ∧ g ⁻¹' T = C := by
  letI : IsAffine Y := isAffine_of_isAffineHom f
  letI : IsAffine W := isAffine_of_isAffineHom g
  let φ : A ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  have hφ : φ.hom.IsIntegral := by
    change (f.appTop.hom.comp (Scheme.ΓSpecIso A).inv.hom).IsIntegral
    exact RingHom.IsIntegral.trans (Scheme.ΓSpecIso A).inv.hom f.appTop.hom
      (RingHom.isIntegral_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).surjective)
      (RingHom.finite_iff_isIntegral_and_finiteType.mp f.finite_appTop).1
  letI : Algebra A Γ(Y, ⊤) := φ.hom.toAlgebra
  letI : Algebra.IsIntegral A Γ(Y, ⊤) := ⟨hφ⟩
  let e := W.isoSpec.hom.homeomorph
  have he : (e : W → PrimeSpectrum Γ(W, ⊤)) = W.isoSpec.hom := rfl
  obtain ⟨a, ha, hCa⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (s := e.symm ⁻¹' C) (hC.preimage e.symm.continuous)
  obtain ⟨T, hT, hTa⟩ := extend_idempotent_open (A := A) hsplit g.appTop.hom
    (IsClosedImmersion.isAffine_surjective_of_isAffine g).2 a ha
  refine ⟨Y.isoSpec.hom ⁻¹' T, hT.preimage Y.isoSpec.hom.continuous, ?_⟩
  ext w
  change Y.isoSpec.hom (g w) ∈ T ↔ w ∈ C
  rw [← Scheme.Hom.comp_apply, ← Scheme.isoSpec_hom_naturality, Scheme.Hom.comp_apply]
  change e w ∈ PrimeSpectrum.comap g.appTop.hom ⁻¹' T ↔ _
  rw [hTa, ← hCa]
  change e.symm (e w) ∈ C ↔ w ∈ C
  rw [e.symm_apply_apply]

private lemma local_extension {A : CommRingCat.{u}} [IsDomain A] [IsLocalRing A]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits) {S Y W : Scheme.{u}}
    (f : Y ⟶ S) [IsFinite f] (g : W ⟶ Y) [IsClosedImmersion g]
    (j : Spec A ⟶ S) (C : Set W) (hC : IsClopen C) :
    ∃ T : Set ↥(pullback f j : Scheme.{u}), IsClopen T ∧
      ∀ (y : ↥(pullback f j : Scheme.{u})) (w : W),
        pullback.fst f j y = g w → (y ∈ T ↔ w ∈ C) := by
  let a : pullback f j ⟶ Y := pullback.fst f j
  let ψ : pullback a g ⟶ W := pullback.snd a g
  obtain ⟨T, hT, he⟩ := extend_clopen_finite_spec hsplit (pullback.snd f j)
    (pullback.fst a g) (ψ ⁻¹' C) (hC.preimage ψ.continuous)
  refine ⟨T, hT, fun y w h => ?_⟩
  obtain ⟨z, hy, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := g) y w h
  change ψ z = w at hw
  rw [← hy, ← hw]
  exact Set.ext_iff.mp he z


private lemma two_indices (i j k : Bool) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  cases i <;> cases j <;> cases k <;> contradiction

private lemma eqToHom_open {X Y : Scheme.{u}} (h : X = Y) : IsOpenImmersion (eqToHom h) := by
  subst Y
  infer_instance

-- The double of a scheme along an open immersion, with an optional transition isomorphism.
private abbrev twoGlueData' {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) : CategoryTheory.GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U := fun _ => X
  V := fun _ _ _ => U
  f := fun _ _ _ => j
  t i _ _ := if i.down then e.hom else e.inv
  t' i j k hij hik hjk := (two_indices i.down j.down k.down
    (fun h => hij (ULift.ext _ _ h)) (fun h => hik (ULift.ext _ _ h)) (fun h => hjk (ULift.ext _ _ h))).elim
  t_fac i j k hij hik hjk := (two_indices i.down j.down k.down
    (fun h => hij (ULift.ext _ _ h)) (fun h => hik (ULift.ext _ _ h)) (fun h => hjk (ULift.ext _ _ h))).elim
  t_inv i j hij := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    cases i <;> cases j <;> simp_all
  cocycle i j k hij hik hjk := (two_indices i.down j.down k.down
    (fun h => hij (ULift.ext _ _ h)) (fun h => hik (ULift.ext _ _ h)) (fun h => hjk (ULift.ext _ _ h))).elim

private abbrev twoGlueData {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) : Scheme.GlueData where
  toGlueData := {
    CategoryTheory.GlueData.ofGlueData' (twoGlueData' j e) with
    J := ULift.{u} Bool
    U := fun _ => X }
  f_open i k := by
    change IsOpenImmersion ((twoGlueData' j e).f' i k)
    classical
    unfold CategoryTheory.GlueData'.f'
    split_ifs
    · infer_instance
    · change IsOpenImmersion (eqToHom _ ≫ j)
      exact MorphismProperty.comp_mem (@IsOpenImmersion) (eqToHom _) j (eqToHom_open _) inferInstance

private def twoOverlapIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (i k : Bool) (h : i ≠ k) :
    (twoGlueData j e).V (ULift.up i, ULift.up k) ≅ U :=
  eqToIso (by
    classical
    simp [twoGlueData, CategoryTheory.GlueData.ofGlueData', twoGlueData', h])

private lemma scheme_eqToHom_cancel {X Y Z : Scheme.{u}} (p : X = Y) (q : Y = X)
    (f : X ⟶ Z) : eqToHom p ≫ eqToHom q ≫ f = f := by
  subst Y
  simp

private lemma twoOverlapIso_f {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (i k : Bool) (h : i ≠ k) :
    (twoOverlapIso j e i k h).inv ≫ (twoGlueData j e).f (ULift.up i) (ULift.up k) = j := by
  cases i <;> cases k <;> first | contradiction |
    (classical
     simp [twoOverlapIso, eqToIso, twoGlueData, CategoryTheory.GlueData.ofGlueData',
       CategoryTheory.GlueData'.f', twoGlueData']
     exact scheme_eqToHom_cancel _ _ _)

private lemma twoOverlapIso_t {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (i k : Bool) (h : i ≠ k) :
    (twoOverlapIso j e i k h).inv ≫ (twoGlueData j e).t (ULift.up i) (ULift.up k) =
      (if i then e.hom else e.inv) ≫ (twoOverlapIso j e k i h.symm).inv := by
  cases i <;> cases k <;> first | contradiction |
    (classical
     simp [twoOverlapIso, eqToIso, twoGlueData, CategoryTheory.GlueData.ofGlueData', twoGlueData']
     exact scheme_eqToHom_cancel _ _ _)

private lemma twoOverlap_condition {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) :
    j ≫ (twoGlueData j e).ι (ULift.up true) = e.hom ≫ j ≫ (twoGlueData j e).ι (ULift.up false) := by
  let D := twoGlueData j e
  have h : true ≠ false := Bool.noConfusion
  have H := congrArg ((twoOverlapIso j e true false h).inv ≫ ·) (D.glue_condition (ULift.up true) (ULift.up false))
  dsimp only at H
  rw [← Category.assoc, twoOverlapIso_t, Category.assoc, ← Category.assoc (twoOverlapIso j e false true h.symm).inv,
    twoOverlapIso_f, ← Category.assoc (twoOverlapIso j e true false h).inv, twoOverlapIso_f] at H
  exact H.symm

private def twoOverlap_pullback {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) :
    IsPullback j (e.hom ≫ j) ((twoGlueData j e).ι (ULift.up true)) ((twoGlueData j e).ι (ULift.up false)) := by
  let D := twoGlueData j e
  have h : true ≠ false := Bool.noConfusion
  let iso := twoOverlapIso j e true false h
  have hfst : iso.inv ≫ D.f (ULift.up true) (ULift.up false) = j := twoOverlapIso_f _ _ _ _ _
  have hsnd : iso.inv ≫ D.t (ULift.up true) (ULift.up false) ≫ D.f (ULift.up false) (ULift.up true) = e.hom ≫ j := by
    rw [← Category.assoc, twoOverlapIso_t, Category.assoc, twoOverlapIso_f]
    rfl
  refine IsPullback.of_isLimit' ⟨(twoOverlap_condition j e).trans (Category.assoc _ _ _).symm⟩
    (IsLimit.ofIsoLimit (D.vPullbackConeIsLimit (ULift.up true) (ULift.up false))
      (PullbackCone.ext iso ?_ ?_))
  · change _ = iso.hom ≫ j
    exact (iso.inv_comp_eq).mp hfst
  · change _ = iso.hom ≫ e.hom ≫ j
    exact (iso.inv_comp_eq).mp hsnd

private def twoGlueLift {U X Y : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (f : Bool → (X ⟶ Y))
    (heq : j ≫ f true = e.hom ≫ j ≫ f false) : (twoGlueData j e).glued ⟶ Y := by
  let D := twoGlueData j e
  have hp : pullback.fst (D.ι (ULift.up true)) (D.ι (ULift.up false)) ≫ f true =
      pullback.snd (D.ι (ULift.up true)) (D.ι (ULift.up false)) ≫ f false := by
    let h := twoOverlap_pullback j e
    have hl : h.isoPullback.hom ≫ pullback.fst (D.ι (ULift.up true)) (D.ι (ULift.up false)) = j :=
      h.isoPullback_hom_fst
    have hr : h.isoPullback.hom ≫ pullback.snd (D.ι (ULift.up true)) (D.ι (ULift.up false)) = e.hom ≫ j :=
      h.isoPullback_hom_snd
    apply (cancel_epi h.isoPullback.hom).mp
    calc
      _ = j ≫ f true := by rw [← Category.assoc, hl]
      _ = e.hom ≫ j ≫ f false := heq
      _ = _ := by rw [← Category.assoc h.isoPullback.hom, hr, Category.assoc]
  refine D.openCover.glueMorphisms (fun b => f b.down) (fun ⟨b⟩ ⟨c⟩ => ?_)
  change pullback.fst (D.ι (ULift.up b)) (D.ι (ULift.up c)) ≫ f b = pullback.snd (D.ι (ULift.up b)) (D.ι (ULift.up c)) ≫ f c
  obtain rfl | hn := eq_or_ne b c
  · have h : pullback.fst (D.ι (ULift.up b)) (D.ι (ULift.up b)) = pullback.snd (D.ι (ULift.up b)) (D.ι (ULift.up b)) := by
      letI : IsOpenImmersion (D.ι (ULift.up b)) := D.ι_isOpenImmersion (ULift.up b)
      exact (cancel_mono (D.ι (ULift.up b))).mp pullback.condition
    rw [h]
  cases b <;> cases c
  · contradiction
  · apply (cancel_epi (pullbackSymmetry (D.ι (ULift.up true)) (D.ι (ULift.up false))).hom).mp
    simp only [reassoc_of% pullbackSymmetry_hom_comp_fst,
      reassoc_of% pullbackSymmetry_hom_comp_snd]
    exact hp.symm
  · exact hp
  · contradiction

private lemma twoGlueLift_ι {U X Y : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (f : Bool → (X ⟶ Y)) (heq : j ≫ f true = e.hom ≫ j ≫ f false)
    (b : Bool) : (twoGlueData j e).ι (ULift.up b) ≫ twoGlueLift j e f heq = f b := by
  unfold twoGlueLift
  exact (twoGlueData j e).openCover.ι_glueMorphisms _ _ (ULift.up b)

private lemma twoGlue_eq_iff {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (x y : X) :
    (twoGlueData j e).ι (ULift.up true) x = (twoGlueData j e).ι (ULift.up false) y ↔
      ∃ z : U, j z = x ∧ j (e.hom z) = y := by
  let h := twoOverlap_pullback j e
  constructor
  · intro hxy
    obtain ⟨z, hz, hz'⟩ := Scheme.exists_preimage_of_isPullback h x y hxy
    exact ⟨z, hz, hz'⟩
  · rintro ⟨z, hz, hz'⟩
    rw [← hz, ← hz']
    exact scheme_hom_apply h.w z

private lemma twoGlue_other_range {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (e : U ≅ U) (b : Bool) (x : X) :
    (twoGlueData j e).ι (ULift.up (!b)) x ∈ Set.range ((twoGlueData j e).ι (ULift.up b)) ↔ x ∈ Set.range j := by
  cases b
  · change (∃ y, (twoGlueData j e).ι (ULift.up false) y = (twoGlueData j e).ι (ULift.up true) x) ↔ _
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨z, hz, _⟩ := (twoGlue_eq_iff j e x y).mp h.symm
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨j (e.hom z), ((twoGlue_eq_iff j e _ _).mpr ⟨z, rfl, rfl⟩).symm⟩
  · change (∃ y, (twoGlueData j e).ι (ULift.up true) y = (twoGlueData j e).ι (ULift.up false) x) ↔ _
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨z, _, hz⟩ := (twoGlue_eq_iff j e y x).mp h
      exact ⟨e.hom z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨j (e.inv z), (twoGlue_eq_iff j e _ _).mpr
        ⟨e.inv z, rfl, by simp [← Scheme.Hom.comp_apply]⟩⟩

private def doubleMap {U X V W : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : V ⟶ W) [IsOpenImmersion k] (e : V ≅ V) (f : W ⟶ X) (g : V ⟶ U)
    (h : k ≫ f = g ≫ j) (he : e.hom ≫ g = g) :
    (twoGlueData k e).glued ⟶ (twoGlueData j (Iso.refl U)).glued :=
  twoGlueLift k e (fun b => f ≫ (twoGlueData j (Iso.refl U)).ι (ULift.up b)) (by
    simp only [← Category.assoc k f, h, Category.assoc]
    have hj := twoOverlap_condition j (Iso.refl U)
    simp only [Iso.refl_hom, Category.id_comp] at hj
    rw [hj, reassoc_of% he])

private lemma doubleMap_ι {U X V W : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : V ⟶ W) [IsOpenImmersion k] (e : V ≅ V) (f : W ⟶ X) (g : V ⟶ U)
    (h : k ≫ f = g ≫ j) (he : e.hom ≫ g = g) (b : Bool) :
    (twoGlueData k e).ι (ULift.up b) ≫ doubleMap j k e f g h he =
      f ≫ (twoGlueData j (Iso.refl U)).ι (ULift.up b) :=
  twoGlueLift_ι ..

private lemma doubleMap_pullback {U X V W : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : V ⟶ W) [IsOpenImmersion k] (e : V ≅ V) (f : W ⟶ X) (g : V ⟶ U)
    (h : k ≫ f = g ≫ j) (he : e.hom ≫ g = g)
    (hr : ∀ w : W, f w ∈ Set.range j ↔ w ∈ Set.range k) (b : Bool) :
    IsPullback f ((twoGlueData k e).ι (ULift.up b)) ((twoGlueData j (Iso.refl U)).ι (ULift.up b))
      (doubleMap j k e f g h he) := by
  letI : IsOpenImmersion ((twoGlueData k e).ι (ULift.up b)) := (twoGlueData k e).ι_isOpenImmersion (ULift.up b)
  letI : IsOpenImmersion ((twoGlueData j (Iso.refl U)).ι (ULift.up b)) :=
    (twoGlueData j (Iso.refl U)).ι_isOpenImmersion (ULift.up b)
  refine @IsOpenImmersion.isPullback W X (twoGlueData k e).glued (twoGlueData j (Iso.refl U)).glued
    f _ _ _ ((twoGlueData k e).ι_isOpenImmersion (ULift.up b))
    ((twoGlueData j (Iso.refl U)).ι_isOpenImmersion (ULift.up b)) (doubleMap_ι ..) ?_
  ext z
  obtain ⟨⟨c⟩, w, rfl⟩ := (twoGlueData k e).ι_jointly_surjective z
  change doubleMap j k e f g h he ((twoGlueData k e).ι (ULift.up c) w) ∈
    Set.range ((twoGlueData j (Iso.refl U)).ι (ULift.up b)) ↔ _ ∈ Set.range ((twoGlueData k e).ι (ULift.up b))
  rw [← Scheme.Hom.comp_apply, doubleMap_ι, Scheme.Hom.comp_apply]
  obtain rfl | hbc := eq_or_ne b c
  · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact (twoGlue_other_range j (Iso.refl U) b (f w)).trans
      ((hr w).trans (twoGlue_other_range k e b w).symm)


private def part {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) : V.Opens :=
  ⟨C, hC.isOpen⟩

private def otherPart {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) : V.Opens :=
  ⟨Cᶜ, hC.isClosed.isOpen_compl⟩

private def clopenCofan {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) :
    IsColimit (BinaryCofan.mk (part C hC).ι (otherPart C hC).ι) := by
  apply Classical.choice
  refine nonempty_isColimit_binaryCofanMk_of_isCompl _ _ ?_
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext v
    change (v ∈ C ∧ v ∉ C) ↔ False
    simp
  · rw [codisjoint_iff]
    ext v
    change (v ∈ C ∨ v ∉ C) ↔ True
    exact iff_true_intro (Classical.em _)

private def clopenDesc {V Y : Scheme.{u}} (C : Set V) (hC : IsClopen C) (f g : V ⟶ Y) :
    V ⟶ Y :=
  (clopenCofan C hC).desc (BinaryCofan.mk ((part C hC).ι ≫ f) ((otherPart C hC).ι ≫ g))

private lemma part_clopenDesc {V Y : Scheme.{u}} (C : Set V) (hC : IsClopen C) (f g : V ⟶ Y) :
    (part C hC).ι ≫ clopenDesc C hC f g = (part C hC).ι ≫ f :=
  (clopenCofan C hC).fac _ ⟨WalkingPair.left⟩

private lemma otherPart_clopenDesc {V Y : Scheme.{u}} (C : Set V) (hC : IsClopen C) (f g : V ⟶ Y) :
    (otherPart C hC).ι ≫ clopenDesc C hC f g = (otherPart C hC).ι ≫ g :=
  (clopenCofan C hC).fac _ ⟨WalkingPair.right⟩

private lemma clopen_hom_ext {V Y : Scheme.{u}} (C : Set V) (hC : IsClopen C)
    {f g : V ⟶ Y} (h : (part C hC).ι ≫ f = (part C hC).ι ≫ g)
    (h' : (otherPart C hC).ι ≫ f = (otherPart C hC).ι ≫ g) : f = g := by
  apply (clopenCofan C hC).hom_ext
  rintro ⟨b⟩
  cases b
  · exact h
  · exact h'

private def twoFold (V : Scheme.{u}) : V ⨿ V ⟶ V := coprod.desc (𝟙 V) (𝟙 V)

private def clopenSwapHom {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) :
    V ⨿ V ⟶ V ⨿ V :=
  coprod.desc (clopenDesc C hC coprod.inl coprod.inr)
    (clopenDesc C hC coprod.inr coprod.inl)

private lemma clopenSwapHom_invol {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) :
    clopenSwapHom C hC ≫ clopenSwapHom C hC = 𝟙 (V ⨿ V) := by
  apply coprod.hom_ext
  all_goals apply clopen_hom_ext C hC
  all_goals
    simp only [Category.assoc, clopenSwapHom, coprod.inl_desc, coprod.inr_desc,
      reassoc_of% coprod.inl_desc, reassoc_of% coprod.inr_desc, Category.comp_id,
      part_clopenDesc, otherPart_clopenDesc, reassoc_of% part_clopenDesc,
      reassoc_of% otherPart_clopenDesc]

private def clopenSwap {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) : V ⨿ V ≅ V ⨿ V where
  hom := clopenSwapHom C hC
  inv := clopenSwapHom C hC
  hom_inv_id := clopenSwapHom_invol C hC
  inv_hom_id := clopenSwapHom_invol C hC

private lemma clopenSwap_fold {V : Scheme.{u}} (C : Set V) (hC : IsClopen C) :
    (clopenSwap C hC).hom ≫ twoFold V = twoFold V := by
  apply coprod.hom_ext
  all_goals apply clopen_hom_ext C hC
  all_goals
    simp only [clopenSwap, clopenSwapHom, twoFold, Category.assoc,
      coprod.inl_desc, coprod.inr_desc, Category.comp_id,
      reassoc_of% coprod.inl_desc, reassoc_of% coprod.inr_desc,
      reassoc_of% part_clopenDesc, reassoc_of% otherPart_clopenDesc]

private lemma clopenSwap_inl_of_mem {V : Scheme.{u}} (C : Set V) (hC : IsClopen C)
    (v : V) (hv : v ∈ C) :
    (clopenSwap C hC).hom ((coprod.inl : V ⟶ V ⨿ V) v) = (coprod.inl : V ⟶ V ⨿ V) v := by
  let w : (part C hC).toScheme := ⟨v, hv⟩
  have h := scheme_hom_apply (part_clopenDesc C hC (coprod.inl : V ⟶ V ⨿ V) coprod.inr) w
  change (clopenDesc C hC (coprod.inl : V ⟶ V ⨿ V) coprod.inr) v = _ at h
  rw [← Scheme.Hom.comp_apply, show (coprod.inl : V ⟶ V ⨿ V) ≫ (clopenSwap C hC).hom = _ from
    coprod.inl_desc _ _]
  exact h

private lemma clopenSwap_inl_of_notMem {V : Scheme.{u}} (C : Set V) (hC : IsClopen C)
    (v : V) (hv : v ∉ C) :
    (clopenSwap C hC).hom ((coprod.inl : V ⟶ V ⨿ V) v) = (coprod.inr : V ⟶ V ⨿ V) v := by
  let w : (otherPart C hC).toScheme := ⟨v, hv⟩
  have h := scheme_hom_apply (otherPart_clopenDesc C hC (coprod.inl : V ⟶ V ⨿ V) coprod.inr) w
  change (clopenDesc C hC (coprod.inl : V ⟶ V ⨿ V) coprod.inr) v = _ at h
  rw [← Scheme.Hom.comp_apply, show (coprod.inl : V ⟶ V ⨿ V) ≫ (clopenSwap C hC).hom = _ from
    coprod.inl_desc _ _]
  exact h

private lemma range_two_coprodMap {V W : Scheme.{u}} (k : V ⟶ W) (w : ↥(W ⨿ W : Scheme.{u})) :
    twoFold W w ∈ Set.range k ↔ w ∈ Set.range (coprod.map k k) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h
    obtain ⟨w | w, rfl⟩ := (coprodMk W W).surjective w
    · rw [coprodMk_inl, ← Scheme.Hom.comp_apply] at hv
      have hv' : k v = w := hv.trans (scheme_hom_apply (coprod.inl_desc (𝟙 W) _) w)
      use (coprod.inl : V ⟶ V ⨿ V) v
      rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_map, Scheme.Hom.comp_apply, hv']
    · rw [coprodMk_inr, ← Scheme.Hom.comp_apply] at hv
      have hv' : k v = w := hv.trans (scheme_hom_apply (coprod.inr_desc _ (𝟙 W)) w)
      use (coprod.inr : V ⟶ V ⨿ V) v
      rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply, hv']
  · rintro ⟨v, rfl⟩
    use twoFold V v
    have hh : twoFold V ≫ k = coprod.map k k ≫ twoFold W := by
      apply coprod.hom_ext <;> simp [twoFold]
    exact scheme_hom_apply hh v

private lemma twoFold_etale (V : Scheme.{u}) : Etale (twoFold V) := by
  letI : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
  apply IsZariskiLocalAtSource.of_openCover (P := @Etale.{u}) (f := twoFold V) (coprodOpenCover.{u, 0} V V)
  intro b
  cases b
  · change Etale ((coprod.inl : V ⟶ V ⨿ V) ≫ coprod.desc (𝟙 V) (𝟙 V))
    rw [coprod.inl_desc]
    infer_instance
  · change Etale ((coprod.inr : V ⟶ V ⨿ V) ≫ coprod.desc (𝟙 V) (𝟙 V))
    rw [coprod.inr_desc]
    infer_instance

-- The finite images of disagreement loci force local clopen extensions to agree on the overlap.
set_option maxHeartbeats 500000 in
private lemma henselian_double {A : CommRingCat.{u}} [IsDomain A] [IsLocalRing A]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits) {U : Scheme.{u}}
    (j : U ⟶ Spec A) [IsOpenImmersion j] {Z : Scheme.{u}}
    (i : Z ⟶ (twoGlueData j (Iso.refl U)).glued) [IsClosedImmersion i]
    (hS : ∀ T : Set (twoGlueData j (Iso.refl U)).glued,
      IsClosed T → T.Nonempty → (T ∩ Set.range i).Nonempty)
    (hU : ∀ T : Set U, IsClosed T → T.Nonempty →
      ∃ u ∈ T, (j ≫ (twoGlueData j (Iso.refl U)).ι (ULift.up true)) u ∈ Set.range i) :
    IsHenselianCouple i := by
  refine ⟨inferInstance, fun Y f hf => ⟨restrict_injective_of_closed_meets i f hS, ?_⟩⟩
  letI : IsFinite f := hf
  intro C
  let D := twoGlueData j (Iso.refl U)
  let J (b : Bool) : Spec A ⟶ D.glued := D.ι (ULift.up b)
  letI (b : Bool) : IsOpenImmersion (J b) := D.ι_isOpenImmersion (ULift.up b)
  let a (b : Bool) : pullback f (J b) ⟶ Y := pullback.fst f (J b)
  letI (b : Bool) : IsOpenImmersion (a b) := by dsimp [a]; infer_instance
  let g : pullback f i ⟶ Y := pullback.fst f i
  letI : IsClosedImmersion g := by dsimp [g]; infer_instance
  choose T hT hTC using fun b => local_extension hsplit f g (J b) C C.isClopen
  let o : U ⟶ D.glued := j ≫ J true
  have hoj (b : Bool) : j ≫ J b = o := by
    cases b
    · have hh : j ≫ J true = j ≫ J false := by
        simpa only [Iso.refl_hom, Category.id_comp] using twoOverlap_condition j (Iso.refl U)
      exact hh.symm
    · rfl
  let r : pullback f o ⟶ U := pullback.snd f o
  let l : pullback f o ⟶ Y := pullback.fst f o
  let β (b : Bool) : pullback f o ⟶ pullback f (J b) :=
    pullback.lift l (r ≫ j) (by rw [Category.assoc, hoj]; exact pullback.condition)
  have hβ (b : Bool) : β b ≫ a b = l := by exact pullback.lift_fst _ _ _
  haveI : IsFinite r := by dsimp [r]; infer_instance
  have hsub (b c : Bool) : β b ⁻¹' T b ⊆ β c ⁻¹' T c := by
    intro w hw
    by_contra hn
    let E : Set ↥(pullback f o : Scheme.{u}) := β b ⁻¹' T b \ β c ⁻¹' T c
    have hE : IsClosed E := ((hT b).isClosed.preimage (β b).continuous).sdiff
      ((hT c).isOpen.preimage (β c).continuous)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzi⟩ := hU (r '' E) (r.isClosedMap _ hE) ⟨r w, w, ⟨hw, hn⟩, rfl⟩
    have hlg : l z ∈ Set.range g := by
      change l z ∈ Set.range (pullback.fst f i)
      rw [Scheme.Pullback.range_fst]
      change f (l z) ∈ Set.range i
      rwa [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    obtain ⟨v, hv⟩ := hlg
    have hh (k : Bool) : a k (β k z) = g v :=
      (scheme_hom_apply (hβ k) z).trans hv.symm
    exact hz.2 ((hTC c _ _ (hh c)).mpr ((hTC b _ _ (hh b)).mp hz.1))
  have hcompare (w : ↥(pullback f (J true) : Scheme.{u}))
      (v : ↥(pullback f (J false) : Scheme.{u})) (h : a true w = a false v) :
      w ∈ T true ↔ v ∈ T false := by
    have heval (b : Bool) (x : ↥(pullback f (J b) : Scheme.{u})) :
        J b (pullback.snd f (J b) x) = f (a b x) :=
      (scheme_hom_apply pullback.condition x).symm
    have hJ := (heval true w).trans ((congrArg f h).trans (heval false v).symm)
    obtain ⟨u, hu, _⟩ := (twoGlue_eq_iff j (Iso.refl U) _ _).mp hJ
    have hfu : f (a true w) = o u := by
      rw [← heval true w, ← hu]
      rfl
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hfu
    have hh (b : Bool) : a b (β b z) = a true w :=
      (scheme_hom_apply (hβ b) z).trans hz
    have h₁ : β true z = w := (a true).injective (hh true)
    have h₂ : β false z = v := (a false).injective ((hh false).trans h)
    simpa only [Set.mem_preimage, h₁, h₂] using
      Set.ext_iff.mp (Set.Subset.antisymm (hsub true false) (hsub false true)) z
  have hall (y : Y) : ∃ b w, a b w = y := by
    obtain ⟨⟨b⟩, x, hx⟩ := D.ι_jointly_surjective (f y)
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (g := J b) y x hx.symm
    exact ⟨b, w, hw⟩
  let E : Set Y := ⋃ b, a b '' T b
  have hpre (b : Bool) (w : ↥(pullback f (J b) : Scheme.{u})) : a b w ∈ E ↔ w ∈ T b := by
    constructor
    · intro hw
      obtain ⟨c, v, hv, heq⟩ := Set.mem_iUnion.mp hw
      cases b <;> cases c
      · exact (a false).injective heq ▸ hv
      · exact (hcompare _ _ heq).mp hv
      · exact (hcompare _ _ heq.symm).mpr hv
      · exact (a true).injective heq ▸ hv
    · intro hw
      exact Set.mem_iUnion.mpr ⟨b, w, hw, rfl⟩
  have hc : Eᶜ = ⋃ b, a b '' (T b)ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, w, rfl⟩ := hall y
      exact Set.mem_iUnion.mpr ⟨b, w, fun hw => hy ((hpre b w).mpr hw), rfl⟩
    · intro hy
      obtain ⟨b, w, hw, rfl⟩ := Set.mem_iUnion.mp hy
      exact fun h => hw ((hpre b w).mp h)
  have hE : IsClopen E := ⟨isOpen_compl_iff.mp (hc ▸ isOpen_iUnion fun b =>
    (a b).isOpenMap _ (hT b).isClosed.isOpen_compl),
    isOpen_iUnion fun b => (a b).isOpenMap _ (hT b).isOpen⟩
  refine ⟨⟨E, hE⟩, SetLike.coe_injective ?_⟩
  ext v
  change g v ∈ E ↔ v ∈ C
  obtain ⟨b, w, hw⟩ := hall (g v)
  rw [← hw, hpre]
  exact hTC b w v hw


-- The image of the intersection of two lifted sheets is clopen on the connected overlap.
set_option maxHeartbeats 600000 in
private lemma obstruction_of_sheet_pairing {A : CommRingCat.{u}} [IsDomain A] [IsLocalRing A]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits)
    {S Z U H : Scheme.{u}} (J : Bool → (Spec A ⟶ S)) [∀ b, IsOpenImmersion (J b)]
    (j : U ⟶ Spec A) (o : U ⟶ S) (ho : ∀ b, j ≫ J b = o)
    [PreconnectedSpace U] (i : Z ⟶ S) [IsClosedImmersion i]
    (p : H ⟶ Z) [IsFinite p] [Etale p]
    (K L : Bool → Set H) (hK : ∀ b, IsOpen (K b)) (hL : ∀ b, IsOpen (L b))
    (hdisj : ∀ b, Disjoint (K b) (L b))
    (hcov : ∀ b h, i (p h) ∈ Set.range (J b) → h ∈ K b ∨ h ∈ L b)
    (hgood : ∃ u h, o u = i (p h) ∧ h ∈ K true ∧ h ∈ K false)
    (hbad : ∃ u z, o u = i z ∧ ∀ h, p h = z → ¬(h ∈ K true ∧ h ∈ K false)) :
    ¬ (finiteEtaleBaseChange i).IsEquivalence := by
  intro he
  letI : (finiteEtaleBaseChange i).IsEquivalence := he
  let P : FiniteEtaleOver Z := MorphismProperty.Over.mk ⊤ p ⟨inferInstance, inferInstance⟩
  let F := (finiteEtaleBaseChange i).objPreimage P
  let f : F.left ⟶ S := F.hom
  letI : IsFinite f := F.prop.1
  letI : Etale f := F.prop.2
  let E : pullback f i ≅ H :=
    ((MorphismProperty.Over.forget finiteEtale ⊤ Z) ⋙ CategoryTheory.Over.forget Z).mapIso
      ((finiteEtaleBaseChange i).objObjPreimageIso P)
  let g : pullback f i ⟶ F.left := pullback.fst f i
  letI : IsClosedImmersion g := by dsimp [g]; infer_instance
  have hE : E.hom ≫ p = pullback.snd f i := by
    exact CategoryTheory.Over.w ((MorphismProperty.Over.forget finiteEtale ⊤ Z).map
      ((finiteEtaleBaseChange i).objObjPreimageIso P).hom)
  let a (b : Bool) : pullback f (J b) ⟶ F.left := pullback.fst f (J b)
  have Hext (b : Bool) : ∃ T : Set ↥(pullback f (J b) : Scheme.{u}), IsClopen T ∧
      ∀ (y : ↥(pullback f (J b) : Scheme.{u})) (w : ↥(pullback f i : Scheme.{u})),
        a b y = g w → (y ∈ T ↔ E.hom w ∈ K b) := by
    let B := pullback (a b) g
    let m : B ⟶ pullback f (J b) := pullback.fst (a b) g
    let n : B ⟶ pullback f i := pullback.snd (a b) g
    let ψ := n ≫ E.hom
    letI : IsClosedImmersion m := by dsimp [m]; infer_instance
    have hr (v : B) : i (p (ψ v)) ∈ Set.range (J b) := by
      refine ⟨pullback.snd f (J b) (m v), ?_⟩
      have hh : n ≫ E.hom ≫ p ≫ i = m ≫ pullback.snd f (J b) ≫ J b := by
        rw [reassoc_of% hE, ← pullback.condition, ← Category.assoc, ← pullback.condition]
        simp only [Category.assoc]
        exact congrArg (m ≫ ·) (pullback.condition (f := f) (g := J b))
      exact (scheme_hom_apply hh v).symm
    have hcompl : (ψ ⁻¹' K b)ᶜ = ψ ⁻¹' L b := by
      ext v
      exact ⟨fun h => (hcov b _ (hr v)).resolve_left h, fun h h' =>
        Set.disjoint_left.mp (hdisj b) h' h⟩
    have hC : IsClopen (ψ ⁻¹' K b) := ⟨isOpen_compl_iff.mp
      (hcompl ▸ (hL b).preimage ψ.continuous), (hK b).preimage ψ.continuous⟩
    obtain ⟨T, hT, ht⟩ := extend_clopen_finite_spec hsplit (pullback.snd f (J b)) m _ hC
    refine ⟨T, hT, fun y w hyw => ?_⟩
    obtain ⟨v, hv, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := a b) (g := g) y w hyw
    change m v = y at hv
    change n v = w at hw
    rw [← hv, ← hw]
    exact Set.ext_iff.mp ht v
  choose T hT hTE using Hext
  let l : pullback f o ⟶ F.left := pullback.fst f o
  let r : pullback f o ⟶ U := pullback.snd f o
  let β (b : Bool) : pullback f o ⟶ pullback f (J b) :=
    pullback.lift l (r ≫ j) (by rw [Category.assoc, ho]; exact pullback.condition)
  have hβ (b : Bool) : β b ≫ a b = l := pullback.lift_fst _ _ _
  let C : Set ↥(pullback f o : Scheme.{u}) := (β true ⁻¹' T true) ∩ (β false ⁻¹' T false)
  have hC : IsClopen C := ((hT true).preimage (β true).continuous).inter
    ((hT false).preimage (β false).continuous)
  haveI : IsFinite r := by dsimp [r]; infer_instance
  haveI : Etale r := by dsimp [r]; infer_instance
  have hiC : IsClopen (r '' C) := ⟨r.isClosedMap _ hC.isClosed, r.isOpenMap _ hC.isOpen⟩
  have hg (v : ↥(pullback f i : Scheme.{u})) : f (g v) = i (p (E.hom v)) := by
    exact (scheme_hom_apply (pullback.condition (f := f) (g := i)) v).trans
      (congrArg i (scheme_hom_apply hE v).symm)
  have hcompat (v : ↥(pullback f o : Scheme.{u})) (w : ↥(pullback f i : Scheme.{u}))
      (hvw : l v = g w) (b : Bool) :
      β b v ∈ T b ↔ E.hom w ∈ K b :=
    hTE b _ _ ((scheme_hom_apply (hβ b) v).trans hvw)
  obtain ⟨u₁, h₁, hu₁, h₁t, h₁f⟩ := hgood
  obtain ⟨w, hw⟩ := E.hom.homeomorph.surjective h₁
  change E.hom w = h₁ at hw
  have hwu : f (g w) = o u₁ := by rw [hg, hw, hu₁]
  obtain ⟨v, hvg, hvr⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := o) (g w) u₁ hwu
  have hu₁C : u₁ ∈ r '' C := ⟨v, ⟨(hcompat v w hvg true).mpr (hw ▸ h₁t),
    (hcompat v w hvg false).mpr (hw ▸ h₁f)⟩, hvr⟩
  have htop := hiC.eq_univ ⟨u₁, hu₁C⟩
  obtain ⟨u₂, z₂, hu₂, h₂⟩ := hbad
  have hu₂C : u₂ ∈ r '' C := htop ▸ Set.mem_univ _
  obtain ⟨v', hv', hv₂⟩ := hu₂C
  have hfv : f (l v') = i z₂ :=
    (scheme_hom_apply pullback.condition v').trans ((congrArg o hv₂).trans hu₂)
  obtain ⟨w', hw'l, hw'z⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := i) (l v') z₂ hfv
  have hpz : p (E.hom w') = z₂ := (scheme_hom_apply hE w').trans hw'z
  exact h₂ _ hpz ⟨(hcompat v' w' hw'l.symm true).mp hv'.1,
    (hcompat v' w' hw'l.symm false).mp hv'.2⟩


private lemma doubleMap_local {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {U X V W : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : V ⟶ W) [IsOpenImmersion k] (e : V ≅ V) (f : W ⟶ X) (g : V ⟶ U)
    (h : k ≫ f = g ≫ j) (he : e.hom ≫ g = g)
    (hr : ∀ w : W, f w ∈ Set.range j ↔ w ∈ Set.range k) (hf : P f) :
    P (doubleMap j k e f g h he) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := P)
    (twoGlueData j (Iso.refl U)).openCover).mpr
  rintro ⟨b⟩
  let pb := (doubleMap_pullback j k e f g h he hr b).flip
  change P (pullback.snd (doubleMap j k e f g h he) ((twoGlueData j (Iso.refl U)).ι (ULift.up b)))
  exact (P.cancel_left_of_respectsIso pb.isoPullback.hom _).mp
    (pb.isoPullback_hom_snd.symm ▸ hf)

private lemma twoFold_coprodMap {V W : Scheme.{u}} (k : V ⟶ W) :
    coprod.map k k ≫ twoFold W = twoFold V ≫ k := by
  apply coprod.hom_ext <;> simp [twoFold]

private lemma twoFold_inl_apply (W : Scheme.{u}) (w : W) :
    twoFold W ((coprod.inl : W ⟶ W ⨿ W) w) = w := by
  rw [← Scheme.Hom.comp_apply]
  exact scheme_hom_apply (coprod.inl_desc (𝟙 W) (𝟙 W)) w

private lemma coprod_map_inl_apply {V W : Scheme.{u}} (k : V ⟶ W) (v : V) :
    coprod.map k k ((coprod.inl : V ⟶ V ⨿ V) v) = (coprod.inl : W ⟶ W ⨿ W) (k v) := by
  rw [← Scheme.Hom.comp_apply, coprod.inl_map, Scheme.Hom.comp_apply]

private lemma coprod_map_inr_apply {V W : Scheme.{u}} (k : V ⟶ W) (v : V) :
    coprod.map k k ((coprod.inr : V ⟶ V ⨿ V) v) = (coprod.inr : W ⟶ W ⨿ W) (k v) := by
  rw [← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply]

-- The two sheets are identified over the chosen clopen and interchanged over its complement.
set_option maxHeartbeats 650000 in
private lemma twisted_double {A : CommRingCat.{u}} [IsDomain A] [IsLocalRing A]
    (hsplit : ∀ p : A[X], p.Monic → p.Splits)
    {U V W : Scheme.{u}} [PreconnectedSpace U] (j : U ⟶ Spec A) [IsOpenImmersion j]
    (k : V ⟶ W) [IsOpenImmersion k] (f : W ⟶ Spec A) [IsClosedImmersion f]
    (g : V ⟶ U) (h : k ≫ f = g ≫ j)
    (hr : ∀ w : W, f w ∈ Set.range j ↔ w ∈ Set.range k)
    (C : Set V) (hC : IsClopen C) (hCn : C.Nonempty) (hCcn : Cᶜ.Nonempty) :
    ¬ (finiteEtaleBaseChange (doubleMap j k (Iso.refl V) f g h
      (Category.id_comp g))).IsEquivalence := by
  let D := twoGlueData j (Iso.refl U)
  let E := twoGlueData k (Iso.refl V)
  let i := doubleMap j k (Iso.refl V) f g h (Category.id_comp g)
  letI : IsClosedImmersion i := doubleMap_local j k (Iso.refl V) f g h _ hr inferInstance
  let J (b : Bool) : Spec A ⟶ D.glued := D.ι (ULift.up b)
  let Q (b : Bool) : W ⟶ E.glued := E.ι (ULift.up b)
  letI (b : Bool) : IsOpenImmersion (J b) := D.ι_isOpenImmersion (ULift.up b)
  letI (b : Bool) : IsOpenImmersion (Q b) := E.ι_isOpenImmersion (ULift.up b)
  have hi (b : Bool) : IsPullback f (Q b) (J b) i :=
    doubleMap_pullback j k (Iso.refl V) f g h _ hr b
  let m : V ⨿ V ⟶ W ⨿ W := coprod.map k k
  letI : IsOpenImmersion m := IsZariskiLocalAtTarget.coprodMap (P := @IsOpenImmersion)
    k k inferInstance inferInstance
  let e := clopenSwap C hC
  let G := twoGlueData m e
  let R (b : Bool) : W ⨿ W ⟶ G.glued := G.ι (ULift.up b)
  letI (b : Bool) : IsOpenImmersion (R b) := G.ι_isOpenImmersion (ULift.up b)
  let p : G.glued ⟶ E.glued := doubleMap k m e (twoFold W) (twoFold V)
    (twoFold_coprodMap k) (clopenSwap_fold C hC)
  letI : IsZariskiLocalAtTarget (@IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  letI : IsFinite p := doubleMap_local (P := @IsFinite.{u}) k m e (twoFold W) (twoFold V)
    _ _ (range_two_coprodMap k) (inferInstanceAs (IsFinite (coprod.desc (𝟙 W) (𝟙 W))))
  letI : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Etale.{u}) (Q := @RingHom.Etale)
  letI : Etale p := doubleMap_local (P := @Etale) k m e (twoFold W) (twoFold V)
    _ _ (range_two_coprodMap k) (twoFold_etale W)
  have hp (b : Bool) : IsPullback (twoFold W) (R b) (Q b) p :=
    doubleMap_pullback k m e (twoFold W) (twoFold V) _ _ (range_two_coprodMap k) b
  let o := j ≫ J true
  have ho (b : Bool) : j ≫ J b = o := by
    cases b
    · have hJ : j ≫ J true = j ≫ J false := by
        simpa only [Iso.refl_hom, Category.id_comp] using twoOverlap_condition j (Iso.refl U)
      exact hJ.symm
    · rfl
  let l : W ⟶ W ⨿ W := coprod.inl
  let r : W ⟶ W ⨿ W := coprod.inr
  let K (b : Bool) : Set G.glued := Set.range (l ≫ R b)
  let L (b : Bool) : Set G.glued := Set.range (r ≫ R b)
  have hk (b : Bool) : IsOpen (K b) := (l ≫ R b).isOpenEmbedding.isOpen_range
  have hl (b : Bool) : IsOpen (L b) := (r ≫ R b).isOpenEmbedding.isOpen_range
  have hd (b : Bool) : Disjoint (K b) (L b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    exact inr_ne_inl W W w w' ((R b).injective hw')
  have hcov (b : Bool) (x : G.glued) (hx : i (p x) ∈ Set.range (J b)) :
      x ∈ K b ∨ x ∈ L b := by
    have hz := (range_iff_of_pullback (hi b) (p x)).mp hx
    obtain ⟨a, rfl⟩ := (range_iff_of_pullback (hp b) x).mp hz
    obtain ⟨w | w, hw⟩ := (coprodMk W W).surjective a
    · exact Or.inl ⟨w, congrArg (R b) ((coprodMk_inl W W w).symm.trans hw)⟩
    · exact Or.inr ⟨w, congrArg (R b) ((coprodMk_inr W W w).symm.trans hw)⟩
  have hp_l (b : Bool) (w : W) : p (R b (l w)) = Q b w :=
    (scheme_hom_apply (hp b).w (l w)).symm.trans (congrArg (Q b) (twoFold_inl_apply W w))
  have hi_v (v : V) : o (g v) = i (Q true (k v)) := by
    change J true (j (g v)) = i (Q true (k v))
    exact (congrArg (J true) (scheme_hom_apply h v).symm).trans
      (scheme_hom_apply (hi true).w (k v))
  refine obstruction_of_sheet_pairing hsplit J j o ho i p K L hk hl hd hcov ?_ ?_
  · obtain ⟨v, hv⟩ := hCn
    refine ⟨g v, R true (l (k v)), (hi_v v).trans (congrArg i (hp_l true (k v)).symm),
      ⟨k v, rfl⟩, ⟨k v, ?_⟩⟩
    symm
    apply (twoGlue_eq_iff m e _ _).mpr
    refine ⟨(coprod.inl : V ⟶ V ⨿ V) v, coprod_map_inl_apply k v, ?_⟩
    rw [show e.hom ((coprod.inl : V ⟶ V ⨿ V) v) = _ from clopenSwap_inl_of_mem C hC v hv]
    exact coprod_map_inl_apply k v
  · obtain ⟨v, hv⟩ := hCcn
    refine ⟨g v, Q true (k v), hi_v v, ?_⟩
    rintro x hx ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
    have hwv : w = k v := (Q true).injective
      ((hp_l true w).symm.trans ((congrArg p hw).trans hx))
    obtain ⟨t, ht, ht'⟩ := (twoGlue_eq_iff m e (l w) (l w')).mp (hw.trans hw'.symm)
    have htv : t = (coprod.inl : V ⟶ V ⨿ V) v := m.injective (by
      change m t = m ((coprod.inl : V ⟶ V ⨿ V) v)
      rw [ht, hwv]
      exact (coprod_map_inl_apply k v).symm)
    rw [htv, show e.hom ((coprod.inl : V ⟶ V ⨿ V) v) = _ from
      clopenSwap_inl_of_notMem C hC v hv] at ht'
    exact inr_ne_inl W W w' (k v) ((coprod_map_inr_apply k v).symm.trans ht')


set_option maxHeartbeats 650000 in
private lemma doubled_branch_ring (B : BranchRing.{u}) :
    ∃ (S Z : Scheme.{u}) (i : Z ⟶ S),
      IsHenselianCouple i ∧ ¬ (finiteEtaleBaseChange i).IsEquivalence := by
  letI : CommRing B.A := B.commRing
  letI : IsDomain B.A := B.domain
  letI : IsLocalRing B.A := B.localRing
  letI : IsIntegrallyClosed B.A := B.normal
  letI : IsAlgClosed (FractionRing B.A) := B.closedFraction
  let A := CommRingCat.of B.A
  let X := Spec A
  let d := B.x * B.y
  let I : Ideal B.A := Ideal.span {d}
  let W := Spec (CommRingCat.of (B.A ⧸ I))
  let f : W ⟶ X := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  letI : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let U : X.Opens := PrimeSpectrum.basicOpen (B.x + B.y)
  let V : W.Opens := f ⁻¹ᵁ U
  let j := U.ι
  let k := V.ι
  let g := f ∣_ U
  have pb : IsPullback g k j f := isPullback_morphismRestrict f U
  have hc : k ≫ f = g ≫ j := pb.w.symm
  have hr (w : W) : f w ∈ Set.range j ↔ w ∈ Set.range k := range_iff_of_pullback pb w
  have hrf : Set.range f = PrimeSpectrum.zeroLocus {d} := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
    exact PrimeSpectrum.zeroLocus_span _
  let p : PrimeSpectrum B.A := ⟨B.p, B.primeP⟩
  let q : PrimeSpectrum B.A := ⟨B.q, B.primeQ⟩
  have hall (r : PrimeSpectrum B.A) (h : r.asIdeal ≠ ⊥) : d ∈ r.asIdeal :=
    @B.all_primes r.asIdeal r.isPrime h
  obtain ⟨hU, hclose, C, hC, hCn, hCcn⟩ := branch_topology B.x B.y B.nonzero p q
    B.x_mem B.y_notMem B.y_mem B.x_notMem hall
  letI : PreconnectedSpace U.toScheme := hU
  let D := twoGlueData j (Iso.refl U.toScheme)
  let E := twoGlueData k (Iso.refl V.toScheme)
  let i := doubleMap j k (Iso.refl V.toScheme) f g hc (Category.id_comp g)
  letI : IsClosedImmersion i := doubleMap_local (P := @IsClosedImmersion) j k
    (Iso.refl V.toScheme) f g hc _ hr inferInstance
  have hi (b : Bool) : IsPullback f (E.ι (ULift.up b)) (D.ι (ULift.up b)) i :=
    doubleMap_pullback j k (Iso.refl V.toScheme) f g hc _ hr b
  have hir (b : Bool) (w : X) : D.ι (ULift.up b) w ∈ Set.range i ↔ w ∈ Set.range f :=
    range_iff_of_pullback (hi b).flip w
  have hS (s : Set D.glued) (hs : IsClosed s) (hne : s.Nonempty) :
      (s ∩ Set.range i).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨⟨b⟩, w, rfl⟩ := D.ι_jointly_surjective z
    by_cases hw : w.asIdeal = ⊥
    · have hwp : w ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).mp (by
        change w.asIdeal ≤ p.asIdeal
        rw [hw]
        exact bot_le)
      refine ⟨D.ι (ULift.up b) p, (hwp.map (D.ι (ULift.up b)).continuous).mem_closed hs hz, (hir b p).mpr ?_⟩
      rw [hrf]
      change ({d} : Set B.A) ⊆ (p.asIdeal : Set B.A)
      exact Set.singleton_subset_iff.mpr (B.p.mul_mem_right B.y B.x_mem)
    · refine ⟨D.ι (ULift.up b) w, hz, (hir b w).mpr ?_⟩
      rw [hrf]
      change ({d} : Set B.A) ⊆ (w.asIdeal : Set B.A)
      exact Set.singleton_subset_iff.mpr (hall w hw)
  have hO (s : Set U.toScheme) (hs : IsClosed s) (hne : s.Nonempty) :
      ∃ z ∈ s, (j ≫ D.ι (ULift.up true)) z ∈ Set.range i := by
    obtain ⟨z, hz, hz'⟩ := hclose s hs hne
    refine ⟨z, hz, (hir true (j z)).mpr ?_⟩
    rw [hrf]
    exact hz'.2
  let m (v : V.toScheme) : ↥((U : Set X) ∩ PrimeSpectrum.zeroLocus {d}) :=
    ⟨f (k v), (scheme_hom_apply hc v).symm ▸ (g v).2, hrf ▸ ⟨k v, rfl⟩⟩
  have hm : Continuous m := (f.continuous.comp k.continuous).subtype_mk _
  have hms : Function.Surjective m := by
    intro t
    let z : U.toScheme := ⟨t.1, t.2.1⟩
    obtain ⟨w, hw⟩ : t.1 ∈ Set.range f := hrf.symm ▸ t.2.2
    obtain ⟨v, _, hv⟩ := Scheme.exists_preimage_of_isPullback pb z w hw.symm
    exact ⟨v, Subtype.ext ((congrArg f hv).trans hw)⟩
  have hsplit (P : A[X]) (hP : P.Monic) : P.Splits := monic_splits_of_closed_fraction hP
  refine ⟨D.glued, E.glued, i, henselian_double hsplit j i hS hO, ?_⟩
  exact twisted_double hsplit j k f g hc hr (m ⁻¹' C) (hC.preimage hm)
    (hCn.preimage hms) (hCcn.preimage hms)

end

end HenselianDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149231.main) := by
  intro h
  obtain ⟨D⟩ := HenselianDisproof.exists_branch_ring
  obtain ⟨S, Z, i, hi, hn⟩ := HenselianDisproof.doubled_branch_ring D
  exact hn (h i hi)
