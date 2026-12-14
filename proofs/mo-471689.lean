import OMAStatements.S_mo_471689

namespace OMA.Mo471689
open NumberField FractionalIdeal OMA.S_mo_471689
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
variable {p m : ℕ}

private theorem gen_ne {I : (FI K)ˣ} {a : K}
    (h : spanSingleton (𝓞 K)⁰ a = I.val ^ m) : a ≠ 0 := by
  intro ha
  have hn : (I ^ m : (FI K)ˣ).val ≠ 0 := Units.ne_zero _
  exact hn (by simpa [ha] using h.symm)

private theorem rep_ne (hm : m ≠ 0) {I : (FI K)ˣ} {x : L}
    (h : Represents m x I) : x ≠ 0 := by
  obtain ⟨a, ha, hI⟩ := h
  intro hx
  exact gen_ne hI ((algebraMap K L).injective (by simpa [hx, zero_pow hm] using ha.symm))

omit [NumberField K] in
private theorem integral_unit {a : K} (ha : a ≠ 0) (h : IsIntegral ℤ a)
    (hi : IsIntegral ℤ a⁻¹) : ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  refine ⟨⟨⟨a, h⟩, ⟨a⁻¹, hi⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    exact mul_inv_cancel₀ ha
  · apply Subtype.ext
    exact inv_mul_cancel₀ ha

omit [NumberField K] in
private theorem descent {u : L} {a : K} (hu : u ≠ 0) (h : IsIntegral ℤ u)
    (hi : IsIntegral ℤ u⁻¹) (ha : u ^ m = algebraMap K L a) :
    ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  have han : a ≠ 0 := by
    intro hz
    exact (pow_ne_zero m hu) (by simpa [hz] using ha)
  apply integral_unit han
  · exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp (ha ▸ h.pow m)
  · apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    rw [map_inv₀, ← ha, ← inv_pow]
    exact hi.pow m

private theorem count_pow_aux (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {I : FI K} (hI : I ≠ 0) (n : ℕ) :
    count K v (I ^ n) = n • count K v I := by
  induction n with
  | zero =>
    have h := count_mul (K := K) (v := v) (one_ne_zero : (1 : FI K) ≠ 0) hI
    rw [one_mul] at h
    simp only [pow_zero, zero_smul]
    omega
  | succ n ih =>
    rw [pow_succ, count_mul (K := K) (v := v) (pow_ne_zero n hI) hI, ih, succ_nsmul]

private theorem ideal_pow_inj (hm : m ≠ 0) {I J : (FI K)ˣ}
    (h : I.val ^ m = J.val ^ m) : I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  congr 1
  funext v
  have hv := congrArg (count K v) h
  rw [count_pow_aux v (Units.ne_zero I), count_pow_aux v (Units.ne_zero J)] at hv
  rw [nsmul_eq_mul, nsmul_eq_mul] at hv
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) hv]

private theorem principal_unit {a : K} (ha : a ≠ 0) :
    spanSingleton (𝓞 K)⁰ a = 1 ↔ ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  constructor
  · intro h
    have hab : a ∈ (1 : FI K) := h ▸ mem_spanSingleton_self _ a
    have hib : a⁻¹ ∈ (1 : FI K) := by
      have hh := congrArg Inv.inv h
      rw [spanSingleton_inv, inv_one] at hh
      exact hh ▸ mem_spanSingleton_self _ _
    rw [← spanSingleton_one] at hab hib
    obtain ⟨b, hb⟩ := (mem_spanSingleton _).mp hab
    obtain ⟨c, hc⟩ := (mem_spanSingleton _).mp hib
    apply integral_unit ha
    · simpa [← hb, Algebra.smul_def] using b.isIntegral_coe
    · simpa [← hc, Algebra.smul_def] using c.isIntegral_coe
  · rintro ⟨e, rfl⟩
    rw [← spanSingleton_one]
    exact spanSingleton_eq_spanSingleton.mpr ⟨e⁻¹, by
      change (algebraMap (𝓞 K) K (↑(e⁻¹) * ↑e)) = 1
      rw [Units.inv_mul, map_one]⟩

private theorem ideal_fiber (hm : m ≠ 0) {x y : L} {I J : (FI K)ˣ}
    (hx : Represents m x I) (hy : Represents m y J) :
    I = J ↔ UnitRoot K m (x / y) := by
  obtain ⟨a, ha, hI⟩ := hx
  obtain ⟨b, hb, hJ⟩ := hy
  have hd : (x / y) ^ m = algebraMap K L (a / b) := by rw [div_pow, ha, hb, map_div₀]
  have hs : spanSingleton (𝓞 K)⁰ (a / b) = I.val ^ m / J.val ^ m := by
    rw [← spanSingleton_div_spanSingleton, hI, hJ]
  have hh : UnitRoot K m (x / y) ↔ spanSingleton (𝓞 K)⁰ (a / b) = 1 := by
    rw [principal_unit (div_ne_zero (gen_ne hI) (gen_ne hJ))]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, (algebraMap K L).injective (he.symm.trans hd)⟩
    · rintro ⟨e, he⟩
      exact ⟨e, he ▸ hd⟩
  rw [hh, hs, div_eq_one_iff_eq (pow_ne_zero _ (Units.ne_zero J))]
  exact ⟨fun h => h ▸ rfl, ideal_pow_inj hm⟩

private theorem mk_mul_principal (c : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K c) = 1 := by
  apply ClassGroup.mk_eq_one_iff.mpr
  rw [coe_toPrincipalIdeal, coe_spanSingleton]
  exact ⟨_, rfl⟩

private theorem scale_rep {I : (FI K)ˣ} {y : L}
    (hy : Represents m y I) (c : Kˣ) :
    Represents m (y * algebraMap K L (c : K)) (I * toPrincipalIdeal (𝓞 K) K c) := by
  obtain ⟨b, hb, hI⟩ := hy
  refine ⟨b * (c : K)^m, ?_, ?_⟩
  · rw [mul_pow, hb, map_mul, map_pow]
  · rw [← spanSingleton_mul_spanSingleton, hI, ← spanSingleton_pow,
      Units.val_mul, coe_toPrincipalIdeal, mul_pow]

private theorem class_fiber (hm : m ≠ 0) {x y : L} {I J : (FI K)ˣ}
    (hx : Represents m x I) (hy : Represents m y J) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x / y / algebraMap K L c) := by
  constructor
  · intro h
    have hq : ClassGroup.mk K (I / J) = 1 := by rw [map_div, h, div_self']
    obtain ⟨c, hc⟩ := ClassGroup.mk_eq_one_iff.mp hq
    have hc' : spanSingleton (𝓞 K)⁰ c = (I / J).val := by
      exact coeToSubmodule_injective (by simpa [coe_spanSingleton] using hc.symm)
    have hn : c ≠ 0 := gen_ne (K := K) (I := I / J) (m := 1) (by simpa using hc')
    let cu := Units.mk0 c hn
    have he : I / J = toPrincipalIdeal (𝓞 K) K cu := by
      apply Units.ext
      rw [coe_toPrincipalIdeal]
      exact hc'.symm
    have he' : I = J * toPrincipalIdeal (𝓞 K) K cu := by
      rw [← he, mul_comm, div_mul_cancel]
    refine ⟨c, hn, ?_⟩
    rw [div_div]
    exact (ideal_fiber hm hx (scale_rep hy cu)).mp he'
  · rintro ⟨c, hn, h⟩
    rw [div_div] at h
    have he := (ideal_fiber hm hx (scale_rep hy (Units.mk0 c hn))).mpr h
    rw [he, map_mul, mk_mul_principal, mul_one]

private theorem exists_rep [IsAlgClosed L] (hm : 0 < m) (I : (FI K)ˣ) (a : K)
    (h : spanSingleton (𝓞 K)⁰ a = I.val ^ m) :
    ∃ x : L, x ^ m = algebraMap K L a ∧ Represents m x I := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hm
  exact ⟨x, hx, a, hx, h⟩

private theorem domain_aux [IsAlgClosed L] (hm : 0 < m) : Domain K L p m := by
  classical
  constructor
  · intro x
    constructor
    · rintro ⟨I, a, hx, hI⟩
      exact ⟨a, I.val, gen_ne hI, I.prop.1, I.prop.2.1, hI, hx⟩
    · rintro ⟨a, I, _, h1, h2, h3, hx⟩
      exact ⟨⟨I, h1, h2, a, h3⟩, a, hx, h3⟩
  · let q : ↥(radicals K L p m) → Index K p m := fun x => x.prop.choose
    have hq (x : ↥(radicals K L p m)) : Represents m x.val (q x).val :=
      x.prop.choose_spec
    refine ⟨q, ?_, hq, ?_, ?_⟩
    · intro I
      obtain ⟨a, ha⟩ := I.prop.2.2
      obtain ⟨x, _, hx⟩ := exists_rep (L := L) hm I.val a ha
      let z : ↥(radicals K L p m) := ⟨x, I, hx⟩
      refine ⟨z, Subtype.ext ?_⟩
      apply (ideal_fiber hm.ne' (hq z) hx).mpr
      rw [div_self (rep_ne hm.ne' hx)]
      exact ⟨1, by simp⟩
    · intro x y
      exact Subtype.ext_iff.trans (ideal_fiber hm.ne' (hq x) (hq y))
    · intro x y
      exact Subtype.ext_iff.trans (class_fiber hm.ne' (hq x) (hq y))

section Extension

variable {T : Type} [Field T] [NumberField T] [Algebra K T] [Algebra T L]
  [IsScalarTower K T L]

private theorem fraction_map (hf : Function.Injective (algebraMap (𝓞 K) (𝓞 T))) :
    IsFractionRing.map (K := K) (L := T) hf = algebraMap K T := by
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  change IsLocalization.map T _ _ _ = _
  rw [IsLocalization.map_eq]
  exact (IsScalarTower.algebraMap_apply (𝓞 K) K T x).symm

private theorem extend_span (a : K) :
    extendedHom T (𝓞 T) (spanSingleton (𝓞 K)⁰ a) =
      spanSingleton (𝓞 T)⁰ (algebraMap K T a) := by
  rw [extendedHom_spanSingleton, fraction_map]

private theorem extend_away {I : FI K} (h : Away p I) :
    Away p (extendedHom T (𝓞 T) I) := by
  obtain ⟨d, hd, hm⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [extendedHom, extendedHom'_apply]
  apply (mem_extended_iff _ _ _ _).mpr
  apply Submodule.subset_span
  refine ⟨(d : K), hm, ?_⟩
  exact map_natCast _ _

private theorem extend_index (I : Index K p m) :
    ∃ J : Index T p (m * p), J.val.val = extendedHom T (𝓞 T) I.val.val ∧
      ∀ x : L, Represents m x I.val → Represents (m * p) x J.val := by
  let f : FI K →+* FI T := extendedHom T (𝓞 T)
  let J := Units.map f.toMonoidHom I.val
  have hs {a : K} (ha : spanSingleton (𝓞 K)⁰ a = I.val.val ^ m) :
      spanSingleton (𝓞 T)⁰ ((algebraMap K T a) ^ p) = J.val ^ (m * p) := by
    rw [← spanSingleton_pow, ← extend_span, ha, map_pow, pow_mul]
    rfl
  have hg : Good p (m * p) J := by
    obtain ⟨h1, h2, a, ha⟩ := I.prop
    refine ⟨extend_away h1, ?_, _, hs ha⟩
    simpa [J, f, ← Units.val_inv_eq_inv_val] using (extend_away (T := T) h2)
  refine ⟨⟨J, hg⟩, rfl, ?_⟩
  intro x hx
  obtain ⟨a, ha, hI⟩ := hx
  refine ⟨(algebraMap K T a) ^ p, ?_, hs hI⟩
  rw [pow_mul, ha, map_pow, ← IsScalarTower.algebraMap_apply]

end Extension

omit [NumberField K] in
private theorem away_mul {I J : FI K} (hI : Away p I) (hJ : Away p J) :
    Away p (I * J) := by
  obtain ⟨a, ha, hIa⟩ := hI
  obtain ⟨b, hb, hJb⟩ := hJ
  exact ⟨a * b, ha.mul_left hb, by simpa using mul_mem_mul hIa hJb⟩

private theorem index_mul (I J : Index K p m) : Good p m (I.val * J.val) := by
  obtain ⟨hI, hiI, a, ha⟩ := I.prop
  obtain ⟨hJ, hiJ, b, hb⟩ := J.prop
  refine ⟨away_mul hI hJ, ?_, a * b, ?_⟩
  · rw [← Units.val_inv_eq_inv_val, mul_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    exact away_mul hiI hiJ
  · rw [← spanSingleton_mul_spanSingleton, ha, hb, Units.val_mul, mul_pow]

private theorem rep_mul {x y : L} {I J : (FI K)ˣ}
    (hx : Represents m x I) (hy : Represents m y J) :
    Represents m (x * y) (I * J) := by
  obtain ⟨a, ha, hI⟩ := hx
  obtain ⟨b, hb, hJ⟩ := hy
  exact ⟨a * b, by rw [mul_pow, ha, hb, map_mul],
    by rw [← spanSingleton_mul_spanSingleton, hI, hJ, Units.val_mul, mul_pow]⟩

private theorem class_covered [IsAlgClosed L] (hm : 0 < m) (C : Classes K p m) :
    ∃ (I : Index K p m) (x : L), cls I = C ∧ Represents m x I.val := by
  obtain ⟨I, hI⟩ := C.prop
  obtain ⟨a, ha⟩ := I.prop.2.2
  obtain ⟨x, _, hx⟩ := exists_rep (L := L) hm I.val a ha
  exact ⟨I, x, Subtype.ext hI, hx⟩

section Pairings

variable {F : Type} [Field F] [Algebra F L]

private theorem layer_normal [Normal F L]
    (hbase : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a) :
    Normal F (layer K F L p m) := by
  apply IntermediateField.normal_iff_forall_map_le.mpr
  intro σ
  rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, ⟨I, a, ha, hI⟩, rfl⟩
  apply IntermediateField.subset_adjoin
  refine ⟨I, a, ?_, hI⟩
  obtain ⟨b, hb⟩ := hbase a
  rw [← map_pow, ha, ← hb, σ.commutes]

private theorem fixed_base {D : IntermediateField F L} (h : AutF D) (x : D) {b : F}
    (hb : algebraMap F L b = (x : L)) : h x = x := by
  have he : algebraMap F D b = x := Subtype.ext hb
  rw [← he, AlgEquiv.commutes]

private theorem ratio_root {D : IntermediateField F L}
    (hbase : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
    (h : AutF D) (x : D) (hm : m ≠ 0) {I : (FI K)ˣ}
    (hx : Represents m (x : L) I) : ((h x / x : D) : L) ^ m = 1 := by
  have xn := rep_ne hm hx
  obtain ⟨a, ha, _⟩ := hx
  obtain ⟨b, hb⟩ := hbase a
  have he : h (x ^ m) = x ^ m := fixed_base h _ (hb.trans ha.symm)
  have he' : (h x : L) ^ m = (x : L) ^ m := by
    rw [← IntermediateField.coe_pow, ← map_pow, he]
    rfl
  change ((h x : L) / (x : L)) ^ m = 1
  rw [div_pow, he', div_self (pow_ne_zero _ xn)]

private theorem class_ratio {D : IntermediateField F L}
    (hbase : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
    (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)
    (hm : m ≠ 0) (h : AutF D) (x y : D) {I J : Index K p m}
    (hx : Represents m (x : L) I.val) (hy : Represents m (y : L) J.val)
    (hc : cls I = cls J) : h x / x = h y / y := by
  have hc' : ClassGroup.mk K I.val = ClassGroup.mk K J.val := congrArg Subtype.val hc
  obtain ⟨c, hc0, hcu⟩ := (class_fiber hm hx hy).mp hc'
  obtain ⟨b, hb⟩ := units _ hcu
  obtain ⟨d, hd⟩ := hbase c
  have he : algebraMap F L (b * d) = ((x / y : D) : L) := by
    change _ = (x : L) / (y : L)
    rw [map_mul, hb, hd, div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 hc0)]
  have he' := fixed_base h (x / y) he
  rw [map_div₀] at he'
  have xn : x ≠ 0 := fun h0 => rep_ne hm hx (congrArg Subtype.val h0)
  have yn : y ≠ 0 := fun h0 => rep_ne hm hy (congrArg Subtype.val h0)
  apply (div_eq_div_iff xn yn).mpr
  have hh := (div_eq_div_iff ((_root_.map_ne_zero h).2 yn) yn).mp he'
  simpa only [mul_comm] using hh

omit [NumberField K] in
private theorem ratio_comp {D : IntermediateField F L}
    (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)
    (g h : AutF D) (x : D) (xn : x ≠ 0)
    (hr : ((h x / x : D) : L) ^ m = 1) :
    (g * h) x / x = (g x / x) * (h x / x) := by
  obtain ⟨b, hb⟩ := units _ ⟨1, by simpa using hr⟩
  have hf := fixed_base g (h x / x) hb
  have he : g (h x) = (h x / x) * g x := by
    calc
      g (h x) = g ((h x / x) * x) := by rw [div_mul_cancel₀ _ xn]
      _ = _ := by rw [map_mul, hf]
  change g (h x) / x = _
  rw [he, mul_div_assoc, mul_comm]

private theorem pairs_aux [IsAlgClosed L] [Normal F L]
    (hm : 0 < m)
    (hbase : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
    (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)
    {U : IntermediateField F L} [Normal F U]
    (i : layer K F L p m ≤ U) : Pairs K p m U := by
  classical
  let D := layer K F L p m
  have hD : Normal F D := layer_normal hbase
  let instDU : Algebra D U := (IntermediateField.inclusion i).toRingHom.toAlgebra
  have hTower : IsScalarTower F D U := IsScalarTower.of_algebraMap_eq'
    ((IntermediateField.inclusion i).comp_algebraMap).symm
  let r : AutF U →* AutF D := AlgEquiv.restrictNormalHom D
  have hr (g : AutF U) (x : D) :
      IntermediateField.inclusion i (r g x) = g (IntermediateField.inclusion i x) :=
    AlgEquiv.restrictNormal_commutes g D x
  have hex (C : Classes K p m) := class_covered (L := L) hm C
  let I₀ (C : Classes K p m) := (hex C).choose
  let x₀ (C : Classes K p m) := (hex C).choose_spec.choose
  have h₀ (C : Classes K p m) :
      cls (I₀ C) = C ∧ Represents m (x₀ C) (I₀ C).val :=
    (hex C).choose_spec.choose_spec
  let z (C : Classes K p m) : D :=
    ⟨x₀ C, IntermediateField.subset_adjoin F _ ⟨I₀ C, (h₀ C).2⟩⟩
  let Q (g : AutF D) (C : Classes K p m) : Mu L m :=
    ⟨(g (z C) / z C : D), ratio_root hbase g (z C) hm.ne' (h₀ C).2⟩
  have hQ (g : AutF D) (I : Index K p m) (x : D)
      (hx : Represents m (x : L) I.val) :
      (Q g (cls I)).val = (g x : L) / (x : L) :=
    congrArg Subtype.val
      (class_ratio hbase units hm.ne' g (z (cls I)) x (h₀ _).2 hx (h₀ _).1)
  refine ⟨i, r, AlgEquiv.restrictNormalHom_surjective (K₁ := D) U, hr,
    fun g I => Q (r g) (cls I), Q, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro I x hx
    have hxd : x ∈ D := IntermediateField.subset_adjoin F _ ⟨I, hx⟩
    refine ⟨hxd, ?_, fun h => hQ h I ⟨x, hxd⟩ hx⟩
    intro g
    rw [hQ (r g) I ⟨x, hxd⟩ hx]
    exact congrArg (fun y : U => (y : L) / x) (hr g ⟨x, hxd⟩)
  · intro g h C
    have xn : z C ≠ 0 := fun h0 => rep_ne hm.ne' (h₀ C).2 (congrArg Subtype.val h0)
    have he := ratio_comp units g h (z C) xn (ratio_root hbase h (z C) hm.ne' (h₀ C).2)
    exact congrArg Subtype.val he
  · intro I J
    let H : Index K p m := ⟨I.val * J.val, index_mul I J⟩
    have hc : (cls H).val = (cls I).val * (cls J).val :=
      map_mul (ClassGroup.mk K) I.val J.val
    refine ⟨H, rfl, hc, ?_⟩
    intro h
    obtain ⟨a, ha⟩ := I.prop.2.2
    obtain ⟨b, hb⟩ := J.prop.2.2
    obtain ⟨v, _, hv⟩ := exists_rep (L := L) hm I.val a ha
    obtain ⟨w, _, hw⟩ := exists_rep (L := L) hm J.val b hb
    let X : D := ⟨v, IntermediateField.subset_adjoin F _ ⟨I, hv⟩⟩
    let Y : D := ⟨w, IntermediateField.subset_adjoin F _ ⟨J, hw⟩⟩
    rw [hQ h H (X * Y) (rep_mul hv hw), hQ h I X hv, hQ h J Y hw, map_mul]
    change (h X : L) * (h Y : L) / ((X : L) * (Y : L)) = _
    exact mul_div_mul_comm ..

end Pairings

end OMA.Mo471689

open NumberField FractionalIdeal OMA.S_mo_471689 OMA.Mo471689
open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_471689.main := by
  intro K L _ _ _ _ F T _ _ _ _ _ _ _ _ _ _ _ p n hp units
  dsimp only
  have hm : 0 < p ^ n := pow_pos hp.pos _
  have hn : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have hT (t : T) : ∃ b : F, algebraMap F L b = algebraMap T L t :=
    ⟨algebraMap T F t, (IsScalarTower.algebraMap_apply T F L t).symm⟩
  have hK (a : K) : ∃ b : F, algebraMap F L b = algebraMap K L a := by
    simpa only [← IsScalarTower.algebraMap_apply K T L] using hT (algebraMap K T a)
  have he (I : Index K p (p ^ n)) :
      ∃ J : Index T p (p ^ (n + 1)),
        J.val.val = extendedHom T (𝓞 T) I.val.val ∧
        ∀ x : L, Represents (p ^ n) x I.val → Represents (p ^ (n + 1)) x J.val := by
    rw [pow_succ]
    exact extend_index I
  have hs : radicals K L p (p ^ n) ⊆ radicals T L p (p ^ (n + 1)) := by
    rintro x ⟨I, hx⟩
    obtain ⟨J, _, hJ⟩ := he I
    exact ⟨J, hJ x hx⟩
  refine ⟨fun _ _ => descent, fun _ _ _ _ hx hy =>
    ⟨ideal_fiber hm.ne' hx hy, class_fiber hm.ne' hx hy⟩,
    exists_rep hm, domain_aux hm, domain_aux hn, class_covered hm,
    ?_, hs, ?_⟩
  · intro I
    refine ⟨?_, he I⟩
    obtain ⟨a, ha⟩ := I.prop.2.2
    change (ClassGroup.mk K I.val) ^ (p ^ n) = 1
    rw [← map_pow]
    apply ClassGroup.mk_eq_one_iff.mpr
    rw [Units.val_pow_eq_pow_val, ← ha, coe_spanSingleton]
    exact ⟨_, rfl⟩
  · have hU : Normal F (layer T F L p (p ^ (n + 1))) := layer_normal hT
    exact pairs_aux hm hK units (IntermediateField.adjoin_le_iff.mpr
      (fun _ hx => IntermediateField.subset_adjoin F _ (hs hx)))
