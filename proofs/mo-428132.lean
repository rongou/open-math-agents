import OMAStatements.S_mo_428132

namespace OMA.Mo428132Proof

noncomputable section

open OMA.S_mo_428132

open Polynomial
open scoped Polynomial

abbrev q0 : Ideal ℚ[X] := Ideal.span {Polynomial.X}

instance mo428132Prime_maximal : q0.IsMaximal := by
  change (Ideal.span {(Polynomial.X : ℚ[X])}).IsMaximal
  rw [← Polynomial.ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective _ (fun r ↦ ⟨Polynomial.C r, by simp⟩)

abbrev q1 := Localization.AtPrime q0
abbrev q2 := PowerSeries ℚ

noncomputable def q3 : q1 →+* q2 :=
  IsLocalization.lift (g := Polynomial.coeToPowerSeries.ringHom)
    (M := q0.primeCompl) fun y ↦ by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      apply isUnit_iff_ne_zero.mpr
      have h := Ideal.mem_primeCompl_iff.mp y.property
      simpa [← Polynomial.ker_constantCoeff, RingHom.mem_ker, ←
        PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] using h

@[simp] lemma mo428132Map_algebraMap (v : ℚ[X]) :
    q3 (algebraMap ℚ[X] q1 v) = (v : q2) :=
  IsLocalization.lift_eq _ _

@[simp] lemma mo428132Map_X :
    q3 (algebraMap ℚ[X] q1 Polynomial.X) = PowerSeries.X := by
  simp

lemma q4 :
    (IsLocalRing.maximalIdeal q1).map q3 =
      Ideal.span {(PowerSeries.X : q2)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  exact (Ideal.map_span _ _).trans (by
    simp [q0])

lemma q5 (n : ℕ) :
    IsLocalRing.maximalIdeal q1 ^ n ≤
      (Ideal.span {(PowerSeries.X : q2)} ^ n).comap q3 := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, q4]

noncomputable def q6 (n : ℕ) :=
  Ideal.quotientMap (Ideal.span {(PowerSeries.X : q2)} ^ n)
    q3 (q5 n)

lemma q7 (n : ℕ) :
    Function.Bijective (q6 n) := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow q0 q1 n
  have heq :
      (q6 n).comp e.toRingEquiv.toRingHom =
      Ideal.quotientMap (Ideal.span {(PowerSeries.X : q2)} ^ n)
        Polynomial.coeToPowerSeries.ringHom (I := q0 ^ n) (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span]
          simp) := by
    apply RingHom.ext
    intro p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    simp [e, q6, Ideal.quotientMap_mk]
  have hinj : Function.Injective ((q6 n).comp e.toRingEquiv.toRingHom) := by
    rw [heq]
    apply Ideal.quotientMap_injective'
    intro p hp
    change ((p : ℚ[X]) : q2) ∈ Ideal.span {(PowerSeries.X : q2)} ^ n at hp
    rw [q0, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨q, hq⟩ := hp
    intro d hd
    rw [← Polynomial.coeff_coe, hq, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hd)]
  have hsurj : Function.Surjective ((q6 n).comp e.toRingEquiv.toRingHom) := by
    rw [heq]
    intro p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    refine ⟨Ideal.Quotient.mk _ (q.trunc n), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    change PowerSeries.X ^ n ∣ ((q.trunc n : ℚ[X]) : q2) - q
    refine ⟨-(PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) q), ?_⟩
    have hq := PowerSeries.eq_X_pow_mul_shift_add_trunc n q
    rw [mul_neg]
    linear_combination - hq
  exact ⟨fun x y h ↦ by
      have hz := hinj (a₁ := e.symm x) (a₂ := e.symm y) (by simpa using h)
      simpa using congrArg e hz,
    fun q ↦ by
      obtain ⟨v, hv⟩ := hsurj q
      exact ⟨e v, hv⟩⟩

abbrev q8 : Ideal q1 := IsLocalRing.maximalIdeal q1
abbrev q9 : Ideal q2 := Ideal.span {PowerSeries.X}

noncomputable def q10 (n : ℕ) :
    (q1 ⧸ q8 ^ n) ≃+* (q2 ⧸ q9 ^ n) :=
  RingEquiv.ofBijective _ (q7 n)

lemma q11 (n : ℕ) (a : q1) :
    q10 n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (q3 a) :=
  rfl

lemma q12 {m n : ℕ} (hmn : m ≤ n)
    (x : q1 ⧸ q8 ^ n) :
    Ideal.Quotient.factorPow q9 hmn (q10 n x) =
      q10 m (Ideal.Quotient.factorPow q8 hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma q13 {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion q8 q1) :
    Ideal.Quotient.factorPow q8 hmn (AdicCompletion.evalₐ q8 n x) =
      AdicCompletion.evalₐ q8 m x := by
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective q8 q1 x
  change Ideal.Quotient.factorPow q8 hmn
      (AdicCompletion.evalₐ q8 n (AdicCompletion.mkₐ q8 r)) =
    AdicCompletion.evalₐ q8 m (AdicCompletion.mkₐ q8 r)
  rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.evalₐ_mkₐ]
  exact AdicCompletion.Ideal.mk_eq_mk q8 hmn r

private def q14 (n : ℕ) :
    AdicCompletion q8 q1 →+* (q2 ⧸ q9 ^ n) :=
  (q10 n).toRingHom.comp (AdicCompletion.evalₐ q8 n).toRingHom

private lemma q15 {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow q9 hmn).comp (q14 n) =
      q14 m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow q9 hmn
      (q10 _ (AdicCompletion.evalₐ q8 _ x)) =
    q10 _ (AdicCompletion.evalₐ q8 _ x)
  rw [q12, q13]

noncomputable def q16 : AdicCompletion q8 q1 →+* q2 :=
  IsAdicComplete.liftRingHom q9 q14 q15

@[simp] lemma mo428132FromCompletion_mk (n : ℕ) (x : AdicCompletion q8 q1) :
    Ideal.Quotient.mk (q9 ^ n) (q16 x) =
      q10 n (AdicCompletion.evalₐ q8 n x) := by
  exact IsAdicComplete.mk_liftRingHom q9 q14
    q15 n x

private def q17 (n : ℕ) : q2 →+* (q1 ⧸ q8 ^ n) :=
  (q10 n).symm.toRingHom.comp (Ideal.Quotient.mk _)

private lemma q18 {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow q8 hmn).comp (q17 n) =
      q17 m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow q8 hmn
      ((q10 n).symm (Ideal.Quotient.mk _ x)) =
    (q10 m).symm (Ideal.Quotient.mk _ x)
  apply (q10 m).injective
  rw [← q12, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]
  rfl

noncomputable def q19 : q2 →+* AdicCompletion q8 q1 :=
  AdicCompletion.liftRingHom q8 q17 q18

@[simp] lemma mo428132ToCompletion_eval (n : ℕ) (x : q2) :
    AdicCompletion.evalₐ q8 n (q19 x) =
      (q10 n).symm (Ideal.Quotient.mk _ x) := by
  exact AdicCompletion.evalₐ_liftRingHom q8 q17
    q18 n x

noncomputable def q20 : AdicCompletion q8 q1 ≃+* q2 where
  __ := q16
  invFun := q19
  left_inv x := AdicCompletion.ext_evalₐ (fun n ↦ by simp)
  right_inv := by
    have h : (q16 ∘ q19) = id := by
      apply IsHausdorff.funext' q9
      intro n x
      simp
    exact congrFun h

@[simp] lemma mo428132CompletionEquiv_algebraMap (a : q1) :
    q20 (algebraMap q1 _ a) = q3 a := by
  have h : (q16 ∘ algebraMap q1 _) = ⇑q3 := by
    apply IsHausdorff.funext' q9
    intro n x
    simp [AdicCompletion.algebraMap_apply, q11]
  exact congrFun h a

open Algebra TensorProduct Ideal nonZeroDivisors

private theorem q21 (D : Type) [CommRing D] [IsArtinianRing D]
    [IsReduced D] : IsRegularRing D := by
  rw [isRegularRing_iff]
  intro p hp
  let f := (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p)).toField
  infer_instance

private theorem q22 (k F K : Type) [Field k] [Field F]
    [Field K] [CharZero k] [Algebra k F] [Algebra k K] [Module.Finite k K] :
    IsRegularRing (K ⊗[k] F) := by
  letI : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  letI : Algebra.FormallyUnramified F (F ⊗[k] K) := inferInstance
  letI : Module.Finite F (F ⊗[k] K) := inferInstance
  letI : IsArtinianRing (F ⊗[k] K) := IsArtinianRing.of_finite F _
  letI : IsReduced (F ⊗[k] K) :=
    Algebra.FormallyUnramified.isReduced_of_field F _
  letI := q21 (F ⊗[k] K)
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k F K).toRingEquiv

private theorem q23 (R S : Type) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    IsField ((IsLocalRing.maximalIdeal R).Fiber S) := by
  let p := IsLocalRing.maximalIdeal R
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let SO := Localization M
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  let e := Ideal.Fiber.algEquivAux₁ (S := S) p
  let eS : S ≃ₐ[S] SO := IsLocalization.atUnits S M (by
    rintro x ⟨a, ha, rfl⟩
    exact (show IsUnit a from by simpa [p, IsLocalRing.mem_maximalIdeal] using ha).map _)
  let eQ : (S ⧸ p.map (algebraMap R S)) ≃+*
      (SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO)) :=
    Ideal.quotientEquiv _ _ eS.toRingEquiv (by congr)
  have hfield : IsField (S ⧸ p.map (algebraMap R S)) := by
    rw [show p.map (algebraMap R S) = IsLocalRing.maximalIdeal S from hmap]
    exact (inferInstance : Field (IsLocalRing.ResidueField S)).toIsField
  exact (e.toRingEquiv.trans eQ.symm).toMulEquiv.isField hfield

private theorem q24 (R S : Type) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    (inj : Function.Injective (algebraMap R S)) (t : R)
    (ht : Irreducible (algebraMap R S t)) : IsField ((⊥ : Ideal R).Fiber S) := by
  let p : Ideal R := ⊥
  letI : p.IsPrime := isPrime_bot
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let SO := Localization M
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  let e := Ideal.Fiber.algEquivAux₁ (S := S) p
  change p.Fiber S ≃ₐ[S] SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO) at e
  have hsub : M ≤ S⁰ := by
    rintro x ⟨a, ha, rfl⟩
    have hane : a ≠ 0 := by simpa [p] using ha
    simpa [mem_nonZeroDivisors_iff_ne_zero] using inj.ne hane
  have hdiv : ∀ x ∈ S⁰, ∃ y ∈ M, x ∣ y := by
    intro x hx
    have hxne : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hxne ht
    refine ⟨(algebraMap R S t)^n, ⟨t^n, ?_, map_pow _ _ _⟩, hn.dvd⟩
    have htne : t ≠ 0 := by
      intro h
      apply ht.ne_zero
      simp [h]
    simpa [p] using pow_ne_zero n htne
  letI : IsFractionRing S SO :=
    IsLocalization.of_le_of_exists_dvd M (S := SO) S⁰ hsub hdiv
  let eF := IsLocalization.algEquiv S⁰ SO (FractionRing S)
  have hf : IsField SO := eF.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  have hp : (p.map (algebraMap R S)).map (algebraMap S SO) = ⊥ := by simp [p]
  have hq : IsField (SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO)) := by
    rw [hp]
    exact (RingEquiv.quotientBot SO).toMulEquiv.isField hf
  exact e.toRingEquiv.toMulEquiv.isField hq

theorem q25 (R S : Type) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra ℚ R] [Algebra R S] (inj : Function.Injective (algebraMap R S))
    (t : R) (ht : Irreducible (algebraMap R S t))
    (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    RegularAlgebra R S := by
  letI : Module.IsTorsionFree R S := by
    constructor
    intro a ha x y h
    have ha0 : a ≠ 0 := by
      intro haz
      exact zero_ne_one (ha.left (show a * 0 = a * 1 by simp [haz]))
    have hmapne : algebraMap R S a ≠ 0 := fun h ↦ ha0 (inj (h.trans (map_zero _).symm))
    exact mul_left_cancel₀ hmapne (by simpa [Algebra.smul_def] using h)
  refine ⟨inferInstance, ?_⟩
  intro p hp K _ _ _
  have hf : IsField (p.Fiber S) := by
    by_cases h : p = ⊥
    · subst p
      exact q24 R S inj t ht
    · have hmax := hp.isMaximal_of_ne_bot h
      have heq := IsLocalRing.eq_maximalIdeal hmax
      subst p
      exact q23 R S hmap
  letI F := hf.toField
  haveI : CharZero p.ResidueField := by
    let e : ℚ →+* p.ResidueField := (algebraMap R p.ResidueField).comp (algebraMap ℚ R)
    exact charZero_of_injective_ringHom e.injective
  exact q22 p.ResidueField (p.Fiber S) K

open scoped TensorProduct

theorem q26 {R K L S : Type*} [CommRing R] [Field K] [Field L]
    [CommRing S] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R S] [Algebra.Etale R S] (f : S →ₐ[R] L) (s : S) :
    IsAlgebraic K (f s) := by
  let : Module.Finite K (K ⊗[R] S) :=
    Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  let g := f.liftEquiv R K S L
  have hs : IsIntegral K (1 ⊗ₜ[R] s : K ⊗[R] S) := IsIntegral.of_finite K _
  simpa [g] using (IsIntegral.map g hs).isAlgebraic

theorem q27 {R K B L : Type} [CommRing R] [Field K]
    [Countable K] [CommRing B] [Field L] [Algebra R K] [Algebra R B] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] (i : B →ₐ[R] L) (hi : Function.Injective i)
    (h : ∀ b : B, ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S),
      ∃ (f : S →ₐ[R] B) (s : S), f s = b) : Countable B := by
  have halg (b : B) : IsAlgebraic K (i b) := by
    obtain ⟨S, _, _, _, f, s, rfl⟩ := h b
    exact q26 (i.comp f) s
  let : Countable { x : L // IsAlgebraic K x } := Algebraic.countable K L
  let a : B → { x : L // IsAlgebraic K x } := fun b ↦ ⟨i b, halg b⟩
  exact (show Function.Injective a from fun _ _ hEq ↦ hi (Subtype.ext_iff.mp hEq)).countable

theorem q28 : ¬ Countable (PowerSeries ℚ) := by
  classical
  intro h
  let : Countable (PowerSeries ℚ) := h
  let f (S : Set ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n ↦ if n ∈ S then 1 else 0)
  have hf : Function.Injective f := by
    intro S T hST
    ext n
    have e := congrArg (PowerSeries.coeff n) hST
    by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;>
      simp [f, PowerSeries.coeff_mk, hnS, hnT] at e ⊢
  obtain ⟨g, hg⟩ := exists_injective_nat (PowerSeries ℚ)
  exact Function.cantor_injective (g ∘ f) (hg.comp hf)

open CategoryTheory Limits

theorem q29 {R K B L : Type} [CommRing R] [Field K]
    [Countable K] [CommRing B] [Field L] [Algebra R K] [Algebra R B] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] (i : B →ₐ[R] L) (hi : Function.Injective i)
    {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (hpt : c.pt = CommRingCat.mkUnder (CommRingCat.of R) B)
    (het : ∀ j, ((F.obj j).hom.hom).Etale) : Countable B := by
  obtain ⟨P, ι⟩ := c
  dsimp at hpt
  subst P
  apply q27 (K := K) i hi
  intro b
  let U : Under (CommRingCat.of R) ⥤ Type := Under.forget _ ⋙ forget CommRingCat
  have hU := isColimitOfPreserves U hc
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hU b
  let : Algebra R (F.obj j).right := ((F.obj j).hom.hom).toAlgebra
  let f : (F.obj j).right →ₐ[R] B :=
    { __ := (ι.app j).right.hom
      commutes' := fun r ↦
        congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of B ↦ g r) (Under.w (ι.app j)) }
  exact ⟨(F.obj j).right, inferInstance, inferInstance, (het j).toAlgebra, f, a, ha⟩

theorem q30 {R S : Type*} [CommRing R] [Countable R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] : Countable S :=
  (IsLocalization.mk'_surjective (S := S) M).countable

theorem q31 {R B : Type} [CommRing R] [IsDomain R]
    [Countable R] [CommRing B] [IsDomain B] [Algebra R B]
    (hRB : Function.Injective (algebraMap R B)) {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (hpt : c.pt = CommRingCat.mkUnder (CommRingCat.of R) B)
    (het : ∀ j, ((F.obj j).hom.hom).Etale) : Countable B := by
  let K := FractionRing R
  let L := FractionRing B
  let aRL : Algebra R L := ((algebraMap B L).comp (algebraMap R B)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : SMul B L := (inferInstance : Algebra B L).toSMul
  let : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq' (R := R) (S := B) (A := L) rfl
  let aKL : Algebra K L := (IsFractionRing.map (K := K) (L := L) hRB).toAlgebra
  let : SMul K L := aKL.toSMul
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  let : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' (R := R) (S := K) (A := L) <| by
    change (algebraMap B L).comp (algebraMap R B) =
      (IsFractionRing.map (K := K) (L := L) hRB).comp (algebraMap R K)
    simp only [IsFractionRing.map, IsLocalization.map_comp]
  let : Countable K := q30 (S := K) (nonZeroDivisors R)
  exact q29 (K := K) (IsScalarTower.toAlgHom R B L)
    (IsFractionRing.injective B L) F c hc hpt het

private theorem q32 : Function.Injective q3 := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq q0.primeCompl _).2
  intro p q
  simp only [mo428132Map_algebraMap]
  exact ⟨fun h ↦ congrArg (fun r : ℚ[X] ↦ (r : q2))
      (IsLocalization.injective _ q0.primeCompl_le_nonZeroDivisors h),
    fun h ↦ congrArg (algebraMap ℚ[X] q1) (Polynomial.coe_injective ℚ h)⟩

theorem q33 : type_of% @OMA.S_mo_428132.main := by
  letI : Algebra q1 q2 := q3.toAlgebra
  let : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp <| by
    rw [Polynomial.cardinalMk_eq_max]
    exact max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl
  let : Countable q1 := q30 q0.primeCompl
  have hne : q0 ≠ ⊥ := by
    intro h
    have hx : (Polynomial.X : ℚ[X]) ∈ q0 := Ideal.subset_span (Set.mem_singleton _)
    exact Polynomial.X_ne_zero (R := ℚ) (by simpa [h] using hx)
  have : IsDiscreteValuationRing q1 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℚ[X] hne _
  have hinj : Function.Injective (algebraMap q1 q2) := q32
  refine ⟨q1, inferInstance, inferInstance, inferInstance, q2, inferInstance,
    inferInstance, ⟨{ __ := q20
                      commutes' := mo428132CompletionEquiv_algebraMap }⟩, ?_, ?_⟩
  · apply q25 q1 q2 hinj (algebraMap ℚ[X] q1 Polynomial.X)
    · change Irreducible (q3 (algebraMap ℚ[X] q1 Polynomial.X))
      simpa only [mo428132Map_X] using (PowerSeries.X_irreducible (R := ℚ))
    · change Ideal.map q3 _ = _
      rw [q4, PowerSeries.maximalIdeal_eq_span_X]
  · intro ⟨J, _, _, F, c, hpt, ⟨hc⟩, het⟩
    exact q28
      (q31 hinj F c hc hpt het)

end

end OMA.Mo428132Proof

theorem OMA.solution : type_of% @OMA.S_mo_428132.main := by
  exact OMA.Mo428132Proof.q33
