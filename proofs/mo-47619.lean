import OMAStatements.S_mo_47619

-- Crux: For every finite algebra T over a Noetherian local ring D with
-- maximal ideal m, and every maximal ideal Q of T, the canonical map
-- from the m-adic completion of T to the completion of T_Q at its maximal
-- ideal is surjective. The maps for all maximal Q are jointly injective.

open OMA.S_mo_47619
open scoped TensorProduct Pointwise

private theorem completion_eval {D E : Type*} [CommRing D] [CommRing E]
    [IsLocalRing D] [IsLocalRing E] (f : D →+* E) [IsLocalHom f]
    (n : ℕ) (x : LocalCompletion D) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal E) n (completionMap f x) =
      Ideal.quotientMap (IsLocalRing.maximalIdeal E ^ n) f
        (Ideal.map_le_iff_le_comap.mp (by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) n))
        (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal D) n x) := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _))]
  let J := IsLocalRing.maximalIdeal E
  change Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (J ^ n)))
    (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (J ^ n)).symm) _) = _
  rw [Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_eq, RingHom.id_apply]
  rfl

private theorem completion_algebraMap {D E : Type*} [CommRing D] [CommRing E]
    [IsLocalRing D] [IsLocalRing E] (f : D →+* E) [IsLocalHom f] (x : D) :
    completionMap f (algebraMap D (LocalCompletion D) x) =
      algebraMap E (LocalCompletion E) (f x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completion_eval]
  simp [AdicCompletion.algebraMap_apply]

private theorem completion_congr {D E H : Type*} [CommRing D] [CommRing E] [CommRing H]
    [IsLocalRing D] [IsLocalRing E] [IsLocalRing H]
    (f : D →+* E) (g : E →+* H) (k : D →+* H)
    [IsLocalHom f] [IsLocalHom g] [IsLocalHom k] (h : g.comp f = k) :
    (completionMap g).comp (completionMap f) = completionMap k := by
  ext x : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal D) n x)
  simp only [RingHom.comp_apply, completion_eval, ← ha, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h a)

private theorem completion_id {D : Type*} [CommRing D] [IsLocalRing D] :
    completionMap (RingHom.id D) = RingHom.id (LocalCompletion D) := by
  ext x : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal D) n x)
  simp only [RingHom.id_apply, completion_eval, ← ha, Ideal.quotientMap_mk]

private theorem completion_eq {D E : Type*} [CommRing D] [CommRing E]
    [IsLocalRing D] [IsLocalRing E] (f g : D →+* E) [IsLocalHom f] [IsLocalHom g] (h : f = g) :
    completionMap f = completionMap g := by
  subst g
  rfl

section Actions

variable (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
  [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
  [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
  [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
  (P : Ideal S) [P.IsPrime]

private theorem stabilizes_comap (σ : decompositionGroup R S F L P) :
    P = P.comap (galRestrict R F L S σ.val).toRingEquiv.toRingHom := by
  let e := galRestrict R F L S σ.val
  have h : e⁻¹ • P = P := (MulAction.stabilizer (S ≃ₐ[R] S) P).inv_mem σ.property
  rw [Ideal.pointwise_smul_eq_comap] at h
  exact h.symm

private theorem localAction_apply (σ : decompositionGroup R S F L P) (s : S) :
    Localization.localRingHom P P (galRestrict R F L S σ.val).toRingEquiv.toRingHom
      (stabilizes_comap R S F L P σ) (algebraMap S (Localization.AtPrime P) s) =
      algebraMap S (Localization.AtPrime P) (galRestrict R F L S σ.val s) :=
  Localization.localRingHom_to_map _ _ _ _ _

private theorem completedAction_one :
    completedAction R S F L P 1 = RingHom.id _ := by
  unfold completedAction
  rw [← completion_id (D := Localization.AtPrime P)]
  refine @completion_eq _ _ _ _ _ _ _ _
    (Localization.isLocalHom_localRingHom _ _ _ _) (by infer_instance) ?_
  apply IsLocalization.ringHom_ext P.primeCompl
  apply RingHom.ext
  intro s
  simp [Localization.localRingHom_to_map]

private theorem completedAction_mul (σ τ : decompositionGroup R S F L P) :
    completedAction R S F L P (σ * τ) =
      (completedAction R S F L P σ).comp (completedAction R S F L P τ) := by
  unfold completedAction
  symm
  refine @completion_congr _ _ _ _ _ _ _ _ _ _ _ _
    (Localization.isLocalHom_localRingHom _ _ _ _)
    (Localization.isLocalHom_localRingHom _ _ _ _)
    (Localization.isLocalHom_localRingHom _ _ _ _) ?_
  apply IsLocalization.ringHom_ext P.primeCompl
  ext s
  simp only [RingHom.comp_apply]
  change Localization.localRingHom P P _ (stabilizes_comap R S F L P σ)
    (Localization.localRingHom P P _ (stabilizes_comap R S F L P τ) (algebraMap S _ s)) =
    Localization.localRingHom P P _ (stabilizes_comap R S F L P (σ * τ)) (algebraMap S _ s)
  rw [localAction_apply, localAction_apply, localAction_apply]
  simp [AlgEquiv.mul_apply]

variable {R S} (p : Ideal R) [p.IsPrime] (hp : p = P.comap (algebraMap R S))

private theorem completedAction_inclusion (σ : decompositionGroup R S F L P) :
    (completedAction R S F L P σ).comp (completedInclusion p P hp) =
      completedInclusion p P hp := by
  unfold completedAction completedInclusion
  refine @completion_congr _ _ _ _ _ _ _ _ _ _ _ _
    (Localization.isLocalHom_localRingHom _ _ _ _)
    (Localization.isLocalHom_localRingHom _ _ _ _)
    (Localization.isLocalHom_localRingHom _ _ _ _) ?_
  apply IsLocalization.ringHom_ext p.primeCompl
  ext r
  simp only [RingHom.comp_apply]
  rw [Localization.localRingHom_to_map]
  change Localization.localRingHom P P _ (stabilizes_comap R S F L P σ)
    (algebraMap S _ (algebraMap R S r)) = _
  rw [localAction_apply, AlgEquiv.commutes]

private noncomputable abbrev sourceToCompletion (P : Ideal S) [P.IsPrime] :
    S →+* LocalCompletion (Localization.AtPrime P) :=
  (algebraMap (Localization.AtPrime P) _).comp (algebraMap S _)

private theorem completedAction_source (σ : decompositionGroup R S F L P) (s : S) :
    completedAction R S F L P σ (sourceToCompletion P s) =
      sourceToCompletion P (galRestrict R F L S σ.val s) := by
  unfold completedAction sourceToCompletion
  simp only [RingHom.comp_apply, completion_algebraMap]
  exact congrArg (algebraMap (Localization.AtPrime P) _)
    (localAction_apply R S F L P σ s)

private noncomputable def completedActionHom :
    letI := (completedInclusion p P hp).toAlgebra
    decompositionGroup R S F L P →*
      (LocalCompletion (Localization.AtPrime P) ≃ₐ[LocalCompletion (Localization.AtPrime p)]
        LocalCompletion (Localization.AtPrime P)) := by
  letI := (completedInclusion p P hp).toAlgebra
  let g := completedAction R S F L P
  refine
    { toFun := fun σ ↦
        { g σ with
          invFun := g σ⁻¹
          left_inv := fun x ↦ ?_
          right_inv := fun x ↦ ?_
          commutes' := fun x ↦ DFunLike.congr_fun
            (completedAction_inclusion F L P p hp σ) x }
      map_one' := ?_
      map_mul' := fun σ τ ↦ ?_ }
  · change (g σ⁻¹).comp (g σ) x = x
    rw [← completedAction_mul, inv_mul_cancel, completedAction_one]
    rfl
  · change (g σ).comp (g σ⁻¹) x = x
    rw [← completedAction_mul, mul_inv_cancel, completedAction_one]
    rfl
  · apply AlgEquiv.ext
    intro x
    change g 1 x = x
    exact DFunLike.congr_fun (completedAction_one R S F L P) x
  · apply AlgEquiv.ext
    intro x
    change g (σ * τ) x = g σ (g τ x)
    exact DFunLike.congr_fun (completedAction_mul R S F L P σ τ) x

end Actions

open IsLocalRing

section FiniteLocal

variable {D T U : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
  [CommRing T] [Algebra D T] [Module.Finite D T]
  [CommRing U] [IsLocalRing U] [Algebra T U] [Algebra D U] [IsScalarTower D T U]
  (Q : Ideal T) [Q.IsMaximal] [IsLocalization.AtPrime U Q]

private theorem maximal_comap_finite (J : Ideal T) [J.IsMaximal] :
    J.comap (algebraMap D T) = maximalIdeal D :=
  eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal J)

include Q in
private theorem local_radical :
    (Ideal.map (algebraMap D U) (maximalIdeal D)).radical = maximalIdeal U := by
  have hQ : Q.comap (algebraMap D T) = maximalIdeal D := maximal_comap_finite Q
  have hU : (maximalIdeal U).comap (algebraMap T U) = Q :=
    IsLocalization.AtPrime.under_maximalIdeal U Q
  rw [Ideal.radical_eq_sInf]
  apply le_antisymm
  · apply sInf_le
    refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, inferInstance⟩
    rw [IsScalarTower.algebraMap_eq D T U, ← Ideal.comap_comap, hU, hQ]
  · apply le_sInf
    rintro J ⟨hJ, hprime⟩
    letI : J.IsPrime := hprime
    let I := J.comap (algebraMap T U)
    have hI : I.comap (algebraMap D T) = maximalIdeal D := by
      apply le_antisymm
      · exact le_maximalIdeal (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _))
      · simpa only [I, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq] using
          (Ideal.map_le_iff_le_comap.mp hJ)
    have hi : (I.comap (algebraMap D T)).IsMaximal := by rw [hI]; infer_instance
    have hmax : I.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap I hi
    have hIQ : I = Q := hmax.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) <|
      hU ▸ Ideal.comap_mono (le_maximalIdeal hprime.ne_top)
    have hJU : I.map (algebraMap T U) = J := IsLocalization.map_under Q.primeCompl U J
    rw [← hJU, hIQ, IsLocalization.AtPrime.map_eq_maximalIdeal Q]

end FiniteLocal

private theorem precomplete_finite {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (I : Ideal A) [IsPrecomplete I A] :
    IsPrecomplete I M := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A M
  apply (AdicCompletion.of_surjective_iff (I := I) (M := M)).mp
  intro y
  obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective I hg y
  let e := AdicCompletion.piEquivFin I n
  choose a ha using fun i : Fin n ↦ AdicCompletion.of_surjective I A (e x i)
  refine ⟨g a, ?_⟩
  rw [← AdicCompletion.map_of]
  congr 1
  apply e.injective
  funext i
  simpa only [e, AdicCompletion.piEquivFin_apply, AdicCompletion.pi,
    LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply] using ha i

private theorem eval_eq_sub_mem {U : Type*} [CommRing U] [IsLocalRing U] [IsNoetherianRing U]
    (n : ℕ) {x y : LocalCompletion U}
    (h : AdicCompletion.evalₐ (maximalIdeal U) n x =
      AdicCompletion.evalₐ (maximalIdeal U) n y) :
    x - y ∈ maximalIdeal (LocalCompletion U) ^ n := by
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem U,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval
      (maximalIdeal U).fg_of_isNoetherianRing, LinearMap.mem_ker, map_sub, sub_eq_zero]
  simpa only [AdicCompletion.factor_evalₐ_eq_eval] using congrArg
    (Ideal.Quotient.factor (show maximalIdeal U ^ n ≤ maximalIdeal U ^ n • ⊤ by
      simp [smul_eq_mul])) h

section FiniteGeneration

variable {D T U : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
  [CommRing T] [Algebra D T] [Module.Finite D T]
  [CommRing U] [IsLocalRing U] [IsNoetherianRing U]
  [Algebra T U] [Algebra D U] [IsScalarTower D T U]
  (Q : Ideal T) [Q.IsMaximal] [IsLocalization.AtPrime U Q]
  [IsLocalHom (algebraMap D U)]

include Q in
private theorem completed_span :
    letI : Algebra (LocalCompletion D) (LocalCompletion U) :=
      (completionMap (algebraMap D U)).toAlgebra
    Submodule.span (LocalCompletion D) (Set.range
      ((algebraMap U (LocalCompletion U)).comp (algebraMap T U))) = ⊤ := by
  classical
  let A := LocalCompletion D
  let B := LocalCompletion U
  letI : Algebra A B := (completionMap (algebraMap D U)).toAlgebra
  haveI : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsScalarTower.algebraMap_apply D U B d).trans
      (completion_algebraMap (algebraMap D U) d).symm
  let g : T →ₗ[D] B :=
    ((IsScalarTower.toAlgHom D U B).comp (IsScalarTower.toAlgHom D T U)).toLinearMap
  let f : A ⊗[D] T →ₗ[A] B := g.liftBaseChange A
  let m := maximalIdeal A
  haveI : IsPrecomplete m (A ⊗[D] T) := precomplete_finite m
  have hmmap : m.map (algebraMap A B) ≤ maximalIdeal B := by
    change m.map (completionMap (algebraMap D U)) ≤ maximalIdeal B
    rw [show m = (maximalIdeal D).map (algebraMap D A) from AdicCompletion.maximalIdeal_eq_map]
    rw [Ideal.map_map, show (completionMap (algebraMap D U)).comp (algebraMap D A) =
      (algebraMap U B).comp (algebraMap D U) from RingHom.ext (completion_algebraMap _),
      ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map (R := U)]
    exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le (algebraMap D U))
  haveI : IsHausdorff m B := IsHausdorff.of_map hmmap
  have hsurj : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := m)
    rw [Ideal.smul_top_eq_map]
    intro b
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (local_radical Q (D := D) (U := U)).ge (maximalIdeal U).fg_of_isNoetherianRing
    obtain ⟨t, ht⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow Q U n).surjective
      (AdicCompletion.evalₐ (maximalIdeal U) n b)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨1 ⊗ₜ[D] t, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    have hft : f (1 ⊗ₜ[D] t) = g t := LinearMap.liftBaseChange_one_tmul _ _ _
    rw [hft]
    change g t - b ∈ m.map (algebraMap A B)
    have hsub : g t - b ∈ maximalIdeal B ^ n := by
      apply eval_eq_sub_mem
      rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] at ht
      change AdicCompletion.evalₐ (maximalIdeal U) n
        (algebraMap U B (algebraMap T U t)) = _
      change AdicCompletion.evalₐ (maximalIdeal U) n
        (AdicCompletion.of (maximalIdeal U) U (algebraMap T U t)) = _
      rw [AdicCompletion.evalₐ_of]
      exact ht
    have hpow : maximalIdeal B ^ n ≤ m.map (algebraMap A B) := by
      rw [AdicCompletion.maximalIdeal_eq_map (R := U), ← Ideal.map_pow,
        show m = (maximalIdeal D).map (algebraMap D A) from
        AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq D A B,
        IsScalarTower.algebraMap_eq D U B, ← Ideal.map_map]
      exact Ideal.map_mono hn
    exact hpow hsub
  change Submodule.span A (Set.range g) = ⊤
  rwa [← LinearMap.coe_range, ← LinearMap.range_liftBaseChange, LinearMap.range_eq_top]

end FiniteGeneration


section LocalizationData

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
  (hp : p = P.comap (algebraMap R S))

private abbrev baseLocal := Localization.AtPrime p
private abbrev sourceLocal := Localization.AtPrime P
private abbrev finiteLocal := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)

include hp in
private theorem denominator_le :
    Algebra.algebraMapSubmonoid S p.primeCompl ≤ P.primeCompl := by
  rintro _ ⟨r, hr, rfl⟩
  exact fun h ↦ hr (hp.symm ▸ h)

private noncomputable abbrev primeLocalizationAlgebra :
    Algebra (finiteLocal (S := S) p) (sourceLocal P) :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _ (denominator_le p P hp)

private theorem primeLocalizationTower :
    letI := primeLocalizationAlgebra p P hp
    IsScalarTower S (finiteLocal (S := S) p) (sourceLocal P) :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ (denominator_le p P hp)

private theorem primeLocalization_isLocalization (Q : Ideal (finiteLocal (S := S) p))
    [Q.IsPrime] (hQ : Q.comap (algebraMap S _) = P) :
    letI := primeLocalizationAlgebra p P hp
    IsLocalization.AtPrime (sourceLocal P) Q := by
  let T := finiteLocal (S := S) p
  let U := sourceLocal P
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  letI := primeLocalizationAlgebra p P hp
  haveI := primeLocalizationTower p P hp
  haveI : IsLocalization (P.primeCompl.map (algebraMap S T)) U :=
    IsLocalization.isLocalization_of_submonoid_le T U M _ (denominator_le p P hp)
  refine IsLocalization.isLocalization_of_is_exists_mul_mem U
    (P.primeCompl.map (algebraMap S T)) Q.primeCompl ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact fun h ↦ hs (hQ ▸ h)
  · intro x
    obtain ⟨⟨s, a⟩, ha⟩ := IsLocalization.surj M (x : T)
    have haQ : algebraMap S T a ∉ Q := by
      intro h
      exact denominator_le p P hp a.property (hQ ▸ h)
    refine ⟨algebraMap S T a, s, ?_, ?_⟩
    · intro h
      have hs : algebraMap S T s ∈ Q := by
        change s ∈ Q.comap (algebraMap S T)
        rwa [hQ]
      exact ((inferInstance : Q.IsPrime).mem_or_mem (ha ▸ hs)).elim x.property haQ
    · exact ha.symm.trans (mul_comm _ _)

private theorem sourceLocal_tower :
    letI := primeLocalizationAlgebra p P hp
    letI : Algebra (baseLocal p) (sourceLocal P) :=
      (Localization.localRingHom p P (algebraMap R S) hp).toAlgebra
    IsScalarTower (baseLocal p) (finiteLocal (S := S) p) (sourceLocal P) := by
  let D := baseLocal p
  let T := finiteLocal (S := S) p
  let U := sourceLocal P
  letI := primeLocalizationAlgebra p P hp
  letI : Algebra D U := (Localization.localRingHom p P (algebraMap R S) hp).toAlgebra
  haveI := primeLocalizationTower p P hp
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext p.primeCompl
  ext r
  change Localization.localRingHom p P (algebraMap R S) hp (algebraMap R D r) =
    algebraMap T U (algebraMap D T (algebraMap R D r))
  rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply R D T,
    IsScalarTower.algebraMap_apply R S T, ← IsScalarTower.algebraMap_apply S T U]

private theorem completedInclusion_span [IsNoetherianRing R] [Module.Finite R S] :
    letI := (completedInclusion p P hp).toAlgebra
    Submodule.span (LocalCompletion (baseLocal p)) (Set.range (sourceToCompletion P)) = ⊤ := by
  let D := baseLocal p
  let T := finiteLocal (S := S) p
  let U := sourceLocal P
  let A := LocalCompletion D
  let B := LocalCompletion U
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  letI := primeLocalizationAlgebra p P hp
  letI : Algebra D U := (Localization.localRingHom p P (algebraMap R S) hp).toAlgebra
  letI : Algebra A B := (completedInclusion p P hp).toAlgebra
  haveI := primeLocalizationTower p P hp
  haveI := sourceLocal_tower p P hp
  haveI : IsLocalHom (algebraMap D U) :=
    Localization.isLocalHom_localRingHom p P (algebraMap R S) hp
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  letI : P.LiesOver p := ⟨hp⟩
  let Q := P.map (algebraMap S T)
  have hQP : Q.comap (algebraMap S T) = P :=
    IsLocalization.under_map_of_isPrime_disjoint M T inferInstance
      (Ideal.disjoint_primeCompl_of_liesOver P p)
  have hQ : Q.LiesOver (maximalIdeal D) :=
    IsLocalization.AtPrime.liesOver_map_of_liesOver p D T P
  haveI : Q.IsPrime := IsLocalization.AtPrime.isPrime_map_of_liesOver S p T P
  have hQD : Q.comap (algebraMap D T) = maximalIdeal D := hQ.over.symm
  haveI : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q
    (by rw [hQD]; infer_instance)
  haveI := primeLocalization_isLocalization p P hp Q hQP
  let j : T →+* B := (algebraMap U B).comp (algebraMap T U)
  have hspan : Submodule.span A (Set.range j) = ⊤ := completed_span Q (D := D)
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  obtain ⟨⟨s, a⟩, ha⟩ := IsLocalization.surj M t
  obtain ⟨r, hr, har⟩ := a.property
  have hj : j (algebraMap S T s) = sourceToCompletion P s := by
    change algebraMap U B (algebraMap T U (algebraMap S T s)) =
      algebraMap U B (algebraMap S U s)
    rw [← IsScalarTower.algebraMap_apply S T U]
  have hunit : IsUnit (algebraMap D A (algebraMap R D r)) :=
    (IsLocalization.map_units D (⟨r, hr⟩ : p.primeCompl)).map (algebraMap D A)
  have hden : j (algebraMap S T a) = algebraMap A B (algebraMap D A (algebraMap R D r)) := by
    change j (algebraMap S T a) =
      completionMap (algebraMap D U) (algebraMap D A (algebraMap R D r))
    rw [completion_algebraMap (algebraMap D U)]
    change algebraMap U B (algebraMap T U (algebraMap S T (a : S))) = _
    have hden' : algebraMap S T (a : S) = algebraMap D T (algebraMap R D r) := by
      rw [← har, ← IsScalarTower.algebraMap_apply R S T, IsScalarTower.algebraMap_apply R D T]
    rw [hden', ← IsScalarTower.algebraMap_apply D T U]
  apply (Submodule.smul_mem_iff_of_isUnit _ hunit).mp
  rw [Algebra.smul_def, ← hden, mul_comm, ← map_mul, ha, hj]
  exact Submodule.subset_span ⟨s, rfl⟩

end LocalizationData


private theorem eval_at_smaller {D : Type*} [CommRing D] [IsLocalRing D]
    (x : LocalCompletion D) {a b : ℕ} (hab : a ≤ b) (r : D)
    (hr : Ideal.Quotient.mk (maximalIdeal D ^ b) r = AdicCompletion.evalₐ (maximalIdeal D) b x) :
    Ideal.Quotient.mk (maximalIdeal D ^ a) r = AdicCompletion.evalₐ (maximalIdeal D) a x := by
  let m := maximalIdeal D
  let y := AdicCompletion.of m D r
  have he : AdicCompletion.evalₐ m b y = AdicCompletion.evalₐ m b x := by
    rw [AdicCompletion.evalₐ_of, hr]
  have hv : y.val b = x.val b :=
    (Ideal.quotientEquivAlgOfEq D (Ideal.mul_top (m ^ b))).injective he
  have hv' : y.val a = x.val a := by rw [← y.property hab, ← x.property hab, hv]
  exact (AdicCompletion.evalₐ_of m a r).symm.trans
    (congrArg (Ideal.quotientEquivAlgOfEq D (Ideal.mul_top (m ^ a))) hv')

section Injectivity

variable {R S : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] (p : Ideal R) [p.IsPrime]

private theorem completedInclusion_zero_at (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hp : p = P.comap (algebraMap R S)) (hq : p = Q.comap (algebraMap R S))
    (e : S ≃ₐ[R] S) (hPQ : P = Q.comap e.toRingEquiv.toRingHom)
    (x : LocalCompletion (baseLocal p)) (hx : completedInclusion p P hp x = 0) :
    completedInclusion p Q hq x = 0 := by
  let f := Localization.localRingHom p P (algebraMap R S) hp
  let g := Localization.localRingHom P Q e.toRingEquiv.toRingHom hPQ
  let k := Localization.localRingHom p Q (algebraMap R S) hq
  haveI : IsLocalHom f := Localization.isLocalHom_localRingHom .. 
  haveI : IsLocalHom g := Localization.isLocalHom_localRingHom .. 
  haveI : IsLocalHom k := Localization.isLocalHom_localRingHom .. 
  have heq : g.comp f = k := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext r
    simp only [g, f, k, RingHom.comp_apply, Localization.localRingHom_to_map]
    exact congrArg (algebraMap S (sourceLocal Q)) (e.commutes r)
  change completionMap k x = 0
  rw [← completion_congr f g k heq, RingHom.comp_apply]
  change completionMap g (completedInclusion p P hp x) = 0
  rw [hx, map_zero]

private theorem completedInclusion_injective (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    (hRS : Function.Injective (algebraMap R S))
    (hconj : ∀ (Q : Ideal S) [Q.IsPrime], p = Q.comap (algebraMap R S) →
      ∃ e : S ≃ₐ[R] S, P = Q.comap e.toRingEquiv.toRingHom) :
    Function.Injective (completedInclusion p P hp) := by
  let D := baseLocal p
  let T := finiteLocal (S := S) p
  let m := maximalIdeal D
  let f := Algebra.linearMap D T
  have hf : Function.Injective f := localizationAlgebra_injective (M := p.primeCompl) D T hRS
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul m (LinearMap.range f)
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro d
  let b := d + k + 1
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m b x)
  have hmap : algebraMap D T r ∈ (m ^ b).map (algebraMap D T) := by
    apply Ideal.mem_of_localization_maximal
    intro Q hQmax
    letI : Q.IsMaximal := hQmax
    haveI : Q.LiesOver m := ⟨(maximal_comap_finite Q).symm⟩
    let P' := Q.comap (algebraMap S T)
    haveI : P'.IsPrime := Ideal.comap_isPrime _ Q
    have hP' : P'.LiesOver p := IsLocalization.AtPrime.liesOver_comap_of_liesOver (S := S) p D Q
    let hp' : p = P'.comap (algebraMap R S) := hP'.over
    obtain ⟨e, he⟩ := hconj P' hp'
    have hzero := completedInclusion_zero_at p P P' hp hp' e he x hx
    let U := sourceLocal P'
    letI := primeLocalizationAlgebra p P' hp'
    letI : Algebra D U := (Localization.localRingHom p P' (algebraMap R S) hp').toAlgebra
    haveI := primeLocalization_isLocalization p P' hp' Q rfl
    haveI := sourceLocal_tower p P' hp'
    haveI : IsLocalHom (algebraMap D U) := Localization.isLocalHom_localRingHom p P' _ hp'
    have hrad := local_radical Q (D := D) (U := U)
    have hrpow : ((m ^ b).map (algebraMap D U)).radical = maximalIdeal U := by
      rwa [Ideal.map_pow, Ideal.radical_pow _ (show b ≠ 0 by dsimp [b]; omega)]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      hrpow.ge (maximalIdeal U).fg_of_isNoetherianRing
    let N := max n b
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m N x)
    have hNs : algebraMap D U s ∈ maximalIdeal U ^ N := by
      have hh := congrArg (AdicCompletion.evalₐ (maximalIdeal U) N) hzero
      change AdicCompletion.evalₐ (maximalIdeal U) N
        (completionMap (algebraMap D U) x) = _ at hh
      rwa [completion_eval, ← hs, Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hh
    have hEq : Ideal.Quotient.mk (m ^ b) s = Ideal.Quotient.mk (m ^ b) r :=
      (eval_at_smaller x (le_max_right n b) s hs).trans hr.symm
    have hsr : s - r ∈ m ^ b := (Ideal.Quotient.eq.mp hEq)
    have hsU := hn ((Ideal.pow_le_pow_right (le_max_left n b)) hNs)
    have hsrU := Ideal.mem_map_of_mem (algebraMap D U) hsr
    rw [map_sub] at hsrU
    have hrU : algebraMap D U r ∈ (m ^ b).map (algebraMap D U) := by
      simpa only [sub_sub_cancel] using ((m ^ b).map (algebraMap D U)).sub_mem hsU hsrU
    have hrU' : algebraMap T U (algebraMap D T r) ∈
        ((m ^ b).map (algebraMap D T)).map (algebraMap T U) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
      simpa [IsScalarTower.algebraMap_apply D T U] using hrU
    let eqv := (IsLocalization.algEquiv Q.primeCompl U (Localization.AtPrime Q)).toRingEquiv
    have heqv : eqv.toRingHom.comp (algebraMap T U) = algebraMap T (Localization.AtPrime Q) :=
      RingHom.ext fun t ↦ (IsLocalization.algEquiv Q.primeCompl U (Localization.AtPrime Q)).commutes t
    rw [← heqv, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem eqv.toRingHom hrU'
  have hmem : f r ∈ m ^ b • (⊤ : Submodule D T) ⊓ LinearMap.range f := by
    exact ⟨by rw [Ideal.smul_top_eq_map]; exact hmap, ⟨r, rfl⟩⟩
  rw [hk b (by dsimp [b]; omega)] at hmem
  have hfr : f r ∈ (m ^ d • (⊤ : Submodule D D)).map f := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (Submodule.smul_mono (Ideal.pow_le_pow_right (show d ≤ b - k by dsimp [b]; omega))
      inf_le_right) hmem
  have hdr : r ∈ m ^ d := by
    rw [← Ideal.mul_top (m ^ d)]
    change r ∈ m ^ d • (⊤ : Submodule D D)
    rw [← Submodule.comap_map_eq_of_injective hf (m ^ d • (⊤ : Submodule D D))]
    exact hfr
  have hrb := eval_at_smaller x (show d ≤ b by dsimp [b]; omega) r hr
  rw [← hrb, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hdr

end Injectivity

theorem OMA.solution : type_of% @OMA.S_mo_47619.main := by
  classical
  intro R S F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR p _ P _ hp _ _
  let D := baseLocal p
  let U := sourceLocal P
  let A := LocalCompletion D
  let B := LocalCompletion U
  let K := FractionRing A
  let E := FractionRing B
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  haveI : IsIntegralClosure S R L := inferInstance
  let f := completedInclusion p P hp
  have hRS : Function.Injective (algebraMap R S) := by
    apply Function.Injective.of_comp (f := algebraMap S L) (g := algebraMap R S)
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq R S L,
      IsScalarTower.algebraMap_eq R F L, RingHom.coe_comp]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  have hconj (Q : Ideal S) [Q.IsPrime] (hq : p = Q.comap (algebraMap R S)) :
      ∃ e : S ≃ₐ[R] S, P = Q.comap e.toRingEquiv.toRingHom := by
    haveI : P.LiesOver p := ⟨hp⟩
    haveI : Q.LiesOver p := ⟨hq⟩
    letI : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
    haveI : IsGaloisGroup (L ≃ₐ[F] L) R S := IsGaloisGroup.of_isFractionRing _ _ _ F L
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q (L ≃ₐ[F] L)
    refine ⟨galRestrict R F L S σ, ?_⟩
    rw [← hσ]
    exact (Ideal.comap_map_of_bijective _ (galRestrict R F L S σ).bijective).symm
  have hf : Function.Injective f := completedInclusion_injective p P hp hRS hconj
  refine ⟨hf, ?_⟩
  letI : Algebra K E := (IsFractionRing.map (K := K) (L := E) hf).toAlgebra
  letI : Algebra A B := f.toAlgebra
  let i : B →+* E := algebraMap B E
  letI : Algebra A E := (i.comp f).toAlgebra
  letI : SMul B E := (inferInstance : Algebra B E).toSMul
  letI : SMul A E := (inferInstance : Algebra A E).toSMul
  letI : SMul A K := (inferInstance : Algebra A K).toSMul
  haveI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.map_eq (S := K) (Q := E) (g := f)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf) a).symm
  let j := sourceToCompletion P
  let jR := sourceToCompletion p
  have hj : Function.Injective j :=
    (AdicCompletion.of_injective (maximalIdeal U) U).comp
      (IsLocalization.injective U P.primeCompl_le_nonZeroDivisors)
  have hjR : Function.Injective jR :=
    (AdicCompletion.of_injective (maximalIdeal D) D).comp
      (IsLocalization.injective D p.primeCompl_le_nonZeroDivisors)
  let iF : F →+* K := IsFractionRing.map hjR
  let iL : L →+* E := IsFractionRing.map hj
  letI : Algebra F K := iF.toAlgebra
  letI : Algebra F E := ((algebraMap K E).comp iF).toAlgebra
  letI : Algebra L E := iL.toAlgebra
  haveI : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have hiF (r : R) : iF (algebraMap R F r) = algebraMap A K (jR r) :=
    IsLocalization.map_eq (S := F) (Q := K) (g := jR)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective jR hjR) r
  have hiL (s : S) : iL (algebraMap S L s) = i (j s) :=
    IsLocalization.map_eq (S := L) (Q := E) (g := j)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective j hj) s
  have hfj (r : R) : f (jR r) = j (algebraMap R S r) := by
    unfold f jR j completedInclusion sourceToCompletion
    simp only [RingHom.comp_apply, completion_algebraMap, Localization.localRingHom_to_map]
  haveI : IsScalarTower F L E := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    change algebraMap K E (iF (algebraMap R F r)) = iL (algebraMap F L (algebraMap R F r))
    rw [hiF, ← IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A B E]
    rw [← IsScalarTower.algebraMap_apply R F L, IsScalarTower.algebraMap_apply R S L, hiL]
    exact congrArg i (hfj r)
  let g := (IsFractionRing.fieldEquivOfAlgEquivHom K E).comp
    (completedActionHom F L P p hp)
  have hg (σ : decompositionGroup R S F L P) (x : B) :
      g σ (i x) = i (completedAction R S F L P σ x) :=
    IsFractionRing.fieldEquivOfAlgEquiv_algebraMap _ _ _ _ x
  have hi : Function.Injective i := IsFractionRing.injective B E
  have hspan : Submodule.span A (Set.range j) = ⊤ := completedInclusion_span p P hp
  have ginj : Function.Injective g := by
    intro σ τ h
    apply Subtype.ext
    apply AlgEquiv.coe_ringEquiv_injective
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := S)
    intro s
    have hh := DFunLike.congr_fun h (i (j s))
    rw [hg, hg, completedAction_source, completedAction_source] at hh
    change σ.val (algebraMap S L s) = τ.val (algebraMap S L s)
    simpa only [algebraMap_galRestrict_apply] using
      congrArg (algebraMap S L) (hj (hi hh))
  have gsurj : Function.Surjective g := by
    intro β
    let σ := (β.restrictScalars F).restrictNormal L
    let γ := galRestrict R F L S σ
    have hβ (s : S) : β (i (j s)) = i (j (γ s)) := by
      rw [← hiL, ← hiL, algebraMap_galRestrict_apply]
      exact (AlgEquiv.restrictNormal_commutes (β.restrictScalars F) L (algebraMap S L s)).symm
    have hβA (a : A) : β (i (f a)) = i (f a) := by
      change β (algebraMap A E a) = algebraMap A E a
      rw [IsScalarTower.algebraMap_apply A K E, AlgEquiv.commutes]
    have hs (x : B) : ∃ y : B, i y = β (i x) := by
      have hx : x ∈ Submodule.span A (Set.range j) := by rw [hspan]; trivial
      refine Submodule.span_induction (p := fun x _ ↦ ∃ y : B, i y = β (i x))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨s, rfl⟩
        exact ⟨j (γ s), (hβ s).symm⟩
      · exact ⟨0, by simp⟩
      · rintro x z _ _ ⟨y, hy⟩ ⟨w, hw⟩
        exact ⟨y + w, by simp [hy, hw]⟩
      · rintro a x _ ⟨y, hy⟩
        refine ⟨a • y, ?_⟩
        change i (f a * y) = β (i (f a * x))
        simp only [map_mul, hy, hβA]
    have hP : (maximalIdeal B).comap j = P := by
      rw [show j = (algebraMap U B).comp (algebraMap S U) from rfl,
        ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap]
      exact IsLocalization.AtPrime.under_maximalIdeal U P
    have hstab : P.comap γ.toRingEquiv.toRingHom = P := by
      have hle : P.comap γ.toRingEquiv.toRingHom ≤ P := by
        intro s hsP
        by_contra hnot
        have hunit : IsUnit (j s) := by
          rw [← notMem_maximalIdeal, ← Ideal.mem_comap, hP]
          exact hnot
        obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hunit
        obtain ⟨u, hu⟩ := hs t
        have ht' : j (γ s) * u = 1 := hi <| calc
          i (j (γ s) * u) = β (i (j s * t)) := by simp only [map_mul, hu, hβ]
          _ = i 1 := by rw [ht, map_one, map_one]
        have hunit' := isUnit_iff_exists_inv.mpr ⟨u, ht'⟩
        apply (notMem_maximalIdeal.mpr hunit')
        change γ s ∈ P at hsP
        change γ s ∈ (maximalIdeal B).comap j
        rwa [hP]
      have hcon : (P.comap γ.toRingEquiv.toRingHom).comap (algebraMap R S) =
          P.comap (algebraMap R S) := by
        rw [Ideal.comap_comap, show γ.toRingEquiv.toRingHom.comp (algebraMap R S) =
          algebraMap R S from RingHom.ext γ.commutes]
      exact hle.eq_of_not_lt (fun hlt ↦ (ne_of_lt
        (Ideal.IsIntegral.comap_lt_comap (R := R) hlt)) hcon)
    have hmember : σ ∈ decompositionGroup R S F L P := by
      change γ • P = P
      apply (MulAction.stabilizer (S ≃ₐ[R] S) P).inv_mem_iff.mp
      change γ⁻¹ • P = P
      rw [Ideal.pointwise_smul_eq_comap]
      exact hstab
    let τ : decompositionGroup R S F L P := ⟨σ, hmember⟩
    use τ
    apply AlgEquiv.coe_ringEquiv_injective
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := B)
    intro x
    have hx : x ∈ Submodule.span A (Set.range j) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun x _ ↦ g τ (i x) = β (i x))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩
      rw [hg, completedAction_source, hβ]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ h
      have hgA : g τ (i (f a)) = i (f a) := by
        change (g τ) (algebraMap A E a) = algebraMap A E a
        rw [IsScalarTower.algebraMap_apply A K E, AlgEquiv.commutes]
      change g τ (i (f a * x)) = β (i (f a * x))
      simp only [map_mul, hgA, hβA, h]
  refine ⟨MulEquiv.ofBijective g ⟨ginj, gsurj⟩, ?_⟩
  exact hg
