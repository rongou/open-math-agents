import OMAStatements.S_mo_360590

/- Crux (finite projective dimension).
For every field k, every natural number n, and every ideal I of
R = MvPolynomial (Fin n) k, let m be the kernel of the constant coefficient
map R → k and let S be the localization of R at m. There exists a natural
number a such that the S-module I.map (algebraMap R S) has projective
dimension at most a.
-/

noncomputable section

open CategoryTheory Function
open scoped Pointwise TensorProduct

universe u

private lemma exact_after_regular_quotient {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {x : R} {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g)
    (hf : Injective f) (hg : Surjective g) (hx : IsSMulRegular C x) :
    let S := R ⧸ Ideal.span {x}
    Exact (f.lTensor S) (g.lTensor S) ∧
      Injective (f.lTensor S) ∧ Surjective (g.lTensor S) := by
  intro S
  refine ⟨lTensor_exact S h hg, ?_, LinearMap.lTensor_surjective S hg⟩
  have ez : Exact (0 : A →ₗ[R] A) f := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_eq_bot.mpr hf]
  have q := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last ez h hx
  have hi : Injective (QuotSMulTop.map x f) := by
    rw [LinearMap.exact_iff, map_zero, LinearMap.range_zero] at q
    exact LinearMap.ker_eq_bot.mp q
  intro p q hpq
  apply (QuotSMulTop.equivQuotTensor x A).symm.injective
  apply hi
  apply (QuotSMulTop.equivQuotTensor x B).injective
  have key (t : S ⊗[R] A) :
      QuotSMulTop.equivQuotTensor x B (QuotSMulTop.map x f
        ((QuotSMulTop.equivQuotTensor x A).symm t)) = f.lTensor S t := by
    have e := LinearMap.congr_fun (QuotSMulTop.equivQuotTensor_naturality x f)
      ((QuotSMulTop.equivQuotTensor x A).symm t)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using e
  rwa [key, key]

private lemma pd_after_regular_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : R) (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hr : IsSMulRegular R x) (hx : IsSMulRegular M x) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x})
      ((R ⧸ Ideal.span {x}) ⊗[R] M)) n := by
  let S := R ⧸ Ideal.span {x}
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    have : Module.Projective R M := M.projective_of_module_projective
    apply (projective_iff_hasProjectiveDimensionLE_zero _).mp
    exact ModuleCat.projective_of_categoryTheory_projective _
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    let T := g.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hg
    have hP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    have hK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker g)) n :=
      (hT.hasProjectiveDimensionLT_X₃_iff n hP).mp inferInstance
    let f := (LinearMap.ker g).subtype
    have hf : Injective f := (LinearMap.ker g).injective_subtype
    have h : Exact f g := by
      rw [LinearMap.exact_iff]
      exact (LinearMap.ker g).range_subtype.symm
    have ⟨hex, hinj, hsurj⟩ := exact_after_regular_quotient h hf hg hx
    let f' := f.baseChange S
    let g' := g.baseChange S
    have hbase : Exact f' g' ∧ Injective f' ∧ Surjective g' := by
      simpa only [f', g', LinearMap.baseChange_eq_ltensor] using
        And.intro hex (And.intro hinj hsurj)
    have zero : g'.comp f' = 0 := hbase.1.linearMap_comp_eq_zero
    let T' := ModuleCat.shortComplexOfCompEqZero f' g' zero
    have hT' : T'.ShortExact :=
      ModuleCat.shortComplex_shortExact T' hbase.1 hbase.2.1 hbase.2.2
    have hP' : Projective T'.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    have hFP : IsSMulRegular P x :=
      ((TensorProduct.rid R P).isSMulRegular_congr x).mp (hr.lTensor P)
    exact (hT'.hasProjectiveDimensionLT_X₃_iff n hP').mpr
      (ih (ModuleCat.of R (LinearMap.ker g)) (hFP.submodule _ _))

private lemma pd_image_after_regular_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (x : I) (n : ℕ) (hr : IsSMulRegular R (x : R))
    (coord : I →ₗ[R] R ⧸ I) (hcoord : coord x = 1)
    [HasProjectiveDimensionLE (ModuleCat.of R I) n] :
    let K := Ideal.span ({(x : R)} : Set R)
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ K) (I.map (Ideal.Quotient.mk K))) n := by
  intro K
  let S := R ⧸ K
  let q := Ideal.Quotient.mk K
  let J := I.map q
  let T := S ⊗[R] I
  let g : I →ₗ[R] J :=
    { toFun := fun t ↦ ⟨q t, Ideal.mem_map_of_mem q t.property⟩
      map_add' := fun t v ↦ Subtype.ext (map_add q (t : R) (v : R))
      map_smul' := fun a t ↦ Subtype.ext (map_mul q a (t : R)) }
  have hg : Surjective g := by
    intro y
    obtain ⟨t, ht, he⟩ := (Ideal.mem_map_iff_of_surjective q
      Ideal.Quotient.mk_surjective).mp y.property
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  let G : T →ₗ[S] J :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S (I →ₗ[R] J) g)
  have hG (s : S) (t : I) : G (s ⊗ₜ[R] t) = s • g t := rfl
  let i : I →ₗ[R] T := TensorProduct.mk R S I 1
  let j : R →ₗ[R] T := LinearMap.toSpanSingleton R T (i x)
  have hj : (I : Submodule R R) ≤ LinearMap.ker j := by
    intro a ha
    change a • ((1 : S) ⊗ₜ[R] x) = 0
    have e : a • x = (x : R) • (⟨a, ha⟩ : I) :=
      Subtype.ext (mul_comm a (x : R))
    have hx0 : (x : R) • (1 : S) = 0 := by
      change q x * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, e, ← TensorProduct.smul_tmul, hx0,
      TensorProduct.zero_tmul]
  let σ := (I : Submodule R R).liftQ j hj
  have hσ (a : R) : σ (Ideal.Quotient.mk I a) = j a := rfl
  let f : I →ₗ[R] T := i - σ.comp coord
  have hfg : LinearMap.ker g ≤ LinearMap.ker f := by
    intro t ht
    have ht' : (t : R) ∈ K :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (LinearMap.mem_ker.mp ht))
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ht'
    have e : t = a • x := Subtype.ext (ha.trans (mul_comm _ _))
    rw [LinearMap.mem_ker, e]
    change i (a • x) - σ (coord (a • x)) = 0
    rw [map_smul, map_smul, hcoord]
    change a • i x - σ (Ideal.Quotient.mk I a * 1) = 0
    rw [mul_one, hσ]
    exact sub_self _
  let F₀ : J →ₗ[R] T := ((LinearMap.ker g).liftQ f hfg).comp
    (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hF (t : I) : F₀ (g t) = f t := by
    simp [F₀, LinearMap.quotKerEquivOfSurjective_symm_apply]
  let F : J →ₗ[S] T :=
    (LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := S)
      Ideal.Quotient.mk_surjective) F₀
  have hgx : g x = 0 := by
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hGs (z : R ⧸ I) : G (σ z) = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ]
    change G (a • i x) = 0
    change G.restrictScalars R (a • i x) = 0
    rw [map_smul]
    change a • G ((1 : S) ⊗ₜ[R] x) = 0
    rw [hG, hgx, smul_zero, smul_zero]
  have hret : G.comp F = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨t, rfl⟩ := hg y
    change G (F₀ (g t)) = g t
    rw [hF]
    change G (i t - σ (coord t)) = g t
    rw [map_sub, hGs, sub_zero]
    change G ((1 : S) ⊗ₜ[R] t) = g t
    rw [hG, one_smul]
  have hT : HasProjectiveDimensionLE (ModuleCat.of S T) n :=
    pd_after_regular_quotient (x : R) n (ModuleCat.of R I) hr (hr.submodule I _)
  exact (show Retract (ModuleCat.of S J) (ModuleCat.of S T) from
    ⟨ModuleCat.ofHom F, ModuleCat.ofHom G, ModuleCat.hom_ext hret⟩).hasProjectiveDimensionLT (n + 1)

private lemma residue_tensor_injective_of_socle {R : Type u} [CommRing R] [IsLocalRing R]
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [Module.Flat R A] (ι : IsLocalRing.ResidueField R →ₗ[R] R) (hι : Injective ι)
    (f : A →ₗ[R] B) (hf : Injective f) :
    Injective (f.lTensor (IsLocalRing.ResidueField R)) := by
  let k := IsLocalRing.ResidueField R
  have hleft : Injective (ι.rTensor A) := Module.Flat.rTensor_preserves_injective_linearMap ι hι
  have hbottom : Injective (f.lTensor R) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  intro a b hab
  apply hleft
  apply hbottom
  have hc : (f.lTensor R).comp (ι.rTensor A) = (ι.rTensor B).comp (f.lTensor k) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  change ((f.lTensor R).comp (ι.rTensor A)) a = ((f.lTensor R).comp (ι.rTensor A)) b
  rw [hc]
  exact congrArg (ι.rTensor B) hab

private lemma residue_embeds_of_associated {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (h : IsAssociatedPrime (IsLocalRing.maximalIdeal R) R) :
    ∃ ι : IsLocalRing.ResidueField R →ₗ[R] R, Injective ι := by
  obtain ⟨_, a, ha⟩ := isAssociatedPrime_iff.mp h
  let f := LinearMap.toSpanSingleton R R a
  have hker : LinearMap.ker f = (IsLocalRing.maximalIdeal R : Submodule R R) := by
    ext b
    rw [ha, Submodule.mem_colon_singleton, Submodule.mem_bot, LinearMap.mem_ker]
    rfl
  refine ⟨(IsLocalRing.maximalIdeal R : Submodule R R).liftQ f hker.ge, ?_⟩
  exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ f hker.symm)

private lemma free_of_pd_of_socle {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (ι : IsLocalRing.ResidueField R →ₗ[R] R) (hι : Injective ι)
    (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M] [HasProjectiveDimensionLE M n] :
    Module.Free R M := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    have : Module.Projective R M := M.projective_of_module_projective
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    let T := g.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hg
    have hP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    have hK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker g)) n :=
      (hT.hasProjectiveDimensionLT_X₃_iff n hP).mp inferInstance
    have : Module.Free R (LinearMap.ker g) := ih (ModuleCat.of R (LinearMap.ker g))
    let f := (LinearMap.ker g).subtype
    have h : Exact f g := by
      rw [LinearMap.exact_iff]
      exact (LinearMap.ker g).range_subtype.symm
    exact Module.free_of_lTensor_residueField_injective f g hg h
      (residue_tensor_injective_of_socle ι hι f (LinearMap.ker g).injective_subtype)

private lemma finrank_of_shortExact_free {R : Type u} [CommRing R] [Nontrivial R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module.Free R A] [Module.Free R C]
    [Module.Finite R A] [Module.Finite R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g) (hf : Injective f)
    (hg : Surjective g) :
    Module.finrank R B = Module.finrank R A + Module.finrank R C := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g (LinearMap.id : C →ₗ[R] C) hg
  have hs' (c : C) : g (s c) = c := LinearMap.congr_fun hs c
  have hgf (a : A) : g (f a) = 0 := h.apply_apply_eq_zero a
  have hi : Injective (f.coprod s) := by
    intro a b hab
    have hab' : a.2 = b.2 := by
      simpa only [LinearMap.coprod_apply, map_add, hgf, hs', zero_add] using congrArg g hab
    have hab'' : a.1 = b.1 := by
      apply hf
      simpa only [LinearMap.coprod_apply, hab', add_left_inj] using hab
    exact Prod.ext hab'' hab'
  have hsurj : Surjective (f.coprod s) := by
    intro b
    have hz : g (b - s (g b)) = 0 := by rw [map_sub, hs', sub_self]
    obtain ⟨a, ha⟩ := (h _).mp hz
    exact ⟨(a, g b), by rw [LinearMap.coprod_apply]; dsimp; rw [ha, sub_add_cancel]⟩
  rw [← (LinearEquiv.ofBijective (f.coprod s) ⟨hi, hsurj⟩).finrank_eq, Module.finrank_prod]

private lemma associated_atPrime {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (hp : IsAssociatedPrime p R) :
    IsAssociatedPrime (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) := by
  apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    p.primeCompl (Algebra.linearMap R (Localization.AtPrime p))
  rw [AssociatedPrimes.mem_iff]
  change IsAssociatedPrime ((IsLocalRing.maximalIdeal (Localization p.primeCompl)).under R) R
  rw [Localization.AtPrime.under_maximalIdeal]
  exact hp

private lemma free_localized_at_associated {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hp : IsAssociatedPrime p R)
    (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M] [HasProjectiveDimensionLE M n] :
    Module.Free (Localization.AtPrime p) (M.localizedModule p.primeCompl) := by
  let S := p.primeCompl
  let Rₚ := Localization.AtPrime p
  have hfinite : Module.Finite Rₚ (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  have hpd := M.localizedModule_hasProjectiveDimensionLE n S
  obtain ⟨ι, hι⟩ := residue_embeds_of_associated (associated_atPrime p hp)
  exact free_of_pd_of_socle ι hι n (M.localizedModule S)

private lemma constant_rank_at_associated {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    [HasProjectiveDimensionLE M n] :
    ∃ r : ℕ, ∀ (p : Ideal R) [p.IsPrime], IsAssociatedPrime p R →
      Module.finrank (Localization.AtPrime p) (M.localizedModule p.primeCompl) = r := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    have : Module.Projective R M := M.projective_of_module_projective
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    refine ⟨Module.finrank R M, fun p _ _ ↦ ?_⟩
    exact Module.finrank_of_isLocalizedModule_of_free (Localization.AtPrime p)
      p.primeCompl (M.localizedModuleMkLinearMap p.primeCompl)
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    let T := g.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hg
    have hP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    let K := ModuleCat.of R (LinearMap.ker g)
    have hK : HasProjectiveDimensionLE K n :=
      (hT.hasProjectiveDimensionLT_X₃_iff n hP).mp inferInstance
    obtain ⟨r, hr⟩ := ih K
    refine ⟨Module.finrank R P - r, fun p _ hp ↦ ?_⟩
    let S := p.primeCompl
    let Rₚ := Localization.AtPrime p
    let T' := T.map (ModuleCat.localizedModuleFunctor S)
    have hT' : T'.ShortExact := hT.map_of_exact (ModuleCat.localizedModuleFunctor S)
    have hA : Module.Free Rₚ T'.X₁ := free_localized_at_associated p hp n K
    have hC : Module.Free Rₚ T'.X₃ := free_localized_at_associated p hp (n + 1) M
    have := ModuleCat.localizedModule_isLocalizedModule K S
    have hfA : Module.Finite Rₚ (K.localizedModule S) :=
      Module.Finite.of_isLocalizedModule S (K.localizedModuleMkLinearMap S)
    have hfC : Module.Finite Rₚ (M.localizedModule S) :=
      Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    have hfA' : Module.Finite Rₚ T'.X₁ := hfA
    have hfC' : Module.Finite Rₚ T'.X₃ := hfC
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T').mp hT'.exact
    have hdim := finrank_of_shortExact_free (f := T'.f.hom) (g := T'.g.hom)
      hex hT'.moduleCat_injective_f hT'.moduleCat_surjective_g
    change Module.finrank Rₚ ((ModuleCat.of R P).localizedModule S) =
      Module.finrank Rₚ (K.localizedModule S) + Module.finrank Rₚ (M.localizedModule S) at hdim
    have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of R P) S
    have hdimP : Module.finrank Rₚ ((ModuleCat.of R P).localizedModule S) =
        Module.finrank R P :=
      Module.finrank_of_isLocalizedModule_of_free Rₚ S
        ((ModuleCat.of R P).localizedModuleMkLinearMap S)
    rw [hdimP, hr p hp] at hdim
    change Module.finrank Rₚ (M.localizedModule S) = Module.finrank R P - r
    omega

private lemma ideal_contains_regular_of_pd {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (I : Ideal R) (hne : I ≠ ⊥) (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R I) n] :
    ∃ x : I, IsSMulRegular R (x : R) := by
  let M := ModuleCat.of R I
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨r, hr⟩ := constant_rank_at_associated n M
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R I
  have hqI : IsAssociatedPrime q I := hq
  have : q.IsPrime := hqI.isPrime
  have hqR : IsAssociatedPrime q R := hqI.map_of_injective I.subtype I.injective_subtype
  let Rq := Localization.AtPrime q
  let Mq := M.localizedModule q.primeCompl
  have hFq : Module.Free Rq Mq := free_localized_at_associated q hqR n M
  have := ModuleCat.localizedModule_isLocalizedModule M q.primeCompl
  have hfq : Module.Finite Rq Mq :=
    Module.Finite.of_isLocalizedModule q.primeCompl (M.localizedModuleMkLinearMap q.primeCompl)
  have hq' : IsLocalRing.maximalIdeal Rq ∈ associatedPrimes Rq Mq := by
    apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      q.primeCompl (M.localizedModuleMkLinearMap q.primeCompl)
    change ((IsLocalRing.maximalIdeal (Localization q.primeCompl)).under R) ∈
      associatedPrimes R I
    rwa [Localization.AtPrime.under_maximalIdeal]
  have hrpos : 0 < r := by
    rw [← hr q hqR]
    apply (Module.finrank_pos_iff_of_free Rq Mq).mpr
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    rw [associatedPrimes.eq_empty_of_subsingleton] at hq'
    exact hq'
  have avoid (p : Ideal R) (hp : IsAssociatedPrime p R) : ¬ I ≤ p := by
    intro hIp
    have : p.IsPrime := hp.isPrime
    let S := p.primeCompl
    let Rp := Localization.AtPrime p
    let Mp := M.localizedModule S
    let loc := M.localizedModuleMkLinearMap S
    let α := Algebra.linearMap R Rp
    have : IsLocalizedModule S loc := ModuleCat.localizedModule_isLocalizedModule M S
    let f : Mp →ₗ[Rp] Rp := IsLocalizedModule.mapExtendScalars S loc α Rp I.subtype
    have hf : Injective f := IsLocalizedModule.map_injective S loc α I.subtype I.injective_subtype
    have hf' (y : Mp) : f y ∈ IsLocalRing.maximalIdeal Rp := by
      obtain ⟨⟨t, s⟩, hs⟩ := IsLocalizedModule.surj S loc y
      apply (IsLocalization.smul_mem_iff (s := s)).mp
      change (s : R) • f y ∈ IsLocalRing.maximalIdeal Rp
      rw [← LinearMap.map_smul_of_tower f (s : R) y]
      change (s : R) • y = loc t at hs
      rw [hs]
      change IsLocalizedModule.map S loc α I.subtype (loc t) ∈ IsLocalRing.maximalIdeal Rp
      rw [IsLocalizedModule.map_apply]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rp p (t : R)).mpr (hIp t.property)
    have hF : Module.Free Rp Mp := free_localized_at_associated p hp n M
    have hfinite : Module.Finite Rp Mp := Module.Finite.of_isLocalizedModule S loc
    have hn : Nontrivial Mp := Module.nontrivial_of_finrank_pos
      (show 0 < Module.finrank Rp Mp from (hr p hp).symm ▸ hrpos)
    obtain ⟨s, hs⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).mpr
      (by
        obtain ⟨ι, hι⟩ := residue_embeds_of_associated (associated_atPrime p hp)
        exact residue_tensor_injective_of_socle ι hι f hf)
    have zero (y : Mp) : y = 0 := by
      have hy : s (f y) = y := LinearMap.congr_fun hs y
      have hy' : f y * f (s 1) = f y := by
        calc
          f y * f (s 1) = f (f y • s 1) := (map_smul f _ _).symm
          _ = f (s (f y * 1)) := congrArg f (map_smul s _ _).symm
          _ = f y := by rw [mul_one, hy]
      have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (f (s 1))
        ((IsLocalRing.mem_maximalIdeal _).mp (hf' (s 1)))
      apply hf
      rw [map_zero]
      apply hu.isRegular.right
      change f y * (1 - f (s 1)) = 0 * (1 - f (s 1))
      rw [mul_sub, mul_one, hy', sub_self, zero_mul]
    exact (not_subsingleton_iff_nontrivial.mpr hn) ⟨fun a b ↦ (zero a).trans (zero b).symm⟩
  by_contra! h
  have hsub : (I : Set R) ⊆ (nonZeroDivisors R : Set R)ᶜ := by
    intro x hx hreg
    exact h ⟨x, hx⟩ (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hsub
  obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime_finite
    (associatedPrimes.finite R R) (f := id) 0 0
    (fun _ hp _ _ ↦ (AssociatedPrimes.mem_iff.mp hp).isPrime)).mp hsub
  exact avoid p hp hIp

private lemma coord_zero_on_square {R : Type u} [CommRing R] (I : Ideal R)
    (c : I →ₗ[R] R ⧸ I) (x : I) (hx : (x : R) ∈ I * I) : c x = 0 := by
  let J : Ideal R := (LinearMap.ker c).map I.subtype
  have hJ : I * I ≤ J := Ideal.mul_le.mpr fun a ha b hb ↦ by
    have hc : a • (⟨b, hb⟩ : I) ∈ LinearMap.ker c := by
      rw [LinearMap.mem_ker, map_smul]
      change Ideal.Quotient.mk I a * _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    exact ⟨_, hc, rfl⟩
  obtain ⟨y, hy, he⟩ := hJ hx
  exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker c from Subtype.ext he ▸ hy)

private lemma regular_replacement {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) (a : I)
    (c : I →ₗ[R] R ⧸ I) (hc : c a = 1) (hy : ∃ y : I, IsSMulRegular R (y : R)) :
    ∃ x : I, IsSMulRegular R (x : R) ∧ (x : R) - a ∈ I * I := by
  let m := IsLocalRing.maximalIdeal R
  let A := Ideal.span ({(a : R)} : Set R)
  let J := A ⊔ I * I
  let W := m * A ⊔ I * I
  have hIm : I ≤ m := IsLocalRing.le_maximalIdeal hI
  have haA : (a : R) ∈ A := Ideal.subset_span (Set.mem_singleton _)
  have haW : (a : R) ∉ W := by
    intro h
    obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp h
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_mul_span_singleton.mp hz
    let wI : I := ⟨w, Ideal.mul_le_left hw⟩
    have e : b • a + wI = a := Subtype.ext he
    have et := congrArg c e
    rw [map_add, map_smul, hc, coord_zero_on_square I c wI hw, add_zero] at et
    change Ideal.Quotient.mk I b * 1 = 1 at et
    rw [mul_one, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at et
    have h1 : (1 : R) ∈ m := by
      convert m.sub_mem hb (hIm et) using 1 <;> abel
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (m.eq_top_of_isUnit_mem h1 isUnit_one)
  have hx : ∃ x ∈ J, x ∉ W ∧ IsSMulRegular R x := by
    by_contra! hn
    let ps := associatedPrimes R R
    have hsub : (J : Set R) ⊆ ⋃ p ∈ insert W ps, (p : Set R) := by
      intro x hx
      by_cases hw : x ∈ W
      · exact Set.mem_iUnion₂_of_mem (Set.mem_insert _ _) hw
      · have hn' : x ∈ (nonZeroDivisors R : Set R)ᶜ :=
          fun hx' ↦ hn x hx hw (isRegular_iff_mem_nonZeroDivisors.mpr hx').left
        rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hn'
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hn'
        exact Set.mem_iUnion₂_of_mem (Set.mem_insert_of_mem _ hp) hxp
    obtain ⟨p, hp, hJp⟩ := (Ideal.subset_union_prime_finite
      ((associatedPrimes.finite R R).insert W) (f := id) W W
      (fun p hp hpW _ ↦ (AssociatedPrimes.mem_iff.mp ((Set.mem_insert_iff.mp hp).resolve_left hpW)).isPrime)).mp hsub
    rcases Set.mem_insert_iff.mp hp with hpW | hp'
    · exact haW (hpW ▸ hJp (Submodule.mem_sup_left haA))
    · obtain ⟨y, hy⟩ := hy
      have hyp := hJp (Submodule.mem_sup_right (Ideal.mul_mem_mul y.property y.property))
      have hy' := ((AssociatedPrimes.mem_iff.mp hp').isPrime.mem_or_mem hyp).elim id id
      have hz : (y : R) ∈ (nonZeroDivisors R : Set R)ᶜ := by
        rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
        exact Set.mem_iUnion₂_of_mem hp' hy'
      exact hz (isRegular_iff_mem_nonZeroDivisors.mp
        ⟨hy, fun a b e ↦ hy (by
          change (y : R) * a = (y : R) * b
          rw [mul_comm (y : R) a, mul_comm (y : R) b]
          exact e)⟩)
  obtain ⟨x, hxJ, hxW, hxreg⟩ := hx
  obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp hxJ
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hz
  have e : x = b * (a : R) + w := by rw [← he, hb, mul_comm b (a : R)]
  have bunit : IsUnit b := by
    by_contra hb'
    have hbm : b ∈ m := (IsLocalRing.mem_maximalIdeal _).mpr hb'
    apply hxW
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mul_mem_mul hbm haA))
      (Submodule.mem_sup_right hw)
  obtain ⟨u, rfl⟩ := bunit
  let x' : R := (↑u⁻¹ : R) * x
  have hdiff : x' - a ∈ I * I := by
    have e' : x' - ↑a = (↑u⁻¹ : R) * w := by
      change (↑u⁻¹ : R) * x - ↑a = _
      rw [e, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
      abel
    rw [e']
    exact (I * I).mul_mem_left _ hw
  have hx'I : x' ∈ I := by
    convert I.add_mem (Ideal.mul_le_left hdiff) a.property using 1 <;> abel
  refine ⟨⟨x', hx'I⟩, ?_, hdiff⟩
  intro b d hbd
  apply hxreg
  apply (Units.isUnit u⁻¹).isRegular.left
  change ↑u⁻¹ * (x * b) = ↑u⁻¹ * (x * d)
  change (↑u⁻¹ * x) * b = (↑u⁻¹ * x) * d at hbd
  simpa only [mul_assoc] using hbd

private def idealQuotientLinearMap {R : Type u} [CommRing R] (I K : Ideal R) :
    I →ₗ[R] I.map (Ideal.Quotient.mk K) where
  toFun t := ⟨Ideal.Quotient.mk K t, Ideal.mem_map_of_mem _ t.property⟩
  map_add' t v := Subtype.ext (map_add (Ideal.Quotient.mk K) (t : R) (v : R))
  map_smul' a t := Subtype.ext (map_mul (Ideal.Quotient.mk K) a (t : R))

private lemma idealQuotientLinearMap_surjective {R : Type u} [CommRing R]
    (I K : Ideal R) : Surjective (idealQuotientLinearMap I K) := by
  intro y
  obtain ⟨t, ht, he⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective).mp y.property
  exact ⟨⟨t, ht⟩, Subtype.ext he⟩

private lemma descend_coord {R : Type u} [CommRing R] (I K : Ideal R) (hle : K ≤ I)
    (c : I →ₗ[R] R ⧸ I) (hc : ∀ t : I, (t : R) ∈ K → c t = 0) :
    let Q := R ⧸ K
    let J := I.map (Ideal.Quotient.mk K)
    ∃ c' : J →ₗ[Q] Q ⧸ J, ∀ t : I,
      c' (idealQuotientLinearMap I K t) =
        (DoubleQuot.quotQuotEquivQuotOfLE hle).symm (c t) := by
  intro Q J
  let g := idealQuotientLinearMap I K
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ R hle
  have hker : LinearMap.ker g ≤ LinearMap.ker c := by
    intro t ht
    apply LinearMap.mem_ker.mpr
    apply hc
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg Subtype.val (LinearMap.mem_ker.mp ht)
  let c₀ : J →ₗ[R] Q ⧸ J := e.symm.toLinearMap.comp
    (((LinearMap.ker g).liftQ c hker).comp
      (g.quotKerEquivOfSurjective (idealQuotientLinearMap_surjective I K)).symm.toLinearMap)
  let c' : J →ₗ[Q] Q ⧸ J :=
    (LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := Q)
      Ideal.Quotient.mk_surjective) c₀
  refine ⟨c', fun t ↦ ?_⟩
  change c₀ (g t) = e.symm (c t)
  change e.symm (((LinearMap.ker g).liftQ c hker)
    ((g.quotKerEquivOfSurjective (idealQuotientLinearMap_surjective I K)).symm (g t))) = e.symm (c t)
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

private lemma ideal_smul_self_top {R : Type u} [CommRing R] (J : Ideal R) :
    J • (⊤ : Submodule R R) = (J : Submodule R R) := Ideal.mul_top J

private def quotient_smul_equiv {R : Type u} [CommRing R] (x : R) :
    QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} :=
  Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, ideal_smul_self_top])

private lemma replace_head_of_regular {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (a x : R) (fs : List R) (I : Ideal R)
    (ha : Ideal.ofList (a :: fs) = I) (hx : Ideal.ofList (x :: fs) = I)
    (hI : I ≠ ⊤) (hax : a - x ∈ I * I)
    (hreg : RingTheory.Sequence.IsRegular R (x :: fs)) :
    RingTheory.Sequence.IsRegular R (a :: fs) := by
  let J := Ideal.ofList fs
  let K := Ideal.span ({x} : Set R)
  let q := Ideal.Quotient.mk J
  have hJK : K ⊔ J = I := (Ideal.ofList_cons x fs).symm.trans hx
  have hprod : I * I ≤ I * K ⊔ J := by
    calc
      I * I = I * (K ⊔ J) := congrArg (I * ·) hJK.symm
      _ = I * K ⊔ I * J := Ideal.mul_sup I K J
      _ ≤ _ := sup_le_sup_left Ideal.mul_le_right _
  obtain ⟨t, ht, v, hv, he⟩ := Submodule.mem_sup.mp (hprod hax)
  obtain ⟨d, hd, hdt⟩ := Ideal.mem_mul_span_singleton.mp ht
  have eq : q a = q (1 + d) * q x := by
    have h : a = (1 + d) * x + v := by
      linear_combination -he - hdt
    rw [h, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero]
  have hu : IsUnit (q (1 + d)) := by
    have hdm := (IsLocalRing.le_maximalIdeal hI) hd
    have hneg := (IsLocalRing.mem_maximalIdeal (-d)).mp
      ((IsLocalRing.maximalIdeal R).neg_mem hdm)
    exact (show IsUnit (1 + d) by
      simpa only [sub_neg_eq_add] using
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-d) hneg).map q
  have hp (b : R) : List.Perm (b :: fs) (fs ++ [b]) :=
    List.perm_append_comm (l₁ := [b]) (l₂ := fs)
  have hw := (IsLocalRing.isRegular_of_perm hreg (hp x)).toIsWeaklyRegular
  obtain ⟨htail, hxlast⟩ := (RingTheory.Sequence.isWeaklyRegular_append_iff R fs [x]).mp hw
  let e : (R ⧸ (J • (⊤ : Submodule R R))) ≃ₗ[R] R ⧸ J :=
    Submodule.quotEquivOfEq _ _ (ideal_smul_self_top J)
  have hxq : IsSMulRegular (R ⧸ J) x := (e.isSMulRegular_congr x).mp
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ x).mp hxlast)
  have haq : IsSMulRegular (R ⧸ J) a := by
    intro b c hbc
    apply hxq
    apply hu.isRegular.left
    change q (1 + d) * (q x * b) = q (1 + d) * (q x * c)
    change q a * b = q a * c at hbc
    simpa only [eq, mul_assoc] using hbc
  have hweak : RingTheory.Sequence.IsWeaklyRegular R (fs ++ [a]) :=
    (RingTheory.Sequence.isWeaklyRegular_append_iff R fs [a]).mpr
      ⟨htail, (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ a).mpr
        ((e.isSMulRegular_congr a).mpr haq)⟩
  apply IsLocalRing.isRegular_of_perm _ (hp a).symm
  refine ⟨hweak, ?_⟩
  rw [ideal_smul_self_top, Ideal.ofList_append, Ideal.ofList_singleton, sup_comm,
    ← Ideal.ofList_cons, ha]
  exact Ne.symm hI

private lemma ofList_get_mem {R : Type u} [CommRing R] (fs : List R) (i : Fin fs.length) :
    fs.get i ∈ Ideal.ofList fs := Ideal.subset_span (List.get_mem fs i)

private lemma regular_of_list_coordinates (r : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (I : Ideal R) (n : ℕ) [HasProjectiveDimensionLE (ModuleCat.of R I) n]
      (fs : List R) (_ : fs.length = r), I ≠ ⊤ →
      ∀ (hgen : Ideal.ofList fs = I),
      (∀ i : Fin fs.length, ∃ c : I →ₗ[R] R ⧸ I, ∀ j : Fin fs.length,
        c ⟨fs.get j, hgen ▸ ofList_get_mem fs j⟩ = if j = i then 1 else 0) →
      RingTheory.Sequence.IsRegular R fs := by
  induction r with
  | zero =>
    intro R _ _ _ I n _ fs hlen _ _ _
    obtain rfl := List.length_eq_zero_iff.mp hlen
    exact RingTheory.Sequence.IsRegular.nil R R
  | succ r ih =>
    intro R _ _ _ I n hpd fs hlen hI hgen hc
    cases fs with
    | nil => simp at hlen
    | cons a fs =>
      let aI : I := ⟨a, hgen ▸ ofList_get_mem (a :: fs) 0⟩
      obtain ⟨c, hcoord⟩ := hc 0
      have hca : c aI = 1 := by simpa [aI] using hcoord 0
      have hI0 : I ≠ ⊥ := by
        intro e
        have ha0 : aI = 0 := Subtype.ext (Ideal.mem_bot.mp (e ▸ aI.property))
        have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
        rw [ha0, map_zero] at hca
        exact zero_ne_one hca
      obtain ⟨x, hxreg, hxa⟩ := regular_replacement I hI aI c hca
        (ideal_contains_regular_of_pd I hI0 n)
      let K := Ideal.span ({(x : R)} : Set R)
      let L := Ideal.ofList fs
      let Q := R ⧸ K
      let q := Ideal.Quotient.mk K
      let J := I.map q
      have hK : K ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr x.property)
      have hL : L ≤ I := by
        rw [← hgen, Ideal.ofList_cons]
        exact le_sup_right
      have hax : a - (x : R) ∈ I * I := by
        simpa only [neg_sub] using (I * I).neg_mem hxa
      have hg : Ideal.ofList ((x : R) :: fs) = I := by
        rw [Ideal.ofList_cons]
        refine le_antisymm (sup_le hK hL) ?_
        apply Submodule.le_of_le_smul_of_le_jacobson_bot
          (IsNoetherian.noetherian I) ((IsLocalRing.le_maximalIdeal hI).trans
            (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)))
        change I ≤ (K ⊔ L) ⊔ I * I
        conv_lhs => rw [← hgen, Ideal.ofList_cons]
        refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
        · have ha' : a = (x : R) + (a - (x : R)) := by abel
          rw [ha']
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))))
            (Submodule.mem_sup_right hax)
        · exact le_sup_right.trans le_sup_left
      have hKtop : K ≠ ⊤ := fun e ↦ hI (top_unique (e ▸ hK))
      have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hKtop
      have : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
      have hJ : J ≠ ⊤ := by
        intro e
        apply hI
        have he := Ideal.comap_map_mk hK
        change Ideal.comap q J = I at he
        rw [← he, e, Ideal.comap_top]
      have hg' : Ideal.ofList (fs.map q) = J := by
        change Ideal.ofList (fs.map q) = I.map q
        rw [← hg, Ideal.map_ofList, List.map_cons, Ideal.ofList_cons]
        have hqx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hqx, Ideal.span_singleton_zero, bot_sup_eq]
      have he (c : I →ₗ[R] R ⧸ I) : c x = c aI := by
        have e := coord_zero_on_square I c (x - aI) hxa
        rwa [map_sub, sub_eq_zero] at e
      have hpd' : HasProjectiveDimensionLE (ModuleCat.of Q J) n :=
        pd_image_after_regular_quotient I x n hxreg c ((he c).trans hca)
      have hlen' : (fs.map q).length = r := by
        rw [List.length_map]
        exact Nat.succ.inj hlen
      have htail := ih J n (fs.map q) hlen' hJ hg' (by
        intro i
        let i₀ : Fin fs.length := i.cast (List.length_map q)
        obtain ⟨ci, hci⟩ := hc i₀.succ
        have hci0 : ci x = 0 := by
          rw [he]
          have hi : (0 : Fin (a :: fs).length) ≠ i₀.succ := (Fin.succ_ne_zero _).symm
          simpa [aI, hi] using hci 0
        obtain ⟨c', hc'⟩ := descend_coord I K hK ci (by
          intro t ht
          obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ht
          have htb : t = b • x := Subtype.ext (hb.trans (mul_comm _ _))
          rw [htb, map_smul, hci0, smul_zero])
        refine ⟨c', fun j ↦ ?_⟩
        let j₀ : Fin fs.length := j.cast (List.length_map q)
        have h := hc' ⟨(a :: fs).get j₀.succ, hgen ▸ ofList_get_mem (a :: fs) j₀.succ⟩
        have hval : idealQuotientLinearMap I K
            ⟨(a :: fs).get j₀.succ, hgen ▸ ofList_get_mem (a :: fs) j₀.succ⟩ =
            (⟨(fs.map q).get j, hg' ▸ ofList_get_mem (fs.map q) j⟩ : J) := by
          apply Subtype.ext
          simp [idealQuotientLinearMap, j₀, q]
        rw [hval, hci] at h
        rw [h]
        by_cases e : j = i
        · subst j
          simp [i₀, j₀]
        · have e' : j₀.succ ≠ i₀.succ := by
            intro h
            apply e
            have h' := Fin.succ_injective fs.length h
            exact Fin.ext (congrArg (fun x : Fin fs.length ↦ x.val) h')
          rw [if_neg e', if_neg e, map_zero])
      have e : QuotSMulTop (x : R) R ≃ₗ[Q] Q :=
        (quotient_smul_equiv (x : R)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      have hreg : RingTheory.Sequence.IsRegular R ((x : R) :: fs) :=
        (RingTheory.Sequence.isRegular_cons_iff' R _ _).mpr
          ⟨hxreg, (e.isRegular_congr _).mpr htail⟩
      exact replace_head_of_regular a x fs I hgen hg hI hax hreg

private lemma component_mul_homogeneous {k : Type u} [Field k] {n : ℕ}
    (p f : MvPolynomial (Fin n) k) (i d : ℕ) (hf : f.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent (i + d) (p * f) =
      MvPolynomial.homogeneousComponent i p * f := by
  classical
  let c := fun j ↦ MvPolynomial.homogeneousComponent j p
  have hre := MvPolynomial.sum_homogeneousComponent p
  calc
    _ = MvPolynomial.homogeneousComponent (i + d)
        ((∑ j ∈ Finset.range (p.totalDegree + 1), c j) * f) :=
      congrArg (fun a ↦ MvPolynomial.homogeneousComponent (i + d) (a * f)) hre.symm
    _ = _ := by
      rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
      · exact MvPolynomial.homogeneousComponent_eq_self
          ((MvPolynomial.homogeneousComponent_isHomogeneous i p).mul hf)
      · intro j _ hji
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.homogeneousComponent_isHomogeneous j p).mul hf), if_neg]
        exact fun h ↦ hji (Nat.add_right_cancel h).symm
      · intro hi
        have hi' : p.totalDegree < i := by simpa using hi
        change MvPolynomial.homogeneousComponent (i + d)
          (MvPolynomial.homogeneousComponent i p * f) = 0
        rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hi', zero_mul, map_zero]

private lemma component_mul_homogeneous_below {k : Type u} [Field k] {n : ℕ}
    (p f : MvPolynomial (Fin n) k) (i d : ℕ) (hf : f.IsHomogeneous d) (hi : i < d) :
    MvPolynomial.homogeneousComponent i (p * f) = 0 := by
  let c := fun j ↦ MvPolynomial.homogeneousComponent j p
  have hre := MvPolynomial.sum_homogeneousComponent p
  calc
    _ = MvPolynomial.homogeneousComponent i
        ((∑ j ∈ Finset.range (p.totalDegree + 1), c j) * f) :=
      congrArg (fun a ↦ MvPolynomial.homogeneousComponent i (a * f)) hre.symm
    _ = _ := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous j p).mul hf), if_neg]
      omega

private lemma homogeneous_ideal_cancel_constant {k : Type u} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) :
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin n) k) :=
      MvPolynomial.gradedAlgebra
    ∀ (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
      (s p : MvPolynomial (Fin n) k), MvPolynomial.constantCoeff s ≠ 0 →
      s * p ∈ I → p ∈ I := by
  intro hI s p hs hp
  classical
  apply (MvPolynomial.mem_iff_homogeneousComponent_mem hI p).mpr
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let F := Finset.range (s.totalDegree + 1)
    let c := fun j ↦ MvPolynomial.homogeneousComponent j s
    let C := fun j ↦ MvPolynomial.homogeneousComponent i (c j * p)
    have hsum : (∑ j ∈ F, C j) ∈ I := by
      change (∑ j ∈ Finset.range (s.totalDegree + 1),
        MvPolynomial.homogeneousComponent i (c j * p)) ∈ I
      rw [← map_sum, ← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
      exact MvPolynomial.homogeneousComponent_mem_of_mem hI hp i
    have hz : 0 ∈ F := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have htail : (∑ j ∈ F.erase 0, C j) ∈ I := by
      apply Submodule.sum_mem
      intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      change MvPolynomial.homogeneousComponent i (c j * p) ∈ I
      rw [mul_comm]
      have hc := MvPolynomial.homogeneousComponent_isHomogeneous j s
      by_cases hji : j ≤ i
      · rw [← Nat.sub_add_cancel hji, component_mul_homogeneous p (c j) (i - j) j hc]
        exact I.mul_mem_right _ (ih _ (by omega))
      · rw [component_mul_homogeneous_below p (c j) i j hc (by omega)]
        exact I.zero_mem
    have hzero : C 0 ∈ I := by
      rw [← Finset.sum_erase_add _ _ hz] at hsum
      simpa only [add_sub_cancel_left] using I.sub_mem hsum htail
    change MvPolynomial.homogeneousComponent i
      (MvPolynomial.homogeneousComponent 0 s * p) ∈ I at hzero
    rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_C_mul] at hzero
    exact (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hs).map MvPolynomial.C)).mp hzero

private def localize_coord {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] (I : Ideal R) (c : I →ₗ[R] R ⧸ I) :
    let J := I.map (algebraMap R S)
    { c' : J →ₗ[S] S ⧸ J // ∀ x : I,
      c' ⟨algebraMap R S x, Ideal.mem_map_of_mem _ x.property⟩ =
        Ideal.quotientMap J (algebraMap R S) (Ideal.le_comap_map : I ≤ _) (c x) } := by
  intro J
  let a := Algebra.linearMap R S
  have hloc : I.localized' S T a = J := Ideal.localized'_eq_map S T I
  let v := I.toLocalized' S T a
  let w := I.toLocalizedQuotient' S T a
  let e := Submodule.quotEquivOfEq _ _ hloc
  have hw : ∀ y : R ⧸ I,
      e (w y) = Ideal.quotientMap J (algebraMap R S) (Ideal.le_comap_map : I ≤ _) y := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Submodule.quotEquivOfEq_mk _ _ hloc (algebraMap R S y)
  let g := (IsLocalizedModule.map T v w c).extendScalarsOfIsLocalization T S
  let l := Submodule.inclusion (le_of_eq hloc.symm)
  refine ⟨e.toLinearMap.comp (g.comp l), ?_⟩
  intro x
  change e (g (v x)) = _
  rw [show g (v x) = w (c x) from IsLocalizedModule.map_apply T v w c x]
  exact hw (c x)

private lemma pd_flat_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (n : ℕ) (M : ModuleCat.{u} R) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) n := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    have : Module.Projective R M := M.projective_of_module_projective
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      (ModuleCat.projective_of_categoryTheory_projective _)
  | succ n ih =>
    let P := M →₀ R
    let g : P →ₗ[R] M := Finsupp.linearCombination R id
    have hg : Surjective g := by
      intro m
      refine ⟨Finsupp.single m 1, ?_⟩
      change Finsupp.linearCombination R (id : M → M) (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single]
      exact one_smul R m
    let K := LinearMap.ker g
    let f : K →ₗ[R] P := K.subtype
    have hf : Injective f := K.injective_subtype
    have hT := LinearMap.shortExact_shortComplexKer hg
    have hP : Projective (ModuleCat.of R P) := ModuleCat.projective_of_categoryTheory_projective _
    have hK : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hT.hasProjectiveDimensionLT_X₃_iff n hP).mp inferInstance
    let f' := f.baseChange S
    let g' := g.baseChange S
    have he' : Exact f' g' := by
      rw [LinearMap.exact_iff]
      exact Module.Flat.ker_lTensor_eq S S g
    let T' := ModuleCat.shortComplexOfCompEqZero f' g' he'.linearMap_comp_eq_zero
    have hT' : T'.ShortExact := ModuleCat.shortComplex_shortExact T' he'
      (Module.Flat.lTensor_preserves_injective_linearMap f hf) (LinearMap.lTensor_surjective S hg)
    have hP' : Projective T'.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    exact (hT'.hasProjectiveDimensionLT_X₃_iff n hP').mpr (ih (ModuleCat.of R K))

open Polynomial in
private lemma pd_polynomial_succ {R : Type u} [CommRing R] (n : ℕ) (M : ModuleCat.{u} R[X])
    (h : ∀ N : ModuleCat.{u} R, HasProjectiveDimensionLE N n) :
    HasProjectiveDimensionLE M (n + 1) := by
  letI : Module R M := Module.compHom M (algebraMap R R[X])
  letI : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let P := PolynomialModule R M
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M
  let j : M →ₗ[R] P := PolynomialModule.lsingle R 0
  let Xₘ : M →ₗ[R] M := DistribSMul.toLinearMap R M (X : R[X])
  let E : P →ₗ[R[X]] M :=
    ((LinearMap.id : M →ₗ[R] M).liftBaseChange R[X]).comp e.symm.toLinearMap
  let B : P →ₗ[R[X]] P :=
    ((j.comp Xₘ).liftBaseChange R[X]).comp e.symm.toLinearMap
  let D : P →ₗ[R[X]] P := (X : R[X]) • LinearMap.id - B
  let σ := PolynomialModule.single R (M := M)
  have he0 (m : M) : e (1 ⊗ₜ[R] m) = σ 0 m := by
    change (j.liftBaseChange R[X]) (1 ⊗ₜ[R] m) = _
    rw [LinearMap.liftBaseChange_one_tmul]
    rfl
  have hσ (i : ℕ) (m : M) : σ i m = (X : R[X]) ^ i • σ 0 m := by
    simp [σ, X_pow_eq_monomial]
  have hE (i : ℕ) (m : M) : E (σ i m) = (X : R[X]) ^ i • m := by
    rw [hσ, map_smul, ← he0 m]
    simp [E]
  have hB (i : ℕ) (m : M) : B (σ i m) = σ i ((X : R[X]) • m) := by
    rw [hσ i m, map_smul, ← he0 m, hσ i ((X : R[X]) • m)]
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.liftBaseChange_one_tmul]
    rfl
  have hD (i : ℕ) (m : M) : D (σ i m) = σ (i + 1) m - σ i ((X : R[X]) • m) := by
    change (X : R[X]) • σ i m - B (σ i m) = _
    rw [hB, ← monomial_one_one_eq_X]
    rw [show (monomial 1 (1 : R)) • σ i m = σ (i + 1) m by
      simp [σ, Nat.add_comm]]
  have hBD (p : P) (i : ℕ) :
      (D p).coeff (i + 1) = p.coeff i - (X : R[X]) • p.coeff (i + 1) := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add D p q]
      change (D p).coeff (i + 1) + (D q).coeff (i + 1) =
        (p.coeff i + q.coeff i) - (X : R[X]) • (p.coeff (i + 1) + q.coeff (i + 1))
      rw [hp, hq, smul_add, add_sub_add_comm]
    | single j m =>
      change (D (σ j m)).coeff (i + 1) =
        (σ j m).coeff i - (X : R[X]) • (σ j m).coeff (i + 1)
      rw [hD]
      change (σ (j + 1) m).coeff (i + 1) - (σ j ((X : R[X]) • m)).coeff (i + 1) = _
      simp [σ, Finsupp.single_apply, smul_ite]
  have hd : Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    change D p = 0 at hp
    by_contra hn
    have hs : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun e ↦ hn (PolynomialModule.coeff_eq_zero.mp e))
    let i := p.coeff.support.max' hs
    have hi : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    have hz : p.coeff (i + 1) = 0 := Finsupp.notMem_support_iff.mp
      (fun hmem ↦ (Nat.not_succ_le_self i) (Finset.le_max' _ _ hmem))
    have heq := hBD p i
    rw [hp, hz] at heq
    exact hi (by simpa using heq.symm)
  have hEs (i : ℕ) (m : M) : E (σ (i + 1) m) = E (σ i ((X : R[X]) • m)) := by
    rw [hE, hE, pow_succ, mul_smul]
  have hzero (p : P) : E (D p) = 0 := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single i m =>
      change E (D (σ i m)) = 0
      rw [hD, map_sub, hEs, sub_self]
  have hrel (i : ℕ) (m : M) :
      σ i m - σ 0 (E (σ i m)) ∈ LinearMap.range D := by
    induction i generalizing m with
    | zero => simp [hE]
    | succ i ih =>
      rw [hEs]
      have hr : D (σ i m) ∈ LinearMap.range D := ⟨_, rfl⟩
      have hh := add_mem hr (ih ((X : R[X]) • m))
      rwa [hD, sub_add_sub_cancel] at hh
  have hall (p : P) : p - σ 0 (E p) ∈ LinearMap.range D := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp [σ]
    | add p q hp hq =>
      simpa only [map_add, σ, PolynomialModule.single_add, ← add_sub_add_comm] using add_mem hp hq
    | single i m => exact hrel i m
  have hex : Exact D E := by
    intro p
    constructor
    · intro hp
      simpa [hp, σ] using hall p
    · rintro ⟨q, rfl⟩
      exact hzero q
  have he : Surjective E := fun m ↦ ⟨σ 0 m, by simp [hE]⟩
  let T := ModuleCat.shortComplexOfCompEqZero D E hex.linearMap_comp_eq_zero
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact T hex hd he
  have hM : HasProjectiveDimensionLE (ModuleCat.of R M) n := h _
  have hT : HasProjectiveDimensionLE (ModuleCat.of R[X] (R[X] ⊗[R] M)) n :=
    pd_flat_baseChange n (ModuleCat.of R M)
  have hP : HasProjectiveDimensionLE (ModuleCat.of R[X] P) n :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of R[X] (R[X] ⊗[R] M)) e n
  exact ht.hasProjectiveDimensionLT_X₃ (n + 1) hP
    (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (Nat.le_succ _))

private lemma pd_all_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (n : ℕ) (h : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N n)
    (M : ModuleCat.{u} R) : HasProjectiveDimensionLE M n := by
  letI : Module S M := Module.compHom M (e.symm : S →+* R)
  let N := ModuleCat.of S M
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.of_ringEquiv_symm e
  let w : N ≃ₛₗ[(e.symm : S →+* R)] M :=
    { Equiv.refl M with
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : HasProjectiveDimensionLE N n := h N
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := N) (N := M) e.symm w n

private lemma pd_mvPolynomial {k : Type u} [Field k] (n : ℕ)
    (M : ModuleCat.{u} (MvPolynomial (Fin n) k)) : HasProjectiveDimensionLE M n := by
  induction n with
  | zero =>
    apply pd_all_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv 0 _ M
    intro N
    have : Module.Free k N := Module.Free.of_divisionRing k N
    exact (projective_iff_hasProjectiveDimensionLE_zero N).mp
      (ModuleCat.projective_of_free (M := N) (Module.Free.chooseBasis k N))
  | succ n ih =>
    apply pd_all_of_ringEquiv (MvPolynomial.finSuccEquiv k n).toRingEquiv (n + 1) _ M
    intro N
    exact pd_polynomial_succ n N ih

theorem OMA.solution : type_of% @OMA.S_mo_360590.main := by
  classical
  intro k _ n I hI hhom ⟨r, b, hb⟩
  let R := MvPolynomial (Fin n) k
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin n) k) :=
    MvPolynomial.gradedAlgebra
  choose f d hf hfb using hb
  let fs : List R := List.ofFn (fun i ↦ (f i : R))
  let J := Ideal.ofList fs
  have hm (y : R) (hy : y ∈ fs) : ∃ d : ℕ, y.IsHomogeneous d := by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact ⟨d i, hf i⟩
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact (f i).property
  have hfJ (i : Fin r) : (f i : R) ∈ J :=
    Ideal.subset_span ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
  have hspan : I ≤ J ⊔ I * I := by
    intro y hy
    let t : I := ⟨y, hy⟩
    choose a ha using fun i : Fin r ↦ Ideal.Quotient.mk_surjective (b.repr (I.toCotangent t) i)
    let z : I := ∑ i, a i • f i
    have hz : I.toCotangent z = I.toCotangent t := by
      change I.toCotangent (∑ i, a i • f i) = I.toCotangent t
      rw [map_sum]
      simp only [map_smul, hfb]
      convert b.sum_repr (I.toCotangent t) using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← ha]
      rfl
    have hzt : ((t - z : I) : R) ∈ I * I := by
      change (t : R) - (z : R) ∈ I * I
      simpa only [pow_two] using I.toCotangent_eq.mp hz.symm
    have hzJ : (z : R) ∈ J := by
      change ((∑ i, a i • f i : I) : R) ∈ J
      rw [Submodule.coe_sum]
      exact Ideal.sum_mem _ fun i _ ↦ J.mul_mem_left _ (hfJ i)
    change (t : R) ∈ J ⊔ I * I
    have e : t = z + (t - z) := by abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left hzJ) (Submodule.mem_sup_right hzt)
  let m : Ideal R := RingHom.ker MvPolynomial.constantCoeff
  letI : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ _⟩
  let S := Localization.AtPrime m
  let g := algebraMap R S
  let IS := I.map g
  have hIm : I ≤ m := by
    intro y hy
    change MvPolynomial.constantCoeff y = 0
    by_contra h
    have h0 := MvPolynomial.homogeneousComponent_mem_of_mem hhom hy 0
    rw [MvPolynomial.homogeneousComponent_zero] at h0
    exact hI (Ideal.eq_top_of_isUnit_mem _ h0 ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C))
  have hISm : IS ≤ IsLocalRing.maximalIdeal S := by
    convert Ideal.map_mono hIm using 1
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal m S).symm
  have hIS : IS ≠ ⊤ := fun e ↦ (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique (e ▸ hISm))
  have hg : Ideal.ofList (fs.map g) = IS := by
    rw [← Ideal.map_ofList]
    refine le_antisymm (Ideal.map_mono hJI) ?_
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian IS)
      (hISm.trans (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal S)))
    change IS ≤ J.map g ⊔ IS * IS
    have h := Ideal.map_mono (f := g) hspan
    rw [Ideal.map_sup, Ideal.map_mul g] at h
    exact h
  have hcontract (ls : List R) (hl : ∀ y ∈ ls, ∃ d : ℕ, y.IsHomogeneous d) :
      ((Ideal.ofList ls).map g).comap g = Ideal.ofList ls := by
    refine le_antisymm (fun y hy ↦ ?_) Ideal.le_comap_map
    obtain ⟨s, hs, hsy⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl S (Ideal.ofList ls) y).mp hy
    exact homogeneous_ideal_cancel_constant _ (Ideal.homogeneous_span _ _
      (fun y hy ↦ hl y hy)) s y hs hsy
  have hgen : J = I := by
    change Ideal.ofList fs = I
    rw [← hcontract fs hm, Ideal.map_ofList, hg]
    exact le_antisymm (fun y hy ↦ by
      obtain ⟨s, hs, hsy⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl S I y).mp hy
      exact homogeneous_ideal_cancel_constant I hhom s y hs hsy) Ideal.le_comap_map
  refine ⟨fs, hm, ?_, hgen⟩
  have hpd : ∃ a : ℕ, HasProjectiveDimensionLE (ModuleCat.of S IS) a := by
    refine ⟨n, ?_⟩
    let M := ModuleCat.of R I
    have hp : HasProjectiveDimensionLE M n := pd_mvPolynomial n M
    have hloc := M.localizedModule_hasProjectiveDimensionLE n m.primeCompl
    let l := I.toLocalized' S m.primeCompl (Algebra.linearMap R S)
    haveI : IsLocalizedModule m.primeCompl (M.localizedModuleMkLinearMap m.primeCompl) :=
      M.localizedModule_isLocalizedModule m.primeCompl
    let e := IsLocalizedModule.linearEquiv m.primeCompl
      (M.localizedModuleMkLinearMap m.primeCompl) l
    let e' := e.extendScalarsOfIsLocalization m.primeCompl S
    have hmapped : I.localized' S m.primeCompl (Algebra.linearMap R S) = IS :=
      Ideal.localized'_eq_map S m.primeCompl I
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := M.localizedModule m.primeCompl)
      (e'.trans (LinearEquiv.ofEq _ _ hmapped)) n
  obtain ⟨a, hpda⟩ := hpd
  have hlen : (fs.map g).length = r := by simp [fs]
  have hlreg := regular_of_list_coordinates r IS a (fs.map g) hlen hIS hg (by
    intro i
    let i₀ := i.cast hlen
    let c := ((b.coord i₀).restrictScalars R).comp I.toCotangent
    let c' := localize_coord (S := S) m.primeCompl I c
    refine ⟨c'.1, fun j ↦ ?_⟩
    let j₀ := j.cast hlen
    have hj : (fs.map g).get j = g (f j₀) := by
      simp [fs, j₀]
      rfl
    have ej : (⟨(fs.map g).get j, hg ▸ ofList_get_mem (fs.map g) j⟩ : IS) =
        ⟨g (f j₀), Ideal.mem_map_of_mem g (f j₀).property⟩ := Subtype.ext hj
    rw [ej, c'.2]
    change Ideal.quotientMap IS g Ideal.le_comap_map (b.coord i₀ (I.toCotangent (f j₀))) = _
    rw [hfb]
    have he : b.coord i₀ (b j₀) = if j = i then 1 else 0 := by
      change b.repr (b j₀) i₀ = _
      rw [b.repr_self_apply]
      congr 1
      exact propext ⟨fun h ↦ (Fin.cast_injective hlen) h, congrArg (Fin.cast hlen)⟩
    rw [he]
    split_ifs <;> simp)
  refine ⟨?_, ?_⟩
  · apply (RingTheory.Sequence.isWeaklyRegular_iff_Fin R fs).mpr
    intro i
    let i₀ : Fin (fs.map g).length := i.cast (List.length_map g).symm
    have hr := (RingTheory.Sequence.isWeaklyRegular_iff_Fin S (fs.map g)).mp
      hlreg.toIsWeaklyRegular i₀
    let L := Ideal.ofList (fs.take i)
    have hl (y : R) (hy : y ∈ fs.take i) := hm y (List.mem_of_mem_take hy)
    have hc := hcontract (fs.take i) hl
    have hs : Ideal.ofList ((fs.map g).take i₀) = L.map g := by
      change Ideal.ofList ((fs.map g).take i) = _
      rw [← List.map_take, Ideal.map_ofList]
    rw [ideal_smul_self_top, hs] at hr
    rw [ideal_smul_self_top]
    let q := Ideal.quotientMap (L.map g) g (Ideal.le_comap_map : L ≤ _)
    have hq : Injective q := Ideal.quotientMap_injective' hc.le
    intro x y hxy
    apply hq
    apply hr
    change Ideal.Quotient.mk (L.map g) ((fs.map g).get i₀) * q x =
      Ideal.Quotient.mk (L.map g) ((fs.map g).get i₀) * q y
    have hget : (fs.map g).get i₀ = g (fs.get i) := by
      simp [List.get_eq_getElem, i₀]
    rw [hget]
    change q (Ideal.Quotient.mk L (fs.get i)) * q x = q (Ideal.Quotient.mk L (fs.get i)) * q y
    rw [← map_mul, ← map_mul]
    exact congrArg q hxy
  · rw [ideal_smul_self_top]
    change ⊤ ≠ J
    rw [hgen]
    exact Ne.symm hI
