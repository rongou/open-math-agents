import OMAStatements.S_mo_338597

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite
namespace OMA
universe u
abbrev Res {A : Type u} [CommRing A] [IsLocalRing A] := CommRingCat.ofHom (IsLocalRing.residue A)
lemma tensor_detects {A : Type u} [CommRing A] [IsLocalRing A]
    (hi : IsNilpotent (IsLocalRing.maximalIdeal A))
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Flat A N] (f : M →ₗ[A] N)
    (hf : Function.Bijective (f.lTensor (IsLocalRing.ResidueField A))) : Function.Bijective f := by
  let I := IsLocalRing.maximalIdeal A
  let k := IsLocalRing.ResidueField A
  have hzero (P : Type u) [AddCommGroup P] [Module A P]
      (h : Subsingleton (k ⊗[A] P)) : Subsingleton P := by
    have hh : I • (⊤ : Submodule A P) = ⊤ := by
      rw [← LinearMap.ker_tensorProductMk, LinearMap.ker_eq_top]
      ext x
      exact Subsingleton.elim (α := k ⊗[A] P) _ _
    obtain ⟨n, hn⟩ := hi
    have hh' (i : ℕ) : I ^ i • (⊤ : Submodule A P) = ⊤ := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Submodule.mul_smul, ih, hh]
    have htop : (⊤ : Submodule A P) = ⊥ := by simpa [show I ^ n = 0 from hn] using (hh' n).symm
    have hsub : Subsingleton (↥(⊤ : Submodule A P)) := Submodule.subsingleton_iff_eq_bot.mpr htop
    exact (Submodule.topEquiv : (⊤ : Submodule A P) ≃ₗ[A] P).symm.injective.subsingleton
  let π := f.range.mkQ
  have hs : Function.Surjective f := by
    have hz : Subsingleton (k ⊗[A] (N ⧸ f.range)) := by
      apply subsingleton_iff_forall_eq (0 : k ⊗[A] (N ⧸ f.range)) |>.mpr
      intro x
      obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective k (Submodule.mkQ_surjective f.range) x
      obtain ⟨z, rfl⟩ := hf.2 y
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : π.comp f = 0 := by
        ext m
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
      change (LinearMap.lTensor k (π.comp f)) z = 0
      simp [this]
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    exact hzero _ hz
  refine ⟨?_, hs⟩
  have he (x : k ⊗[A] f.ker) : (f.lTensor k) ((f.ker.subtype.lTensor k) x) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      (LinearMap.exact_subtype_ker_map f).linearMap_comp_eq_zero, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  have ht : Function.Injective (f.ker.subtype.lTensor k) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective (M₃ := k)
      (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective I)
      (LinearMap.exact_subtype_ker_map f) hs
      (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
      (Module.Flat.lTensor_preserves_injective_linearMap f.ker.subtype Subtype.val_injective)
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  apply hzero
  exact (subsingleton_iff_forall_eq (0 : k ⊗[A] f.ker)).mpr
    (fun x => ht (hf.1 ((he x).trans (he 0).symm)))

lemma pushout_detects {A : Type u} [CommRing A] [IsLocalRing A]
    (hi : IsNilpotent (IsLocalRing.maximalIdeal A))
    {R T Rk Tk : CommRingCat.{u}}
    (a : CommRingCat.of A ⟶ R) (b : CommRingCat.of A ⟶ T)
    (g : R ⟶ T) (gk : Rk ⟶ Tk)
    (r : R ⟶ Rk) (rk : CommRingCat.of (IsLocalRing.ResidueField A) ⟶ Rk)
    (t : T ⟶ Tk) (tk : CommRingCat.of (IsLocalRing.ResidueField A) ⟶ Tk)
    (ha : a ≫ g = b) (hr : r ≫ gk = g ≫ t) (hk : rk ≫ gk = tk)
    (hR : IsPushout Res a rk r) (hT : IsPushout Res b tk t)
    (hb : b.hom.Flat) [IsIso gk] : IsIso g := by
  let k := IsLocalRing.ResidueField A
  algebraize [a.hom, b.hom]
  have hflat : Module.Flat A T := (RingHom.flat_algebraMap_iff).mp hb
  let φ : R →ₐ[A] T := { g.hom with commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) x }
  let lR : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[A] R) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let lT : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[A] T) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let rR : R ⟶ CommRingCat.of (k ⊗[A] R) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let rT : T ⟶ CommRingCat.of (k ⊗[A] T) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hR' : IsPushout Res a lR rR := CommRingCat.isPushout_tensorProduct A k R
  have hT' : IsPushout Res b lT rT := CommRingCat.isPushout_tensorProduct A k T
  let eR := hR'.isoIsPushout _ _ hR
  let eT := hT'.isoIsPushout _ _ hT
  let G := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A k) φ).toRingHom
  have hleft : lR ≫ G = lT := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Algebra.TensorProduct.map (AlgHom.id A k) φ (x ⊗ₜ[A] 1) = x ⊗ₜ[A] 1
    simp
  have hright : rR ≫ G = g ≫ rT := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Algebra.TensorProduct.map (AlgHom.id A k) φ (1 ⊗ₜ[A] x) = 1 ⊗ₜ[A] φ x
    simp
  have hl1 : lR ≫ eR.hom = rk := hR'.inl_isoIsPushout_hom _ _ hR
  have hl2 : lT ≫ eT.hom = tk := hT'.inl_isoIsPushout_hom _ _ hT
  have hr1 : rR ≫ eR.hom = r := hR'.inr_isoIsPushout_hom _ _ hR
  have hr2 : rT ≫ eT.hom = t := hT'.inr_isoIsPushout_hom _ _ hT
  have he : G ≫ eT.hom = eR.hom ≫ gk := by
    apply hR'.hom_ext
    · rw [← Category.assoc, hleft, ← Category.assoc, hl1, hl2, hk]
    · rw [← Category.assoc, hright, Category.assoc, hr2, ← Category.assoc _ eR.hom, hr1, hr]
  have hG : IsIso G := by
    apply (isIso_comp_right_iff G eT.hom).mp
    rw [he]
    infer_instance
  have hlin : Function.Bijective (φ.toLinearMap.lTensor k) := ConcreteCategory.bijective_of_isIso G
  exact (RingEquiv.ofBijective g.hom (tensor_detects hi φ.toLinearMap hlin)).toCommRingCatIso.isIso_hom

lemma appTop_pb {X Y : Scheme.{u}} {A B : CommRingCat.{u}} [IsAffine Y]
    {i : X ⟶ Y} {q : X ⟶ Spec B} {p : Y ⟶ Spec A} {s : A ⟶ B}
    (h : IsPullback i q p (Spec.map s)) :
    IsPushout s ((Scheme.ΓSpecIso A).inv ≫ p.appTop)
      ((Scheme.ΓSpecIso B).inv ≫ q.appTop) i.appTop := by
  have : ∀ j, IsAffine ((cospan p (Spec.map s)).obj j) := by
    rintro (_ | _ | _) <;> dsimp <;> infer_instance
  have H := (h.map Scheme.Γ.rightOp).unop
  refine H.of_iso (Scheme.ΓSpecIso A) (Scheme.ΓSpecIso B) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change (Spec.map s).appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso A).hom ≫ s
    rw [← cancel_epi (Scheme.ΓSpecIso A).inv, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  · simp
  · simp
  · simp

lemma flat_appTop_base {X : Scheme.{u}} {A : CommRingCat.{u}} [IsAffine X] {p : X ⟶ Spec A}
    [Flat p] : ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom.Flat := by
  apply Flat.SpecMap_iff.mp
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]
  infer_instance

lemma liftAffine {A : Type u} [CommRing A] [IsLocalRing A]
    (hm : IsNilpotent (IsLocalRing.maximalIdeal A))
    {X Y X' Y' : Scheme.{u}} [IsAffine X'] [IsAffine Y']
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    {pX : X' ⟶ Spec (CommRingCat.of A)} {pY : Y' ⟶ Spec (CommRingCat.of A)}
    {iX : X ⟶ X'} {iY : Y ⟶ Y'}
    {qX : X ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField A))}
    {qY : Y ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField A))}
    (hf : Flat pX) (hp : g ≫ pY = pX) (hX : IsPullback iX qX pX (Spec.map Res))
    (hY : IsPullback iY qY pY (Spec.map Res)) (hi : f ≫ iY = iX ≫ g) (hq : f ≫ qY = qX)
    (h : IsIso f) : IsIso g := by
  have : IsIso f.appTop := inferInstanceAs (IsIso (Scheme.Γ.map f.op))
  have hiso : IsIso g.appTop := by
    refine pushout_detects hm _ _ _ f.appTop _ _ _ _ ?_ ?_ ?_ (appTop_pb hY) (appTop_pb hX) flat_appTop_base
    · rw [Category.assoc, ← Scheme.Hom.comp_appTop, hp]
    · rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hi]
    · rw [Category.assoc, ← Scheme.Hom.comp_appTop, hq]
  apply (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine g)).mpr
  change IsIso (Spec.map g.appTop)
  infer_instance

lemma artAlgebra {A : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    IsNilpotent (IsLocalRing.maximalIdeal A) := by
  rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

lemma spec_res_surj (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    Surjective (Spec.map (Res (A := A))) := by
  constructor
  intro p
  change PrimeSpectrum A at p
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (IsLocalRing.residue A) ⊥ = p.asIdeal
  rw [← RingHom.ker, IsLocalRing.ker_residue]
  exact (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime p.asIdeal)).symm

lemma fiber_props {A : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    {X Z : Scheme.{u}} {i : X ⟶ Z} {q : X ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField A))}
    {p : Z ⟶ Spec (CommRingCat.of A)} (h : IsPullback i q p (Spec.map (Res (A := A)))) :
    IsClosedImmersion i ∧ Surjective i := by
  have hc : IsClosedImmersion (Spec.map (Res (A := A))) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  exact ⟨MorphismProperty.of_isPullback h.flip hc,
    MorphismProperty.of_isPullback h.flip (spec_res_surj A)⟩

lemma fiberRestrict {X Z S K : Scheme.{u}} {i : X ⟶ Z} {q : X ⟶ K} {p : Z ⟶ S} {s : K ⟶ S}
    (h : IsPullback i q p s) (W : Z.Opens) :
    IsPullback (morphismRestrict i W) ((i ⁻¹ᵁ W).ι ≫ q) (W.ι ≫ p) s :=
  ((isPullback_morphismRestrict i W).flip.paste_horiz h.flip).flip

lemma isoRestrictLe {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V)
    [IsIso (morphismRestrict f V)] : IsIso (morphismRestrict f U) := by
  have eq := morphismRestrict_homOfLE f U V h
  have hh : IsPullback (morphismRestrict f U) (X.homOfLE (f.preimage_mono h))
      (Y.homOfLE h) (morphismRestrict f V) := by
    refine IsPullback.of_bot ?_ eq (isPullback_morphismRestrict f V)
    simpa [morphismRestrict_ι, Scheme.homOfLE_ι, Category.assoc] using isPullback_morphismRestrict f U
  exact MorphismProperty.of_isPullback hh.flip inferInstance

lemma art_case (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (ds dt : Bool) : S_mo_338597.LiftsOpenIsomorphism A ds dt := by
  intro X Y XA YA f g pX pY iX iY qX qY _ _ _ _ _ _ _ hV _ _ _ hp hX hY hi hq
  obtain ⟨V, hd, hv⟩ := hV
  have ⟨_, _⟩ := fiber_props hX
  have ⟨_, _⟩ := fiber_props hY
  have hxirr : IrreducibleSpace XA := Function.Surjective.irreducibleSpace iX.continuous iX.surjective
  have hyirr : IrreducibleSpace YA := Function.Surjective.irreducibleSpace iY.continuous iY.surjective
  have hopen : IsOpen (iY '' (V : Set Y)) := by
    have he : (iY '' (V : Set Y))ᶜ = iY '' ((V : Set Y)ᶜ) := by
      ext x
      obtain ⟨y, rfl⟩ := iY.surjective x
      simp [Set.mem_image, iY.isClosedEmbedding.injective.eq_iff]
    rw [← isClosed_compl_iff, he]
    exact iY.isClosedEmbedding.isClosedMap _ V.isOpen.isClosed_compl
  let W : YA.Opens := ⟨iY '' (V : Set Y), hopen⟩
  have hVW : iY ⁻¹ᵁ W = V := by
    ext y
    exact ⟨fun ⟨z, hz, he⟩ => iY.isClosedEmbedding.injective he ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  obtain ⟨y, hy⟩ := hd.nonempty
  obtain ⟨U, hUa, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset (show iY y ∈ W from ⟨y, hy, rfl⟩)
  let UX := g ⁻¹ᵁ U
  let VY := iY ⁻¹ᵁ U
  let VX := iX ⁻¹ᵁ UX
  have hVY : VY ≤ V := hVW ▸ iY.preimage_mono hUW
  have he : VX = f ⁻¹ᵁ VY := by
    dsimp [VX, UX, VY]
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hi]
  have : IsAffine U.toScheme := hUa
  have : IsAffine UX.toScheme := IsAffineHom.isAffine_preimage U hUa
  let ff := f.resLE VY VX he.le
  have hff : IsIso ff := by
    have hz : IsIso (morphismRestrict f VY) := isoRestrictLe f hVY
    exact (f.resLE_congr he.le rfl he (MorphismProperty.isomorphisms Scheme)).mpr
      (by rwa [Scheme.Hom.resLE_eq_morphismRestrict])
  have hffι : ff ≫ VY.ι = VX.ι ≫ f := Scheme.Hom.resLE_comp_ι _ _
  have hg : IsIso (morphismRestrict g U) := by
    refine liftAffine artAlgebra (f := ff) (g := morphismRestrict g U) (pX := UX.ι ≫ pX) (pY := U.ι ≫ pY)
      inferInstance ?_ (fiberRestrict hX UX) (fiberRestrict hY U) ?_ ?_ hff
    · simp [hp, UX]
    · rw [← cancel_mono U.ι]
      simp only [Category.assoc, morphismRestrict_ι]
      change ff ≫ VY.ι ≫ iY = morphismRestrict iX UX ≫ UX.ι ≫ g
      rw [← Category.assoc ff, hffι, Category.assoc, hi, morphismRestrict_ι_assoc]
    · change ff ≫ VY.ι ≫ qY = VX.ι ≫ qX
      rw [← Category.assoc ff, hffι, Category.assoc, hq]
  have hU : (U : Set YA).Nonempty := ⟨iY y, hyU⟩
  have hUX : (UX : Set XA).Nonempty :=
    ⟨(inv (morphismRestrict g U) ⟨iY y, hyU⟩ : UX).val,
      (inv (morphismRestrict g U) ⟨iY y, hyU⟩ : UX).property⟩
  exact ⟨UX, U, hUX, hU, fun _ => UX.isOpen.dense hUX, fun _ => U.isOpen.dense hU,
    asIso (morphismRestrict g U), morphismRestrict_ι g U⟩

lemma local_kill {B R : Type u} [CommRing B] [CommRing R] (g : B →+* R)
    (p : Ideal R) [p.IsPrime] (q : Ideal B) [q.IsPrime] (hp : q = p.comap g)
    (h : Function.Injective (Localization.localRingHom q p g hp)) (b : B) (hb : g b = 0) :
    ∃ c : q.primeCompl, (c : B) * b = 0 := by
  apply (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) b).mp
  apply h
  rw [Localization.localRingHom_to_map, hb, map_zero, map_zero]

section Counter
variable (A : Type u) [CommRing A]
abbrev Frac := FractionRing A
abbrev Thick := TrivSqZeroExt A (Frac A)
abbrev cA := CommRingCat.of A
abbrev cB := CommRingCat.of (Thick A)
noncomputable def incl : cA A ⟶ cB A := CommRingCat.ofHom (algebraMap A (Thick A))
noncomputable def pr : cB A ⟶ cA A := CommRingCat.ofHom (TrivSqZeroExt.fstHom A A (Frac A)).toRingHom
@[simp] lemma incl_pr : incl A ≫ pr A = 𝟙 _ := by ext x; rfl
lemma incl_flat : Flat (Spec.map (incl A)) := by
  rw [Flat.SpecMap_iff, incl, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  change Module.Flat A (Thick A)
  have : Module.Flat A (Frac A) := IsLocalization.flat _ (nonZeroDivisors A)
  have : Module.Flat A (A × Frac A) := by
    apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
    intro N P _ _ _ _ g hg x y hxy
    let en := TensorProduct.prodRight A A N A (Frac A)
    let ep := TensorProduct.prodRight A A P A (Frac A)
    have he : ep.toLinearMap ∘ₗ g.rTensor (A × Frac A) =
        ((g.rTensor A).prodMap (g.rTensor (Frac A))) ∘ₗ en.toLinearMap := by
      apply TensorProduct.ext
      apply LinearMap.ext
      intro n
      apply LinearMap.ext
      intro p
      rfl
    apply en.injective
    apply (Function.Injective.prodMap (Module.Flat.rTensor_preserves_injective_linearMap g hg)
      (Module.Flat.rTensor_preserves_injective_linearMap g hg))
    exact (LinearMap.congr_fun he x).symm.trans ((congrArg ep hxy).trans (LinearMap.congr_fun he y))
  exact Module.Flat.of_linearEquiv (show Thick A ≃ₗ[A] A × Frac A from
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => (x.1, x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
lemma pr_finite : AlgebraicGeometry.IsFinite (Spec.map (pr A)) := by
  have : IsClosedImmersion (Spec.map (pr A)) := IsClosedImmersion.spec_of_surjective _
    (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩)
  infer_instance

variable [IsDomain A] [IsLocalRing A]
abbrev cK := CommRingCat.of (IsLocalRing.ResidueField A)

lemma fiber_pushout (t : A) (ht : t ≠ 0) (ht' : ¬ IsUnit t) :
    IsPushout (incl A) (Res (A := A)) (pr A ≫ Res) (𝟙 _) := by
  have hw : incl A ≫ (pr A ≫ Res) = Res ≫ 𝟙 (cK A) := by simp [← Category.assoc]
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw)
  refine PushoutCocone.IsColimit.mk hw (fun c => c.inr) ?_ (by simp) ?_
  · intro c
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    have h (a : A) : c.inl.hom (algebraMap A (Thick A) a) = c.inr.hom (IsLocalRing.residue A a) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) a
    have ht0 : IsLocalRing.residue A t = 0 := by
      change t ∈ RingHom.ker (IsLocalRing.residue A)
      rwa [IsLocalRing.ker_residue]
    have hz (m : Frac A) : c.inl.hom (TrivSqZeroExt.inr m) = 0 := by
      have htF : algebraMap A (Frac A) t ≠ 0 := by
        simpa only [map_zero] using (IsFractionRing.injective A (Frac A)).ne ht
      let n := (algebraMap A (Frac A) t)⁻¹ * m
      have hm : t • n = m := by
        rw [Algebra.smul_def, show n = _ from rfl, ← mul_assoc, mul_inv_cancel₀ htF, one_mul]
      calc
        _ = c.inl.hom (TrivSqZeroExt.inl t * TrivSqZeroExt.inr n) := by
          exact congrArg c.inl.hom ((TrivSqZeroExt.inl_mul_inr t n).trans (congrArg TrivSqZeroExt.inr hm)).symm
        _ = c.inl.hom (algebraMap A (Thick A) t) * c.inl.hom (TrivSqZeroExt.inr n) := map_mul _ _ _
        _ = 0 := by rw [h, ht0, map_zero, zero_mul]
    change c.inr.hom (IsLocalRing.residue A b.fst) = c.inl.hom b
    rw [← h]
    have he : TrivSqZeroExt.inl b.fst + TrivSqZeroExt.inr b.snd = b := by ext <;> simp
    conv_rhs => rw [← he]
    rw [map_add, hz, add_zero]
    rfl
  · intros c m _ hm
    simpa using hm

lemma pr_noniso_stalk (p : PrimeSpectrum (cA A)) : ¬ IsIso ((Spec.map (pr A)).stalkMap p) := by
  intro hi
  let e := Scheme.arrowStalkMapSpecIso (pr A) p
  have hh := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat) e).mp hi
  let q : Ideal (cB A) := (PrimeSpectrum.comap (pr A).hom p).asIdeal
  let : q.IsPrime := (PrimeSpectrum.comap (pr A).hom p).isPrime
  let f := Localization.localRingHom q p.asIdeal (pr A).hom rfl
  have hf : IsIso (CommRingCat.ofHom f) := hh
  have hin : Function.Injective f := (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom f)).1
  let b : cB A := TrivSqZeroExt.inr 1
  obtain ⟨c, hc⟩ := local_kill (pr A).hom p.asIdeal q rfl hin b rfl
  have hc1 : (c : cB A).fst ≠ 0 := by
    intro h
    apply c.property
    change (c : cB A).fst ∈ p.asIdeal
    rw [h]
    exact p.asIdeal.zero_mem
  apply hc1
  apply IsFractionRing.injective A (Frac A)
  rw [map_zero]
  have hs := congrArg (TrivSqZeroExt.snd : Thick A → Frac A) hc
  change (c : cB A).fst • (1 : Frac A) + (MulOpposite.op (0 : A)) • (c : cB A).snd = 0 at hs
  rw [op_smul_eq_smul, zero_smul, add_zero, Algebra.smul_def, mul_one] at hs
  exact hs

lemma no_lift (t : A) (ht : t ≠ 0) (ht' : ¬ IsUnit t) (ds dt : Bool) :
    ¬ S_mo_338597.LiftsOpenIsomorphism A ds dt := by
  intro h
  let K := Spec (cK A)
  let S := Spec (cA A)
  let Y := Spec (cB A)
  let s := Spec.map (Res (A := A))
  let f := Spec.map (pr A)
  let p := Spec.map (incl A)
  have e : f ≫ p = 𝟙 S := by rw [← Spec.map_comp, incl_pr, Spec.map_id]
  have hs : IsPullback s (𝟙 K) (𝟙 S) s := IsPullback.id_vert s
  have hp : IsPullback (s ≫ f) (𝟙 K) p s := by
    simpa only [Spec.map_comp, Spec.map_id] using
      isPullback_SpecMap_of_isPushout _ _ _ _ (fiber_pushout A t ht ht')
  obtain ⟨U, V, ⟨x, hx⟩, _, _, _, j, hj⟩ := h K K S Y (𝟙 K) f (𝟙 S) p s (s ≫ f)
    (𝟙 K) (𝟙 K) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance ⟨⊤, by simp, inferInstance⟩ inferInstance (incl_flat A) (pr_finite A)
    e hs hp (by simp) (by simp)
  let x' : U.toScheme := ⟨x, hx⟩
  have h0 : IsOpenImmersion (U.ι ≫ f) := by
    rw [← hj]
    infer_instance
  have H : IsIso (f.stalkMap (U.ι x') ≫ U.ι.stalkMap x') := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact (IsOpenImmersion.iff_isIso_stalkMap.mp h0).2 x'
  have Hι : IsIso (U.ι.stalkMap x') := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 x'
  exact pr_noniso_stalk A (U.ι x') (IsIso.of_isIso_comp_right (f.stalkMap (U.ι x')) (U.ι.stalkMap x'))
end Counter

lemma counter_all (ds dt : Bool) :
    ¬ (∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      S_mo_338597.LiftsOpenIsomorphism A ds dt) := by
  intro h
  let A := PowerSeries (ULift.{u} ℚ)
  have hunit : ¬ IsUnit (PowerSeries.X : PowerSeries (ULift.{u} ℚ)) := by
    simp [PowerSeries.isUnit_iff_constantCoeff]
  exact no_lift A PowerSeries.X PowerSeries.X_ne_zero hunit ds dt (h A)
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_338597.main := by
  intro ds dt h
  constructor
  · exact OMA.counter_all ds dt
  · intro A _ _ _ _
    exact OMA.art_case A ds dt
