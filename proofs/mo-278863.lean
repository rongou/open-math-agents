import OMAStatements.S_mo_278863

/- Crux: For every universe u, let A be the ring of dual numbers over the
integers in universe u, let ε = (0, 1), and let j : A → A[1/2] be
localization. For all a b : Aˣ, (1 + j(ε)/2) * j(a) ≠ j(b).
This is the square-zero overlap obstruction on the doubled affine chart. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits hiding pullback
open Scheme.Modules OMA.S_mo_278863

universe u

namespace MOPicard

private abbrev A := ULift.{u} (TrivSqZeroExt ℤ ℤ)
private abbrev B := Localization.Away (2 : A.{u})

private def eps : A.{u} := ⟨TrivSqZeroExt.inr 1⟩

private lemma eps_sq : (eps : A.{u}) ^ 2 = 0 := by
  apply ULift.ext
  exact (pow_two _).trans (TrivSqZeroExt.inr_mul_inr ℤ 1 1)

private abbrev loc : A.{u} →+* B.{u} := algebraMap _ _

private lemma loc_inj : Function.Injective (loc : A.{u} → B.{u}) := by
  apply IsLocalization.injective (M := Submonoid.powers (2 : A.{u})) B.{u}
  apply Submonoid.powers_le.mpr
  rw [mem_nonZeroDivisors_iff]
  suffices h : ∀ a : A.{u}, (2 : A.{u}) * a = 0 → a = 0 from
    ⟨h, fun a ha => h a (by rwa [mul_comm])⟩
  intro a ha
  have h₁ := congrArg (fun x : A.{u} => x.down.fst) ha
  have h₂ := congrArg (fun x : A.{u} => x.down.snd) ha
  change (2 : ℤ) * a.down.fst = 0 at h₁
  change (2 : ℤ) * a.down.snd + 0 * a.down.fst = 0 at h₂
  have hf : a.down.fst = 0 := by omega
  have hs : a.down.snd = 0 := by simpa using h₂
  exact ULift.ext _ _ (TrivSqZeroExt.ext hf hs)

private noncomputable def twoUnit : B.{u}ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := B.{u}) (2 : A.{u})).unit

private lemma twoUnit_val : (twoUnit : B.{u}) = loc 2 :=
  IsUnit.unit_spec _

private noncomputable def delta : B.{u} := loc eps * ↑(twoUnit⁻¹ : B.{u}ˣ)

private lemma delta_sq : (delta : B.{u}) ^ 2 = 0 := by
  rw [delta, mul_pow, ← map_pow, eps_sq, map_zero, zero_mul]

private noncomputable def twist : B.{u}ˣ :=
  (IsNilpotent.isUnit_one_add (show IsNilpotent (delta : B.{u}) from ⟨2, delta_sq⟩)).unit

private lemma twist_val : (twist : B.{u}) = 1 + delta :=
  IsUnit.unit_spec _

private lemma twice_twist : loc 2 * (twist : B.{u}) = loc (2 + eps) := by
  rw [twist_val, mul_add, mul_one, map_add, delta, ← twoUnit_val]
  rw [mul_left_comm, Units.mul_inv, mul_one]

private lemma noFactor (a b : A.{u}ˣ) : (twist : B.{u}) * loc a ≠ loc b := by
  intro h
  have h' : (2 + eps) * (a : A.{u}) = 2 * (b : A.{u}) := by
    apply loc_inj
    simpa only [map_mul, ← twice_twist, mul_assoc] using
      congrArg (fun x : B.{u} => loc 2 * x) h
  let fst : A.{u} →+* ℤ :=
    (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.comp ULift.ringEquiv.toRingHom
  have ha : IsUnit (fst a) := a.isUnit.map fst
  have hs := congrArg (fun x : A.{u} => x.down.snd) h'
  change 2 * (a : A.{u}).down.snd + 1 * (a : A.{u}).down.fst =
    2 * (b : A.{u}).down.snd + 0 * (b : A.{u}).down.fst at hs
  change IsUnit ((a : A.{u}).down.fst) at ha
  rcases Int.isUnit_iff.mp ha with hh | hh <;> omega


section


variable {S T : Scheme.{u}} (j : T ⟶ S) [IsOpenImmersion j]

private abbrev doubleDiagram : WalkingSpan ⥤ Scheme.{u} := span j j

private instance {i k : WalkingSpan} (f : i ⟶ k) :
    IsOpenImmersion ((doubleDiagram j).map f) := by
  change WidePushoutShape.Hom i k at f
  cases f with
  | id =>
    change IsOpenImmersion ((doubleDiagram j).map (𝟙 i))
    exact ((doubleDiagram j).map_id i).symm ▸
      (inferInstance : IsOpenImmersion (𝟙 ((doubleDiagram j).obj i)))
  | init a => cases a <;> exact ‹IsOpenImmersion j›

private instance (i : WalkingPair) :
    Mono (((doubleDiagram j) ⋙ Scheme.forget).map (WidePushoutShape.Hom.init i)) := by
  cases i <;> exact (CategoryTheory.mono_iff_injective (Scheme.forget.map j)).mpr
    j.isOpenEmbedding.injective

private noncomputable abbrev double : Scheme.{u} := colimit (doubleDiagram j)
private noncomputable abbrev left : S ⟶ double j := colimit.ι (doubleDiagram j) WalkingSpan.left
private noncomputable abbrev right : S ⟶ double j := colimit.ι (doubleDiagram j) WalkingSpan.right

private instance : IsOpenImmersion (left j) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (doubleDiagram j) WalkingSpan.left))

private instance : IsOpenImmersion (right j) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (doubleDiagram j) WalkingSpan.right))

private lemma double_comm : j ≫ left j = j ≫ right j := by
  exact (colimit.w (doubleDiagram j) WalkingSpan.Hom.fst).trans
    (colimit.w (doubleDiagram j) WalkingSpan.Hom.snd).symm

private lemma double_cover : (left j).opensRange ⊔ (right j).opensRange = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (doubleDiagram j) x
  cases i with
  | none =>
    apply Or.inl
    use j y
    exact congrArg (fun f : T ⟶ double j => f y)
      (colimit.w (doubleDiagram j) WalkingSpan.Hom.fst)
  | some a =>
    cases a
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

private lemma double_overlap :
    (left j).opensRange ⊓ (right j).opensRange = (j ≫ left j).opensRange := by
  apply le_antisymm
  · rintro x ⟨⟨y, rfl⟩, z, hz⟩
    obtain ⟨i, f, g, w, hw, _⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (doubleDiagram j)).mp hz.symm
    cases i with
    | none =>
      have ef : f = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      subst f
      exact ⟨w, congrArg (left j) hw⟩
    | some a =>
      cases a
      · change WidePushoutShape.Hom _ _ at g
        cases g
      · change WidePushoutShape.Hom _ _ at f
        cases f
  · rintro x ⟨y, rfl⟩
    exact ⟨⟨j y, rfl⟩, ⟨j y, congrArg (fun f : T ⟶ double j => f y) (double_comm j).symm⟩⟩

end

noncomputable section

private abbrev affine := Spec (CommRingCat.of A.{u})
private abbrev affineOverlap := Spec (CommRingCat.of B.{u})
private abbrev j : affineOverlap.{u} ⟶ affine.{u} :=
  Spec.map (CommRingCat.ofHom loc)

private instance : IsOpenImmersion j.{u} :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of A.{u}) (2 : A.{u})


private abbrev exampleScheme := double j.{u}
private abbrev chartL := (left j.{u}).opensRange
private abbrev chartR := (right j.{u}).opensRange
private abbrev overlap := (j.{u} ≫ left j.{u}).opensRange

private lemma cover : chartL.{u} ⊔ chartR.{u} = ⊤ := double_cover _
private lemma overlapEq : overlap.{u} = chartL.{u} ⊓ chartR.{u} := (double_overlap _).symm
private lemma overlapL : overlap.{u} ≤ chartL.{u} := overlapEq.le.trans inf_le_left
private lemma overlapR : overlap.{u} ≤ chartR.{u} := overlapEq.le.trans inf_le_right

private def evalOn {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {O : X.Opens} (ho : f.opensRange = O) : Γ(X, O) ≅ Γ(Y, ⊤) := by
  subst O
  exact (IsOpenImmersion.ΓIsoTop f).symm

private lemma evalOn_hom {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {O : X.Opens} (ho : f.opensRange = O) :
    (evalOn f ho).hom = f.appLE O ⊤ (by subst O; rw [f.preimage_opensRange]) := by
  subst O
  simp only [evalOn, IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv,
    Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_hom, Iso.symm_inv, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

private lemma evalOn_restrict {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] {O P : X.Opens}
    (ho : f.opensRange = O) (hp : (g ≫ f).opensRange = P) (h : P ≤ O) :
    X.presheaf.map (homOfLE h).op ≫ (evalOn (g ≫ f) hp).hom =
      (evalOn f ho).hom ≫ g.appTop := by
  rw [evalOn_hom, evalOn_hom, Scheme.Hom.map_appLE]
  change (g ≫ f).appLE O ⊤ _ = f.appLE O ⊤ _ ≫ g.app ⊤
  rw [g.app_eq_appLE (U := ⊤), Scheme.Hom.appLE_comp_appLE]
  rfl

private def evalL : Γ(exampleScheme.{u}, chartL.{u}) ≅ CommRingCat.of A.{u} :=
  evalOn (left j) rfl ≪≫ Scheme.ΓSpecIso _
private def evalR : Γ(exampleScheme.{u}, chartR.{u}) ≅ CommRingCat.of A.{u} :=
  evalOn (right j) rfl ≪≫ Scheme.ΓSpecIso _
private def evalW : Γ(exampleScheme.{u}, overlap.{u}) ≅ CommRingCat.of B.{u} :=
  evalOn (j ≫ left j) rfl ≪≫ Scheme.ΓSpecIso _

private lemma evalOn_congr {X Y : Scheme.{u}} {f g : Y ⟶ X}
    [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g) {O : X.Opens}
    (hf : f.opensRange = O) (hg : g.opensRange = O) :
    evalOn f hf = evalOn g hg := by
  subst g
  rfl

private lemma overlapRightRange : (j.{u} ≫ right j.{u}).opensRange = overlap.{u} := by
  apply Opens.ext
  change Set.range (j.{u} ≫ right j.{u}) = Set.range (j.{u} ≫ left j.{u})
  exact congrArg (fun f : affineOverlap.{u} ⟶ exampleScheme.{u} => Set.range f) (double_comm j).symm

private lemma evalW_eq_right :
    evalW.{u} = evalOn (j ≫ right j) overlapRightRange ≪≫ Scheme.ΓSpecIso _ := by
  unfold evalW
  exact congrArg (fun e => e ≪≫ Scheme.ΓSpecIso (CommRingCat.of B.{u}))
    (evalOn_congr (double_comm j) rfl overlapRightRange)

private lemma evalResL :
    exampleScheme.{u}.presheaf.map (homOfLE overlapL.{u}).op ≫ evalW.{u}.hom =
      evalL.{u}.hom ≫ CommRingCat.ofHom loc := by
  change _ ≫ (evalOn (j ≫ left j) rfl).hom ≫ (Scheme.ΓSpecIso _).hom = _
  rw [← Category.assoc, evalOn_restrict (left j) j rfl rfl, Category.assoc]
  rw [Scheme.ΓSpecIso_naturality]
  rfl

private lemma evalResR :
    exampleScheme.{u}.presheaf.map (homOfLE overlapR.{u}).op ≫ evalW.{u}.hom =
      evalR.{u}.hom ≫ CommRingCat.ofHom loc := by
  rw [evalW_eq_right]
  change _ ≫ (evalOn (j ≫ right j) overlapRightRange).hom ≫ (Scheme.ΓSpecIso _).hom = _
  rw [← Category.assoc, evalOn_restrict (right j) j rfl overlapRightRange, Category.assoc]
  rw [Scheme.ΓSpecIso_naturality]
  rfl

private def d : Γ(exampleScheme.{u}, overlap.{u}) := evalW.inv delta

private lemma d_sq : (d.{u}) ^ 2 = 0 := by
  change (evalW.inv.hom delta) ^ 2 = 0
  rw [← map_pow, delta_sq, map_zero]

private def transition : Γ(exampleScheme.{u}, overlap.{u}) := 1 + d

private lemma transitionUnit : IsUnit transition.{u} :=
  IsNilpotent.isUnit_one_add ⟨2, d_sq⟩

private lemma evalTransition : evalW.{u}.hom transition = (twist : B.{u}) := by
  change evalW.hom.hom (1 + evalW.inv.hom delta) = _
  rw [map_add, map_one, twist_val]
  congr 1
  exact ConcreteCategory.congr_hom evalW.inv_hom_id delta

private lemma eps_ne : (eps : A.{u}) ≠ 0 := by
  intro h
  have h' := congrArg (fun x : A.{u} => x.down.snd) h
  change (1 : ℤ) = 0 at h'
  exact one_ne_zero h'

private lemma example_nonreduced : ¬ AlgebraicGeometry.IsReduced exampleScheme.{u} := by
  intro h
  letI := (affine_isReduced_iff (CommRingCat.of A.{u})).mp
    (isReduced_of_isOpenImmersion (left j))
  exact eps_ne ((show IsNilpotent (eps : A.{u}) from ⟨2, eps_sq⟩).eq_zero)

private lemma reducedTransition : (reductionInclusion exampleScheme.{u}).app overlap transition = 1 := by
  have haff : IsAffineOpen overlap.{u} := isAffineOpen_opensRange (j ≫ left j)
  let O : exampleScheme.{u}.affineOpens := ⟨overlap, haff⟩
  have hd : d.{u} ∈ exampleScheme.{u}.nilradical.ideal O := by
    rw [← Scheme.IdealSheafData.radical_bot, Scheme.IdealSheafData.radical_ideal]
    exact Ideal.mem_radical_iff.mpr ⟨2, by rw [d_sq]; exact Ideal.zero_mem _⟩
  have hk : d.{u} ∈ RingHom.ker ((reductionInclusion exampleScheme.{u}).app overlap).hom := by
    change d.{u} ∈ RingHom.ker (exampleScheme.{u}.nilradical.subschemeι.app O).hom
    rwa [exampleScheme.{u}.nilradical.ker_subschemeι_app O]
  change ((reductionInclusion exampleScheme.{u}).app overlap).hom (1 + d) = 1
  rw [map_add, map_one, RingHom.mem_ker.mp hk, add_zero]

end



noncomputable section

private abbrev unit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def res {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (x : Γ(M, U)) : Γ(M, V) := M.presheaf.map (homOfLE h).op x

private lemma res_refl {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    res M (le_refl U) x = x := by
  simp [res]

private lemma res_trans {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (x : Γ(M, U)) :
    res M k (res M h x) = res M (k.trans h) x := by
  simp only [res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma app_res {X : Scheme.{u}} {M N : X.Modules} (p : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    p.app V (res M h x) = res N h (p.app U x) :=
  ConcreteCategory.congr_hom (p.mapPresheaf.naturality (homOfLE h).op) x

private abbrev localFree {X : Scheme.{u}} (U : X.Opens) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U))

private def localHom {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    (localFree U ⟶ M) ≃ Γ(M, U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _).trans
    PresheafOfModules.freeYonedaEquiv

private lemma localHom_comp {X : Scheme.{u}} {U : X.Opens} {M N : X.Modules}
    (k : localFree U ⟶ M) (p : M ⟶ N) :
    localHom U N (k ≫ p) = p.app U (localHom U M k) := by
  simp only [localHom, Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    PresheafOfModules.freeYonedaEquiv_comp]
  rfl

private def localGen {X : Scheme.{u}} (U : X.Opens) : Γ(localFree U, U) :=
  localHom U _ (𝟙 _)

private lemma localHom_gen {X : Scheme.{u}} {U : X.Opens} {M : X.Modules}
    (p : localFree U ⟶ M) : localHom U M p = p.app U (localGen U) := by
  have hp := localHom_comp (𝟙 (localFree U)) p
  rw [Category.id_comp] at hp
  exact hp

variable {X : Scheme.{u}} {U V W : X.Opens}

private def leftArrow (h : W ≤ U) (t : Γ(X, W)) : localFree W ⟶ localFree U :=
  (localHom W _).symm (t • res _ h (localGen U))

private def rightArrow (k : W ≤ V) : localFree W ⟶ localFree V :=
  (localHom W _).symm (res _ k (localGen V))

private abbrev bundle (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W)) : X.Modules :=
  pushout (leftArrow h t) (rightArrow k)

private def Match (M : X.Modules) (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W)) :=
  { ab : Γ(M, U) × Γ(M, V) // t • res M h ab.1 = res M k ab.2 }

private lemma arrow_comp_iff {M : X.Modules} {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (a : localFree U ⟶ M) (b : localFree V ⟶ M) :
    leftArrow h t ≫ a = rightArrow k ≫ b ↔
      t • res M h (localHom U M a) = res M k (localHom V M b) := by
  rw [← (localHom W M).apply_eq_iff_eq, localHom_comp, localHom_comp]
  simp only [leftArrow, rightArrow, Equiv.apply_symm_apply, Hom.app_smul, app_res,
    ← localHom_gen]

private def bundleHom (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W)) (M : X.Modules) :
    (bundle h k t ⟶ M) ≃ Match M h k t where
  toFun p := ⟨⟨localHom U M (pushout.inl _ _ ≫ p), localHom V M (pushout.inr _ _ ≫ p)⟩,
    (arrow_comp_iff _ _).mp (by simp [pushout.condition_assoc])⟩
  invFun ab := pushout.desc ((localHom U M).symm ab.1.1) ((localHom V M).symm ab.1.2)
    ((arrow_comp_iff _ _).mpr (by simpa only [Equiv.apply_symm_apply] using ab.2))
  left_inv p := by
    apply pushout.hom_ext
    · change pushout.inl (leftArrow h t) (rightArrow k) ≫ pushout.desc _ _ _ = _
      rw [pushout.inl_desc, Equiv.symm_apply_apply]
    · change pushout.inr (leftArrow h t) (rightArrow k) ≫ pushout.desc _ _ _ = _
      rw [pushout.inr_desc, Equiv.symm_apply_apply]
  right_inv ab := by
    apply Subtype.ext
    apply Prod.ext
    · change localHom U M (_ ≫ pushout.desc _ _ _) = ab.1.1
      rw [pushout.inl_desc, Equiv.apply_symm_apply]
    · change localHom V M (_ ≫ pushout.desc _ _ _) = ab.1.2
      rw [pushout.inr_desc, Equiv.apply_symm_apply]

private lemma bundleHom_comp_fst {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)} {M N : X.Modules}
    (a : bundle h k t ⟶ M) (b : M ⟶ N) :
    (bundleHom h k t N (a ≫ b)).1.1 = b.app U (bundleHom h k t M a).1.1 := by
  change localHom U N (_ ≫ a ≫ b) = b.app U (localHom U M (_ ≫ a))
  rw [← Category.assoc, localHom_comp]

private lemma bundleHom_comp_snd {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)} {M N : X.Modules}
    (a : bundle h k t ⟶ M) (b : M ⟶ N) :
    (bundleHom h k t N (a ≫ b)).1.2 = b.app V (bundleHom h k t M a).1.2 := by
  change localHom V N (_ ≫ a ≫ b) = b.app V (localHom V M (_ ≫ a))
  rw [← Category.assoc, localHom_comp]

variable {Y : Scheme.{u}} (f : Y ⟶ X)

private abbrev preLE (h : W ≤ U) : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U :=
  ((Opens.map f.base).map (homOfLE h)).le

private def pulledHom (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W)) (N : Y.Modules) :
    ((pullback f).obj (bundle h k t) ⟶ N) ≃
      Match N (preLE f h) (preLE f k) (f.app W t) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).trans
    (bundleHom h k t ((pushforward f).obj N))

private lemma pulledHom_comp_fst {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)} {M N : Y.Modules}
    (a : (pullback f).obj (bundle h k t) ⟶ M) (b : M ⟶ N) :
    (pulledHom f h k t N (a ≫ b)).1.1 =
      b.app (f ⁻¹ᵁ U) (pulledHom f h k t M a).1.1 := by
  change (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _ (a ≫ b))).1.1 =
    b.app (f ⁻¹ᵁ U) (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _ a)).1.1
  rw [Adjunction.homEquiv_naturality_right, bundleHom_comp_fst,
    pushforward_map_app]
  rfl

private lemma pulledHom_comp_snd {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)} {M N : Y.Modules}
    (a : (pullback f).obj (bundle h k t) ⟶ M) (b : M ⟶ N) :
    (pulledHom f h k t N (a ≫ b)).1.2 =
      b.app (f ⁻¹ᵁ V) (pulledHom f h k t M a).1.2 := by
  change (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _ (a ≫ b))).1.2 =
    b.app (f ⁻¹ᵁ V) (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _ a)).1.2
  rw [Adjunction.homEquiv_naturality_right, bundleHom_comp_snd,
    pushforward_map_app]
  rfl

private def topHom {Y : Scheme.{u}} (N : Y.Modules) : (unit Y ⟶ N) ≃ Γ(N, ⊤) :=
  (SheafOfModules.unitHomEquiv N).trans {
    toFun s := s.val (op ⊤)
    invFun a := ⟨fun O => res N (le_top : O.unop ≤ ⊤) a, fun g => by
      exact res_trans N le_top (leOfHom g.unop) a⟩
    left_inv s := by
      ext O
      exact s.property (homOfLE (le_top : O.unop ≤ ⊤)).op
    right_inv a := res_refl N ⊤ a }

private lemma topHom_apply {Y : Scheme.{u}} {N : Y.Modules} (b : unit Y ⟶ N) :
    topHom N b = b.app ⊤ (1 : Γ(Y, ⊤)) := rfl

private lemma topHom_comp {Y : Scheme.{u}} {M N : Y.Modules}
    (a : unit Y ⟶ M) (b : M ⟶ N) :
    topHom N (a ≫ b) = b.app ⊤ (topHom M a) := rfl

private def isoFromHomEquiv {C : Type*} [Category C] {P Q : C}
    (e : ∀ N : C, (P ⟶ N) ≃ (Q ⟶ N))
    (nat : ∀ {M N : C} (a : P ⟶ M) (b : M ⟶ N), e N (a ≫ b) = e M a ≫ b) :
    Q ≅ P where
  hom := e P (𝟙 P)
  inv := (e Q).symm (𝟙 Q)
  hom_inv_id := by rw [← nat, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (e P).injective
    rw [nat, Equiv.apply_symm_apply, Category.id_comp]

private def topAlong {Y : Scheme.{u}} (N : Y.Modules) {U : Y.Opens} (hu : U = ⊤) :
    Γ(N, U) ≃ Γ(N, ⊤) := by
  subst U
  exact Equiv.refl _

private lemma topAlong_app {Y : Scheme.{u}} {M N : Y.Modules} {U : Y.Opens} (hu : U = ⊤)
    (b : M ⟶ N) (a : Γ(M, U)) :
    topAlong N hu (b.app U a) = b.app ⊤ (topAlong M hu a) := by
  subst U
  rfl

private def leftMatch (M : X.Modules) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hw : W = V) :
    Match M h k t ≃ Γ(M, U) where
  toFun ab := ab.1.1
  invFun a := by
    subst W
    exact ⟨(a, t • res M h a), (res_refl M V _).symm⟩
  left_inv ab := by
    subst W
    exact Subtype.ext (Prod.ext rfl (ab.2.trans (res_refl M V _)))
  right_inv a := by subst W; rfl

private def rightMatch (M : X.Modules) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hw : W = U) (ht : IsUnit t) :
    Match M h k t ≃ Γ(M, V) where
  toFun ab := ab.1.2
  invFun b := by
    subst W
    refine ⟨((↑(ht.unit⁻¹) : Γ(X, U)) • res M k b, b), ?_⟩
    change t • res M h ((↑(ht.unit⁻¹) : Γ(X, U)) • res M k b) = res M k b
    have hu : t * (↑(ht.unit⁻¹) : Γ(X, U)) = 1 :=
      (congrArg (fun x : Γ(X, U) => x * (↑(ht.unit⁻¹) : Γ(X, U))) ht.unit_spec.symm).trans
        (Units.mul_inv ht.unit)
    rw [res_refl, ← mul_smul, hu, one_smul]
  left_inv ab := by
    subst W
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change (↑(ht.unit⁻¹) : Γ(X, U)) • res M k ab.1.2 = ab.1.1
    have hu : (↑(ht.unit⁻¹) : Γ(X, U)) * t = 1 :=
      (congrArg (fun x : Γ(X, U) => (↑(ht.unit⁻¹) : Γ(X, U)) * x) ht.unit_spec.symm).trans
        (Units.inv_mul ht.unit)
    rw [← ab.2, res_refl, ← mul_smul, hu, one_smul]
  right_inv b := by subst W; rfl

private def leftData (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hu : f ⁻¹ᵁ U = ⊤) (hw : f ⁻¹ᵁ W = f ⁻¹ᵁ V) (N : Y.Modules) :
    ((Scheme.Modules.pullback f).obj (bundle h k t) ⟶ N) ≃ Γ(N, ⊤) :=
  (pulledHom f h k t N).trans ((leftMatch N hw).trans (topAlong N hu))

private lemma leftData_nat (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hu : f ⁻¹ᵁ U = ⊤) (hw : f ⁻¹ᵁ W = f ⁻¹ᵁ V)
    {M N : Y.Modules} (a : (Scheme.Modules.pullback f).obj (bundle h k t) ⟶ M) (b : M ⟶ N) :
    leftData f hu hw N (a ≫ b) = b.app ⊤ (leftData f hu hw M a) := by
  change topAlong N hu (pulledHom f h k t N (a ≫ b)).1.1 =
    b.app ⊤ (topAlong M hu (pulledHom f h k t M a).1.1)
  rw [pulledHom_comp_fst, topAlong_app]

private def rightData (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hv : f ⁻¹ᵁ V = ⊤) (hw : f ⁻¹ᵁ W = f ⁻¹ᵁ U) (ht : IsUnit t) (N : Y.Modules) :
    ((Scheme.Modules.pullback f).obj (bundle h k t) ⟶ N) ≃ Γ(N, ⊤) :=
  (pulledHom f h k t N).trans
    ((rightMatch N hw (ht.map (f.app W).hom)).trans (topAlong N hv))

private lemma rightData_nat (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hv : f ⁻¹ᵁ V = ⊤) (hw : f ⁻¹ᵁ W = f ⁻¹ᵁ U) (ht : IsUnit t)
    {M N : Y.Modules} (a : (Scheme.Modules.pullback f).obj (bundle h k t) ⟶ M) (b : M ⟶ N) :
    rightData f hv hw ht N (a ≫ b) = b.app ⊤ (rightData f hv hw ht M a) := by
  change topAlong N hv (pulledHom f h k t N (a ≫ b)).1.2 =
    b.app ⊤ (topAlong M hv (pulledHom f h k t M a).1.2)
  rw [pulledHom_comp_snd, topAlong_app]

private def unitIso {Y : Scheme.{u}} {P : Y.Modules}
    (d : ∀ N : Y.Modules, (P ⟶ N) ≃ Γ(N, ⊤))
    (nat : ∀ {M N : Y.Modules} (a : P ⟶ M) (b : M ⟶ N), d N (a ≫ b) = b.app ⊤ (d M a)) :
    unit Y ≅ P :=
  isoFromHomEquiv (fun N => (d N).trans (topHom N).symm) (by
    intro M N a b
    apply (topHom N).injective
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, topHom_comp] using nat a b)

private lemma unitIso_eval {Y : Scheme.{u}} {P : Y.Modules}
    (d : ∀ N : Y.Modules, (P ⟶ N) ≃ Γ(N, ⊤))
    (nat : ∀ {M N : Y.Modules} (a : P ⟶ M) (b : M ⟶ N), d N (a ≫ b) = b.app ⊤ (d M a))
    {N : Y.Modules} (b : P ⟶ N) :
    topHom N ((unitIso d nat).hom ≫ b) = d N b := by
  rw [topHom_comp]
  change b.app ⊤ (topHom P ((topHom P).symm (d P (𝟙 P)))) = d N b
  rw [Equiv.apply_symm_apply, ← nat, Category.id_comp]

private lemma bundle_line (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W))
    (hw : W = U ⊓ V) (hc : U ⊔ V = ⊤) (ht : IsUnit t) :
    OMA.S_mo_278863.IsLineBundle (bundle h k t) := by
  intro x
  have hx : x ∈ U ⊔ V := by simp [hc]
  rcases hx with hx | hx
  · refine ⟨U, hx, ⟨?_⟩⟩
    have hu : U.ι ⁻¹ᵁ U = ⊤ := (congrArg (fun O => U.ι ⁻¹ᵁ O) U.opensRange_ι).symm.trans
      (Scheme.Hom.preimage_opensRange U.ι)
    have hw' : U.ι ⁻¹ᵁ W = U.ι ⁻¹ᵁ V := by rw [hw, Scheme.Hom.preimage_inf, hu, top_inf_eq]
    exact (Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫
      (unitIso (leftData U.ι hu hw') (leftData_nat U.ι hu hw')).symm
  · refine ⟨V, hx, ⟨?_⟩⟩
    have hv : V.ι ⁻¹ᵁ V = ⊤ := (congrArg (fun O => V.ι ⁻¹ᵁ O) V.opensRange_ι).symm.trans
      (Scheme.Hom.preimage_opensRange V.ι)
    have hw' : V.ι ⁻¹ᵁ W = V.ι ⁻¹ᵁ U := by rw [hw, Scheme.Hom.preimage_inf, hv, inf_top_eq]
    exact (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
      (unitIso (rightData V.ι hv hw' ht) (rightData_nat V.ι hv hw' ht)).symm

private def globalMatch (M : X.Modules) (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W))
    (hw : W = U ⊓ V) (hc : U ⊔ V = ⊤) (ht : t = 1) :
    Γ(M, ⊤) ≃ Match M h k t := by
  subst W
  subst t
  let cover : WalkingPair → X.Opens := fun i => WalkingPair.casesOn i U V
  have hcover : (⊤ : X.Opens) ≤ ⨆ i, cover i := by
    rw [← hc]
    exact sup_le (le_iSup cover WalkingPair.left) (le_iSup cover WalkingPair.right)
  let toPair : Γ(M, ⊤) → Match M h k 1 := fun a =>
    ⟨(res M le_top a, res M le_top a), by rw [one_smul, res_trans, res_trans]⟩
  refine Equiv.ofBijective toPair ?_
  have hex (ab : Match M h k 1) : ∃! a, toPair a = ab := by
    let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨M.presheaf, M.isSheaf⟩
    let sf : ∀ i, Γ(M, cover i) := fun i => WalkingPair.casesOn i ab.1.1 ab.1.2
    have hcompat : TopCat.Presheaf.IsCompatible F.1 cover sf := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact (one_smul _ _).symm.trans ab.2
      · have H : ∀ (W' : X.Opens) (a : W' ≤ U) (b : W' ≤ V),
            res M h ab.1.1 = res M k ab.1.2 → W' = U ⊓ V →
            res M b ab.1.2 = res M a ab.1.1 := by
          intro W' a b hh he
          subst W'
          exact hh.symm
        exact H (V ⊓ U) inf_le_right inf_le_left ((one_smul _ _).symm.trans ab.2) (inf_comm _ _)
      · rfl
    have H := F.existsUnique_gluing' cover ⊤ (fun _ => homOfLE le_top) hcover sf hcompat
    convert H using 1
    ext a
    constructor
    · intro ha i
      cases i
      · exact congrArg (fun z : Match M h k 1 => z.1.1) ha
      · exact congrArg (fun z : Match M h k 1 => z.1.2) ha
    · intro ha
      exact Subtype.ext (Prod.ext (ha WalkingPair.left) (ha WalkingPair.right))
  exact ⟨fun a b he => (hex (toPair b)).unique he rfl, fun ab => (hex ab).exists⟩

private lemma globalMatch_comp {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hw : W = U ⊓ V) (hc : U ⊔ V = ⊤) (ht : t = 1) {M N : X.Modules}
    (p : M ⟶ N) (m : Match M h k t) (n : Match N h k t)
    (h₁ : n.1.1 = p.app U m.1.1) (h₂ : n.1.2 = p.app V m.1.2) :
    (globalMatch N h k t hw hc ht).symm n =
      p.app ⊤ ((globalMatch M h k t hw hc ht).symm m) := by
  subst W
  subst t
  apply (globalMatch N h k 1 rfl hc rfl).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · change n.1.1 = res N le_top (p.app ⊤ _)
    rw [h₁, ← app_res]
    congr 1
    exact (congrArg (fun z : Match M h k 1 => z.1.1)
      ((globalMatch M h k 1 rfl hc rfl).apply_symm_apply m)).symm
  · change n.1.2 = res N le_top (p.app ⊤ _)
    rw [h₂, ← app_res]
    congr 1
    exact (congrArg (fun z : Match M h k 1 => z.1.2)
      ((globalMatch M h k 1 rfl hc rfl).apply_symm_apply m)).symm

private def untwist (f : Y ⟶ X) (h : W ≤ U) (k : W ≤ V) (t : Γ(X, W))
    (hw : W = U ⊓ V) (hc : U ⊔ V = ⊤) (ht : f.app W t = 1) :
    unit Y ≅ (Scheme.Modules.pullback f).obj (bundle h k t) := by
  have hw' : f ⁻¹ᵁ W = f ⁻¹ᵁ U ⊓ f ⁻¹ᵁ V := congrArg (fun O => f ⁻¹ᵁ O) hw
  have hc' : f ⁻¹ᵁ U ⊔ f ⁻¹ᵁ V = ⊤ := congrArg (fun O => f ⁻¹ᵁ O) hc
  refine unitIso (fun N => (pulledHom f h k t N).trans
    (globalMatch N (preLE f h) (preLE f k) (f.app W t) hw' hc' ht).symm) ?_
  intro M N a b
  exact globalMatch_comp hw' hc' ht b _ _ (pulledHom_comp_fst f a b) (pulledHom_comp_snd f a b)

private instance preimage_final {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (Opens.map f.base).Final := by
  let F := Opens.map f.base
  haveI : PreservesLimit (CategoryTheory.Functor.empty.{0} X.Opens) F :=
    preservesTerminal_of_iso F
      (F.mapIso (terminalIsTerminal.uniqueUpToIso (Limits.isTerminalTop :
        IsTerminal (⊤ : X.Opens))) ≪≫
        (Limits.isTerminalTop : IsTerminal (⊤ : Y.Opens)).uniqueUpToIso terminalIsTerminal)
  exact inferInstanceAs F.Final

private def unitToPush {X Y : Scheme.{u}} (f : Y ⟶ X) :
    unit X ⟶ (pushforward f).obj (unit Y) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private abbrev unitPull {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (unit X) ⟶ unit Y :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (unitToPush f)

private instance unitPull_isIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    IsIso (unitPull f) := by
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward f).IsRightAdjoint
  haveI : (Opens.map f.base).Final := preimage_final f
  change IsIso (SheafOfModules.pullbackObjUnitToUnit.{u} (F := Opens.map f.base) f.toRingCatSheafHom)
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) f.toRingCatSheafHom

private abbrev pulledMap (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (p : bundle h k t ⟶ unit X) : (Scheme.Modules.pullback f).obj (bundle h k t) ⟶ unit Y :=
  (Scheme.Modules.pullback f).map p ≫ unitPull f

set_option maxHeartbeats 500000 in
private lemma unitPull_adj (f : Y ⟶ X) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (unitPull f) = unitToPush f :=
  (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction f).homEquiv _ _) (unitToPush f))

private lemma pulledMap_fst (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (p : bundle h k t ⟶ unit X) :
    (pulledHom f h k t (unit Y) (pulledMap f p)).1.1 =
      f.app U (bundleHom h k t (unit X) p).1.1 := by
  change (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _
    ((Scheme.Modules.pullback f).map p ≫ unitPull f))).1.1 = _
  rw [Adjunction.homEquiv_naturality_left, unitPull_adj, bundleHom_comp_fst]
  rfl

private lemma pulledMap_snd (f : Y ⟶ X) {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (p : bundle h k t ⟶ unit X) :
    (pulledHom f h k t (unit Y) (pulledMap f p)).1.2 =
      f.app V (bundleHom h k t (unit X) p).1.2 := by
  change (bundleHom h k t _ ((pullbackPushforwardAdjunction f).homEquiv _ _
    ((Scheme.Modules.pullback f).map p ≫ unitPull f))).1.2 = _
  rw [Adjunction.homEquiv_naturality_left, unitPull_adj, bundleHom_comp_snd]
  rfl

private lemma topHom_isUnit {Y : Scheme.{u}} (g : unit Y ⟶ unit Y) [IsIso g] :
    IsUnit (show Γ(Y, ⊤) from topHom (unit Y) g) := by
  haveI : IsIso (g.app ⊤) := inferInstance
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (g.app ⊤)).2 (1 : Γ(Y, ⊤))
  let r : Γ(Y, ⊤) := a
  let c : Γ(Y, ⊤) := topHom (unit Y) g
  let gg : Γ(Y, ⊤) → Γ(Y, ⊤) := fun x => g.app ⊤ x
  have hr : gg r = (1 : Γ(Y, ⊤)) := ha
  have hh : gg (r * 1) = r * c := Hom.app_smul (U := ⊤) g r (1 : Γ(Y, ⊤))
  exact isUnit_iff_exists_inv.mpr ⟨r,
    (mul_comm c r).trans (hh.symm.trans ((congrArg gg (mul_one r)).trans hr))⟩

private lemma topAlong_unit {Y : Scheme.{u}} {O : Y.Opens} (e : O = ⊤) (c : Γ(Y, O)) :
    IsUnit (show Γ(Y, ⊤) from topAlong (unit Y) e c) ↔ IsUnit c := by
  subst O
  rfl

private lemma chartUnit (f : Y ⟶ X) [IsOpenImmersion f] {O : X.Opens}
    (hO : O = f.opensRange) (hu : f ⁻¹ᵁ O = ⊤) {c : Γ(X, O)}
    (g : unit Y ⟶ unit Y) [IsIso g]
    (hc : topHom (unit Y) g = topAlong (unit Y) hu (f.app O c)) : IsUnit c := by
  have hg := topHom_isUnit g
  rw [hc] at hg
  have hh := (topAlong_unit hu (f.app O c)).mp hg
  haveI := f.isIso_app O hO.le
  let e : Γ(X, O) ≅ Γ(Y, f ⁻¹ᵁ O) := asIso (f.app O)
  exact (MulEquiv.isUnit_map e.commRingCatIsoToRingEquiv.toMulEquiv).mp hh

private lemma coefficients_unit {h : W ≤ U} {k : W ≤ V} {t : Γ(X, W)}
    (hw : W = U ⊓ V) (ht : IsUnit t) (p : bundle h k t ⟶ unit X) [IsIso p] :
    IsUnit (show Γ(X, U) from (bundleHom h k t (unit X) p).1.1) ∧
      IsUnit (show Γ(X, V) from (bundleHom h k t (unit X) p).1.2) := by
  constructor
  · let f := U.ι
    have hu : f ⁻¹ᵁ U = ⊤ :=
      (congrArg (fun O => f ⁻¹ᵁ O) U.opensRange_ι).symm.trans (f.preimage_opensRange)
    have he : f ⁻¹ᵁ W = f ⁻¹ᵁ V := by rw [hw, Scheme.Hom.preimage_inf, hu, top_inf_eq]
    let e := unitIso (leftData f (h := h) (k := k) (t := t) hu he) (leftData_nat f hu he)
    refine chartUnit f U.opensRange_ι.symm hu (e.hom ≫ pulledMap f p) ?_
    change topHom _ ((unitIso (leftData f (h := h) (k := k) (t := t) hu he) (leftData_nat f hu he)).hom ≫ _) = _
    rw [unitIso_eval]
    change topAlong _ hu (pulledHom f h k t _ (pulledMap f p)).1.1 = _
    rw [pulledMap_fst]
  · let f := V.ι
    have hv : f ⁻¹ᵁ V = ⊤ :=
      (congrArg (fun O => f ⁻¹ᵁ O) V.opensRange_ι).symm.trans (f.preimage_opensRange)
    have he : f ⁻¹ᵁ W = f ⁻¹ᵁ U := by rw [hw, Scheme.Hom.preimage_inf, hv, inf_top_eq]
    let e := unitIso (rightData f (h := h) (k := k) hv he ht) (rightData_nat f hv he ht)
    refine chartUnit f V.opensRange_ι.symm hv (e.hom ≫ pulledMap f p) ?_
    change topHom _ ((unitIso (rightData f (h := h) (k := k) hv he ht) (rightData_nat f hv he ht)).hom ≫ _) = _
    rw [unitIso_eval]
    change topAlong _ hv (pulledHom f h k t _ (pulledMap f p)).1.2 = _
    rw [pulledMap_snd]

end

noncomputable section

private abbrev exampleBundle := bundle overlapL.{u} overlapR.{u} transition.{u}

private lemma example_line : IsLineBundle exampleBundle.{u} :=
  bundle_line overlapL overlapR transition overlapEq cover transitionUnit

private lemma unit_line (X : Scheme.{u}) : IsLineBundle (unit X) := by
  intro x
  exact ⟨⊤, by simp, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩

private lemma example_nontrivial (e : exampleBundle.{u} ≅ unit exampleScheme.{u}) : False := by
  let ab := bundleHom overlapL overlapR transition (unit exampleScheme.{u}) e.hom
  have hab := coefficients_unit overlapEq transitionUnit e.hom
  let a : A.{u}ˣ := (hab.1.map evalL.hom.hom).unit
  let b : A.{u}ˣ := (hab.2.map evalR.hom.hom).unit
  have hL (x : Γ(exampleScheme.{u}, chartL.{u})) :
      evalW.hom (res (unit _) overlapL x) = loc (evalL.hom x) :=
    ConcreteCategory.congr_hom evalResL x
  have hR (x : Γ(exampleScheme.{u}, chartR.{u})) :
      evalW.hom (res (unit _) overlapR x) = loc (evalR.hom x) :=
    ConcreteCategory.congr_hom evalResR x
  let xL : Γ(exampleScheme.{u}, overlap.{u}) := res (unit _) overlapL ab.1.1
  let xR : Γ(exampleScheme.{u}, overlap.{u}) := res (unit _) overlapR ab.1.2
  have hO : transition * xL = xR := ab.2
  have hm := congrArg (fun x : Γ(exampleScheme.{u}, overlap.{u}) => evalW.hom.hom x) hO
  change evalW.hom.hom (transition * xL) = evalW.hom.hom xR at hm
  rw [map_mul] at hm
  change evalW.hom transition * evalW.hom (res (unit _) overlapL ab.1.1) =
      evalW.hom (res (unit _) overlapR ab.1.2) at hm
  rw [evalTransition] at hm
  have hA : (a : A.{u}) = evalL.hom ab.1.1 := IsUnit.unit_spec (hab.1.map evalL.hom.hom)
  have hB : (b : A.{u}) = evalR.hom ab.1.2 := IsUnit.unit_spec (hab.2.map evalR.hom.hom)
  have hhL : evalW.hom xL = loc (evalL.hom ab.1.1) := hL ab.1.1
  have hhR : evalW.hom xR = loc (evalR.hom ab.1.2) := hR ab.1.2
  apply noFactor a b
  calc
    (twist : B.{u}) * loc (a : A.{u}) = (twist : B.{u}) * evalW.hom xL :=
      congrArg (fun x : B.{u} => (twist : B.{u}) * x) ((congrArg loc hA).trans hhL.symm)
    _ = evalW.hom xR := hm
    _ = loc (b : A.{u}) := hhR.trans (congrArg loc hB.symm)

private def example_reducedIso :
    (Scheme.Modules.pullback (reductionInclusion exampleScheme.{u})).obj exampleBundle.{u} ≅
      (Scheme.Modules.pullback (reductionInclusion exampleScheme.{u})).obj (unit exampleScheme.{u}) :=
  (untwist (reductionInclusion exampleScheme) overlapL overlapR transition
    overlapEq cover reducedTransition).symm ≪≫
      (asIso (unitPull (reductionInclusion exampleScheme))).symm

end
end MOPicard

open MOPicard in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278863.main) := by
  intro H
  have hinj := (H exampleScheme example_nonreduced).injOn
  let a := Quotient.mk (moduleIsoSetoid exampleScheme) exampleBundle
  let b := Quotient.mk (moduleIsoSetoid exampleScheme) (unit exampleScheme)
  have ha : a ∈ picardClasses exampleScheme := ⟨_, example_line, rfl⟩
  have hb : b ∈ picardClasses exampleScheme := ⟨_, unit_line _, rfl⟩
  have he : pullbackClass (reductionInclusion exampleScheme) a =
      pullbackClass (reductionInclusion exampleScheme) b := Quotient.sound ⟨example_reducedIso⟩
  obtain ⟨e⟩ := Quotient.exact (hinj ha hb he)
  exact example_nontrivial e
