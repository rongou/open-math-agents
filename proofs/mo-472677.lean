import OMAStatements.S_mo_472677

/-!
For a one-point poset, take a one-dimensional representation `V`. The identity
complex `V ⟶ V` in degrees zero and one has a subcomplex given by
its degree-one term and a quotient given by its degree-zero term. A cochain
section of the quotient map would be killed by the identity differential in
degree zero, even though its degree-zero component is a right inverse.
-/

namespace Mo472677Disproof

open CategoryTheory CategoryTheory.Limits HomologicalComplex OMA.S_mo_472677

noncomputable section

private abbrev Rep := Fin 1 ⥤ FGModuleCat.{0} ℚ

private def V : Rep := (Functor.const (Fin 1)).obj (FGModuleCat.of ℚ ℚ)

private lemma id_V_ne_zero : 𝟙 V ≠ 0 := by
  intro h
  have hh := congrArg (fun (f : V ⟶ V) => (f.app 0).hom.hom (1 : ℚ)) h
  change (1 : ℚ) = 0 at hh
  exact one_ne_zero hh

private lemma fg_injective (A : FGModuleCat.{0} ℚ) : Injective A := by
  apply (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).injective_of_map_injective
  constructor
  intro X Y g f hf
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom r ≫ g, ?_⟩
  have h : f ≫ ModuleCat.ofHom r = 𝟙 X := ModuleCat.hom_ext hr
  rw [← Category.assoc, h, Category.id_comp]

private lemma rep_injective (A : Rep) : Injective A := by
  constructor
  intro X Y g f hf
  have : Mono (f.app 0) := (NatTrans.mono_iff_mono_app f).mp hf 0
  obtain ⟨l, hl⟩ := (fg_injective (A.obj 0)).factors (g.app 0) (f.app 0)
  let t (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  let lift : Y ⟶ A :=
    { app := fun i => Y.map (eqToHom (t i)) ≫ l ≫ A.map (eqToHom (t i).symm)
      naturality := by
        intro i j m
        have hi : i = 0 := t i
        have hj : j = 0 := t j
        subst i
        subst j
        have hm : m = 𝟙 0 := Subsingleton.elim _ _
        subst m
        simp }
  refine ⟨lift, ?_⟩
  apply NatTrans.ext
  funext i
  have hi : i = 0 := t i
  subst i
  simpa [lift, t] using hl

private abbrev shape := ComplexShape.up ℤ

private lemma rel01 : shape.Rel 0 1 := by decide

private lemma zero_ne_one_int : (0 : ℤ) ≠ 1 := by decide

private abbrev disk : CochainComplex Rep ℤ := double (𝟙 V) rel01

private abbrev stalk (n : ℤ) : CochainComplex Rep ℤ := (single Rep shape n).obj V

private abbrev diskIso₀ : disk.X 0 ≅ V := doubleXIso₀ (𝟙 V) rel01

private abbrev diskIso₁ : disk.X 1 ≅ V := doubleXIso₁ (𝟙 V) rel01 zero_ne_one_int

private lemma disk_zero (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) : IsZero (disk.X n) :=
  isZero_double_X _ _ _ h₀ h₁

private lemma disk_d : disk.d 0 1 = diskIso₀.hom ≫ diskIso₁.inv := by
  rw [double_d _ _ zero_ne_one_int, Category.id_comp]

private def incl : stalk 1 ⟶ disk :=
  mkHomFromSingle diskIso₁.inv (fun j _ => by
    rw [double_d_eq_zero₀ _ _ _ _ zero_ne_one_int.symm, comp_zero])

private def proj : disk ⟶ stalk 0 :=
  mkHomToSingle diskIso₀.hom (fun i _ => by
    rw [double_d_eq_zero₁ _ _ _ _ zero_ne_one_int, zero_comp])

private abbrev seq : ShortComplex (CochainComplex Rep ℤ) :=
  ShortComplex.mk incl proj (by
    apply from_single_hom_ext
    change incl.f 1 ≫ proj.f 1 = 0
    exact (isZero_single_obj_X shape 0 V 1 zero_ne_one_int.symm).eq_of_tgt _ _)

private lemma seq_exact : seq.ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let T := seq.map (eval Rep shape n)
  change T.ShortExact
  by_cases h₀ : n = 0
  · subst n
    apply (ShortComplex.Splitting.ofIsZeroOfIsIso (S := T)
      (isZero_single_obj_X shape 1 V 0 zero_ne_one_int) ?_).shortExact
    change IsIso (proj.f 0)
    rw [proj, mkHomToSingle_f]
    infer_instance
  by_cases h₁ : n = 1
  · subst n
    apply (ShortComplex.Splitting.ofIsIsoOfIsZero (S := T) ?_
      (isZero_single_obj_X shape 0 V 1 zero_ne_one_int.symm)).shortExact
    change IsIso (incl.f 1)
    rw [incl, mkHomFromSingle_f]
    infer_instance
  exact (ShortComplex.Splitting.ofIsZeroOfIsIso (S := T)
    (isZero_single_obj_X shape 1 V n h₁)
    ((disk_zero n h₀ h₁).isIso (isZero_single_obj_X shape 0 V n h₀) _)).shortExact

private lemma stalk_bounded (n : ℤ) : IsBounded (stalk n) := by
  refine ⟨n, n, fun i hi => isZero_single_obj_X shape n V i ?_⟩
  omega

private lemma disk_bounded : IsBounded disk := by
  refine ⟨0, 1, fun i hi => disk_zero i ?_ ?_⟩ <;> omega

private lemma no_splitting : ¬ Nonempty seq.Splitting := by
  rintro ⟨split⟩
  have hd := split.s.comm 0 1
  change split.s.f 0 ≫ disk.d 0 1 = (stalk 0).d 0 1 ≫ split.s.f 1 at hd
  rw [single_obj_d, zero_comp, disk_d] at hd
  have hz : split.s.f 0 ≫ diskIso₀.hom = 0 := by
    rw [← cancel_mono diskIso₁.inv, zero_comp, Category.assoc, hd]
  have hs := congrArg (fun (f : stalk 0 ⟶ stalk 0) => f.f 0) split.s_g
  change split.s.f 0 ≫ proj.f 0 = 𝟙 ((stalk 0).X 0) at hs
  rw [proj, mkHomToSingle_f, ← Category.assoc, hz, zero_comp] at hs
  apply id_V_ne_zero
  let e := singleObjXSelf shape 0 V
  rw [← cancel_epi e.hom, comp_zero, Category.comp_id, ← Category.id_comp e.hom,
    ← hs, zero_comp]

end

end Mo472677Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472677.main) := by
  intro h
  open Mo472677Disproof in
  exact no_splitting (h (Fin 1) ℚ seq seq_exact (stalk_bounded 1) disk_bounded
    (stalk_bounded 0) (fun _ => rep_injective _) (fun _ => rep_injective _)
    (fun _ => rep_injective _))
