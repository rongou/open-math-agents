import OMAStatements.S_mo_466187
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open OMA.S_mo_466187

namespace OMA.Mo466187

open Pretriangulated
open DerivedCategory.HomologySequence

variable [boundedConstructible.IsTriangulated]

private noncomputable abbrev standard : TStructure SheafComplex := DerivedCategory.TStructure.t

private lemma perv_bounded_above (p : TStructure ConstructibleDerived)
    (hp : IsPerverseStructure p) (X : ConstructibleDerived) :
    ∃ k, p.IsLE X k := by
  obtain ⟨m, hm⟩ := X.property.1.2
  have : X.obj.IsLE m := hm
  have hz : IsZero (usualCohomology X.obj (m + 1)) :=
    (DerivedCategory.isLE_iff X.obj m).mp hm _ (by omega)
  refine ⟨m + 1, ⟨(hp X _).2 ⟨standard.isLE_of_le X.obj m _ (by omega), ?_⟩⟩⟩
  have hs : {x : ℂ | ¬ IsZero (stalk (usualCohomology X.obj (m + 1)) x)} = ∅ := by
    ext x
    have h : IsZero (stalk (usualCohomology X.obj (m + 1)) x) :=
      (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp hz x
    simp [h]
  rw [hs]
  exact Set.finite_empty

private lemma truncLE_ge (p : TStructure ConstructibleDerived)
    (X : ConstructibleDerived) (a b : ℤ) [p.IsGE X a] :
    p.IsGE ((p.truncLE b).obj X) a := by
  let e := (p.truncGELEIsoTruncGELT a b (b + 1) rfl).app X
  let f := (p.truncGELTIsoLTGE a (b + 1)).app X
  let g := (p.truncLT (b + 1)).mapIso (asIso ((p.truncGEπ a).app X))
  exact p.isGE_of_iso
    (e ≪≫ f ≪≫ g.symm ≪≫ ((p.truncLEIsoTruncLT b (b + 1) rfl).app X).symm) a

private lemma truncGE_le (p : TStructure ConstructibleDerived)
    (X : ConstructibleDerived) (a b : ℤ) [p.IsLE X b] :
    p.IsLE ((p.truncGE a).obj X) b := by
  let e := (p.truncGE a).mapIso (asIso ((p.truncLEι b).app X))
  let f := (p.truncGELEIsoTruncGELT a b (b + 1) rfl).app X
  have : p.IsLE ((p.truncGELT a (b + 1)).obj X) b := by
    convert (inferInstance : p.IsLE ((p.truncGELT a (b + 1)).obj X) (b + 1 - 1)) using 1; omega
  exact p.isLE_of_iso (f.symm ≪≫ e) b

variable {p : TStructure ConstructibleDerived}
variable {P : ConstructibleDerived ⥤ ConstructibleDerived}

private lemma projected_single [P.CommShift ℤ] (hP : IsProjector P)
    (he : ∀ (C : ConstructibleDerived) (n : ℤ),
      (p.le n C → p.le n (P.obj C)) ∧ (p.ge n C → p.ge n (P.obj C)))
    (hc : PervZeroCharacterization p) (X : ConstructibleDerived) (n : ℤ)
    [p.IsLE X n] [p.IsGE X n] :
    ∃ F : PlaneSheaf,
      Nonempty ((P.obj X).obj ≅ (DerivedCategory.singleFunctor PlaneSheaf (n - 1)).obj F) := by
  have hl := (p.isLE_shift_iff X n n 0).2 (inferInstance : p.IsLE X n)
  have hg := (p.isGE_shift_iff X n n 0).2 (inferInstance : p.IsGE X n)
  obtain ⟨F, _, _, ⟨f⟩⟩ := (hc (P.obj (X⟦n⟧))).mp
    ⟨(he _ _).1 hl.le, (he _ _).2 hg.ge, hP.1 _⟩
  let i := boundedConstructible.ι
  let e := i.mapIso ((P.commShiftIso n).app X) ≪≫ (i.commShiftIso n).app (P.obj X)
  let s := DerivedCategory.singleFunctors PlaneSheaf
  let g := e.symm ≪≫ f ≪≫ (s.shiftIso 1 (-1) 0 (by omega)).app F ≪≫
    ((s.shiftIso n (-1) (n - 1) (by omega)).app F).symm
  exact ⟨F, ⟨(shiftFunctor SheafComplex n).preimageIso g⟩⟩

private noncomputable abbrev projectedTriangle
    (p : TStructure ConstructibleDerived) (P : ConstructibleDerived ⥤ ConstructibleDerived)
    [P.CommShift ℤ]
    (a b : ℤ) (h : a + 1 = b) (X : ConstructibleDerived) : Triangle SheafComplex :=
  (P ⋙ boundedConstructible.ι).mapTriangle.obj ((p.triangleLEGE a b h).obj X)

private lemma projectedTriangle_distinguished [P.CommShift ℤ] [P.IsTriangulated]
    (a b : ℤ) (h : a + 1 = b) (X : ConstructibleDerived) :
    projectedTriangle p P a b h X ∈ distTriang SheafComplex :=
  (P ⋙ boundedConstructible.ι).map_distinguished _ (p.triangleLEGE_distinguished a b h X)

omit [boundedConstructible.IsTriangulated] in
private lemma middle_zero {T : Triangle SheafComplex} (hT : T ∈ distTriang SheafComplex)
    (i : ℤ) (h₁ : IsZero (usualCohomology T.obj₁ i))
    (h₃ : IsZero (usualCohomology T.obj₃ i)) :
    IsZero (usualCohomology T.obj₂ i) :=
  (exact₂ T hT i).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

variable [P.CommShift ℤ] [P.IsTriangulated]
variable (hp : IsPerverseStructure p) (hP : IsProjector P)
variable (he : ∀ (C : ConstructibleDerived) (n : ℤ),
  (p.le n C → p.le n (P.obj C)) ∧ (p.ge n C → p.ge n (P.obj C)))
variable (hc : PervZeroCharacterization p)

include hP he hc in
private lemma projected_ge_aux (k : ℤ) (d : ℕ) (X : ConstructibleDerived)
    [p.IsGE X k] [p.IsLE X (k + (d : ℤ))] : (P.obj X).obj.IsGE (k - 1) := by
  induction d generalizing X with
  | zero =>
    have : p.IsLE X k := by simpa using (inferInstance : p.IsLE X (k + ((0 : ℕ) : ℤ)))
    obtain ⟨F, ⟨e⟩⟩ := projected_single hP he hc X k
    exact standard.isGE_of_iso e.symm _
  | succ d ih =>
    let m : ℤ := k + (d : ℤ)
    let T := projectedTriangle p P m (m + 1) rfl X
    have hT : T ∈ distTriang SheafComplex := projectedTriangle_distinguished (p := p) (P := P) _ _ rfl X
    have : p.IsLE X (m + 1) := by
      simpa [m, Nat.cast_succ, add_assoc] using
        (inferInstance : p.IsLE X (k + ((d + 1 : ℕ) : ℤ)))
    have : p.IsGE ((p.truncLE m).obj X) k := truncLE_ge p X k m
    have : p.IsLE ((p.truncGE (m + 1)).obj X) (m + 1) := truncGE_le p X _ _
    have h₁ : T.obj₁.IsGE (k - 1) := ih ((p.truncLE m).obj X)
    obtain ⟨F, ⟨e⟩⟩ := projected_single hP he hc ((p.truncGE (m + 1)).obj X) (m + 1)
    have h₃ : T.obj₃.IsGE (m + 1 - 1) := standard.isGE_of_iso e.symm _
    apply (DerivedCategory.isGE_iff _ _).2
    intro i hi
    have hd : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
    exact middle_zero hT i ((DerivedCategory.isGE_iff _ _).1 h₁ _ hi)
      ((DerivedCategory.isGE_iff _ _).1 h₃ _ (by dsimp [m]; omega))

include hp hP he hc in
private lemma projected_ge (X : ConstructibleDerived) (n : ℤ) [p.IsGE X n] :
    (P.obj X).obj.IsGE (n - 1) := by
  obtain ⟨m, hm⟩ := perv_bounded_above p hp X
  have : p.IsLE X m := hm
  let d := (m - n).toNat
  have : p.IsLE X (n + (d : ℤ)) := p.isLE_of_le X m _ (by dsimp [d]; omega)
  exact projected_ge_aux hP he hc n d X

include hp hP he hc in
private lemma projected_le (X : ConstructibleDerived) (n : ℤ) [p.IsLE X n] :
    (P.obj X).obj.IsLE (n - 1) := by
  let T := projectedTriangle p P (n - 1) n (by omega) X
  have hT : T ∈ distTriang SheafComplex := projectedTriangle_distinguished (p := p) (P := P) _ _ _ X
  have : p.IsLE ((p.truncGE n).obj X) n := truncGE_le p X n n
  obtain ⟨F, ⟨e⟩⟩ := projected_single hP he hc ((p.truncGE n).obj X) n
  have h₃ : T.obj₃.IsLE (n - 1) := standard.isLE_of_iso e.symm _
  have h₁ : T.obj₁.IsLE (n - 1) :=
    ((hp _ _).1 ((he ((p.truncLE (n - 1)).obj X) _).1 (p.le_of_isLE _ _))).1
  apply (DerivedCategory.isLE_iff _ _).2
  intro i hi
  exact middle_zero hT i ((DerivedCategory.isLE_iff _ _).1 h₁ _ hi)
    ((DerivedCategory.isLE_iff _ _).1 h₃ _ hi)

include he in
private lemma compare_truncations (a b : ℤ) (h : a + 1 = b) (X : ConstructibleDerived) :
    Nonempty (P.mapTriangle.obj ((p.triangleLEGE a b h).obj X) ≅
      (p.triangleLEGE a b h).obj (P.obj X)) := by
  let T := (p.triangleLEGE a b h).obj X
  let T' := (p.triangleLEGE a b h).obj (P.obj X)
  have hl : p.IsLE (P.obj T.obj₁) a :=
    ⟨(he ((p.truncLE a).obj X) a).1 (p.le_of_isLE _ _)⟩
  have hg : p.IsGE (P.obj T.obj₃) b :=
    ⟨(he ((p.truncGE b).obj X) b).2 (p.ge_of_isGE _ _)⟩
  have hl' : p.IsLE ((p.truncLE a).obj (P.obj X)) a := inferInstance
  have hg' : p.IsGE ((p.truncGE b).obj (P.obj X)) b := inferInstance
  obtain ⟨e, _⟩ := p.triangle_iso_exists (T := P.mapTriangle.obj T) (T' := T')
    (P.map_distinguished _ (p.triangleLEGE_distinguished a b h X))
    (p.triangleLEGE_distinguished a b h (P.obj X))
    (Iso.refl (P.obj X)) a b hl hg hl' hg' (by omega)
  exact ⟨e⟩

omit [boundedConstructible.IsTriangulated] in
private noncomputable def left_cohomology_iso {T : Triangle SheafComplex}
    (hT : T ∈ distTriang SheafComplex) (i : ℤ)
    (hz : T.obj₃.IsGE (i + 1)) :
    usualCohomology T.obj₁ i ≅ usualCohomology T.obj₂ i := by
  let H := DerivedCategory.homologyFunctor PlaneSheaf i
  haveI : Epi (H.map T.mor₁) := (epi_homologyMap_mor₁_iff T hT i).2
    (((DerivedCategory.isGE_iff _ _).1 hz i (by omega)).eq_of_tgt _ _)
  haveI : Mono (H.map T.mor₁) := (mono_homologyMap_mor₁_iff T hT (i - 1) i).2
    (((DerivedCategory.isGE_iff _ _).1 hz (i - 1) (by omega)).eq_of_src _ _)
  have h : IsIso (H.map T.mor₁) := isIso_of_mono_of_epi _
  exact @asIso PlaneSheaf _ (H.obj T.obj₁) (H.obj T.obj₂) (H.map T.mor₁) h

omit [boundedConstructible.IsTriangulated] in
private noncomputable def right_cohomology_iso {T : Triangle SheafComplex}
    (hT : T ∈ distTriang SheafComplex) (i : ℤ)
    (hz : T.obj₁.IsLE (i - 1)) :
    usualCohomology T.obj₂ i ≅ usualCohomology T.obj₃ i := by
  let H := DerivedCategory.homologyFunctor PlaneSheaf i
  haveI : Mono (H.map T.mor₂) := (mono_homologyMap_mor₂_iff T hT i).2
    (((DerivedCategory.isLE_iff _ _).1 hz i (by omega)).eq_of_src _ _)
  haveI : Epi (H.map T.mor₂) := (epi_homologyMap_mor₂_iff T hT i (i + 1)).2
    (((DerivedCategory.isLE_iff _ _).1 hz (i + 1) (by omega)).eq_of_tgt _ _)
  have h : IsIso (H.map T.mor₂) := isIso_of_mono_of_epi _
  exact @asIso PlaneSheaf _ (H.obj T.obj₂) (H.obj T.obj₃) (H.map T.mor₂) h

end OMA.Mo466187

open OMA.Mo466187 in
open Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_466187.main := by
  intro inst p P hp hP hE hc C n
  obtain ⟨hShift, hT, he⟩ := hE
  let L := (p.truncLE n).obj C
  let B := (p.truncGE n).obj L
  have : p.IsLE B n := truncGE_le p L n n
  obtain ⟨F, ⟨f⟩⟩ := projected_single hP he hc B n
  obtain ⟨a⟩ := compare_truncations (P := P) he n (n + 1) rfl C
  obtain ⟨b⟩ := compare_truncations (P := P) he (n - 1) n (by omega) L
  let e : (P.obj B).obj ≅ ((p.truncGELE n n).obj (P.obj C)).obj :=
    boundedConstructible.ι.mapIso
      (Triangle.π₃.mapIso b ≪≫ (p.truncGE n).mapIso (Triangle.π₁.mapIso a))
  let T₁ := projectedTriangle p P n (n + 1) rfl C
  let T₂ := projectedTriangle p P (n - 1) n (by omega) L
  have h₁ : T₁ ∈ distTriang SheafComplex :=
    projectedTriangle_distinguished (p := p) (P := P) _ _ _ _
  have h₂ : T₂ ∈ distTriang SheafComplex :=
    projectedTriangle_distinguished (p := p) (P := P) _ _ _ _
  have hg : T₁.obj₃.IsGE (n - 1 + 1) := by
    rw [show n - 1 + 1 = n + 1 - 1 by omega]
    exact projected_ge hp hP he hc ((p.truncGE (n + 1)).obj C) (n + 1)
  have hl : T₂.obj₁.IsLE (n - 1 - 1) :=
    projected_le hp hP he hc ((p.truncLE (n - 1)).obj L) (n - 1)
  let H := DerivedCategory.homologyFunctor PlaneSheaf (n - 1)
  let q : F ≅ usualCohomology (P.obj C).obj (n - 1) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso PlaneSheaf (n - 1)).app F).symm ≪≫
      H.mapIso f.symm ≪≫ (right_cohomology_iso h₂ (n - 1) hl).symm ≪≫
      left_cohomology_iso h₁ (n - 1) hg
  exact ⟨(shiftFunctor SheafComplex n).mapIso (e.symm ≪≫ f) ≪≫
    ((DerivedCategory.singleFunctors PlaneSheaf).shiftIso n (-1) (n - 1) (by omega)).app F ≪≫
    (((DerivedCategory.singleFunctors PlaneSheaf).shiftIso 1 (-1) 0 (by omega)).app F).symm ≪≫
    (shiftFunctor SheafComplex (1 : ℤ)).mapIso
      ((DerivedCategory.singleFunctor PlaneSheaf 0).mapIso q)⟩
