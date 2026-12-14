import OMAStatements.S_mo_155422
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.PUnit

/- Crux. For every small groupoid P, every functor p : P ⥤ BD₃, and every
functor i : BC₃ ⥤ P, if p followed by the reflection quotient BD₃ ⥤ BC₂
is naturally isomorphic to the trivial functor and i followed by p is
naturally isomorphic to the rotation inclusion BC₃ ⥤ BD₃, then i is not
naturally isomorphic to inversion on BC₃ followed by i. -/

open CategoryTheory OMA.S_mo_155422

namespace OMA

private def rotations : SmallGroupoid := ⟨SingleObj (Multiplicative (ZMod 3))⟩
private def dihedral : SmallGroupoid := ⟨SingleObj (DihedralGroup 3)⟩
private def reflections : SmallGroupoid := ⟨SingleObj (Multiplicative (ZMod 2))⟩
private def point : SmallGroupoid := ⟨SingleObj PUnit⟩

private def trivial (G : SmallGroupoid) (M : Type) [Group M] :
    G.obj ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map _ := 1
  map_id _ := rfl
  map_comp _ _ := (one_mul 1).symm

private def rotationHom : Multiplicative (ZMod 3) →* DihedralGroup 3 where
  toFun x := DihedralGroup.r x.toAdd
  map_one' := DihedralGroup.one_def.symm
  map_mul' x y := (DihedralGroup.r_mul_r x.toAdd y.toAdd).symm

private def reflectionHom : DihedralGroup 3 →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> decide

private def inversionHom : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3) where
  toFun x := x⁻¹
  map_one' := inv_one
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

private def inclusion : rotations.obj ⥤ dihedral.obj :=
  SingleObj.mapHom _ _ rotationHom

private def projection : dihedral.obj ⥤ reflections.obj :=
  SingleObj.mapHom _ _ reflectionHom

private def inversion : rotations.obj ⥤ rotations.obj :=
  SingleObj.mapHom _ _ inversionHom

private lemma rotation_of_kernel (x : DihedralGroup 3) (h : reflectionHom x = 1) :
    ∃ a : ZMod 3, x = DihedralGroup.r a := by
  cases x with
  | r a => exact ⟨a, rfl⟩
  | sr a =>
    change (Multiplicative.ofAdd (1 : ZMod 2)) = 1 at h
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) h |>.elim

private lemma maps_to_rotation {P : SmallGroupoid} (p : P.obj ⥤ dihedral.obj)
    (h : p ⋙ projection ≅ trivial P (Multiplicative (ZMod 2)))
    {x : P.obj} (k : x ⟶ x) :
    ∃ a : ZMod 3, p.map k = DihedralGroup.r a := by
  let t : Multiplicative (ZMod 2) := h.hom.app x
  have hk := h.hom.naturality k
  change t * reflectionHom (p.map k) = 1 * t at hk
  apply rotation_of_kernel
  apply mul_left_cancel (a := t)
  simpa only [mul_one, one_mul] using hk

private lemma inversion_obstruction (P : SmallGroupoid)
    (p : P.obj ⥤ dihedral.obj) (i : rotations.obj ⥤ P.obj)
    (hq : p ⋙ projection ≅ trivial P (Multiplicative (ZMod 2)))
    (hi : i ⋙ p ≅ inclusion) :
    ¬ Nonempty (i ≅ inversion ⋙ i) := by
  rintro ⟨e⟩
  let x : rotations.obj := SingleObj.star (Multiplicative (ZMod 3))
  let k : x ⟶ x := Multiplicative.ofAdd 1
  let l : x ⟶ x := Multiplicative.ofAdd (-1)
  let a : DihedralGroup 3 := p.map (i.map k)
  let b : DihedralGroup 3 := p.map (i.map l)
  let s : DihedralGroup 3 := p.map (e.hom.app x)
  let t : DihedralGroup 3 := hi.hom.app x
  have hk := hi.hom.naturality k
  have hl := hi.hom.naturality l
  change t * a = DihedralGroup.r 1 * t at hk
  change t * b = DihedralGroup.r (-1) * t at hl
  have hab := (Functor.isoWhiskerRight e p).hom.naturality k
  change s * a = b * s at hab
  obtain ⟨c, hc⟩ := maps_to_rotation p hq (e.hom.app x)
  obtain ⟨d, hd⟩ := maps_to_rotation p hq (i.map l)
  have hcomm : b * s = s * b := by
    change s = DihedralGroup.r c at hc
    change b = DihedralGroup.r d at hd
    rw [hc, hd, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  have heq : a = b := mul_left_cancel (hab.trans hcomm)
  have hrot : DihedralGroup.r (1 : ZMod 3) = DihedralGroup.r (-1) :=
    mul_right_cancel (hk.symm.trans ((congrArg (t * ·) heq).trans hl))
  exact (by decide : DihedralGroup.r (1 : ZMod 3) ≠ DihedralGroup.r (-1)) hrot

private lemma map_eq_iff {G H : SmallGroupoid} (F F' : G.obj ⥤ H.obj) :
    hoQuotient.map F = hoQuotient.map F' ↔ Nonempty (F ≅ F') :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := natIsoSetoid G H) h⟩

private lemma map_surjective {X Y : HoGpd} (f : X ⟶ Y) :
    ∃ F : X.val.obj ⥤ Y.val.obj, hoQuotient.map F = f := by
  exact Quotient.exists_rep f

private def pointMorphism (G : SmallGroupoid) : G.obj ⥤ point.obj :=
  trivial G PUnit

private def basepoint : point.obj ⥤ reflections.obj :=
  trivial point (Multiplicative (ZMod 2))

private lemma pointMorphism_unique {G : SmallGroupoid} (F : G.obj ⥤ point.obj) :
    F = pointMorphism G := by
  apply Functor.hext
  · intro x
    exact @Subsingleton.elim (SingleObj PUnit.{1}) inferInstance _ _
  · intro x y k
    change HEq (α := PUnit.{1}) _ (β := PUnit.{1}) _
    exact heq_of_eq (Subsingleton.elim _ _)

private lemma rotation_cone :
    hoQuotient.map inclusion ≫ hoQuotient.map projection =
      hoQuotient.map (pointMorphism rotations) ≫ hoQuotient.map basepoint := by
  apply (map_eq_iff (inclusion ⋙ projection) (pointMorphism rotations ⋙ basepoint)).2
  exact ⟨Iso.refl _⟩

private def inversion_twists_inclusion : inversion ⋙ inclusion ≅ inclusion := by
  refine NatIso.ofComponents (fun x => (Groupoid.isoEquivHom
    ((inversion ⋙ inclusion).obj x) (inclusion.obj x)).symm (DihedralGroup.sr 0)) ?_
  intro x y k
  let z : ZMod 3 := Multiplicative.toAdd k
  change @Eq (DihedralGroup 3) (DihedralGroup.sr 0 * DihedralGroup.r (-z))
    (DihedralGroup.r z * DihedralGroup.sr 0)
  rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub]

private lemma specific_no_pullback (P : HoGpd)
    (p₁ : P ⟶ hoQuotient.obj dihedral) (p₂ : P ⟶ hoQuotient.obj point) :
    ¬ IsPullbackSquare (hoQuotient.map projection) (hoQuotient.map basepoint) p₁ p₂ := by
  intro h
  obtain ⟨p, hp⟩ := map_surjective p₁
  obtain ⟨q, hq⟩ := map_surjective p₂
  have hcomm := h.1
  rw [← hp, ← hq] at hcomm
  have htriv : Nonempty (p ⋙ projection ≅ trivial P.val (Multiplicative (ZMod 2))) :=
    (map_eq_iff (p ⋙ projection) (q ⋙ basepoint)).1 hcomm
  obtain ⟨w, hw, uniq⟩ := h.2 (hoQuotient.obj rotations)
    (hoQuotient.map inclusion) (hoQuotient.map (pointMorphism rotations)) rotation_cone
  obtain ⟨i, hi⟩ := map_surjective w
  have hip : Nonempty (i ⋙ p ≅ inclusion) := by
    apply (map_eq_iff (i ⋙ p) inclusion).1
    change hoQuotient.map i ≫ hoQuotient.map p = _
    rw [hi, hp]
    exact hw.1
  have htwist : hoQuotient.map inversion ≫ hoQuotient.map inclusion =
      hoQuotient.map inclusion :=
    (map_eq_iff (inversion ⋙ inclusion) inclusion).2 ⟨inversion_twists_inclusion⟩
  have hpoint : hoQuotient.map inversion ≫ hoQuotient.map (pointMorphism rotations) =
      hoQuotient.map (pointMorphism rotations) :=
    congrArg (fun F => hoQuotient.map F)
      (pointMorphism_unique (inversion ⋙ pointMorphism rotations))
  have hwi := uniq (hoQuotient.map inversion ≫ w)
    ⟨by rw [Category.assoc, hw.1, htwist], by rw [Category.assoc, hw.2, hpoint]⟩
  have hieq : Nonempty (i ≅ inversion ⋙ i) := by
    apply (map_eq_iff i (inversion ⋙ i)).1
    change hoQuotient.map i = hoQuotient.map inversion ≫ hoQuotient.map i
    exact hi.trans (hwi.symm.trans (congrArg (hoQuotient.map inversion ≫ ·) hi.symm))
  obtain ⟨et⟩ := htriv
  obtain ⟨ei⟩ := hip
  exact inversion_obstruction P.val p i et ei hieq

private lemma equivalence_iff {G H : SmallGroupoid} (F : G.obj ⥤ H.obj) :
    F.IsEquivalence ↔ IsIso (hoQuotient.map F) := by
  constructor
  · intro h
    let e := F.asEquivalence
    refine ⟨⟨hoQuotient.map e.inverse, ?_, ?_⟩⟩
    · exact (map_eq_iff (F ⋙ e.inverse) (𝟭 G.obj)).2 ⟨e.unitIso.symm⟩
    · exact (map_eq_iff (e.inverse ⋙ F) (𝟭 H.obj)).2 ⟨e.counitIso⟩
  · intro h
    obtain ⟨K, hK⟩ : ∃ K : H.obj ⥤ G.obj,
        hoQuotient.map K = inv (hoQuotient.map F) :=
      map_surjective (inv (hoQuotient.map F))
    have h₁ : Nonempty (F ⋙ K ≅ 𝟭 G.obj) :=
      (map_eq_iff (F ⋙ K) (𝟭 G.obj)).1
        (show hoQuotient.map F ≫ hoQuotient.map K = 𝟙 _ by
          rw [hK, IsIso.hom_inv_id])
    have h₂ : Nonempty (K ⋙ F ≅ 𝟭 H.obj) :=
      (map_eq_iff (K ⋙ F) (𝟭 H.obj)).1
        (show hoQuotient.map K ≫ hoQuotient.map F = 𝟙 _ by
          rw [hK, IsIso.inv_hom_id])
    obtain ⟨unit⟩ := h₁
    obtain ⟨counit⟩ := h₂
    exact (CategoryTheory.Equivalence.mk F K unit.symm counit).isEquivalence_functor

private def paths (H : SmallGroupoid) : SmallGroupoid :=
  isoCommaGroupoid (𝟭 H.obj) (𝟭 H.obj)

private def pathFst (H : SmallGroupoid) : paths H ⟶ H :=
  isoCommaFst (𝟭 H.obj) (𝟭 H.obj)

private def pathSnd (H : SmallGroupoid) : paths H ⟶ H :=
  isoCommaSnd (𝟭 H.obj) (𝟭 H.obj)

private lemma isoCommaHom_ext {G₁ G₂ H : SmallGroupoid}
    {F₁ : G₁.obj ⥤ H.obj} {F₂ : G₂.obj ⥤ H.obj}
    {X Y : IsoCommaObj F₁ F₂} {f g : IsoCommaHom X Y}
    (hl : f.left = g.left) (hr : f.right = g.right) : f = g := by
  cases f
  cases g
  cases hl
  cases hr
  rfl

private def pathLift {G H : SmallGroupoid} {F₁ F₂ : G.obj ⥤ H.obj}
    (e : F₁ ≅ F₂) : G ⟶ paths H where
  obj X := ⟨F₁.obj X, F₂.obj X, e.app X⟩
  map f := ⟨F₁.map f, F₂.map f, e.hom.naturality f⟩
  map_id X := by
    apply isoCommaHom_ext
    · exact F₁.map_id X
    · exact F₂.map_id X
  map_comp f g := by
    apply isoCommaHom_ext
    · exact F₁.map_comp f g
    · exact F₂.map_comp f g

private def pathDiagonal (H : SmallGroupoid) : H ⟶ paths H :=
  pathLift (Iso.refl (𝟭 H.obj))

private lemma pathDiagonal_equivalence (H : SmallGroupoid) :
    (show H.obj ⥤ (paths H).obj from pathDiagonal H).IsEquivalence := by
  let d : H.obj ⥤ (paths H).obj := pathDiagonal H
  let p : (paths H).obj ⥤ H.obj := pathFst H
  have eps : p ⋙ d ≅ 𝟭 (paths H).obj := by
    refine NatIso.ofComponents (fun X => ?_) ?_
    · exact (Groupoid.isoEquivHom _ _).symm ⟨𝟙 X.left, X.iso.hom, rfl⟩
    · intro X Y f
      apply isoCommaHom_ext
      · change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
        simp
      · exact f.comm
  exact (CategoryTheory.Equivalence.mk d p (Iso.refl _) eps).isEquivalence_functor

private lemma inverts_implies_respects {C : Type 1} [Category.{0, 1} C]
    (Φ : SmallGroupoid ⥤ C)
    (hΦ : ∀ (G H : SmallGroupoid) (F : G.obj ⥤ H.obj),
      F.IsEquivalence → IsIso (Φ.map F))
    (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj) (h : Nonempty (F₁ ≅ F₂)) :
    Φ.map F₁ = Φ.map F₂ := by
  obtain ⟨e⟩ := h
  let d := pathDiagonal H
  let p₁ := pathFst H
  let p₂ := pathSnd H
  have hd : IsIso (Φ.map d) := hΦ H (paths H) d (pathDiagonal_equivalence H)
  have h₁ : d ≫ p₁ = 𝟙 H := rfl
  have h₂ : d ≫ p₂ = 𝟙 H := rfl
  have hp : Φ.map p₁ = Φ.map p₂ := by
    apply (cancel_epi (Φ.map d)).1
    rw [← Φ.map_comp, ← Φ.map_comp, h₁, h₂]
  let l : G ⟶ paths H := pathLift e
  change Φ.map (l ≫ p₁) = Φ.map (l ≫ p₂)
  rw [Φ.map_comp, Φ.map_comp, hp]

private def factorThrough {C : Type 1} [Category.{0, 1} C]
    (Φ : SmallGroupoid ⥤ C)
    (hΦ : ∀ (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj),
      Nonempty (F₁ ≅ F₂) → Φ.map F₁ = Φ.map F₂) : HoGpd ⥤ C where
  obj G := Φ.obj G.val
  map {G H} f := Quotient.lift (fun F : G.val.obj ⥤ H.val.obj => Φ.map F)
    (fun F F' h => hΦ G.val H.val F F' h) f
  map_id G := Φ.map_id G.val
  map_comp {G H X} f g :=
    Quotient.inductionOn₂ f g (fun F F' => Φ.map_comp F F')

private lemma factorization {C : Type 1} [Category.{0, 1} C]
    (Φ : SmallGroupoid ⥤ C)
    (hΦ : ∀ (G H : SmallGroupoid) (F₁ F₂ : G.obj ⥤ H.obj),
      Nonempty (F₁ ≅ F₂) → Φ.map F₁ = Φ.map F₂) :
    ∃! Ψ : HoGpd ⥤ C, hoQuotient ⋙ Ψ = Φ := by
  refine ⟨factorThrough Φ hΦ, ?_, ?_⟩
  · rfl
  · intro Ψ h
    apply Functor.hext
    · rintro ⟨G⟩
      exact Functor.congr_obj h G
    · intro X Y f
      obtain ⟨F, rfl⟩ := map_surjective f
      change HEq ((hoQuotient ⋙ Ψ).map F) (Φ.map F)
      cases h
      rfl

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_155422.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H F
    exact OMA.equivalence_iff F
  · intro C _ Φ hΦ
    exact ⟨OMA.inverts_implies_respects Φ hΦ,
      OMA.factorization Φ (OMA.inverts_implies_respects Φ hΦ)⟩
  · exact ⟨OMA.dihedral, OMA.point, OMA.reflections, OMA.projection, OMA.basepoint,
      OMA.specific_no_pullback _ _ _⟩
  · refine ⟨hoQuotient.obj OMA.dihedral, hoQuotient.obj OMA.point,
      hoQuotient.obj OMA.reflections, hoQuotient.map OMA.projection,
      hoQuotient.map OMA.basepoint, ?_⟩
    rintro ⟨P, p₁, p₂, h⟩
    exact OMA.specific_no_pullback P p₁ p₂ h
