import Mathlib.Init

/-!
Formalization of MathOverflow 323298:
"Requirement for weak pullback to be a Lie groupoid (Moerdijk)"

Given morphisms `φ : G → K` and `ψ : H → K` of Lie groupoids (modeled internally in any
category with a class of submersions), Moerdijk's single submersion hypothesis
`IsSubmersion (t_K ∘ pr₂ : G₀ ×_{φ₀, K₀, s_K} K₁ → K₀)` suffices to ensure that the
weak pullback / 2-fibre product `G ×_K H` is a Lie groupoid—in particular, both its
object and morphism manifolds exist as the iterated pullbacks
  `(G ×_K H)₀ = (G₀ ×_{φ₀, K₀, s_K} K₁) ×_{t_K ∘ pr₂, K₀, ψ₀} H₀`,
  `(G ×_K H)₁ = (G₁ ×_{t_K ∘ φ₁, K₀, s_K} K₁) ×_{t_K ∘ pr₂, K₀, s_K ∘ ψ₁} H₁`,
and its source and target maps
  `s(u, γ, v) = (s(u), γ ∘ φ(u), s(v))`,
  `t(u, γ, v) = (t(u), ψ(v) ∘ γ, t(v))`
are morphisms and submersions, without assuming `φ` or `ψ` to be submersions.
Moreover, we exhibit an explicit instance satisfying Moerdijk's hypothesis in which
neither `φ` nor `ψ` is a submersion on objects or on morphisms.
-/

namespace OMA.S_mo_323298

universe u

/-- A pullback square for `f : X → Z` and `g : Y → Z` in a category. -/
structure PullbackSquare (Obj : Type u) (Hom : Obj → Obj → Type u)
    (comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z)
    {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z) where
  apex : Obj
  fst : Hom apex X
  snd : Hom apex Y
  comm : comp f fst = comp g snd
  lift : ∀ {W : Obj} (a : Hom W X) (b : Hom W Y), comp f a = comp g b → Hom W apex
  fst_lift : ∀ {W : Obj} (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp fst (lift a b h) = a
  snd_lift : ∀ {W : Obj} (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp snd (lift a b h) = b
  lift_unique : ∀ {W : Obj} (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b)
    (u : Hom W apex), comp fst u = a → comp snd u = b → u = lift a b h

/-- Universal property of a pullback square for `f : X → Z` and `g : Y → Z`. -/
structure IsPullback (Obj : Type u) (Hom : Obj → Obj → Type u)
    (comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z)
    {P X Y Z : Obj} (q1 : Hom P X) (q2 : Hom P Y) (f : Hom X Z) (g : Hom Y Z) : Prop where
  comm : comp f q1 = comp g q2
  univ : ∀ {W : Obj} (a : Hom W X) (b : Hom W Y),
    comp f a = comp g b →
    ∃ u : Hom W P, comp q1 u = a ∧ comp q2 u = b ∧
      ∀ v : Hom W P, comp q1 v = a → comp q2 v = b → v = u

/-- A category equipped with a class of submersions (e.g. smooth manifolds and submersions):
isomorphisms are submersions, submersions are closed under composition, and pullbacks of
submersions along arbitrary morphisms exist and are submersions. -/
structure SubmersionCategory where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  IsSubmersion : ∀ {X Y : Obj}, Hom X Y → Prop
  iso_subm : ∀ {X Y : Obj} (f : Hom X Y) (g : Hom Y X),
    comp g f = id X → comp f g = id Y → IsSubmersion f
  comp_subm : ∀ {X Y Z : Obj} {g : Hom Y Z} {f : Hom X Y},
    IsSubmersion g → IsSubmersion f → IsSubmersion (comp g f)
  pb : ∀ {X Y Z : Obj} (f : Hom X Z) (p : Hom Y Z), IsSubmersion p →
    PullbackSquare Obj Hom comp f p
  pb_fst_subm : ∀ {X Y Z : Obj} (f : Hom X Z) (p : Hom Y Z) (hp : IsSubmersion p),
    IsSubmersion (pb f p hp).fst

/-- An internal Lie groupoid in a category with submersions. -/
structure LieGroupoid (C : SubmersionCategory.{u}) where
  obj : C.Obj
  mor : C.Obj
  src : C.Hom mor obj
  tgt : C.Hom mor obj
  src_subm : C.IsSubmersion src
  tgt_subm : C.IsSubmersion tgt
  unit : C.Hom obj mor
  inv : C.Hom mor mor
  mul : C.Hom (C.pb src tgt tgt_subm).apex mor
  src_unit : C.comp src unit = C.id obj
  tgt_unit : C.comp tgt unit = C.id obj
  src_inv : C.comp src inv = tgt
  tgt_inv : C.comp tgt inv = src
  src_mul : C.comp src mul = C.comp src (C.pb src tgt tgt_subm).snd
  tgt_mul : C.comp tgt mul = C.comp tgt (C.pb src tgt tgt_subm).fst
  mul_left_unit : ∀ {W : C.Obj} (f : C.Hom W mor)
    (h : C.comp src (C.comp unit (C.comp tgt f)) = C.comp tgt f),
    C.comp mul ((C.pb src tgt tgt_subm).lift (C.comp unit (C.comp tgt f)) f h) = f
  mul_right_unit : ∀ {W : C.Obj} (f : C.Hom W mor)
    (h : C.comp src f = C.comp tgt (C.comp unit (C.comp src f))),
    C.comp mul ((C.pb src tgt tgt_subm).lift f (C.comp unit (C.comp src f)) h) = f
  mul_left_inv : ∀ {W : C.Obj} (f : C.Hom W mor)
    (h : C.comp src (C.comp inv f) = C.comp tgt f),
    C.comp mul ((C.pb src tgt tgt_subm).lift (C.comp inv f) f h) =
      C.comp unit (C.comp src f)
  mul_right_inv : ∀ {W : C.Obj} (f : C.Hom W mor)
    (h : C.comp src f = C.comp tgt (C.comp inv f)),
    C.comp mul ((C.pb src tgt tgt_subm).lift f (C.comp inv f) h) =
      C.comp unit (C.comp tgt f)
  mul_assoc : ∀ {W : C.Obj} (f g k : C.Hom W mor)
    (hfg : C.comp src f = C.comp tgt g)
    (hgk : C.comp src g = C.comp tgt k)
    (h1 : C.comp src (C.comp mul ((C.pb src tgt tgt_subm).lift f g hfg)) = C.comp tgt k)
    (h2 : C.comp src f = C.comp tgt (C.comp mul ((C.pb src tgt tgt_subm).lift g k hgk))),
    C.comp mul ((C.pb src tgt tgt_subm).lift
      (C.comp mul ((C.pb src tgt tgt_subm).lift f g hfg)) k h1) =
    C.comp mul ((C.pb src tgt tgt_subm).lift
      f (C.comp mul ((C.pb src tgt tgt_subm).lift g k hgk)) h2)

/-- A morphism (smooth functor) of Lie groupoids, without any submersion assumption. -/
structure LieGroupoidMorphism {C : SubmersionCategory.{u}} (G K : LieGroupoid C) where
  mapObj : C.Hom G.obj K.obj
  mapMor : C.Hom G.mor K.mor
  map_src : C.comp K.src mapMor = C.comp mapObj G.src
  map_tgt : C.comp K.tgt mapMor = C.comp mapObj G.tgt
  map_unit : C.comp mapMor G.unit = C.comp K.unit mapObj
  map_mul : ∀ {W : C.Obj} (f g : C.Hom W G.mor)
    (hG : C.comp G.src f = C.comp G.tgt g)
    (hK : C.comp K.src (C.comp mapMor f) = C.comp K.tgt (C.comp mapMor g)),
    C.comp mapMor (C.comp G.mul ((C.pb G.src G.tgt G.tgt_subm).lift f g hG)) =
      C.comp K.mul ((C.pb K.src K.tgt K.tgt_subm).lift
        (C.comp mapMor f) (C.comp mapMor g) hK)

/-- Main theorem (Moerdijk's weak pullback criterion for Lie groupoids):
1. For any category with submersions `C` and morphisms `φ : G → K`, `ψ : H → K` of Lie
   groupoids in `C`, if `t_K ∘ pr₂ : G₀ ×_{φ₀, K₀, s_K} K₁ → K₀` is a submersion, then
   the weak pullback `W = G ×_K H` exists as a Lie groupoid in `C` (with `W.src` and
   `W.tgt` submersions) whose object and morphism spaces satisfy the exact iterated
   pullback descriptions and source/target formulas
     `s(u, γ, v) = (s(u), γ ∘ φ(u), s(v))`,
     `t(u, γ, v) = (t(u), ψ(v) ∘ γ, t(v))`,
   without requiring `φ` or `ψ` to be submersions.
2. There exists a category with submersions `C` and Lie groupoid morphisms `φ : G → K`,
   `ψ : H → K` satisfying Moerdijk's submersion hypothesis while neither `φ` nor `ψ` is
   a submersion on objects or on morphisms. -/
theorem main :
    (∀ (C : SubmersionCategory.{u}) (G H K : LieGroupoid C)
       (φ : LieGroupoidMorphism G K) (ψ : LieGroupoidMorphism H K),
       let pbGK := C.pb φ.mapObj K.src K.src_subm
       let pbG1K := C.pb (C.comp K.tgt φ.mapMor) K.src K.src_subm
       C.IsSubmersion (C.comp K.tgt pbGK.snd) →
       ∃ (W : LieGroupoid C)
         (objGK : C.Hom W.obj pbGK.apex) (objH : C.Hom W.obj H.obj)
         (morGK : C.Hom W.mor pbG1K.apex) (morH : C.Hom W.mor H.mor),
         IsPullback C.Obj C.Hom C.comp objGK objH (C.comp K.tgt pbGK.snd) ψ.mapObj ∧
         IsPullback C.Obj C.Hom C.comp morGK morH
           (C.comp K.tgt pbG1K.snd) (C.comp K.src ψ.mapMor) ∧
         C.comp (C.comp pbGK.fst objGK) W.src = C.comp G.src (C.comp pbG1K.fst morGK) ∧
         (∃ h : C.Hom W.mor (C.pb K.src K.tgt K.tgt_subm).apex,
           C.comp (C.pb K.src K.tgt K.tgt_subm).fst h = C.comp pbG1K.snd morGK ∧
           C.comp (C.pb K.src K.tgt K.tgt_subm).snd h =
             C.comp φ.mapMor (C.comp pbG1K.fst morGK) ∧
           C.comp (C.comp pbGK.snd objGK) W.src = C.comp K.mul h) ∧
         C.comp objH W.src = C.comp H.src morH ∧
         C.comp (C.comp pbGK.fst objGK) W.tgt = C.comp G.tgt (C.comp pbG1K.fst morGK) ∧
         (∃ h : C.Hom W.mor (C.pb K.src K.tgt K.tgt_subm).apex,
           C.comp (C.pb K.src K.tgt K.tgt_subm).fst h = C.comp ψ.mapMor morH ∧
           C.comp (C.pb K.src K.tgt K.tgt_subm).snd h = C.comp pbG1K.snd morGK ∧
           C.comp (C.comp pbGK.snd objGK) W.tgt = C.comp K.mul h) ∧
         C.comp objH W.tgt = C.comp H.tgt morH ∧
         C.IsSubmersion W.src ∧
         C.IsSubmersion W.tgt) ∧
    (∃ (C : SubmersionCategory.{1}) (G H K : LieGroupoid C)
       (φ : LieGroupoidMorphism G K) (ψ : LieGroupoidMorphism H K),
       C.IsSubmersion (C.comp K.tgt (C.pb φ.mapObj K.src K.src_subm).snd) ∧
       ¬ C.IsSubmersion φ.mapObj ∧
       ¬ C.IsSubmersion φ.mapMor ∧
       ¬ C.IsSubmersion ψ.mapObj ∧
       ¬ C.IsSubmersion ψ.mapMor) := by
  sorry

end OMA.S_mo_323298
