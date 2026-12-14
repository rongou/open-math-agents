import Mathlib.Logic.Basic

/-!
# Internal van Kampen Colimits (MathOverflow 303098)

Source: https://mathoverflow.net/questions/303098/internal-van-kampen-colimits

Given a category `C` with pullbacks, let `C / (-)` be the `C`-indexed functor
sending `(d -> c)` in `(C / c)^op` to the `(C / c)`-indexed category whose fiber
over `(e -> c)` is `C / (d x_c e)`. A `C`-internal colimit in the self-indexing
of `C` is *internally van Kampen* if it is preserved by `C / (-)`.

This file formalizes:
1. Universal preservation of `C`-indexed coproducts `Sigma_p` in every pullback
   category `C`.
2. Equivalence of internal van Kampen with stability under base change, and
   implication to external van Kampen.
3. Positive witness (the category of sets): an LCCC in which all binary
   coproducts and all quotients of internal equivalence relations are internally
   van Kampen, while general internal groupoid quotients still fail 1-categorically.
4. Sharp negative answers to whether all locally cartesian closed categories
   have internally van Kampen colimits:
   - a posetal LCCC where binary coproducts fail to be internally van Kampen;
   - an extensive quasitopos LCCC where binary coproducts are internally van
     Kampen, yet an internal equivalence-relation quotient fails to be
     internally van Kampen.
-/

namespace OMA.S_mo_303098

/-- A category equipped with chosen pullbacks. -/
structure PullbackCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  pb : ∀ {X Y Z}, Hom X Z → Hom Y Z → Obj
  pbFst : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), Hom (pb f g) X
  pbSnd : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), Hom (pb f g) Y
  pbComm : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z),
    comp f (pbFst f g) = comp g (pbSnd f g)
  pbLift : ∀ {X Y Z W} (f : Hom X Z) (g : Hom Y Z)
    (a : Hom W X) (b : Hom W Y), comp f a = comp g b → Hom W (pb f g)
  pbLift_fst : ∀ {X Y Z W} (f : Hom X Z) (g : Hom Y Z)
    (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp (pbFst f g) (pbLift f g a b h) = a
  pbLift_snd : ∀ {X Y Z W} (f : Hom X Z) (g : Hom Y Z)
    (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp (pbSnd f g) (pbLift f g a b h) = b
  pbLift_uniq : ∀ {X Y Z W} (f : Hom X Z) (g : Hom Y Z)
    (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b)
    (k : Hom W (pb f g)),
    comp (pbFst f g) k = a → comp (pbSnd f g) k = b → k = pbLift f g a b h

section Basic

variable {C : PullbackCat}

/-- An object of the slice category `C / c`. -/
structure SliceObj (C : PullbackCat) (c : C.Obj) where
  dom : C.Obj
  hom : C.Hom dom c

/-- A morphism in the slice category `C / c`. -/
structure SliceHom {c : C.Obj} (X Y : SliceObj C c) where
  hom : C.Hom X.dom Y.dom
  comm : C.comp Y.hom hom = X.hom

/-- Identity morphism in `C / c`. -/
def SliceHom.id {c : C.Obj} (X : SliceObj C c) : SliceHom X X :=
  ⟨C.id X.dom, C.comp_id X.hom⟩

/-- Composition of morphisms in `C / c`. -/
def SliceHom.comp {c : C.Obj} {X Y Z : SliceObj C c}
    (g : SliceHom Y Z) (f : SliceHom X Y) : SliceHom X Z :=
  ⟨C.comp g.hom f.hom, by rw [← C.comp_assoc, g.comm, f.comm]⟩

/-- Isomorphism in `C / c`. -/
structure SliceIso {c : C.Obj} (X Y : SliceObj C c) where
  toHom : SliceHom X Y
  invHom : SliceHom Y X
  inv_to : SliceHom.comp invHom toHom = SliceHom.id X
  to_inv : SliceHom.comp toHom invHom = SliceHom.id Y

/-- Pullback reindexing of a slice object `Y -> b` along `f : a -> b`. -/
abbrev pbObj {a b : C.Obj} (f : C.Hom a b) (Y : SliceObj C b) : SliceObj C a :=
  ⟨C.pb Y.hom f, C.pbSnd Y.hom f⟩

/-- Pullback reindexing of a slice morphism along `f : a -> b`. -/
def pbHom {a b : C.Obj} (f : C.Hom a b) {Y₁ Y₂ : SliceObj C b}
    (u : SliceHom Y₁ Y₂) : SliceHom (pbObj f Y₁) (pbObj f Y₂) :=
  ⟨C.pbLift Y₂.hom f (C.comp u.hom (C.pbFst Y₁.hom f)) (C.pbSnd Y₁.hom f)
      (by rw [← C.comp_assoc, u.comm, C.pbComm]),
   C.pbLift_snd _ _ _ _ _⟩

/-- Right adjoint `Pi_f : C / a -> C / b` to pullback `f* : C / b -> C / a`. -/
structure HasPushforward {a b : C.Obj} (f : C.Hom a b) where
  piObj : SliceObj C a → SliceObj C b
  toAdj : ∀ (Y : SliceObj C b) (X : SliceObj C a),
    SliceHom (pbObj f Y) X → SliceHom Y (piObj X)
  fromAdj : ∀ (Y : SliceObj C b) (X : SliceObj C a),
    SliceHom Y (piObj X) → SliceHom (pbObj f Y) X
  from_to : ∀ (Y : SliceObj C b) (X : SliceObj C a) (h : SliceHom (pbObj f Y) X),
    fromAdj Y X (toAdj Y X h) = h
  to_from : ∀ (Y : SliceObj C b) (X : SliceObj C a) (k : SliceHom Y (piObj X)),
    toAdj Y X (fromAdj Y X k) = k
  nat_to : ∀ {Y₁ Y₂ : SliceObj C b} (u : SliceHom Y₁ Y₂) (X : SliceObj C a)
    (h : SliceHom (pbObj f Y₂) X),
    SliceHom.comp (toAdj Y₂ X h) u = toAdj Y₁ X (SliceHom.comp h (pbHom f u))

/-- A pullback category is locally cartesian closed if every pullback functor has a right adjoint. -/
def IsLCCC (C : PullbackCat) : Prop :=
  ∀ {a b : C.Obj} (f : C.Hom a b), Nonempty (HasPushforward f)

/-- Canonical functor `C / (X x_c e) -> C / (X x_I (e x_c I))` comparing
the `C`-indexed coproduct `Sigma_p` with the `C`-indexed product `Pi_p` under `C / (-)`. -/
def indexedCoprodCompare {c I : C.Obj} (p : C.Hom I c) (X : SliceObj C I)
    (e : SliceObj C c) (Y : SliceObj C (C.pb (C.comp p X.hom) e.hom)) :
    SliceObj C (C.pb X.hom (C.pbFst p e.hom)) :=
  ⟨Y.dom,
   C.pbLift X.hom (C.pbFst p e.hom)
     (C.comp (C.pbFst (C.comp p X.hom) e.hom) Y.hom)
     (C.pbLift p e.hom
       (C.comp X.hom (C.comp (C.pbFst (C.comp p X.hom) e.hom) Y.hom))
       (C.comp (C.pbSnd (C.comp p X.hom) e.hom) Y.hom)
       (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm, C.comp_assoc]))
     (by rw [C.pbLift_fst])⟩

/-- The `C`-indexed coproduct `Sigma_p X` is internally van Kampen if for every `e -> c`,
`indexedCoprodCompare` is an equivalence of slice categories. -/
def IsIntVKIndexedCoprod {c I : C.Obj} (p : C.Hom I c) (X : SliceObj C I) : Prop :=
  ∀ (e : SliceObj C c),
    ∃ (G : SliceObj C (C.pb X.hom (C.pbFst p e.hom)) →
           SliceObj C (C.pb (C.comp p X.hom) e.hom))
      (Gmap : ∀ {Z₁ Z₂}, SliceHom Z₁ Z₂ → SliceHom (G Z₁) (G Z₂)),
      (∀ Y, Nonempty (SliceIso (G (indexedCoprodCompare p X e Y)) Y)) ∧
      (∀ Z, Nonempty (SliceIso (indexedCoprodCompare p X e (G Z)) Z)) ∧
      (∀ Z, Gmap (SliceHom.id Z) = SliceHom.id (G Z)) ∧
      (∀ {Z₁ Z₂ Z₃} (w : SliceHom Z₂ Z₃) (u : SliceHom Z₁ Z₂),
        Gmap (SliceHom.comp w u) = SliceHom.comp (Gmap w) (Gmap u)) ∧
      (∀ {Y₁ Y₂} (v : SliceHom (indexedCoprodCompare p X e Y₁) (indexedCoprodCompare p X e Y₂)),
        ∃ u : SliceHom Y₁ Y₂, u.hom = v.hom ∧ ∀ u' : SliceHom Y₁ Y₂, u'.hom = v.hom → u' = u)

/-- A binary coproduct `Q = X₁ ⊔ X₂` in `C / c`. -/
structure IsBinCoprod {c : C.Obj} (X₁ X₂ Q : SliceObj C c)
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) : Prop where
  universal : ∀ (T : SliceObj C c) (u₁ : SliceHom X₁ T) (u₂ : SliceHom X₂ T),
    ∃ u : SliceHom Q T, (SliceHom.comp u i₁ = u₁ ∧ SliceHom.comp u i₂ = u₂) ∧ ∀ u' : SliceHom Q T, SliceHom.comp u' i₁ = u₁ → SliceHom.comp u' i₂ = u₂ → u' = u

/-- External van Kampen property for a binary coproduct `i₁ : X₁ -> Q <- X₂ : i₂`:
pullback along `(i₁, i₂)` induces an equivalence `C / Q ≃ C / X₁ × C / X₂`. -/
def IsExtVKBinCoprod {c : C.Obj} {X₁ X₂ Q : SliceObj C c}
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) : Prop :=
  (∀ (Y₁ : SliceObj C X₁.dom) (Y₂ : SliceObj C X₂.dom),
    ∃ Y : SliceObj C Q.dom,
      Nonempty (SliceIso (pbObj i₁.hom Y) Y₁) ∧
      Nonempty (SliceIso (pbObj i₂.hom Y) Y₂)) ∧
  (∀ (Y Y' : SliceObj C Q.dom)
    (u₁ : SliceHom (pbObj i₁.hom Y) (pbObj i₁.hom Y'))
    (u₂ : SliceHom (pbObj i₂.hom Y) (pbObj i₂.hom Y')),
    ∃ u : SliceHom Y Y', (pbHom i₁.hom u = u₁ ∧ pbHom i₂.hom u = u₂) ∧ ∀ u' : SliceHom Y Y', pbHom i₁.hom u' = u₁ → pbHom i₂.hom u' = u₂ → u' = u)

/-- Internal van Kampen property for a binary coproduct in `C / c`:
the comparison `C / Q -> C / X₁ × C / X₂` is an equivalence in `CAT(C / c)`,
i.e., after base change along every `e -> c`. -/
def IsIntVKBinCoprod {c : C.Obj} {X₁ X₂ Q : SliceObj C c}
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) : Prop :=
  ∀ (e : SliceObj C c),
    IsExtVKBinCoprod
      (pbHom e.hom i₁ : SliceHom (pbObj e.hom X₁) (pbObj e.hom Q))
      (pbHom e.hom i₂ : SliceHom (pbObj e.hom X₂) (pbObj e.hom Q))

/-- An internal groupoid in `C / c`. -/
structure InternalGroupoid (C : PullbackCat) (c : C.Obj) where
  G0 : SliceObj C c
  G1 : SliceObj C c
  src : SliceHom G1 G0
  tgt : SliceHom G1 G0
  refl : SliceHom G0 G1
  symm : SliceHom G1 G1
  trans : C.Hom (C.pb tgt.hom src.hom) G1.dom
  src_refl : SliceHom.comp src refl = SliceHom.id G0
  tgt_refl : SliceHom.comp tgt refl = SliceHom.id G0
  src_symm : SliceHom.comp src symm = tgt
  tgt_symm : SliceHom.comp tgt symm = src
  src_trans : C.comp src.hom trans = C.comp src.hom (C.pbFst tgt.hom src.hom)
  tgt_trans : C.comp tgt.hom trans = C.comp tgt.hom (C.pbSnd tgt.hom src.hom)

/-- An internal groupoid is an internal equivalence relation if `(src, tgt)` is jointly monic. -/
def IsEquivRel {c : C.Obj} (G : InternalGroupoid C c) : Prop :=
  ∀ {W : C.Obj} (a b : C.Hom W G.G1.dom),
    C.comp G.src.hom a = C.comp G.src.hom b →
    C.comp G.tgt.hom a = C.comp G.tgt.hom b → a = b

/-- A coequalizer of `(src, tgt)` in `C / c`. -/
structure IsCoequalizer {c : C.Obj} (G : InternalGroupoid C c)
    (Q : SliceObj C c) (q : SliceHom G.G0 Q) : Prop where
  coeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt
  universal : ∀ (T : SliceObj C c) (u : SliceHom G.G0 T),
    SliceHom.comp u G.src = SliceHom.comp u G.tgt →
    ∃ v : SliceHom Q T, SliceHom.comp v q = u ∧ ∀ v' : SliceHom Q T, SliceHom.comp v' q = u → v' = v

/-- Base change of an internal groupoid along `e : E -> c`. -/
def pbGroupoid {c : C.Obj} (G : InternalGroupoid C c) (e : SliceObj C c) :
    InternalGroupoid C e.dom where
  G0 := pbObj e.hom G.G0
  G1 := pbObj e.hom G.G1
  src := pbHom e.hom G.src
  tgt := pbHom e.hom G.tgt
  refl := pbHom e.hom G.refl
  symm := pbHom e.hom G.symm
  trans :=
    C.pbLift G.G1.hom e.hom
      (C.comp G.trans
        (C.pbLift G.tgt.hom G.src.hom
          (C.comp (C.pbFst G.G1.hom e.hom) (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom))
          (C.comp (C.pbFst G.G1.hom e.hom) (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom))
          (by
            have h1 : C.comp G.tgt.hom (C.pbFst G.G1.hom e.hom) =
                C.comp (C.pbFst G.G0.hom e.hom) (pbHom e.hom G.tgt).hom := by
              dsimp only [pbHom]; rw [C.pbLift_fst]
            have h2 : C.comp G.src.hom (C.pbFst G.G1.hom e.hom) =
                C.comp (C.pbFst G.G0.hom e.hom) (pbHom e.hom G.src).hom := by
              dsimp only [pbHom]; rw [C.pbLift_fst]
            rw [← C.comp_assoc, h1, C.comp_assoc, C.pbComm, ← C.comp_assoc, ← h2, C.comp_assoc])))
      (C.comp (C.pbSnd G.G1.hom e.hom) (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom))
      (by
        have hG1 : C.comp G.G1.hom G.trans = C.comp G.G1.hom (C.pbFst G.tgt.hom G.src.hom) := by
          calc C.comp G.G1.hom G.trans
              = C.comp (C.comp G.G0.hom G.src.hom) G.trans := by rw [G.src.comm]
            _ = C.comp G.G0.hom (C.comp G.src.hom G.trans) := C.comp_assoc _ _ _
            _ = C.comp G.G0.hom (C.comp G.src.hom (C.pbFst G.tgt.hom G.src.hom)) := by rw [G.src_trans]
            _ = C.comp (C.comp G.G0.hom G.src.hom) (C.pbFst G.tgt.hom G.src.hom) := (C.comp_assoc _ _ _).symm
            _ = C.comp G.G1.hom (C.pbFst G.tgt.hom G.src.hom) := by rw [G.src.comm]
        rw [← C.comp_assoc, hG1, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, C.pbComm, C.comp_assoc])
  src_refl := by
    dsimp only [SliceHom.comp, SliceHom.id, pbHom, pbObj]
    congr 1
    refine (C.pbLift_uniq G.G0.hom e.hom (C.pbFst G.G0.hom e.hom) (C.pbSnd G.G0.hom e.hom) (C.pbComm _ _) _ ?_ ?_).trans
      (C.pbLift_uniq G.G0.hom e.hom (C.pbFst G.G0.hom e.hom) (C.pbSnd G.G0.hom e.hom) (C.pbComm _ _) _ (C.comp_id _) (C.comp_id _)).symm
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      have hs : C.comp G.src.hom G.refl.hom = C.id G.G0.dom := congrArg SliceHom.hom G.src_refl
      rw [← C.comp_assoc, hs, C.id_comp]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  tgt_refl := by
    dsimp only [SliceHom.comp, SliceHom.id, pbHom, pbObj]
    congr 1
    refine (C.pbLift_uniq G.G0.hom e.hom (C.pbFst G.G0.hom e.hom) (C.pbSnd G.G0.hom e.hom) (C.pbComm _ _) _ ?_ ?_).trans
      (C.pbLift_uniq G.G0.hom e.hom (C.pbFst G.G0.hom e.hom) (C.pbSnd G.G0.hom e.hom) (C.pbComm _ _) _ (C.comp_id _) (C.comp_id _)).symm
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      have ht : C.comp G.tgt.hom G.refl.hom = C.id G.G0.dom := congrArg SliceHom.hom G.tgt_refl
      rw [← C.comp_assoc, ht, C.id_comp]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  src_symm := by
    dsimp only [SliceHom.comp, pbHom, pbObj]
    congr 1
    apply C.pbLift_uniq
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      have hs : C.comp G.src.hom G.symm.hom = G.tgt.hom := congrArg SliceHom.hom G.src_symm
      rw [← C.comp_assoc, hs]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  tgt_symm := by
    dsimp only [SliceHom.comp, pbHom, pbObj]
    congr 1
    apply C.pbLift_uniq
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      have ht : C.comp G.tgt.hom G.symm.hom = G.src.hom := congrArg SliceHom.hom G.tgt_symm
      rw [← C.comp_assoc, ht]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  src_trans := by
    have hsf : C.comp (C.pbFst G.G0.hom e.hom) (pbHom e.hom G.src).hom =
        C.comp G.src.hom (C.pbFst G.G1.hom e.hom) := C.pbLift_fst _ _ _ _ _
    have hss : C.comp (C.pbSnd G.G0.hom e.hom) (pbHom e.hom G.src).hom =
        C.pbSnd G.G1.hom e.hom := C.pbLift_snd _ _ _ _ _
    refine (C.pbLift_uniq G.G0.hom e.hom
      (C.comp G.src.hom (C.comp (C.pbFst G.G1.hom e.hom) (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom)))
      (C.comp (C.pbSnd G.G1.hom e.hom) (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom))
      (by rw [← C.comp_assoc, G.src.comm, ← C.comp_assoc, C.pbComm, C.comp_assoc]) _ ?_ ?_).trans
      (C.pbLift_uniq G.G0.hom e.hom _ _ _ _ ?_ ?_).symm
    · rw [← C.comp_assoc]
      refine (congrArg (fun k => C.comp k _) hsf).trans ?_
      rw [C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, G.src_trans, C.comp_assoc, C.pbLift_fst]
    · rw [← C.comp_assoc, hss, C.pbLift_snd]
    · rw [← C.comp_assoc, hsf, C.comp_assoc]
    · rw [← C.comp_assoc, hss]
  tgt_trans := by
    have htf : C.comp (C.pbFst G.G0.hom e.hom) (pbHom e.hom G.tgt).hom =
        C.comp G.tgt.hom (C.pbFst G.G1.hom e.hom) := C.pbLift_fst _ _ _ _ _
    have hts : C.comp (C.pbSnd G.G0.hom e.hom) (pbHom e.hom G.tgt).hom =
        C.pbSnd G.G1.hom e.hom := C.pbLift_snd _ _ _ _ _
    have hss : C.comp (C.pbSnd G.G0.hom e.hom) (pbHom e.hom G.src).hom =
        C.pbSnd G.G1.hom e.hom := C.pbLift_snd _ _ _ _ _
    refine (C.pbLift_uniq G.G0.hom e.hom
      (C.comp G.tgt.hom (C.comp (C.pbFst G.G1.hom e.hom) (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom)))
      (C.comp (C.pbSnd G.G1.hom e.hom) (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom))
      (by rw [← C.comp_assoc, G.tgt.comm, ← C.comp_assoc, C.pbComm, C.comp_assoc]) _ ?_ ?_).trans
      (C.pbLift_uniq G.G0.hom e.hom _ _ _ _ ?_ ?_).symm
    · rw [← C.comp_assoc]
      refine (congrArg (fun k => C.comp k _) htf).trans ?_
      rw [C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, G.tgt_trans, C.comp_assoc, C.pbLift_snd]
    · rw [← C.comp_assoc, hts, C.pbLift_snd]
      calc C.comp (C.pbSnd G.G1.hom e.hom) (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom)
          = C.comp (C.comp (C.pbSnd G.G0.hom e.hom) (pbHom e.hom G.tgt).hom)
              (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom) := by rw [hts]
        _ = C.comp (C.pbSnd G.G0.hom e.hom)
              (C.comp (pbHom e.hom G.tgt).hom (C.pbFst (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom)) :=
            C.comp_assoc _ _ _
        _ = C.comp (C.pbSnd G.G0.hom e.hom)
              (C.comp (pbHom e.hom G.src).hom (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom)) := by
            rw [C.pbComm]
        _ = C.comp (C.comp (C.pbSnd G.G0.hom e.hom) (pbHom e.hom G.src).hom)
              (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom) :=
            (C.comp_assoc _ _ _).symm
        _ = C.comp (C.pbSnd G.G1.hom e.hom) (C.pbSnd (pbHom e.hom G.tgt).hom (pbHom e.hom G.src).hom) := by
            rw [hss]
    · rw [← C.comp_assoc, htf, C.comp_assoc]
    · rw [← C.comp_assoc, hts]

/-- An object of the descent category `Desc(G)` for an internal groupoid `G`:
a slice object `Y -> G0` equipped with an isomorphism `theta : src* Y ≅ tgt* Y`
over `G1` satisfying the unit and cocycle conditions. -/
structure DescObj {c : C.Obj} (G : InternalGroupoid C c) where
  obj : SliceObj C G.G0.dom
  theta : SliceIso (pbObj G.src.hom obj) (pbObj G.tgt.hom obj)
  unit_cond :
    C.comp (C.pbFst obj.hom G.tgt.hom)
      (C.comp theta.toHom.hom
        (C.pbLift obj.hom G.src.hom (C.id obj.dom) (C.comp G.refl.hom obj.hom)
          (by
            have hs := congrArg SliceHom.hom G.src_refl
            dsimp only [SliceHom.comp, SliceHom.id] at hs
            rw [C.comp_id, ← C.comp_assoc, hs, C.id_comp]))) =
      C.id obj.dom
  cocycle_cond :
    ∀ {W : C.Obj} (a b : C.Hom W G.G1.dom) (hba : C.comp G.tgt.hom a = C.comp G.src.hom b)
      (y : C.Hom W obj.dom) (hya : C.comp obj.hom y = C.comp G.src.hom a),
      let y1 := C.comp (C.pbFst obj.hom G.tgt.hom)
        (C.comp theta.toHom.hom (C.pbLift obj.hom G.src.hom y a hya))
      let hy1 : C.comp obj.hom y1 = C.comp G.src.hom b := by
        dsimp only [y1]
        have hcomm : C.comp (C.pbSnd obj.hom G.tgt.hom) theta.toHom.hom = C.pbSnd obj.hom G.src.hom :=
          theta.toHom.comm
        rw [← C.comp_assoc, C.pbComm, C.comp_assoc, ← C.comp_assoc (C.pbSnd obj.hom G.tgt.hom),
          hcomm, C.pbLift_snd, hba]
      let y2 := C.comp (C.pbFst obj.hom G.tgt.hom)
        (C.comp theta.toHom.hom (C.pbLift obj.hom G.src.hom y1 b hy1))
      let ab := C.comp G.trans (C.pbLift G.tgt.hom G.src.hom a b hba)
      let hyab : C.comp obj.hom y = C.comp G.src.hom ab := by
        dsimp only [ab]
        rw [← C.comp_assoc, G.src_trans, C.comp_assoc, C.pbLift_fst, hya]
      y2 = C.comp (C.pbFst obj.hom G.tgt.hom)
        (C.comp theta.toHom.hom (C.pbLift obj.hom G.src.hom y ab hyab))

/-- A morphism in the descent category `Desc(G)`. -/
structure DescHom {c : C.Obj} {G : InternalGroupoid C c} (D₁ D₂ : DescObj G) where
  hom : SliceHom D₁.obj D₂.obj
  comm : SliceHom.comp D₂.theta.toHom (pbHom G.src.hom hom) =
    SliceHom.comp (pbHom G.tgt.hom hom) D₁.theta.toHom

/-- Isomorphism in `Desc(G)`. -/
structure DescIso {c : C.Obj} {G : InternalGroupoid C c} (D₁ D₂ : DescObj G) where
  toHom : DescHom D₁ D₂
  invHom : DescHom D₂ D₁
  inv_to : SliceHom.comp invHom.hom toHom.hom = SliceHom.id D₁.obj
  to_inv : SliceHom.comp toHom.hom invHom.hom = SliceHom.id D₂.obj

/-- Canonical descent datum on `q* Z` for any `Z` in `C / Q` when `q ∘ src = q ∘ tgt`. -/
def descPullbackObj {c : C.Obj} (G : InternalGroupoid C c) {Q : SliceObj C c}
    (q : SliceHom G.G0 Q) (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt)
    (Z : SliceObj C Q.dom) : DescObj G :=
  let hq : C.comp q.hom G.src.hom = C.comp q.hom G.tgt.hom := congrArg SliceHom.hom hcoeq
  let toH : SliceHom (pbObj G.src.hom (pbObj q.hom Z)) (pbObj G.tgt.hom (pbObj q.hom Z)) :=
    ⟨C.pbLift (C.pbSnd Z.hom q.hom) G.tgt.hom
      (C.pbLift Z.hom q.hom
        (C.comp (C.pbFst Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom))
        (C.comp G.tgt.hom (C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom))
        (by
          rw [← C.comp_assoc, C.pbComm, C.comp_assoc, C.pbComm,
            ← C.comp_assoc, hq, C.comp_assoc]))
      (C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom)
      (by rw [C.pbLift_snd]),
     C.pbLift_snd _ _ _ _ _⟩
  let invH : SliceHom (pbObj G.tgt.hom (pbObj q.hom Z)) (pbObj G.src.hom (pbObj q.hom Z)) :=
    ⟨C.pbLift (C.pbSnd Z.hom q.hom) G.src.hom
      (C.pbLift Z.hom q.hom
        (C.comp (C.pbFst Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom))
        (C.comp G.src.hom (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom))
        (by
          rw [← C.comp_assoc, C.pbComm, C.comp_assoc, C.pbComm,
            ← C.comp_assoc, ← hq, C.comp_assoc]))
      (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom)
      (by rw [C.pbLift_snd]),
     C.pbLift_snd _ _ _ _ _⟩
  { obj := pbObj q.hom Z
    theta :=
      { toHom := toH
        invHom := invH
        inv_to := by
          dsimp only [SliceHom.comp, SliceHom.id, pbObj]
          congr 1
          refine (C.pbLift_uniq (C.pbSnd Z.hom q.hom) G.src.hom
            (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom) (C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom) (C.pbComm _ _) _ ?_ ?_).trans
            (C.pbLift_uniq (C.pbSnd Z.hom q.hom) G.src.hom
              (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom) (C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom) (C.pbComm _ _) _
              (C.comp_id _) (C.comp_id _)).symm
          · dsimp only [toH, invH]
            rw [← C.comp_assoc, C.pbLift_fst]
            refine (C.pbLift_uniq Z.hom q.hom
              (C.comp (C.pbFst Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom))
              (C.comp (C.pbSnd Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom))
              (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm]) _ ?_ ?_).trans
              (C.pbLift_uniq Z.hom q.hom _ _ _ _ rfl rfl).symm
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.pbComm]
          · dsimp only [toH, invH]
            rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        to_inv := by
          dsimp only [SliceHom.comp, SliceHom.id, pbObj]
          congr 1
          refine (C.pbLift_uniq (C.pbSnd Z.hom q.hom) G.tgt.hom
            (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom) (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom) (C.pbComm _ _) _ ?_ ?_).trans
            (C.pbLift_uniq (C.pbSnd Z.hom q.hom) G.tgt.hom
              (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom) (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom) (C.pbComm _ _) _
              (C.comp_id _) (C.comp_id _)).symm
          · dsimp only [toH, invH]
            rw [← C.comp_assoc, C.pbLift_fst]
            refine (C.pbLift_uniq Z.hom q.hom
              (C.comp (C.pbFst Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom))
              (C.comp (C.pbSnd Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom))
              (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm]) _ ?_ ?_).trans
              (C.pbLift_uniq Z.hom q.hom _ _ _ _ rfl rfl).symm
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.pbComm]
          · dsimp only [toH, invH]
            rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd] }
    unit_cond := by
      refine (C.pbLift_uniq Z.hom q.hom (C.pbFst Z.hom q.hom) (C.pbSnd Z.hom q.hom) (C.pbComm _ _) _ ?_ ?_).trans
        (C.pbLift_uniq Z.hom q.hom (C.pbFst Z.hom q.hom) (C.pbSnd Z.hom q.hom) (C.pbComm _ _) _
          (C.comp_id _) (C.comp_id _)).symm
      · dsimp only [toH]
        rw [← C.comp_assoc (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom), C.pbLift_fst,
          ← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.comp_id]
      · dsimp only [toH]
        have ht : C.comp G.tgt.hom G.refl.hom = C.id G.G0.dom := congrArg SliceHom.hom G.tgt_refl
        rw [← C.comp_assoc (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom), C.pbLift_fst,
          ← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, ht, C.id_comp]
    cocycle_cond := by
      intro W a b hba y hya
      have hstep : ∀ (x : C.Hom W (C.pb Z.hom q.hom)) (g : C.Hom W G.G1.dom)
          (hx : C.comp (C.pbSnd Z.hom q.hom) x = C.comp G.src.hom g),
          C.comp (C.pbFst Z.hom q.hom)
            (C.comp (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom)
              (C.comp toH.hom (C.pbLift (C.pbSnd Z.hom q.hom) G.src.hom x g hx))) =
            C.comp (C.pbFst Z.hom q.hom) x := by
        intro x g hx
        dsimp only [toH]
        rw [← C.comp_assoc (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom), C.pbLift_fst,
          ← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      have hstep2 : ∀ (x : C.Hom W (C.pb Z.hom q.hom)) (g : C.Hom W G.G1.dom)
          (hx : C.comp (C.pbSnd Z.hom q.hom) x = C.comp G.src.hom g),
          C.comp (C.pbSnd Z.hom q.hom)
            (C.comp (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom)
              (C.comp toH.hom (C.pbLift (C.pbSnd Z.hom q.hom) G.src.hom x g hx))) =
            C.comp G.tgt.hom g := by
        intro x g hx
        dsimp only [toH]
        rw [← C.comp_assoc (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom), C.pbLift_fst,
          ← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
      refine (C.pbLift_uniq Z.hom q.hom (C.comp (C.pbFst Z.hom q.hom) y) (C.comp G.tgt.hom b)
        (by
          rw [← C.comp_assoc, C.pbComm, C.comp_assoc, hya, ← C.comp_assoc, hq, C.comp_assoc,
            hba, ← C.comp_assoc, hq, C.comp_assoc]) _ ?_ ?_).trans
        (C.pbLift_uniq Z.hom q.hom (C.comp (C.pbFst Z.hom q.hom) y) (C.comp G.tgt.hom b)
          (by
            rw [← C.comp_assoc, C.pbComm, C.comp_assoc, hya, ← C.comp_assoc, hq, C.comp_assoc,
              hba, ← C.comp_assoc, hq, C.comp_assoc]) _ ?_ ?_).symm
      · rw [hstep, hstep]
      · rw [hstep2]
      · rw [hstep]
      · rw [hstep2, ← C.comp_assoc, G.tgt_trans, C.comp_assoc, C.pbLift_snd] }

/-- Action of `descPullback` on morphisms `u : Z₁ -> Z₂` in `C / Q`. -/
def descPullbackHom {c : C.Obj} (G : InternalGroupoid C c) {Q : SliceObj C c}
    (q : SliceHom G.G0 Q) (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt)
    {Z₁ Z₂ : SliceObj C Q.dom} (u : SliceHom Z₁ Z₂) :
    DescHom (descPullbackObj G q hcoeq Z₁) (descPullbackObj G q hcoeq Z₂) where
  hom := pbHom q.hom u
  comm := by
    dsimp only [SliceHom.comp, descPullbackObj, pbHom, pbObj]
    congr 1
    have hq : C.comp q.hom G.src.hom = C.comp q.hom G.tgt.hom := congrArg SliceHom.hom hcoeq
    refine (C.pbLift_uniq (C.pbSnd Z₂.hom q.hom) G.tgt.hom
      (C.pbLift Z₂.hom q.hom
        (C.comp u.hom (C.comp (C.pbFst Z₁.hom q.hom) (C.pbFst (C.pbSnd Z₁.hom q.hom) G.src.hom)))
        (C.comp G.tgt.hom (C.pbSnd (C.pbSnd Z₁.hom q.hom) G.src.hom))
        (by
          rw [← C.comp_assoc, u.comm, ← C.comp_assoc, C.pbComm, C.comp_assoc, C.pbComm,
            ← C.comp_assoc, hq, C.comp_assoc]))
      (C.pbSnd (C.pbSnd Z₁.hom q.hom) G.src.hom)
      (by rw [C.pbLift_snd]) _ ?_ ?_).trans
      (C.pbLift_uniq (C.pbSnd Z₂.hom q.hom) G.tgt.hom _ _ _ _ ?_ ?_).symm
    · rw [← C.comp_assoc, C.pbLift_fst]
      apply C.pbLift_uniq
      · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc,
          C.pbLift_fst, C.comp_assoc]
      · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      apply C.pbLift_uniq
      · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
      · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]

/-- External van Kampen property for a groupoid quotient `q : G0 -> Q`:
`descPullback : C / Q -> Desc(G)` is an equivalence of categories (essentially
surjective and fully faithful). -/
def IsExtVKGroupoidQuot {c : C.Obj} (G : InternalGroupoid C c) {Q : SliceObj C c}
    (q : SliceHom G.G0 Q) (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt) : Prop :=
  (∀ D : DescObj G, ∃ Z : SliceObj C Q.dom, Nonempty (DescIso (descPullbackObj G q hcoeq Z) D)) ∧
  (∀ (Z₁ Z₂ : SliceObj C Q.dom)
    (d : DescHom (descPullbackObj G q hcoeq Z₁) (descPullbackObj G q hcoeq Z₂)),
    ∃ u : SliceHom Z₁ Z₂, descPullbackHom G q hcoeq u = d ∧ ∀ u' : SliceHom Z₁ Z₂, descPullbackHom G q hcoeq u' = d → u' = u)

/-- Internal van Kampen property for an internal groupoid quotient `q : G0 -> Q` in `C / c`:
the comparison `C / Q -> Desc(G)` is an equivalence in `CAT(C / c)`, i.e., after base
change along every `e -> c`. -/
def IsIntVKGroupoidQuot {c : C.Obj} (G : InternalGroupoid C c) {Q : SliceObj C c}
    (q : SliceHom G.G0 Q) (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt) : Prop :=
  ∀ (e : SliceObj C c),
    IsExtVKGroupoidQuot (pbGroupoid G e) (pbHom e.hom q) (by
      dsimp only [SliceHom.comp, pbGroupoid, pbHom, pbObj]
      congr 1
      have hq : C.comp q.hom G.src.hom = C.comp q.hom G.tgt.hom := congrArg SliceHom.hom hcoeq
      refine (C.pbLift_uniq Q.hom e.hom
        (C.comp (C.comp q.hom G.src.hom) (C.pbFst G.G1.hom e.hom))
        (C.pbSnd G.G1.hom e.hom)
        (by rw [← C.comp_assoc, ← C.comp_assoc, q.comm, G.src.comm, C.pbComm]) _ ?_ ?_).trans
        (C.pbLift_uniq Q.hom e.hom _ _ _ _ ?_ ?_).symm
      · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc]
      · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
      · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, hq]
      · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])

end Basic

/-- Complete characterization and LCCC separation for internal van Kampen colimits:
1. `C`-indexed coproducts `Sigma_p` are internally van Kampen in every pullback category `C`.
2. Internal van Kampen implies external van Kampen and is stable under base change.
3. Positive witness (sets): an LCCC where every binary coproduct and every internal
   equivalence-relation quotient is internally van Kampen, yet a non-equivalence-relation
   internal groupoid quotient fails to be internally van Kampen.
4. Negative answer to whether all LCCCs have internally van Kampen colimits:
   (a) a posetal LCCC with a non-internally-van-Kampen binary coproduct;
   (b) an extensive quasitopos LCCC where all binary coproducts are internally van Kampen,
       yet an internal equivalence-relation quotient fails to be internally van Kampen. -/
theorem main :
    -- (1) Universal internal van Kampen for C-indexed coproducts
    (∀ (C : PullbackCat) (c I : C.Obj) (p : C.Hom I c) (X : SliceObj C I),
      IsIntVKIndexedCoprod p X) ∧
    -- (2) Internal van Kampen implies external van Kampen and is base-change stable
    (∀ (C : PullbackCat) (c : C.Obj) (X₁ X₂ Q : SliceObj C c)
      (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q),
      IsIntVKBinCoprod i₁ i₂ →
        IsExtVKBinCoprod i₁ i₂ ∧
        ∀ (e : SliceObj C c), IsIntVKBinCoprod (pbHom e.hom i₁) (pbHom e.hom i₂)) ∧
    (∀ (C : PullbackCat) (c : C.Obj) (G : InternalGroupoid C c) (Q : SliceObj C c)
      (q : SliceHom G.G0 Q) (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt),
      IsIntVKGroupoidQuot G q hcoeq → IsExtVKGroupoidQuot G q hcoeq) ∧
    -- (3) Positive witness (Set): LCCC with internally van Kampen binary coproducts
    --     and internal equivalence-relation quotients, plus 1-categorical groupoid failure
    (∃ C : PullbackCat,
      IsLCCC C ∧
      (∀ (c : C.Obj) (X₁ X₂ Q : SliceObj C c) (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q),
        IsBinCoprod X₁ X₂ Q i₁ i₂ → IsIntVKBinCoprod i₁ i₂) ∧
      (∀ (c : C.Obj) (G : InternalGroupoid C c) (Q : SliceObj C c)
        (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q),
        IsEquivRel G → IsIntVKGroupoidQuot G q hq.coeq) ∧
      (∃ (c : C.Obj) (G : InternalGroupoid C c) (Q : SliceObj C c)
        (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q),
        ¬ IsIntVKGroupoidQuot G q hq.coeq)) ∧
    -- (4a) Negative answer for LCCCs (binary coproduct fails)
    (∃ (C : PullbackCat),
      IsLCCC C ∧
      ∃ (c : C.Obj) (X₁ X₂ Q : SliceObj C c) (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q),
        IsBinCoprod X₁ X₂ Q i₁ i₂ ∧ ¬ IsIntVKBinCoprod i₁ i₂) ∧
    -- (4b) Sharp negative answer for extensive LCCCs (equivalence-relation quotient fails)
    (∃ (C : PullbackCat),
      IsLCCC C ∧
      (∀ (c : C.Obj) (X₁ X₂ Q : SliceObj C c) (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q),
        IsBinCoprod X₁ X₂ Q i₁ i₂ → IsIntVKBinCoprod i₁ i₂) ∧
      ∃ (c : C.Obj) (G : InternalGroupoid C c) (Q : SliceObj C c)
        (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q),
        IsEquivRel G ∧ ¬ IsIntVKGroupoidQuot G q hq.coeq) := by
  sorry

end OMA.S_mo_303098
