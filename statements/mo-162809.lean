import Mathlib.Logic.Basic

-- Statement for mo-162809: Definition of a cylinder functor in Waldhausen's K-theory
-- Source: https://mathoverflow.net/questions/162809

namespace OMA.S_mo_162809

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id B) = f
  assoc : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a small category. -/
def IsIso (C : SmallCat) {A B : C.Obj} (f : C.Hom A B) : Prop :=
  ∃ g : C.Hom B A, C.comp f g = C.id A ∧ C.comp g f = C.id B

/-- Universal property of a pushout square `Z -> X`, `Z -> Y` with cocone `X -> P <- Y`. -/
def IsPushout (C : SmallCat) {Z X Y P : C.Obj}
    (f : C.Hom Z X) (g : C.Hom Z Y) (iX : C.Hom X P) (iY : C.Hom Y P) : Prop :=
  C.comp f iX = C.comp g iY ∧
  ∀ {Q : C.Obj} (u : C.Hom X Q) (v : C.Hom Y Q),
    C.comp f u = C.comp g v →
    ∃ h : C.Hom P Q,
      C.comp iX h = u ∧ C.comp iY h = v ∧
      ∀ h' : C.Hom P Q, C.comp iX h' = u → C.comp iY h' = v → h' = h

/-- A Waldhausen category: a category with zero object, cofibrations, weak equivalences,
    pushouts along cofibrations, and the gluing lemma. -/
structure WaldhausenCat where
  cat : SmallCat
  zero : cat.Obj
  toZero : ∀ A, cat.Hom A zero
  fromZero : ∀ A, cat.Hom zero A
  toZero_unique : ∀ {A} (f : cat.Hom A zero), f = toZero A
  fromZero_unique : ∀ {A} (f : cat.Hom zero A), f = fromZero A
  Cof : ∀ {A B}, cat.Hom A B → Prop
  Weq : ∀ {A B}, cat.Hom A B → Prop
  cof_of_iso : ∀ {A B} {f : cat.Hom A B}, IsIso cat f → Cof f
  cof_comp : ∀ {A B C} {f : cat.Hom A B} {g : cat.Hom B C}, Cof f → Cof g → Cof (cat.comp f g)
  cof_fromZero : ∀ A, Cof (fromZero A)
  weq_of_iso : ∀ {A B} {f : cat.Hom A B}, IsIso cat f → Weq f
  weq_comp : ∀ {A B C} {f : cat.Hom A B} {g : cat.Hom B C}, Weq f → Weq g → Weq (cat.comp f g)
  pushout_exists : ∀ {Z X Y} (f : cat.Hom Z X) (g : cat.Hom Z Y),
    Cof f →
    ∃ (P : cat.Obj) (iX : cat.Hom X P) (iY : cat.Hom Y P),
      IsPushout cat f g iX iY ∧ Cof iY
  gluing : ∀ {Z X Y P Z' X' Y' P'}
    (f : cat.Hom Z X) (g : cat.Hom Z Y) (iX : cat.Hom X P) (iY : cat.Hom Y P)
    (f' : cat.Hom Z' X') (g' : cat.Hom Z' Y') (iX' : cat.Hom X' P') (iY' : cat.Hom Y' P')
    (α : cat.Hom Z Z') (β : cat.Hom X X') (γ : cat.Hom Y Y') (δ : cat.Hom P P'),
    Cof f → Cof f' →
    IsPushout cat f g iX iY → IsPushout cat f' g' iX' iY' →
    cat.comp f β = cat.comp α f' → cat.comp g γ = cat.comp α g' →
    cat.comp iX δ = cat.comp β iX' → cat.comp iY δ = cat.comp γ iY' →
    Weq α → Weq β → Weq γ → Weq δ

/-- An object of the arrow category `Ar(C)`. -/
structure Arrow (C : SmallCat) where
  src : C.Obj
  dst : C.Obj
  mor : C.Hom src dst

/-- A morphism in the arrow category `Ar(C)`. -/
structure ArrowHom (C : SmallCat) (f f' : Arrow C) where
  srcMap : C.Hom f.src f'.src
  dstMap : C.Hom f.dst f'.dst
  comm : C.comp f.mor dstMap = C.comp srcMap f'.mor

/-- Underlying functorial data of a cylinder functor `T : Ar(C) -> C` with natural
    factorization `A --j1--> T(f) --p--> B` and `B --j2--> T(f)`. -/
structure CylinderData (W : WaldhausenCat) where
  T : Arrow W.cat → W.cat.Obj
  TMap : ∀ {f f'}, ArrowHom W.cat f f' → W.cat.Hom (T f) (T f')
  TMap_id : ∀ f,
    TMap ⟨W.cat.id f.src, W.cat.id f.dst, by rw [W.cat.comp_id, W.cat.id_comp]⟩ = W.cat.id (T f)
  TMap_comp : ∀ {f g h} (α : ArrowHom W.cat f g) (β : ArrowHom W.cat g h),
    TMap ⟨W.cat.comp α.srcMap β.srcMap, W.cat.comp α.dstMap β.dstMap, by
      rw [← W.cat.assoc, α.comm, W.cat.assoc, β.comm, ← W.cat.assoc]⟩ =
      W.cat.comp (TMap α) (TMap β)
  j1 : ∀ f, W.cat.Hom f.src (T f)
  j2 : ∀ f, W.cat.Hom f.dst (T f)
  p : ∀ f, W.cat.Hom (T f) f.dst
  p_j1 : ∀ f, W.cat.comp (j1 f) (p f) = f.mor
  p_j2 : ∀ f, W.cat.comp (j2 f) (p f) = W.cat.id f.dst
  j1_nat : ∀ {f f'} (α : ArrowHom W.cat f f'),
    W.cat.comp α.srcMap (j1 f') = W.cat.comp (j1 f) (TMap α)
  j2_nat : ∀ {f f'} (α : ArrowHom W.cat f f'),
    W.cat.comp α.dstMap (j2 f') = W.cat.comp (j2 f) (TMap α)
  p_nat : ∀ {f f'} (α : ArrowHom W.cat f f'),
    W.cat.comp (TMap α) (p f') = W.cat.comp (p f) α.dstMap
  zero_iso : ∀ A,
    let f0 : Arrow W.cat := ⟨W.zero, A, W.fromZero A⟩
    W.cat.comp (p f0) (j2 f0) = W.cat.id (T f0)

/-- The universal property of the double pushout `Q = A' ⊔_A T(f) ⊔_B B'` associated to
    an arrow morphism `(a, b) : f -> f'`. -/
def IsRelCylPushout (W : WaldhausenCat) (C : CylinderData W)
    {f f' : Arrow W.cat} (α : ArrowHom W.cat f f')
    {Q : W.cat.Obj} (iA' : W.cat.Hom f'.src Q) (iT : W.cat.Hom (C.T f) Q)
    (iB' : W.cat.Hom f'.dst Q) : Prop :=
  W.cat.comp α.srcMap iA' = W.cat.comp (C.j1 f) iT ∧
  W.cat.comp α.dstMap iB' = W.cat.comp (C.j2 f) iT ∧
  ∀ {R : W.cat.Obj} (u : W.cat.Hom f'.src R) (w : W.cat.Hom (C.T f) R) (v : W.cat.Hom f'.dst R),
    W.cat.comp α.srcMap u = W.cat.comp (C.j1 f) w →
    W.cat.comp α.dstMap v = W.cat.comp (C.j2 f) w →
    ∃ h : W.cat.Hom Q R,
      W.cat.comp iA' h = u ∧ W.cat.comp iT h = w ∧ W.cat.comp iB' h = v ∧
      ∀ h' : W.cat.Hom Q R,
        W.cat.comp iA' h' = u → W.cat.comp iT h' = w → W.cat.comp iB' h' = v → h' = h

/-- Weibel's axioms for a cylinder functor (K-book, Ch. II.9):
    (1) `A ∨ B -> T(f)` is a cofibration,
    (2) `p : T(f) -> B` is a weak equivalence,
    (3) `T` preserves weak equivalences,
    (4a) if `a, b` are cofibrations then `T(a, b)` is a cofibration,
    (4b) if `a, b` are cofibrations then the induced map `A' ⊔_A T(f) ⊔_B B' -> T(f')`
         is a cofibration. -/
def IsWeibelCylinder (W : WaldhausenCat) (C : CylinderData W) : Prop :=
  (∀ (f : Arrow W.cat) (P : W.cat.Obj) (iA : W.cat.Hom f.src P) (iB : W.cat.Hom f.dst P)
     (k : W.cat.Hom P (C.T f)),
     IsPushout W.cat (W.fromZero f.src) (W.fromZero f.dst) iA iB →
     W.cat.comp iA k = C.j1 f → W.cat.comp iB k = C.j2 f → W.Cof k) ∧
  (∀ f, W.Weq (C.p f)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f'), W.Weq α.srcMap → W.Weq α.dstMap → W.Weq (C.TMap α)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f'), W.Cof α.srcMap → W.Cof α.dstMap → W.Cof (C.TMap α)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f') {Q : W.cat.Obj}
     (iA' : W.cat.Hom f'.src Q) (iT : W.cat.Hom (C.T f) Q) (iB' : W.cat.Hom f'.dst Q)
     (κ : W.cat.Hom Q (C.T f')),
     W.Cof α.srcMap → W.Cof α.dstMap →
     IsRelCylPushout W C α iA' iT iB' →
     W.cat.comp iA' κ = C.j1 f' → W.cat.comp iT κ = C.TMap α → W.cat.comp iB' κ = C.j2 f' →
     W.Cof κ)

/-- Gunnar Carlsson's axioms for a cylinder functor (augmented with the weak equivalence
    conditions): same as Weibel except the induced map `A' ⊔_A T(f) ⊔_B B' -> T(f')` is
    required to be an isomorphism for all arrow morphisms `(a, b) : f -> f'`. -/
def IsGunnarCylinder (W : WaldhausenCat) (C : CylinderData W) : Prop :=
  (∀ (f : Arrow W.cat) (P : W.cat.Obj) (iA : W.cat.Hom f.src P) (iB : W.cat.Hom f.dst P)
     (k : W.cat.Hom P (C.T f)),
     IsPushout W.cat (W.fromZero f.src) (W.fromZero f.dst) iA iB →
     W.cat.comp iA k = C.j1 f → W.cat.comp iB k = C.j2 f → W.Cof k) ∧
  (∀ f, W.Weq (C.p f)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f'), W.Weq α.srcMap → W.Weq α.dstMap → W.Weq (C.TMap α)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f') {Q : W.cat.Obj}
     (iA' : W.cat.Hom f'.src Q) (iT : W.cat.Hom (C.T f) Q) (iB' : W.cat.Hom f'.dst Q)
     (κ : W.cat.Hom Q (C.T f')),
     IsRelCylPushout W C α iA' iT iB' →
     W.cat.comp iA' κ = C.j1 f' → W.cat.comp iT κ = C.TMap α → W.cat.comp iB' κ = C.j2 f' →
     IsIso W.cat κ)

/-- Waldhausen's axioms for a cylinder functor (Algebraic K-Theory of Spaces, §1.6):
    `f ↦ (A ∨ B -> T(f))` is an exact functor `Ar(C) -> F_1(C)` (in particular preserving
    cofibrations, weak equivalences, and pushouts along cofibrations) and `p : T(f) -> B`
    is a weak equivalence. -/
def IsWaldhausenCylinder (W : WaldhausenCat) (C : CylinderData W) : Prop :=
  (∀ (f : Arrow W.cat) (P : W.cat.Obj) (iA : W.cat.Hom f.src P) (iB : W.cat.Hom f.dst P)
     (k : W.cat.Hom P (C.T f)),
     IsPushout W.cat (W.fromZero f.src) (W.fromZero f.dst) iA iB →
     W.cat.comp iA k = C.j1 f → W.cat.comp iB k = C.j2 f → W.Cof k) ∧
  (∀ f, W.Weq (C.p f)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f'), W.Weq α.srcMap → W.Weq α.dstMap → W.Weq (C.TMap α)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f'), W.Cof α.srcMap → W.Cof α.dstMap → W.Cof (C.TMap α)) ∧
  (∀ {f f'} (α : ArrowHom W.cat f f') {Q : W.cat.Obj}
     (iA' : W.cat.Hom f'.src Q) (iT : W.cat.Hom (C.T f) Q) (iB' : W.cat.Hom f'.dst Q)
     (κ : W.cat.Hom Q (C.T f')),
     W.Cof α.srcMap → W.Cof α.dstMap →
     IsRelCylPushout W C α iA' iT iB' →
     W.cat.comp iA' κ = C.j1 f' → W.cat.comp iT κ = C.TMap α → W.cat.comp iB' κ = C.j2 f' →
     W.Cof κ) ∧
  (∀ {f0 f1 f2 f3 : Arrow W.cat}
     (α : ArrowHom W.cat f0 f1) (β : ArrowHom W.cat f0 f2)
     (γ : ArrowHom W.cat f1 f3) (δ : ArrowHom W.cat f2 f3),
     W.Cof α.srcMap → W.Cof α.dstMap →
     IsPushout W.cat α.srcMap β.srcMap γ.srcMap δ.srcMap →
     IsPushout W.cat α.dstMap β.dstMap γ.dstMap δ.dstMap →
     IsPushout W.cat (C.TMap α) (C.TMap β) (C.TMap γ) (C.TMap δ))

/-- Relationship between the Waldhausen, Weibel, and Gunnar Carlsson definitions of a
    cylinder functor on a Waldhausen category:
    1. Every Gunnar cylinder functor is a Weibel cylinder functor.
    2. Every Waldhausen cylinder functor is a Weibel cylinder functor.
    3. Weibel's axioms are strictly weaker than both Gunnar's and Waldhausen's: there exists
       a Waldhausen category (finite pointed sets with injections as cofibrations) carrying a
       Weibel cylinder functor (`T(f : A -> B) = A × B`) that is neither a Gunnar cylinder
       functor nor a Waldhausen cylinder functor. -/
theorem main :
    (∀ (W : WaldhausenCat) (C : CylinderData W),
      IsGunnarCylinder W C → IsWeibelCylinder W C) ∧
    (∀ (W : WaldhausenCat) (C : CylinderData W),
      IsWaldhausenCylinder W C → IsWeibelCylinder W C) ∧
    (∃ (W : WaldhausenCat) (C : CylinderData W),
      IsWeibelCylinder W C ∧ ¬ IsGunnarCylinder W C ∧ ¬ IsWaldhausenCylinder W C) := by
  sorry

end OMA.S_mo_162809
