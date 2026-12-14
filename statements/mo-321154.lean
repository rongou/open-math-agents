import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_321154

/-!
# Filtered Triangulated Categories Beyond Filtered Derived Categories of Abelian Categories

Formalization of MathOverflow 321154 (Beilinson-Ginsburg-Schechtman Section 1.3 /
Beilinson Appendix A.1 filtered triangulated categories):

1. Full additive categories, triangulated categories (including TR1-TR4, the octahedral
   axiom), bounded t-structures, and filtered triangulated categories (f-categories).
2. Negative-Ext vanishing obstruction for any triangulated category admitting a
   bounded t-structure (hence any bounded derived category of an abelian category).
3. An explicit family of non-trivial filtered triangulated categories over every
   non-trivial commutative ring whose underlying triangulated category (heart of the
   filtration) is 2-periodic and admits no bounded t-structure, together with a
   strictly 1-periodic example over F_2 (modeling the stable module category of
   F_2[x]/(x^2)) whose filtration shift natural transformation alpha is non-invertible.
4. Functoriality and uniqueness of truncation triangles in any filtered triangulated
   category.
5. Negative witness showing that a naive constant filtration on any non-zero
   triangulated category violates the filtered orthogonality axiom.
-/

-- ============================================================================
-- Section 1: Commutative Rings & Concrete Rings (Z, F_2)
-- ============================================================================

structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

-- ============================================================================
-- Section 2: Additive Categories, Functors & Autoequivalences
-- ============================================================================

structure AdditiveCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ {X Y}, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add zero f = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (g h : Hom Y Z) (f : Hom X Y),
    comp (add g h) f = add (comp g f) (comp h f)
  comp_zero : ∀ {X Y Z} (h : Hom Y Z), comp h (zero : Hom X Y) = zero
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero : Hom Y Z) f = zero
  zeroObj : Obj
  zeroObj_to : ∀ X (f : Hom X zeroObj), f = zero
  zeroObj_from : ∀ X (g : Hom zeroObj X), g = zero
  biprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprod X Y)
  inr : ∀ X Y, Hom Y (biprod X Y)
  fst : ∀ X Y, Hom (biprod X Y) X
  snd : ∀ X Y, Hom (biprod X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  biprod_id : ∀ X Y, add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)

structure CatIso (C : AdditiveCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

def IsIso {C : AdditiveCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id Y ∧ C.comp g f = C.id X

structure AdditiveFunctor (C D : AdditiveCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_add : ∀ {X Y} (f g : C.Hom X Y),
    map (C.add f g) = D.add (map f) (map g)
  map_zero : ∀ {X Y}, map (C.zero : C.Hom X Y) = D.zero

def AdditiveFunctor.id (C : AdditiveCat) : AdditiveFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_zero := rfl

def AdditiveFunctor.comp {C D E : AdditiveCat}
    (G : AdditiveFunctor D E) (F : AdditiveFunctor C D) : AdditiveFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := Eq.trans (congrArg G.map (F.map_id X)) (G.map_id (F.obj X))
  map_comp g f := Eq.trans (congrArg G.map (F.map_comp g f)) (G.map_comp (F.map g) (F.map f))
  map_add f g := Eq.trans (congrArg G.map (F.map_add f g)) (G.map_add (F.map f) (F.map g))
  map_zero := Eq.trans (congrArg G.map F.map_zero) G.map_zero

structure NatTrans {C D : AdditiveCat} (F G : AdditiveFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

structure NatIso {C D : AdditiveCat} (F G : AdditiveFunctor C D) where
  toTrans : NatTrans F G
  invTrans : NatTrans G F
  hom_inv : ∀ X, D.comp (toTrans.app X) (invTrans.app X) = D.id (G.obj X)
  inv_hom : ∀ X, D.comp (invTrans.app X) (toTrans.app X) = D.id (F.obj X)

structure AddAutoEquiv (C : AdditiveCat) where
  F : AdditiveFunctor C C
  inv : AdditiveFunctor C C
  unit : NatIso (AdditiveFunctor.id C) (AdditiveFunctor.comp inv F)
  counit : NatIso (AdditiveFunctor.comp F inv) (AdditiveFunctor.id C)

def AddAutoEquiv.iterNat {C : AdditiveCat} (E : AddAutoEquiv C) : Nat → AdditiveFunctor C C
  | 0 => AdditiveFunctor.id C
  | n + 1 => AdditiveFunctor.comp E.F (E.iterNat n)

def AddAutoEquiv.iterInvNat {C : AdditiveCat} (E : AddAutoEquiv C) : Nat → AdditiveFunctor C C
  | 0 => AdditiveFunctor.id C
  | n + 1 => AdditiveFunctor.comp E.inv (E.iterInvNat n)

def AddAutoEquiv.iterInt {C : AdditiveCat} (E : AddAutoEquiv C) : Int → AdditiveFunctor C C
  | Int.ofNat n => E.iterNat n
  | Int.negSucc n => E.iterInvNat (n + 1)

-- ============================================================================
-- Section 3: Triangulated Categories (TR1, TR2, TR3, TR4 Octahedral Axiom)
-- ============================================================================

structure Triangle (C : AdditiveCat) (S : AdditiveFunctor C C) where
  X : C.Obj
  Y : C.Obj
  Z : C.Obj
  f : C.Hom X Y
  g : C.Hom Y Z
  h : C.Hom Z (S.obj X)

def rotTriangle {C : AdditiveCat} {S : AdditiveFunctor C C}
    (T : Triangle C S) : Triangle C S where
  X := T.Y
  Y := T.Z
  Z := S.obj T.X
  f := T.g
  g := T.h
  h := C.neg (S.map T.f)

def IsTriangleMorphism {C : AdditiveCat} {S : AdditiveFunctor C C}
    (T₁ T₂ : Triangle C S)
    (u : C.Hom T₁.X T₂.X) (v : C.Hom T₁.Y T₂.Y) (w : C.Hom T₁.Z T₂.Z) : Prop :=
  C.comp v T₁.f = C.comp T₂.f u ∧
  C.comp w T₁.g = C.comp T₂.g v ∧
  C.comp (S.map u) T₁.h = C.comp T₂.h w

structure TriangleIso {C : AdditiveCat} {S : AdditiveFunctor C C}
    (T₁ T₂ : Triangle C S) where
  isoX : CatIso C T₁.X T₂.X
  isoY : CatIso C T₁.Y T₂.Y
  isoZ : CatIso C T₁.Z T₂.Z
  comm : IsTriangleMorphism T₁ T₂ isoX.hom isoY.hom isoZ.hom

structure TriangulatedCat extends AdditiveCat where
  shift : AddAutoEquiv toAdditiveCat
  Distinguished : Triangle toAdditiveCat shift.F → Prop
  tr1_id : ∀ X : Obj,
    Distinguished ⟨X, X, zeroObj, id X, zero, zero⟩
  tr1_iso : ∀ {T₁ T₂ : Triangle toAdditiveCat shift.F},
    TriangleIso T₁ T₂ → Distinguished T₁ → Distinguished T₂
  tr1_cone : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift.F.obj X)),
      Distinguished ⟨X, Y, Z, f, g, h⟩
  tr2_rot : ∀ T : Triangle toAdditiveCat shift.F,
    Distinguished T ↔ Distinguished (rotTriangle T)
  tr3_morph : ∀ {T₁ T₂ : Triangle toAdditiveCat shift.F},
    Distinguished T₁ → Distinguished T₂ →
    ∀ (u : Hom T₁.X T₂.X) (v : Hom T₁.Y T₂.Y),
      comp v T₁.f = comp T₂.f u →
      ∃ w : Hom T₁.Z T₂.Z, IsTriangleMorphism T₁ T₂ u v w
  tr4_octahedral : ∀ {X Y Z Cf Cg Cgf : Obj}
    (f : Hom X Y) (g : Hom Y Z)
    (if_ : Hom Y Cf) (pf : Hom Cf (shift.F.obj X))
    (ig : Hom Z Cg) (pg : Hom Cg (shift.F.obj Y))
    (igf : Hom Z Cgf) (pgf : Hom Cgf (shift.F.obj X)),
    Distinguished ⟨X, Y, Cf, f, if_, pf⟩ →
    Distinguished ⟨Y, Z, Cg, g, ig, pg⟩ →
    Distinguished ⟨X, Z, Cgf, comp g f, igf, pgf⟩ →
    ∃ (u : Hom Cf Cgf) (v : Hom Cgf Cg),
      Distinguished ⟨Cf, Cgf, Cg, u, v, comp (shift.F.map if_) pg⟩ ∧
      comp u if_ = comp igf g ∧
      comp pgf u = pf ∧
      comp v igf = ig ∧
      comp (shift.F.map f) pgf = comp pg v

-- ============================================================================
-- Section 4: Bounded t-Structures (Obstruction for Derived Categories D^b(A))
-- ============================================================================

structure BoundedTStructure (T : TriangulatedCat) where
  leZero : T.Obj → Prop
  geZero : T.Obj → Prop
  leZero_iso : ∀ {X Y}, CatIso T.toAdditiveCat X Y → leZero X → leZero Y
  geZero_iso : ∀ {X Y}, CatIso T.toAdditiveCat X Y → geZero X → geZero Y
  leZero_shift : ∀ X, leZero X → leZero (T.shift.F.obj X)
  geZero_shift_inv : ∀ X, geZero X → geZero (T.shift.inv.obj X)
  ortho : ∀ X Y, leZero X → geZero (T.shift.F.obj Y) → ∀ f : T.Hom X Y, f = T.zero
  trunc : ∀ X, ∃ (A B : T.Obj) (i : T.Hom A X) (p : T.Hom X B) (d : T.Hom B (T.shift.F.obj A)),
    leZero A ∧ geZero (T.shift.F.obj B) ∧ T.Distinguished ⟨A, X, B, i, p, d⟩
  bounded : ∀ X, ∃ a b : Int,
    geZero ((T.shift.iterInt a).obj X) ∧ leZero ((T.shift.iterInt b).obj X)

-- ============================================================================
-- Section 5: Filtered Triangulated Categories (BGS Section 1.3 / Beilinson A.1)
-- ============================================================================

structure FilteredTriangulatedCat where
  tri : TriangulatedCat
  s : AddAutoEquiv tri.toAdditiveCat
  s_comm_shift : NatIso
    (AdditiveFunctor.comp s.F tri.shift.F)
    (AdditiveFunctor.comp tri.shift.F s.F)
  s_dist : ∀ T : Triangle tri.toAdditiveCat tri.shift.F,
    tri.Distinguished T →
    tri.Distinguished
      ⟨s.F.obj T.X, s.F.obj T.Y, s.F.obj T.Z,
       s.F.map T.f, s.F.map T.g,
       tri.comp (s_comm_shift.toTrans.app T.X) (s.F.map T.h)⟩
  alpha : NatTrans (AdditiveFunctor.id tri.toAdditiveCat) s.F
  alpha_comm_shift : ∀ X : tri.Obj,
    tri.comp (s_comm_shift.toTrans.app X) (alpha.app (tri.shift.F.obj X)) =
      tri.shift.F.map (alpha.app X)
  alpha_s : ∀ X : tri.Obj,
    alpha.app (s.F.obj X) = s.F.map (alpha.app X)
  geZero : tri.Obj → Prop
  leZero : tri.Obj → Prop
  geZero_iso : ∀ {X Y}, CatIso tri.toAdditiveCat X Y → geZero X → geZero Y
  leZero_iso : ∀ {X Y}, CatIso tri.toAdditiveCat X Y → leZero X → leZero Y
  geZero_shift : ∀ X, geZero X ↔ geZero (tri.shift.F.obj X)
  leZero_shift : ∀ X, leZero X ↔ leZero (tri.shift.F.obj X)
  geZero_cone : ∀ {T : Triangle tri.toAdditiveCat tri.shift.F},
    tri.Distinguished T → geZero T.X → geZero T.Y → geZero T.Z
  leZero_cone : ∀ {T : Triangle tri.toAdditiveCat tri.shift.F},
    tri.Distinguished T → leZero T.X → leZero T.Y → leZero T.Z
  -- (FT1) Monotonicity: X(>= 1) <= X(>= 0) and X(<= 0) <= X(<= 1)
  ge_mono : ∀ X, geZero (s.inv.obj X) → geZero X
  le_mono : ∀ X, leZero X → leZero (s.inv.obj X)
  -- (FT2) Exhaustiveness (bounded filtration on every object)
  exhaustive : ∀ X, ∃ a b : Int,
    geZero ((s.iterInt (-a)).obj X) ∧ leZero ((s.iterInt (-b)).obj X)
  -- (FT3) Orthogonality: Hom(X(>= 1), X(<= 0)) = 0
  ortho : ∀ X Y, geZero (s.inv.obj X) → leZero Y → ∀ f : tri.Hom X Y, f = tri.zero
  -- (FT4) Truncation: every X sits in a distinguished triangle X' -> X -> X'' -> Sigma X'
  trunc : ∀ X, ∃ (X' X'' : tri.Obj)
      (i : tri.Hom X' X) (p : tri.Hom X X'') (d : tri.Hom X'' (tri.shift.F.obj X')),
    geZero (s.inv.obj X') ∧ leZero X'' ∧ tri.Distinguished ⟨X', X, X'', i, p, d⟩
  -- (FT5) Beilinson A.1(v) alpha-isomorphisms for X in X(>= 1), Y in X(<= 0)
  alpha_iso_pre : ∀ X Y, geZero (s.inv.obj X) → leZero Y →
    Function.Bijective (fun f : tri.Hom (s.F.obj Y) X => tri.comp f (alpha.app Y))
  alpha_iso_post : ∀ X Y, geZero (s.inv.obj X) → leZero Y →
    Function.Bijective (fun f : tri.Hom Y X => tri.comp (alpha.app X) f)

def FilteredTriangulatedCat.inHeart (F : FilteredTriangulatedCat) (X : F.tri.Obj) : Prop :=
  F.geZero X ∧ F.leZero X

-- ============================================================================
-- Section 6: Main Theorem Statement (MathOverflow 321154)
-- ============================================================================

theorem main :
    -- (1) Bounded t-structure obstruction: every object in a triangulated category
    --     with a bounded t-structure has vanishing Hom(X, Sigma^n X) for n << 0.
    (∀ (T : TriangulatedCat), BoundedTStructure T →
      ∀ X : T.Obj, ∃ N : Int, ∀ n : Int, n < N →
        ∀ f : T.Hom X ((T.shift.iterInt n).obj X), f = T.zero) ∧
    -- (2) Infinite family of non-abelian-derived filtered triangulated categories:
    --     for every non-trivial commutative ring k, there exists a filtered
    --     triangulated category F whose shift is 2-periodic, whose heart contains
    --     an object E with non-zero Hom(E, Sigma^(2n) E) for all n : Int (hence
    --     admits no bounded t-structure), and whose canonical map alpha_E is not
    --     an isomorphism (with non-zero cone).
    (∀ (k : CRing), k.one ≠ k.zero →
      ∃ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
        F.inHeart E ∧
        (∀ X : F.tri.Obj, F.tri.shift.F.obj (F.tri.shift.F.obj X) = X) ∧
        (∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt (2 * n)).obj E), f ≠ F.tri.zero) ∧
        (¬ Nonempty (BoundedTStructure F.tri)) ∧
        (¬ IsIso (F.alpha.app E))) ∧
    -- (3) Strictly 1-periodic Frobenius-type filtered triangulated category (over F_2,
    --     modeling the stable module category of F_2[x]/(x^2)): shift is the identity,
    --     Hom(E, Sigma^n E) != 0 for all n : Int, no bounded t-structure exists, and
    --     alpha_E is not an isomorphism.
    (∃ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
      F.inHeart E ∧
      (∀ X : F.tri.Obj, F.tri.shift.F.obj X = X) ∧
      (∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt n).obj E), f ≠ F.tri.zero) ∧
      (¬ Nonempty (BoundedTStructure F.tri)) ∧
      (¬ IsIso (F.alpha.app E))) ∧
    -- (4) Functoriality and uniqueness of truncation triangles in any filtered
    --     triangulated category (BGS Section 1.3 / Beilinson Appendix A.1).
    (∀ (F : FilteredTriangulatedCat)
       (X Y X' X'' Y' Y'' : F.tri.Obj)
       (iX : F.tri.Hom X' X) (pX : F.tri.Hom X X'') (dX : F.tri.Hom X'' (F.tri.shift.F.obj X'))
       (iY : F.tri.Hom Y' Y) (pY : F.tri.Hom Y Y'') (dY : F.tri.Hom Y'' (F.tri.shift.F.obj Y')),
      F.geZero (F.s.inv.obj X') → F.leZero X'' →
      F.geZero (F.s.inv.obj Y') → F.leZero Y'' →
      F.tri.Distinguished ⟨X', X, X'', iX, pX, dX⟩ →
      F.tri.Distinguished ⟨Y', Y, Y'', iY, pY, dY⟩ →
      ∀ f : F.tri.Hom X Y,
        (∃! f' : F.tri.Hom X' Y', F.tri.comp iY f' = F.tri.comp f iX) ∧
        (∃! f'' : F.tri.Hom X'' Y'', F.tri.comp f'' pX = F.tri.comp pY f)) ∧
    -- (5) Universal non-degeneracy / negative witness: in any filtered triangulated
    --     category, for any non-zero object E in the heart F(>= 0) cap F(<= 0),
    --     the canonical shift map alpha_E : E -> s(E) is never an isomorphism,
    --     and the filtration cannot be constant (not every object can lie in both
    --     F(>= 0) and F(<= 0)).
    (∀ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
      F.inHeart E → F.tri.id E ≠ F.tri.zero →
      (¬ IsIso (F.alpha.app E)) ∧ ¬ (∀ X : F.tri.Obj, F.geZero X ∧ F.leZero X)) := by
  sorry

end OMA.S_mo_321154
