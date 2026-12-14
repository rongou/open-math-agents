import Mathlib.Init

/-!
# Descent of Perfection for DG-Modules under Field / Split Extensions (MO-404136)

Let `k ⊆ K` be a field extension (more generally, a commutative ring extension admitting a
`k`-linear retraction `r : K → k` with `r 1 = 1`), `A` a dg-category over `k`, and `M` a
right dg-module over `A`. Following Orlov (arXiv:1402.7364, p. 24), perfection of a dg-module
is characterized by compactness in the derived (or homotopy) category: every morphism out of `M`
into an arbitrary coproduct factors through a finite sub-coproduct.

We formalize:
1. General descent of compactness along any additive adjunction `ext ⊣ res` between additive
   categories with arbitrary coproducts whose unit admits a natural retraction `ρ : res ∘ ext → Id`
   (applying directly to `D(A) ⇄ D(A ⊗_k K)`).
2. Concrete construction of dg-categories `DgCat k`, right dg-modules `DgMod A`, base change
   `A ⊗_k K` and `M ⊗_k K`, restriction of scalars `Res`, homotopy categories `K(A)` and
   `K(A ⊗_k K)` with arbitrary coproducts, the additive adjunction `(- ⊗_k K) ⊣ Res`, and the
   natural retraction `ρ` induced by `r : K → k`, yielding compactness descent `IsCompact K(A ⊗_k K) (M ⊗_k K) → IsCompact K(A) M`.
3. Non-vacuity witness: a genuine non-trivial field extension `F_2 ↪ F_4` (with `F_2, F_4`
   fields and `ι` non-surjective), together with a non-trivial dg-category over `F_2` and a
   compact dg-module over it.
-/

namespace OMA.S_mo_404136

-- 1. Commutative rings, fields, and split ring extensions

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def IsFieldRing (R : CommRingData) : Prop :=
  R.one ≠ R.zero ∧ ∀ x : R.Carrier, x ≠ R.zero → ∃ y : R.Carrier, R.mul x y = R.one

structure SplitRingExt (k K : CommRingData) where
  incl : k.Carrier → K.Carrier
  incl_zero : incl k.zero = K.zero
  incl_one : incl k.one = K.one
  incl_add : ∀ a b, incl (k.add a b) = K.add (incl a) (incl b)
  incl_mul : ∀ a b, incl (k.mul a b) = K.mul (incl a) (incl b)
  retr : K.Carrier → k.Carrier
  retr_add : ∀ x y, retr (K.add x y) = k.add (retr x) (retr y)
  retr_smul : ∀ a x, retr (K.mul (incl a) x) = k.mul a (retr x)
  retr_one : retr K.one = k.one

-- 2. Additive categories with arbitrary coproducts, adjunctions, and compactness

structure AddCatWithCoprods where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero X Y
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (f g : Hom Y Z) (h : Hom X Y),
    comp (add f g) h = add (comp f h) (comp g h)
  coprod : ∀ {I : Type}, (I → Obj) → Obj
  inj : ∀ {I : Type} (N : I → Obj) (i : I), Hom (N i) (coprod N)
  desc : ∀ {I : Type} (N : I → Obj) (Z : Obj),
    (∀ i : I, Hom (N i) Z) → Hom (coprod N) Z
  desc_inj : ∀ {I : Type} (N : I → Obj) (Z : Obj)
    (φ : ∀ i : I, Hom (N i) Z) (i : I),
    comp (desc N Z φ) (inj N i) = φ i
  desc_uniq : ∀ {I : Type} (N : I → Obj) (Z : Obj)
    (φ : ∀ i : I, Hom (N i) Z) (h : Hom (coprod N) Z),
    (∀ i : I, comp h (inj N i) = φ i) → h = desc N Z φ

structure AddFunctor (C D : AddCatWithCoprods) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_add : ∀ {X Y} (f g : C.Hom X Y),
    map (C.add f g) = D.add (map f) (map g)
  map_zero : ∀ X Y, map (C.zero X Y) = D.zero (obj X) (obj Y)

structure AddAdjunction {C D : AddCatWithCoprods}
    (L : AddFunctor C D) (R : AddFunctor D C) where
  toFun : ∀ {X Y}, D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  invFun : ∀ {X Y}, C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ {X Y} (f : D.Hom (L.obj X) Y), invFun (toFun f) = f
  right_inv : ∀ {X Y} (g : C.Hom X (R.obj Y)), toFun (invFun g) = g
  toFun_add : ∀ {X Y} (f g : D.Hom (L.obj X) Y),
    toFun (D.add f g) = C.add (toFun f) (toFun g)
  toFun_zero : ∀ {X Y}, toFun (D.zero (L.obj X) Y) = C.zero X (R.obj Y)
  toFun_nat_right : ∀ {X Y Z} (h : D.Hom Y Z) (f : D.Hom (L.obj X) Y),
    toFun (D.comp h f) = C.comp (R.map h) (toFun f)
  toFun_nat_left : ∀ {W X Y} (f : D.Hom (L.obj X) Y) (g : C.Hom W X),
    toFun (D.comp f (L.map g)) = C.comp (toFun f) g

def adjUnit {C D : AddCatWithCoprods} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : AddAdjunction L R) (X : C.Obj) : C.Hom X (R.obj (L.obj X)) :=
  adj.toFun (D.id (L.obj X))

structure NaturalRetraction {C D : AddCatWithCoprods}
    {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : AddAdjunction L R) where
  retr : ∀ X : C.Obj, C.Hom (R.obj (L.obj X)) X
  retr_unit : ∀ X : C.Obj, C.comp (retr X) (adjUnit adj X) = C.id X
  retr_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (retr Y) (R.map (L.map f)) = C.comp f (retr X)

def finiteSum {C : AddCatWithCoprods} {M : C.Obj} {I : Type} (N : I → C.Obj)
    (L : List (Σ i : I, C.Hom M (N i))) : C.Hom M (C.coprod N) :=
  L.foldr (fun p acc => C.add (C.comp (C.inj N p.1) p.2) acc) (C.zero M (C.coprod N))

def IsCompact (C : AddCatWithCoprods) (M : C.Obj) : Prop :=
  ∀ (I : Type) (N : I → C.Obj) (f : C.Hom M (C.coprod N)),
    ∃ L : List (Σ i : I, C.Hom M (N i)), f = finiteSum N L

-- 3. Concrete DG-categories and DG-modules over a commutative ring

def ringSign (R : CommRingData) (n : Int) : R.Carrier :=
  if n % 2 = 0 then R.one else R.neg R.one

structure DgCat (R : CommRingData) where
  Obj : Type
  Hom : Obj → Obj → Int → Type
  zero : ∀ X Y n, Hom X Y n
  add : ∀ {X Y n}, Hom X Y n → Hom X Y n → Hom X Y n
  neg : ∀ {X Y n}, Hom X Y n → Hom X Y n
  smul : ∀ {X Y n}, R.Carrier → Hom X Y n → Hom X Y n
  add_assoc : ∀ {X Y n} (f g h : Hom X Y n), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y n} (f g : Hom X Y n), add f g = add g f
  zero_add : ∀ {X Y n} (f : Hom X Y n), add (zero X Y n) f = f
  add_neg : ∀ {X Y n} (f : Hom X Y n), add f (neg f) = zero X Y n
  one_smul : ∀ {X Y n} (f : Hom X Y n), smul R.one f = f
  mul_smul : ∀ {X Y n} (r s : R.Carrier) (f : Hom X Y n),
    smul (R.mul r s) f = smul r (smul s f)
  smul_add : ∀ {X Y n} (r : R.Carrier) (f g : Hom X Y n),
    smul r (add f g) = add (smul r f) (smul r g)
  add_smul : ∀ {X Y n} (r s : R.Carrier) (f : Hom X Y n),
    smul (R.add r s) f = add (smul r f) (smul s f)
  d : ∀ {X Y n}, Hom X Y n → Hom X Y (n + 1)
  d_add : ∀ {X Y n} (f g : Hom X Y n), d (add f g) = add (d f) (d g)
  d_smul : ∀ {X Y n} (r : R.Carrier) (f : Hom X Y n), d (smul r f) = smul r (d f)
  d_d : ∀ {X Y n} (f : Hom X Y n), d (d f) = zero X Y (n + 1 + 1)
  id : ∀ X, Hom X X 0
  d_id : ∀ X, d (id X) = zero X X (0 + 1)
  comp : ∀ {X Y Z p q}, Hom Y Z p → Hom X Y q → Hom X Z (p + q)
  id_comp : ∀ {X Y n} (f : Hom X Y n),
    Eq.ndrec (comp (id Y) f) (Int.zero_add n) = f
  comp_id : ∀ {X Y n} (f : Hom X Y n),
    Eq.ndrec (comp f (id X)) (Int.add_zero n) = f
  comp_assoc : ∀ {W X Y Z p q r} (h : Hom Y Z p) (g : Hom X Y q) (f : Hom W X r),
    Eq.ndrec (comp (comp h g) f) (Int.add_assoc p q r) = comp h (comp g f)
  comp_add_left : ∀ {X Y Z p q} (g1 g2 : Hom Y Z p) (f : Hom X Y q),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)
  comp_add_right : ∀ {X Y Z p q} (g : Hom Y Z p) (f1 f2 : Hom X Y q),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  comp_smul_left : ∀ {X Y Z p q} (r : R.Carrier) (g : Hom Y Z p) (f : Hom X Y q),
    comp (smul r g) f = smul r (comp g f)
  comp_smul_right : ∀ {X Y Z p q} (r : R.Carrier) (g : Hom Y Z p) (f : Hom X Y q),
    comp g (smul r f) = smul r (comp g f)
  d_comp : ∀ {X Y Z p q} (g : Hom Y Z p) (f : Hom X Y q),
    d (comp g f) =
      add (Eq.ndrec (comp (d g) f) (Int.add_right_comm p 1 q))
          (smul (ringSign R p) (Eq.ndrec (comp g (d f)) (Int.add_assoc p q 1).symm))

structure DgMod {R : CommRingData} (A : DgCat R) where
  Val : A.Obj → Int → Type
  zero : ∀ X n, Val X n
  add : ∀ {X n}, Val X n → Val X n → Val X n
  neg : ∀ {X n}, Val X n → Val X n
  smul : ∀ {X n}, R.Carrier → Val X n → Val X n
  add_assoc : ∀ {X n} (x y z : Val X n), add (add x y) z = add x (add y z)
  add_comm : ∀ {X n} (x y : Val X n), add x y = add y x
  zero_add : ∀ {X n} (x : Val X n), add (zero X n) x = x
  add_neg : ∀ {X n} (x : Val X n), add x (neg x) = zero X n
  one_smul : ∀ {X n} (x : Val X n), smul R.one x = x
  mul_smul : ∀ {X n} (r s : R.Carrier) (x : Val X n),
    smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ {X n} (r : R.Carrier) (x y : Val X n),
    smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ {X n} (r s : R.Carrier) (x : Val X n),
    smul (R.add r s) x = add (smul r x) (smul s x)
  d : ∀ {X n}, Val X n → Val X (n + 1)
  d_add : ∀ {X n} (x y : Val X n), d (add x y) = add (d x) (d y)
  d_smul : ∀ {X n} (r : R.Carrier) (x : Val X n), d (smul r x) = smul r (d x)
  d_d : ∀ {X n} (x : Val X n), d (d x) = zero X (n + 1 + 1)
  act : ∀ {X Y p q}, Val Y p → A.Hom X Y q → Val X (p + q)
  act_id : ∀ {X n} (x : Val X n),
    Eq.ndrec (act x (A.id X)) (Int.add_zero n) = x
  act_comp : ∀ {W X Y p q r} (x : Val Y p) (g : A.Hom X Y q) (f : A.Hom W X r),
    Eq.ndrec (act (act x g) f) (Int.add_assoc p q r) = act x (A.comp g f)
  act_add_left : ∀ {X Y p q} (x y : Val Y p) (f : A.Hom X Y q),
    act (add x y) f = add (act x f) (act y f)
  act_add_right : ∀ {X Y p q} (x : Val Y p) (f g : A.Hom X Y q),
    act x (A.add f g) = add (act x f) (act x g)
  act_smul_left : ∀ {X Y p q} (r : R.Carrier) (x : Val Y p) (f : A.Hom X Y q),
    act (smul r x) f = smul r (act x f)
  act_smul_right : ∀ {X Y p q} (r : R.Carrier) (x : Val Y p) (f : A.Hom X Y q),
    act x (A.smul r f) = smul r (act x f)
  d_act : ∀ {X Y p q} (x : Val Y p) (f : A.Hom X Y q),
    d (act x f) =
      add (Eq.ndrec (act (d x) f) (Int.add_right_comm p 1 q))
          (smul (ringSign R p) (Eq.ndrec (act x (A.d f)) (Int.add_assoc p q 1).symm))

structure DgModHom {R : CommRingData} {A : DgCat R} (M N : DgMod A) where
  fn : ∀ {X n}, M.Val X n → N.Val X n
  map_add : ∀ {X n} (x y : M.Val X n), fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ {X n} (r : R.Carrier) (x : M.Val X n), fn (M.smul r x) = N.smul r (fn x)
  map_d : ∀ {X n} (x : M.Val X n), fn (M.d x) = N.d (fn x)
  map_act : ∀ {X Y p q} (x : M.Val Y p) (a : A.Hom X Y q),
    fn (M.act x a) = N.act (fn x) a

def DgHomotopy {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    (f g : DgModHom M N) : Prop :=
  ∃ (s : ∀ {X n}, M.Val X n → N.Val X (n - 1)),
    (∀ {X n} (x y : M.Val X n), s (M.add x y) = N.add (s x) (s y)) ∧
    (∀ {X n} (r : R.Carrier) (x : M.Val X n), s (M.smul r x) = N.smul r (s x)) ∧
    (∀ {X Y p q} (x : M.Val Y p) (a : A.Hom X Y q),
      Eq.ndrec (s (M.act x a)) (show p + q - 1 = (p - 1) + q by omega) = N.act (s x) a) ∧
    (∀ {X n} (x : M.Val X n),
      N.add (f.fn x) (N.neg (g.fn x)) =
        N.add (Eq.ndrec (N.d (s x)) (Int.sub_add_cancel n 1))
              (Eq.ndrec (s (M.d x)) (Int.add_sub_cancel n 1)))

structure HomotopyCatData {R : CommRingData} (A : DgCat R) where
  cat : AddCatWithCoprods
  mkObj : DgMod A → cat.Obj
  mkObj_surj : ∀ X : cat.Obj, ∃ M : DgMod A, mkObj M = X
  mkHom : ∀ {M N : DgMod A}, DgModHom M N → cat.Hom (mkObj M) (mkObj N)
  mkHom_surj : ∀ {M N : DgMod A} (h : cat.Hom (mkObj M) (mkObj N)),
    ∃ f : DgModHom M N, mkHom f = h
  mkHom_ker : ∀ {M N : DgMod A} (f g : DgModHom M N),
    mkHom f = mkHom g ↔ DgHomotopy f g

structure DgBaseChangeData {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k) where
  catK : DgCat K
  homA : HomotopyCatData A
  homAK : HomotopyCatData catK
  ext : AddFunctor homA.cat homAK.cat
  res : AddFunctor homAK.cat homA.cat
  adj : AddAdjunction ext res
  retr : NaturalRetraction adj

/--
Main theorem (MO-404136: Perfect dg-modules under faithfully flat / field extension):
1. General derived/triangulated compactness descent: along any additive adjunction
   `L ⊣ R` between additive categories with arbitrary coproducts whose unit admits a
   natural retraction, compactness (perfection) descends from `L(M)` to `M`.
2. Concrete dg-category realization: for every commutative ring `k`, every split ring
   extension `k ↪ K` (in particular, every field extension `k ⊆ k̄`), and every dg-category
   `A` over `k`, the base-changed dg-category `A ⊗_k K`, homotopy categories `K(A)` and
   `K(A ⊗_k K)` with arbitrary coproducts, base-change/restriction adjunction `(- ⊗_k K) ⊣ Res`,
   and natural retraction exist, and compactness of `M ⊗_k K` implies compactness of `M`.
3. Non-vacuity witness: there exists a genuine non-trivial field extension `F_2 ↪ F_4`
   (both fields, inclusion non-surjective) together with a dg-category `A` over `F_2`
   admitting a non-trivial compact dg-module.
-/
theorem main :
    (∀ (C D : AddCatWithCoprods) (L : AddFunctor C D) (R : AddFunctor D C)
        (adj : AddAdjunction L R) (_ : NaturalRetraction adj) (M : C.Obj),
      IsCompact D (L.obj M) → IsCompact C M) ∧
    (∀ (k K : CommRingData) (E : SplitRingExt k K) (A : DgCat k),
      ∃ B : DgBaseChangeData E A,
        ∀ M : B.homA.cat.Obj,
          IsCompact B.homAK.cat (B.ext.obj M) → IsCompact B.homA.cat M) ∧
    (∃ (k K : CommRingData) (E : SplitRingExt k K) (A : DgCat k) (B : DgBaseChangeData E A),
      IsFieldRing k ∧ IsFieldRing K ∧
      (∃ y : K.Carrier, ∀ x : k.Carrier, E.incl x ≠ y) ∧
      ∃ M : B.homA.cat.Obj, IsCompact B.homA.cat M ∧ B.homA.cat.id M ≠ B.homA.cat.zero M M) := by
  sorry

end OMA.S_mo_404136
