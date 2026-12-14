import Mathlib.Algebra.Group.Int.Defs

/-!
# Formalization of mo-382082: Derived category of an abelian monoidal category

MathOverflow question 382082 asks:
  For any abelian category A, we can consider its derived category D(A), which is
  naturally triangulated. If A is endowed with a monoidal structure (bilinear with
  respect to biproducts), does this imply some extra structure on D(A)? If so, how
  does this extra structure interact with the triangular structure of D(A)?

We formalize the complete answer across four parts:
1. Monoidal structure on the bounded homotopy category K^b(A): for any additive
   monoidal category A (with finite biproducts and bilinear tensor product), the
   total tensor product of bounded cochain complexes (with the Koszul sign rule)
   is a well-defined bifunctor preserving chain homotopies, with natural chain
   isomorphisms for the left/right unitors and associator.
2. Interaction with the triangulated shift [1]: natural chain isomorphisms
   (X[1] ⊗ Y) ≅ (X ⊗ Y)[1] and (X ⊗ Y[1]) ≅ (X ⊗ Y)[1] satisfying May's TC3 /
   Balmer's anti-commutativity sign axiom (the two composite paths from
   X[1] ⊗ Y[1] to (X ⊗ Y)[2] differ by -1).
3. Interaction with distinguished triangles (mapping cones): for every cochain map
   f : X → Y and bounded complex Z, canonical chain isomorphisms
   Cone(f) ⊗ Z ≅ Cone(f ⊗ id_Z) and Z ⊗ Cone(f) ≅ Cone(id_Z ⊗ f) compatible with
   the distinguished triangle morphisms.
4. Descent to the derived category D^b(A) and necessity of flatness:
   (a) K-flatness / extension closure of acyclicity in short exact sequences of
       complexes (the inductive step proving K-flatness of bounded complexes of
       flat objects, yielding the derived tensor product on D^b).
   (b) Necessity of flatness in Ab = Mod(ℤ): the bounded complex
       0 → ℤ --(·2)--> ℤ --(mod 2)--> ℤ/2ℤ → 0 is acyclic, yet for any realization
       of ℤ ⊗_ℤ (ℤ/2ℤ) satisfying the universal property of the tensor product of
       abelian groups, tensoring with ℤ/2ℤ fails to remain acyclic at degree -1.
-/

namespace OMA.S_mo_382082

/-- An additive category equipped with binary biproducts and a bilinear monoidal
    structure (tensor product, unit object, natural associator and unitors). -/
structure AddMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  homAdd : ∀ X Y, AddCommGroup (Hom X Y)
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (f₁ + f₂) = comp g f₁ + comp g f₂
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (g₁ + g₂) f = comp g₁ f + comp g₂ f
  zeroObj : Obj
  zero_id : id zeroObj = 0
  biprod : Obj → Obj → Obj
  inl : ∀ {X Y}, Hom X (biprod X Y)
  inr : ∀ {X Y}, Hom Y (biprod X Y)
  fst : ∀ {X Y}, Hom (biprod X Y) X
  snd : ∀ {X Y}, Hom (biprod X Y) Y
  fst_inl : ∀ {X Y}, comp (@fst X Y) inl = id X
  snd_inr : ∀ {X Y}, comp (@snd X Y) inr = id Y
  fst_inr : ∀ {X Y}, comp (@fst X Y) inr = 0
  snd_inl : ∀ {X Y}, comp (@snd X Y) inl = 0
  biprod_id : ∀ {X Y}, comp (@inl X Y) fst + comp inr snd = id (biprod X Y)
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X X' Y Y'}, Hom X X' → Hom Y Y' → Hom (tensorObj X Y) (tensorObj X' Y')
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X X' X'' Y Y' Y''} (f₂ : Hom X' X'') (f₁ : Hom X X')
    (g₂ : Hom Y' Y'') (g₁ : Hom Y Y'),
    tensorHom (comp f₂ f₁) (comp g₂ g₁) = comp (tensorHom f₂ g₂) (tensorHom f₁ g₁)
  tensor_add_left : ∀ {X X' Y Y'} (f₁ f₂ : Hom X X') (g : Hom Y Y'),
    tensorHom (f₁ + f₂) g = tensorHom f₁ g + tensorHom f₂ g
  tensor_add_right : ∀ {X X' Y Y'} (f : Hom X X') (g₁ g₂ : Hom Y Y'),
    tensorHom f (g₁ + g₂) = tensorHom f g₁ + tensorHom f g₂
  unit : Obj
  assocHom : ∀ X Y Z, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv_hom : ∀ X Y Z, comp (assocInv X Y Z) (assocHom X Y Z) = id _
  assoc_hom_inv : ∀ X Y Z, comp (assocHom X Y Z) (assocInv X Y Z) = id _
  assoc_nat : ∀ {X X' Y Y' Z Z'} (f : Hom X X') (g : Hom Y Y') (h : Hom Z Z'),
    comp (assocHom X' Y' Z') (tensorHom (tensorHom f g) h) =
    comp (tensorHom f (tensorHom g h)) (assocHom X Y Z)
  leftUnitorHom : ∀ X, Hom (tensorObj unit X) X
  leftUnitorInv : ∀ X, Hom X (tensorObj unit X)
  leftUnitor_inv_hom : ∀ X, comp (leftUnitorInv X) (leftUnitorHom X) = id _
  leftUnitor_hom_inv : ∀ X, comp (leftUnitorHom X) (leftUnitorInv X) = id _
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (leftUnitorHom Y) (tensorHom (id unit) f) = comp f (leftUnitorHom X)
  rightUnitorHom : ∀ X, Hom (tensorObj X unit) X
  rightUnitorInv : ∀ X, Hom X (tensorObj X unit)
  rightUnitor_inv_hom : ∀ X, comp (rightUnitorInv X) (rightUnitorHom X) = id _
  rightUnitor_hom_inv : ∀ X, comp (rightUnitorHom X) (rightUnitorInv X) = id _
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (rightUnitorHom Y) (tensorHom f (id unit)) = comp f (rightUnitorHom X)

instance instAddCommGroupHom (C : AddMonoidalCat) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) :=
  C.homAdd X Y

/-- Sign multiplication by (-1)^p in any additive commutative group. -/
def signSmul (p : ℤ) {M : Type} [AddCommGroup M] (x : M) : M :=
  if p % 2 = 0 then x else -x

/-- Integer range [lo, hi] as a list of integers. -/
def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (Int.toNat (hi - lo + 1))).map (fun k : ℕ => lo + (k : ℤ))

/-- Finite biproduct indexed by a list, built recursively from binary biproducts. -/
def finBiprod (C : AddMonoidalCat) {α : Type} : List α → (α → C.Obj) → C.Obj
  | [], _ => C.zeroObj
  | a :: as, F => C.biprod (F a) (finBiprod C as F)

/-- Canonical morphism out of a finite biproduct. -/
def biprodFrom (C : AddMonoidalCat) {α : Type} :
    ∀ (L : List α) (F : α → C.Obj) (B : C.Obj),
      (∀ a, C.Hom (F a) B) → C.Hom (finBiprod C L F) B
  | [], _, _, _ => 0
  | a :: as, F, B, f => C.comp (f a) C.fst + C.comp (biprodFrom C as F B f) C.snd

/-- Canonical morphism into a finite biproduct. -/
def biprodTo (C : AddMonoidalCat) {α : Type} :
    ∀ (M : List α) (G : α → C.Obj) (A : C.Obj),
      (∀ b, C.Hom A (G b)) → C.Hom A (finBiprod C M G)
  | [], _, _, _ => 0
  | b :: bs, G, A, g => C.comp C.inl (g b) + C.comp C.inr (biprodTo C bs G A g)

/-- Matrix morphism between two finite biproducts. -/
def biprodMatrix (C : AddMonoidalCat) {α β : Type} (L : List α) (M : List β)
    (F : α → C.Obj) (G : β → C.Obj) (mat : ∀ a b, C.Hom (F a) (G b)) :
    C.Hom (finBiprod C L F) (finBiprod C M G) :=
  biprodFrom C L F (finBiprod C M G) fun a => biprodTo C M G (F a) fun b => mat a b

/-- Transporting the identity morphism along an equality of integer indices. -/
def eqHom (C : AddMonoidalCat) (F : ℤ → C.Obj) {a b : ℤ} (h : a = b) :
    C.Hom (F a) (F b) :=
  h ▸ C.id (F a)

/-- Transporting a morphism along equalities of its source and target objects. -/
def castHom (C : AddMonoidalCat) {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : C.Hom A B) : C.Hom A' B' :=
  hB ▸ hA ▸ f

/-- A bounded cochain complex in an additive monoidal category C. -/
structure BoundedComplex (C : AddMonoidalCat) where
  obj : ℤ → C.Obj
  d : ∀ n, C.Hom (obj n) (obj (n + 1))
  d_sq : ∀ n, C.comp (d (n + 1)) (d n) = 0
  lo : ℤ
  hi : ℤ
  lo_le_hi : lo ≤ hi
  zero_outside : ∀ n, (n < lo ∨ hi < n) → C.id (obj n) = 0

/-- A cochain map between bounded cochain complexes. -/
structure ChainMap {C : AddMonoidalCat} (X Y : BoundedComplex C) where
  f : ∀ n, C.Hom (X.obj n) (Y.obj n)
  comm : ∀ n, C.comp (Y.d n) (f n) = C.comp (f (n + 1)) (X.d n)

/-- Identity cochain map. -/
def idChainMap {C : AddMonoidalCat} (X : BoundedComplex C) : ChainMap X X where
  f := fun n => C.id (X.obj n)
  comm := fun n => (C.comp_id (X.d n)).trans (C.id_comp (X.d n)).symm

/-- Composition of cochain maps. -/
def compChainMap {C : AddMonoidalCat} {X Y Z : BoundedComplex C}
    (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun n => C.comp (g.f n) (f.f n)
  comm := fun n =>
    (C.comp_assoc (Z.d n) (g.f n) (f.f n)).trans
      ((congrArg (fun u => C.comp u (f.f n)) (g.comm n)).trans
        ((C.comp_assoc (g.f (n + 1)) (Y.d n) (f.f n)).symm.trans
          ((congrArg (C.comp (g.f (n + 1))) (f.comm n)).trans
            (C.comp_assoc (g.f (n + 1)) (f.f (n + 1)) (X.d n)))))

/-- Negation of a cochain map. -/
def negChainMap {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) : ChainMap X Y where
  f := fun n => -(φ.f n)
  comm := fun n =>
    have h0L : C.comp (Y.d n) (0 : C.Hom (X.obj n) (Y.obj n)) = 0 :=
      add_right_cancel
        ((C.comp_add (Y.d n) 0 0).symm.trans
          ((congrArg (C.comp (Y.d n)) (add_zero 0)).trans (zero_add _).symm))
    have h0R : C.comp (0 : C.Hom (X.obj (n + 1)) (Y.obj (n + 1))) (X.d n) = 0 :=
      add_right_cancel
        ((C.add_comp 0 0 (X.d n)).symm.trans
          ((congrArg (fun u => C.comp u (X.d n)) (add_zero 0)).trans (zero_add _).symm))
    (eq_neg_of_add_eq_zero_left
      ((C.comp_add (Y.d n) (-(φ.f n)) (φ.f n)).symm.trans
        ((congrArg (C.comp (Y.d n)) (neg_add_cancel (φ.f n))).trans h0L))).trans
      ((congrArg Neg.neg (φ.comm n)).trans
        (eq_neg_of_add_eq_zero_left
          ((C.add_comp (-(φ.f (n + 1))) (φ.f (n + 1)) (X.d n)).symm.trans
            ((congrArg (fun u => C.comp u (X.d n)) (neg_add_cancel (φ.f (n + 1)))).trans h0R))).symm)

/-- Chain homotopy between two cochain maps φ, ψ : X → Y. -/
def ChainHomotopic {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ ψ : ChainMap X Y) : Prop :=
  ∃ s : ∀ n, C.Hom (X.obj n) (Y.obj (n - 1)),
    ∀ n, φ.f n - ψ.f n =
      C.comp (eqHom C Y.obj (Int.sub_add_cancel n 1)) (C.comp (Y.d (n - 1)) (s n)) +
      C.comp (eqHom C Y.obj (Int.add_sub_cancel n 1)) (C.comp (s (n + 1)) (X.d n))

/-- An isomorphism of cochain complexes. -/
structure ChainIso {C : AddMonoidalCat} (X Y : BoundedComplex C) where
  toFun : ChainMap X Y
  invFun : ChainMap Y X
  inv_to : ∀ n, C.comp (invFun.f n) (toFun.f n) = C.id (X.obj n)
  to_inv : ∀ n, C.comp (toFun.f n) (invFun.f n) = C.id (Y.obj n)

/-- The monoidal unit complex 1[0] concentrated in degree 0. -/
def unitComplex (C : AddMonoidalCat) : BoundedComplex C where
  obj := fun n => if n = 0 then C.unit else C.zeroObj
  d := fun _ => 0
  d_sq := fun _ =>
    add_right_cancel
      ((C.comp_add 0 0 0).symm.trans ((congrArg (C.comp 0) (add_zero 0)).trans (zero_add _).symm))
  lo := 0
  hi := 0
  lo_le_hi := Int.le_refl 0
  zero_outside := fun n hn =>
    have hne : n ≠ 0 := Or.elim hn (fun hlt h0 => Int.lt_irrefl 0 (h0 ▸ hlt))
      (fun hgt h0 => Int.lt_irrefl 0 (h0 ▸ hgt))
    (if_neg hne).symm ▸ C.zero_id

/-- The triangulated shift X[1]: (X[1])^n = X^{n+1} and d_{X[1]}^n = -d_X^{n+1}. -/
def shiftComplex {C : AddMonoidalCat} (X : BoundedComplex C) : BoundedComplex C where
  obj := fun n => X.obj (n + 1)
  d := fun n => -(X.d (n + 1))
  d_sq := fun n =>
    have h0L : C.comp (-(X.d (n + 1 + 1))) (0 : C.Hom (X.obj (n + 1)) (X.obj (n + 1 + 1))) = 0 :=
      add_right_cancel
        ((C.comp_add (-(X.d (n + 1 + 1))) 0 0).symm.trans
          ((congrArg (C.comp (-(X.d (n + 1 + 1)))) (add_zero 0)).trans (zero_add _).symm))
    have h0R : C.comp (0 : C.Hom (X.obj (n + 1 + 1)) (X.obj (n + 1 + 1 + 1))) (X.d (n + 1)) = 0 :=
      add_right_cancel
        ((C.add_comp 0 0 (X.d (n + 1))).symm.trans
          ((congrArg (fun u => C.comp u (X.d (n + 1))) (add_zero 0)).trans (zero_add _).symm))
    have hneg : C.comp (-(X.d (n + 1 + 1))) (-(X.d (n + 1))) =
        -(C.comp (-(X.d (n + 1 + 1))) (X.d (n + 1))) :=
      eq_neg_of_add_eq_zero_left
        ((C.comp_add (-(X.d (n + 1 + 1))) (-(X.d (n + 1))) (X.d (n + 1))).symm.trans
          ((congrArg (C.comp (-(X.d (n + 1 + 1)))) (neg_add_cancel (X.d (n + 1)))).trans h0L))
    have hneg2 : C.comp (-(X.d (n + 1 + 1))) (X.d (n + 1)) =
        -(C.comp (X.d (n + 1 + 1)) (X.d (n + 1))) :=
      eq_neg_of_add_eq_zero_left
        ((C.add_comp (-(X.d (n + 1 + 1))) (X.d (n + 1 + 1)) (X.d (n + 1))).symm.trans
          ((congrArg (fun u => C.comp u (X.d (n + 1))) (neg_add_cancel (X.d (n + 1 + 1)))).trans h0R))
    (hneg.trans ((congrArg Neg.neg hneg2).trans (neg_neg _))).trans (X.d_sq (n + 1))
  lo := X.lo - 1
  hi := X.hi - 1
  lo_le_hi := Int.sub_le_sub_right X.lo_le_hi 1
  zero_outside := fun n hn =>
    X.zero_outside (n + 1)
      (Or.elim hn
        (fun hlt => Or.inl (Int.add_lt_of_lt_sub_right hlt))
        (fun hgt => Or.inr (Int.lt_add_of_sub_right_lt hgt)))

/-- Action of shift [1] on cochain maps. -/
def shiftMap {C : AddMonoidalCat} {X Y : BoundedComplex C}
    (φ : ChainMap X Y) : ChainMap (shiftComplex X) (shiftComplex Y) where
  f := fun n => φ.f (n + 1)
  comm := fun n =>
    have h0L : C.comp (0 : C.Hom (Y.obj (n + 1)) (Y.obj (n + 1 + 1))) (φ.f (n + 1)) = 0 :=
      add_right_cancel
        ((C.add_comp 0 0 (φ.f (n + 1))).symm.trans
          ((congrArg (fun u => C.comp u (φ.f (n + 1))) (add_zero 0)).trans (zero_add _).symm))
    have h0R : C.comp (φ.f (n + 1 + 1)) (0 : C.Hom (X.obj (n + 1)) (X.obj (n + 1 + 1))) = 0 :=
      add_right_cancel
        ((C.comp_add (φ.f (n + 1 + 1)) 0 0).symm.trans
          ((congrArg (C.comp (φ.f (n + 1 + 1))) (add_zero 0)).trans (zero_add _).symm))
    (eq_neg_of_add_eq_zero_left
      ((C.add_comp (-(Y.d (n + 1))) (Y.d (n + 1)) (φ.f (n + 1))).symm.trans
        ((congrArg (fun u => C.comp u (φ.f (n + 1))) (neg_add_cancel (Y.d (n + 1)))).trans h0L))).trans
      ((congrArg Neg.neg (φ.comm (n + 1))).trans
        (eq_neg_of_add_eq_zero_left
          ((C.comp_add (φ.f (n + 1 + 1)) (-(X.d (n + 1))) (X.d (n + 1))).symm.trans
            ((congrArg (C.comp (φ.f (n + 1 + 1))) (neg_add_cancel (X.d (n + 1)))).trans h0R))).symm)

/-- Degree-n object of the mapping cone Cone(φ): Cone(φ)^n = X^{n+1} ⊕ Y^n. -/
def coneObj {C : AddMonoidalCat} {X Y : BoundedComplex C} (n : ℤ) : C.Obj :=
  C.biprod (X.obj (n + 1)) (Y.obj n)

/-- Differential of the mapping cone Cone(φ): (-d_X^{n+1}, 0; φ^{n+1}, d_Y^n). -/
def coneDiff {C : AddMonoidalCat} {X Y : BoundedComplex C} (φ : ChainMap X Y) (n : ℤ) :
    C.Hom (coneObj (X := X) (Y := Y) n) (coneObj (X := X) (Y := Y) (n + 1)) :=
  C.comp C.inl (C.comp (-(X.d (n + 1))) C.fst) +
  C.comp C.inr (C.comp (φ.f (n + 1)) C.fst + C.comp (Y.d n) C.snd)

/-- Degree-n object of the total tensor product X ⊗ Y. -/
def totalTensorObj {C : AddMonoidalCat} (X Y : BoundedComplex C) (n : ℤ) : C.Obj :=
  finBiprod C (intRange X.lo X.hi) fun p => C.tensorObj (X.obj p) (Y.obj (n - p))

/-- Matrix entry (p, q) of the Koszul-sign differential d_{X ⊗ Y}^n. -/
def totalTensorDiffEntry {C : AddMonoidalCat} (X Y : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p)))
          (C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) :=
  if h1 : q = p then
    C.tensorHom (eqHom C X.obj h1.symm)
      (C.comp (eqHom C Y.obj (show (n - p) + 1 = n + 1 - q from
        h1.symm ▸ (Int.add_comm (n - p) 1).trans
          ((Int.add_sub_assoc 1 n p).symm.trans (congrArg (· - p) (Int.add_comm 1 n)))))
        (signSmul p (Y.d (n - p))))
  else if h2 : q = p + 1 then
    C.tensorHom (C.comp (eqHom C X.obj h2.symm) (X.d p))
      (eqHom C Y.obj (show n - p = n + 1 - q from
        h2.symm ▸ (Int.add_sub_add_right n 1 p).symm))
  else
    0

/-- The Koszul-sign differential on the total tensor product X ⊗ Y. -/
def totalTensorDiff {C : AddMonoidalCat} (X Y : BoundedComplex C) (n : ℤ) :
    C.Hom (totalTensorObj X Y n) (totalTensorObj X Y (n + 1)) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
    (totalTensorDiffEntry X Y n)

/-- Degree-n component of the tensor product of two cochain maps φ : X → X' and ψ : Y → Y'. -/
def totalTensorMapDeg {C : AddMonoidalCat} {X X' Y Y' : BoundedComplex C}
    (φ : ChainMap X X') (ψ : ChainMap Y Y') (n : ℤ) :
    C.Hom (totalTensorObj X Y n) (totalTensorObj X' Y' n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (fun p q => if h : q = p then
      C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f p))
        (C.comp (eqHom C Y'.obj (congrArg (n - ·) h.symm)) (ψ.f (n - p)))
    else 0)

/-- A concrete bounded cochain complex of abelian groups (ℤ-modules), used to express
    exactness (acyclicity) and descent to the derived category D^b. -/
structure AbComplex where
  obj : ℤ → Type
  grp : ∀ n, AddCommGroup (obj n)
  d : ∀ n, obj n → obj (n + 1)
  d_add : ∀ n x y, d n (x + y) = d n x + d n y
  d_sq : ∀ n x, d (n + 1) (d n x) = 0
  lo : ℤ
  hi : ℤ
  lo_le_hi : lo ≤ hi
  zero_outside : ∀ n, (n < lo ∨ hi < n) → ∀ x : obj n, x = 0

instance instAddCommGroupAbComplex (X : AbComplex) (n : ℤ) : AddCommGroup (X.obj n) :=
  X.grp n

/-- Exactness (acyclicity) of an AbComplex at degree n: ker(d^n) = im(d^{n-1}). -/
def IsExactAt (X : AbComplex) (n : ℤ) : Prop :=
  ∀ x : X.obj n, X.d n x = 0 →
    ∃ y : X.obj (n - 1), (Int.sub_add_cancel n 1 ▸ X.d (n - 1) y : X.obj n) = x

/-- Acyclicity of an AbComplex at all degrees. -/
def IsAcyclic (X : AbComplex) : Prop := ∀ n, IsExactAt X n

/-- A short exact sequence 0 → A → B → C → 0 of AbComplexes. -/
structure ShortExactAbSeq (A B C : AbComplex) where
  i : ∀ n, A.obj n → B.obj n
  p : ∀ n, B.obj n → C.obj n
  i_add : ∀ n x y, i n (x + y) = i n x + i n y
  p_add : ∀ n x y, p n (x + y) = p n x + p n y
  i_comm : ∀ n x, B.d n (i n x) = i (n + 1) (A.d n x)
  p_comm : ∀ n x, C.d n (p n x) = p (n + 1) (B.d n x)
  i_inj : ∀ n x y, i n x = i n y → x = y
  p_surj : ∀ n c, ∃ b, p n b = c
  exact_mid : ∀ n b, p n b = 0 ↔ ∃ a, i n a = b

/-- Universal property of the tensor product M ⊗_ℤ N of two abelian groups. -/
def IsTensorProductℤ (M N T : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (t : M → N → T) : Prop :=
  (∀ m₁ m₂ n, t (m₁ + m₂) n = t m₁ n + t m₂ n) ∧
  (∀ m n₁ n₂, t m (n₁ + n₂) = t m n₁ + t m n₂) ∧
  (∀ (P : Type) [AddCommGroup P] (β : M → N → P),
    (∀ m₁ m₂ n, β (m₁ + m₂) n = β m₁ n + β m₂ n) →
    (∀ m n₁ n₂, β m (n₁ + n₂) = β m n₁ + β m n₂) →
    ∃ φ : T → P, ((∀ x y, φ (x + y) = φ x + φ y) ∧ ∀ m n, φ (t m n) = β m n) ∧
      ∀ ψ : T → P, (∀ x y, ψ (x + y) = ψ x + ψ y) → (∀ m n, ψ (t m n) = β m n) → ψ = φ)

/-- Main theorem for mo-382082:
    1. Induced monoidal structure on bounded cochain complexes and the homotopy
       category K^b(C) of any additive monoidal category C (Koszul total tensor
       product, functoriality, homotopy invariance, unitors, and associator).
    2. Interaction with the triangulated shift [1]: natural left and right shift
       isomorphisms satisfying May's TC3 / Balmer's anti-commutativity sign axiom.
    3. Interaction with distinguished triangles (mapping cones): right and left
       tensoring preserve mapping cones up to canonical chain isomorphism compatible
       with the triangle morphisms.
    4. Descent to the derived category D^b and necessity of flatness:
       (a) Extension closure of acyclicity in short exact sequences of complexes
           (the inductive step proving K-flatness of bounded complexes of flat
           objects, yielding the derived tensor product on D^b).
       (b) Counterexample in Ab = Mod(ℤ): the bounded acyclic complex
           0 → ℤ --(·2)--> ℤ → ℤ/2ℤ → 0 fails to remain acyclic upon underived
           tensoring with ℤ/2ℤ (for any universal realization of ℤ ⊗_ℤ ℤ/2ℤ). -/
theorem main :
    (∀ (C : AddMonoidalCat),
      ∃ (tens : BoundedComplex C → BoundedComplex C → BoundedComplex C)
        (tensMap : ∀ {X X' Y Y'}, ChainMap X X' → ChainMap Y Y' →
          ChainMap (tens X Y) (tens X' Y'))
        (cone : ∀ {X Y : BoundedComplex C}, ChainMap X Y → BoundedComplex C)
        (coneIn : ∀ {X Y : BoundedComplex C} (φ : ChainMap X Y), ChainMap Y (cone φ))
        (coneOut : ∀ {X Y : BoundedComplex C} (φ : ChainMap X Y),
          ChainMap (cone φ) (shiftComplex X))
        (leftShift : ∀ X Y, ChainIso (tens (shiftComplex X) Y) (shiftComplex (tens X Y)))
        (rightShift : ∀ X Y, ChainIso (tens X (shiftComplex Y)) (shiftComplex (tens X Y))),
        -- Part 1a: total tensor product and maps match the explicit Koszul-sign formulas
        (∀ X Y n, ∃ (h1 : (tens X Y).obj n = totalTensorObj X Y n)
          (h2 : (tens X Y).obj (n + 1) = totalTensorObj X Y (n + 1)),
          (tens X Y).lo = X.lo + Y.lo ∧ (tens X Y).hi = X.hi + Y.hi ∧
          castHom C h1 h2 ((tens X Y).d n) = totalTensorDiff X Y n) ∧
        (∀ {X X' Y Y'} (φ : ChainMap X X') (ψ : ChainMap Y Y') (n : ℤ),
          ∃ (h1 : (tens X Y).obj n = totalTensorObj X Y n)
            (h2 : (tens X' Y').obj n = totalTensorObj X' Y' n),
            castHom C h1 h2 ((tensMap φ ψ).f n) = totalTensorMapDeg φ ψ n) ∧
        -- Part 1b: functoriality and homotopy invariance (descends to K^b(C))
        (∀ X Y n, (tensMap (idChainMap X) (idChainMap Y)).f n =
          C.id ((tens X Y).obj n)) ∧
        (∀ {X X' X'' Y Y' Y''} (f₂ : ChainMap X' X'') (f₁ : ChainMap X X')
          (g₂ : ChainMap Y' Y'') (g₁ : ChainMap Y Y') (n : ℤ),
          (tensMap (compChainMap f₂ f₁) (compChainMap g₂ g₁)).f n =
          (compChainMap (tensMap f₂ g₂) (tensMap f₁ g₁)).f n) ∧
        (∀ {X X' Y Y'} (f₁ f₂ : ChainMap X X') (g₁ g₂ : ChainMap Y Y'),
          ChainHomotopic f₁ f₂ → ChainHomotopic g₁ g₂ →
          ChainHomotopic (tensMap f₁ g₁) (tensMap f₂ g₂)) ∧
        -- Part 1c: monoidal unitors and associator on bounded complexes
        (∀ X, Nonempty (ChainIso (tens (unitComplex C) X) X)) ∧
        (∀ X, Nonempty (ChainIso (tens X (unitComplex C)) X)) ∧
        (∀ X Y Z, Nonempty (ChainIso (tens (tens X Y) Z) (tens X (tens Y Z)))) ∧
        -- Part 2: shift compatibility and May's TC3 anti-commutativity (-1 sign)
        (∀ X Y n,
          (compChainMap (shiftMap (rightShift X Y).toFun) (leftShift X (shiftComplex Y)).toFun).f n =
          (negChainMap (compChainMap (shiftMap (leftShift X Y).toFun)
            (rightShift (shiftComplex X) Y).toFun)).f n) ∧
        -- Part 3: mapping cone compatibility on both right and left
        (∀ {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C),
          (∀ n, ∃ (h1 : (cone φ).obj n = coneObj (X := X) (Y := Y) n)
            (h2 : (cone φ).obj (n + 1) = coneObj (X := X) (Y := Y) (n + 1)),
            castHom C h1 h2 ((cone φ).d n) = coneDiff φ n) ∧
          (∃ eR : ChainIso (tens (cone φ) Z) (cone (tensMap φ (idChainMap Z))),
            (∀ n, (compChainMap eR.toFun (tensMap (coneIn φ) (idChainMap Z))).f n =
              (coneIn (tensMap φ (idChainMap Z))).f n) ∧
            (∀ n, (compChainMap (coneOut (tensMap φ (idChainMap Z))) eR.toFun).f n =
              (compChainMap (leftShift X Z).toFun (tensMap (coneOut φ) (idChainMap Z))).f n)) ∧
          (∃ eL : ChainIso (tens Z (cone φ)) (cone (tensMap (idChainMap Z) φ)),
            (∀ n, (compChainMap eL.toFun (tensMap (idChainMap Z) (coneIn φ))).f n =
              (coneIn (tensMap (idChainMap Z) φ)).f n) ∧
            (∀ n, (compChainMap (coneOut (tensMap (idChainMap Z) φ)) eL.toFun).f n =
              (compChainMap (rightShift Z X).toFun (tensMap (idChainMap Z) (coneOut φ))).f n)))) ∧
    -- Part 4a: K-flatness induction / extension closure of acyclicity in short exact sequences
    (∀ (A B C : AbComplex), ShortExactAbSeq A B C → IsAcyclic A → IsAcyclic C → IsAcyclic B) ∧
    -- Part 4b: Necessity of flatness in Ab = Mod(ℤ)
    (∃ (X : AbComplex), IsAcyclic X ∧
      ∀ (M : Type) [AddCommGroup M] (e : M) (h2 : e + e = 0) (hne : e ≠ 0)
        (T : Type) [AddCommGroup T] (t : ℤ → M → T),
        IsTensorProductℤ ℤ M T t →
        t 1 e ≠ 0 ∧ t (2 : ℤ) e = 0) := by
  sorry

end OMA.S_mo_382082
