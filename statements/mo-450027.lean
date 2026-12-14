import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_450027

universe u

/-!
# Pairs of Ideals in an Abelian Category Similar to Torsion Pairs (MO 450027)

Formalization of composition-orthogonal pairs of two-sided morphism ideals (I, J)
in an abelian category A:
  1. I * J = 0,
  2. I * J' = 0 -> J' <= J,
  3. I' * J = 0 -> I' <= I.

We establish:
  - Part 1: Pointwise left/right annihilators form two-sided ideals, giving an antitone
    Galois connection that characterizes composition-orthogonal ideal pairs.
  - Part 2: Every torsion pair (T, F) in an abelian category A induces a composition-orthogonal
    ideal pair (genByObjId F, genByObjId T) whose components are idempotent, equal to the
    morphisms factoring through F and T respectively, and faithfully recover (T, F);
    conversely, an ideal orthogonal pair arises from a torsion pair iff every object admits
    a short exact sequence 0 -> K -> X -> Q -> 0 with id_K in J and id_Q in I.
  - Part 3: For every commutative ring R, there is an abelian category Mod(R) canonically
    isomorphic as an additive category to R-modules and R-module homomorphisms, in which
    every element r in R defines the explicit r-annihilation ideal orthogonal pair (I_r, J_r);
    whenever r != 0 and r^2 = 0 (explicitly realized by R = Z/4Z, r = 2), (I_r, J_r) is
    strictly non-trivial, nilpotent of index 2 (not idempotent), has zero identity-generated
    subideal, and cannot arise from any torsion pair in Mod(R).
  - Part 4: In Ab = Mod(Z), the classical (torsion, torsion-free) torsion pair yields a
    strictly non-trivial idempotent ideal orthogonal pair (I_F, I_T) with non-zero
    intersection witnessed by the canonical projection Z -> Z/2Z.
-/

/-- A full abelian category with additive Hom-groups, zero object, binary biproducts,
    kernels, cokernels, and canonical coimage-to-image isomorphisms. -/
structure AbCat where
  Obj : Type (u + 1)
  Hom : Obj -> Obj -> Type u
  zero : ∀ (X Y : Obj), Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y -> Hom X Y -> Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y -> Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  add_left_neg : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  id : ∀ (X : Obj), Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z -> Hom X Y -> Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z : Obj} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)
  comp_add_right : ∀ {X Y Z : Obj} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  -- Zero object
  zeroObj : Obj
  hom_zeroObj_unique : ∀ {X : Obj} (f : Hom X zeroObj), f = zero X zeroObj
  zeroObj_hom_unique : ∀ {Y : Obj} (f : Hom zeroObj Y), f = zero zeroObj Y
  -- Binary biproducts
  biprod : Obj -> Obj -> Obj
  inl : ∀ (X Y : Obj), Hom X (biprod X Y)
  inr : ∀ (X Y : Obj), Hom Y (biprod X Y)
  fst : ∀ (X Y : Obj), Hom (biprod X Y) X
  snd : ∀ (X Y : Obj), Hom (biprod X Y) Y
  fst_inl : ∀ (X Y : Obj), comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ (X Y : Obj), comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ (X Y : Obj), comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ (X Y : Obj), comp (snd X Y) (inl X Y) = zero X Y
  biprod_id : ∀ (X Y : Obj),
    add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)
  -- Kernels
  kerObj : ∀ {X Y : Obj}, Hom X Y -> Obj
  kerIncl : ∀ {X Y : Obj} (f : Hom X Y), Hom (kerObj f) X
  ker_comp : ∀ {X Y : Obj} (f : Hom X Y), comp f (kerIncl f) = zero (kerObj f) Y
  kerLift : ∀ {W X Y : Obj} (f : Hom X Y) (g : Hom W X), comp f g = zero W Y -> Hom W (kerObj f)
  kerLift_spec : ∀ {W X Y : Obj} (f : Hom X Y) (g : Hom W X) (hg : comp f g = zero W Y),
    comp (kerIncl f) (kerLift f g hg) = g
  kerLift_uniq : ∀ {W X Y : Obj} (f : Hom X Y) (u v : Hom W (kerObj f)),
    comp (kerIncl f) u = comp (kerIncl f) v -> u = v
  -- Cokernels
  cokerObj : ∀ {X Y : Obj}, Hom X Y -> Obj
  cokerProj : ∀ {X Y : Obj} (f : Hom X Y), Hom Y (cokerObj f)
  coker_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (cokerProj f) f = zero X (cokerObj f)
  cokerDesc : ∀ {X Y W : Obj} (f : Hom X Y) (g : Hom Y W), comp g f = zero X W -> Hom (cokerObj f) W
  cokerDesc_spec : ∀ {X Y W : Obj} (f : Hom X Y) (g : Hom Y W) (hg : comp g f = zero X W),
    comp (cokerDesc f g hg) (cokerProj f) = g
  cokerDesc_uniq : ∀ {X Y W : Obj} (f : Hom X Y) (u v : Hom (cokerObj f) W),
    comp u (cokerProj f) = comp v (cokerProj f) -> u = v
  -- Abelian axiom: canonical coimage-to-image morphism is an isomorphism
  coim_to_im_iso : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (phi : Hom (cokerObj (kerIncl f)) (kerObj (cokerProj f)))
      (psi : Hom (kerObj (cokerProj f)) (cokerObj (kerIncl f))),
      comp (kerIncl (cokerProj f)) (comp phi (cokerProj (kerIncl f))) = f ∧
      comp psi phi = id (cokerObj (kerIncl f)) ∧
      comp phi psi = id (kerObj (cokerProj f))

/-- A two-sided morphism ideal in an abelian category A: a family of additive subgroups
    of Hom(X, Y) closed under left and right composition by arbitrary morphisms. -/
structure CatIdeal (A : AbCat.{u}) where
  mem : ∀ (X Y : A.Obj), A.Hom X Y -> Prop
  zero_mem : ∀ (X Y : A.Obj), mem X Y (A.zero X Y)
  add_mem : ∀ {X Y : A.Obj} {f g : A.Hom X Y}, mem X Y f -> mem X Y g -> mem X Y (A.add f g)
  neg_mem : ∀ {X Y : A.Obj} {f : A.Hom X Y}, mem X Y f -> mem X Y (A.neg f)
  comp_left : ∀ {X Y Z : A.Obj} {f : A.Hom X Y} (g : A.Hom Y Z), mem X Y f -> mem X Z (A.comp g f)
  comp_right : ∀ {X Y Z : A.Obj} {g : A.Hom Y Z} (f : A.Hom X Y), mem Y Z g -> mem X Z (A.comp g f)

/-- Inclusion of two-sided ideals: I <= J. -/
def IdealSub {A : AbCat.{u}} (I J : CatIdeal A) : Prop :=
  ∀ (X Y : A.Obj) (f : A.Hom X Y), I.mem X Y f -> J.mem X Y f

/-- Extensional equality of two-sided ideals. -/
def IdealEq {A : AbCat.{u}} (I J : CatIdeal A) : Prop :=
  ∀ (X Y : A.Obj) (f : A.Hom X Y), I.mem X Y f ↔ J.mem X Y f

/-- The zero ideal in A. -/
def zeroIdeal (A : AbCat.{u}) : CatIdeal A where
  mem X Y f := f = A.zero X Y
  zero_mem _ _ := rfl
  add_mem hf hg := by rw [hf, hg, A.zero_add]
  neg_mem {X Y _} hf := by
    rw [hf]
    have h1 := A.add_left_neg (A.zero X Y)
    rw [A.add_comm, A.zero_add] at h1
    exact h1
  comp_left {X Y Z _} g hf := by
    rw [hf]
    have h1 := A.comp_add_right g (A.zero X Y) (A.zero X Y)
    rw [A.zero_add] at h1
    have h2 := congrArg (A.add (A.neg (A.comp g (A.zero X Y)))) h1
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2.symm
  comp_right {X Y Z _} f hg := by
    rw [hg]
    have h1 := A.comp_add_left (A.zero Y Z) (A.zero Y Z) f
    rw [A.zero_add] at h1
    have h2 := congrArg (A.add (A.neg (A.comp (A.zero Y Z) f))) h1
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2.symm

/-- The total (improper) ideal containing all morphisms of A. -/
def topIdeal (A : AbCat.{u}) : CatIdeal A where
  mem _ _ _ := True
  zero_mem _ _ := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial
  comp_left _ _ := trivial
  comp_right _ _ := trivial

/-- Vanishing of the ideal product I * J = 0: every composable pair phi in I, psi in J
    satisfies phi o psi = 0. -/
def IdealProdZero {A : AbCat.{u}} (I J : CatIdeal A) : Prop :=
  ∀ (X Y Z : A.Obj) (phi : A.Hom Y Z) (psi : A.Hom X Y),
    I.mem Y Z phi -> J.mem X Y psi -> A.comp phi psi = A.zero X Z

/-- Composition-orthogonal pair of ideals (I, J) in A (the exact definition from MO 450027):
    I * J = 0, and I, J are mutually maximal with respect to this annihilation condition. -/
def IsIdealOrthPair {A : AbCat.{u}} (I J : CatIdeal A) : Prop :=
  IdealProdZero I J ∧
  (∀ J' : CatIdeal A, IdealProdZero I J' -> IdealSub J' J) ∧
  (∀ I' : CatIdeal A, IdealProdZero I' J -> IdealSub I' I)

/-- Product ideal I * J: the smallest two-sided ideal containing all composites phi o psi
    with phi in I and psi in J. -/
def idealProd {A : AbCat.{u}} (I J : CatIdeal A) : CatIdeal A where
  mem X Z h := ∀ (K : CatIdeal A),
    (∀ (X' Y' Z' : A.Obj) (phi : A.Hom Y' Z') (psi : A.Hom X' Y'),
      I.mem Y' Z' phi -> J.mem X' Y' psi -> K.mem X' Z' (A.comp phi psi)) ->
    K.mem X Z h
  zero_mem _ _ K _ := K.zero_mem _ _
  add_mem hf hg K hK := K.add_mem (hf K hK) (hg K hK)
  neg_mem hf K hK := K.neg_mem (hf K hK)
  comp_left g hf K hK := K.comp_left g (hf K hK)
  comp_right f hg K hK := K.comp_right f (hg K hK)

/-- Intersection of two ideals. -/
def idealInter {A : AbCat.{u}} (I J : CatIdeal A) : CatIdeal A where
  mem X Y f := I.mem X Y f ∧ J.mem X Y f
  zero_mem X Y := ⟨I.zero_mem X Y, J.zero_mem X Y⟩
  add_mem hf hg := ⟨I.add_mem hf.1 hg.1, J.add_mem hf.2 hg.2⟩
  neg_mem hf := ⟨I.neg_mem hf.1, J.neg_mem hf.2⟩
  comp_left g hf := ⟨I.comp_left g hf.1, J.comp_left g hf.2⟩
  comp_right f hg := ⟨I.comp_right f hg.1, J.comp_right f hg.2⟩

/-- Pointwise right annihilator of an ideal I:
    psi in Hom(X, Y) such that phi o psi = 0 for all Z and all phi in I(Y, Z). -/
def rightAnnMem {A : AbCat.{u}} (I : CatIdeal A) (X Y : A.Obj) (psi : A.Hom X Y) : Prop :=
  ∀ (Z : A.Obj) (phi : A.Hom Y Z), I.mem Y Z phi -> A.comp phi psi = A.zero X Z

/-- Pointwise left annihilator of an ideal J:
    phi in Hom(Y, Z) such that phi o psi = 0 for all X and all psi in J(X, Y). -/
def leftAnnMem {A : AbCat.{u}} (J : CatIdeal A) (Y Z : A.Obj) (phi : A.Hom Y Z) : Prop :=
  ∀ (X : A.Obj) (psi : A.Hom X Y), J.mem X Y psi -> A.comp phi psi = A.zero X Z

/-- Two-sided ideal generated by the identity morphisms of all objects in a class C. -/
def genByObjId {A : AbCat.{u}} (C : A.Obj -> Prop) : CatIdeal A where
  mem X Y f := ∀ (K : CatIdeal A), (∀ T : A.Obj, C T -> K.mem T T (A.id T)) -> K.mem X Y f
  zero_mem _ _ K _ := K.zero_mem _ _
  add_mem hf hg K hK := K.add_mem (hf K hK) (hg K hK)
  neg_mem hf K hK := K.neg_mem (hf K hK)
  comp_left g hf K hK := K.comp_left g (hf K hK)
  comp_right f hg K hK := K.comp_right f (hg K hK)

/-- A morphism f : X -> Y factors through some object in a class C. -/
def FactorsThrough {A : AbCat.{u}} (C : A.Obj -> Prop) {X Y : A.Obj} (f : A.Hom X Y) : Prop :=
  ∃ (T : A.Obj) (a : A.Hom T Y) (b : A.Hom X T), C T ∧ f = A.comp a b

/-- Short exact sequence 0 -> K --i--> X --q--> Q -> 0 in A, stated via kernel and cokernel
    universal properties. -/
def IsShortExact {A : AbCat.{u}} {K X Q : A.Obj} (i : A.Hom K X) (q : A.Hom X Q) : Prop :=
  A.comp q i = A.zero K Q ∧
  (∀ (W : A.Obj) (g : A.Hom W X), A.comp q g = A.zero W Q ->
    ∃ u : A.Hom W K, A.comp i u = g ∧ ∀ u' : A.Hom W K, A.comp i u' = g -> u' = u) ∧
  (∀ (W : A.Obj) (g : A.Hom X W), A.comp g i = A.zero K W ->
    ∃ v : A.Hom Q W, A.comp v q = g ∧ ∀ v' : A.Hom Q W, A.comp v' q = g -> v' = v)

/-- A Dickson torsion pair (T, F) in an abelian category A:
    Hom(T, F) = 0, mutual maximality, and canonical torsion short exact sequence for every X. -/
structure TorsionPair (A : AbCat.{u}) where
  T : A.Obj -> Prop
  F : A.Obj -> Prop
  hom_zero : ∀ (X Y : A.Obj), T X -> F Y -> ∀ (f : A.Hom X Y), f = A.zero X Y
  T_max : ∀ (X : A.Obj), (∀ (Y : A.Obj), F Y -> ∀ (f : A.Hom X Y), f = A.zero X Y) -> T X
  F_max : ∀ (Y : A.Obj), (∀ (X : A.Obj), T X -> ∀ (f : A.Hom X Y), f = A.zero X Y) -> F Y
  decomp : ∀ (X : A.Obj), ∃ (tX fX : A.Obj) (i : A.Hom tX X) (q : A.Hom X fX),
    T tX ∧ F fX ∧ IsShortExact i q

/-- Commutative unital ring data. -/
structure CommRingData where
  α : Type
  zero : α
  one : α
  add : α -> α -> α
  neg : α -> α
  mul : α -> α -> α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- The ring of integers Z as a CommRingData. -/
def ZRing : CommRingData where
  α := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- A module over a commutative ring R. -/
structure RMod (R : CommRingData) where
  carrier : Type
  zero : carrier
  add : carrier -> carrier -> carrier
  neg : carrier -> carrier
  smul : R.α -> carrier -> carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- An R-module homomorphism. -/
structure RModHom {R : CommRingData} (M N : RMod R) where
  toFun : M.carrier -> N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- An explicit additive-category isomorphism witnessing that an AbCat A is the category
    of R-modules and R-module homomorphisms. -/
structure IsModCat (R : CommRingData) (A : AbCat.{0}) where
  objEquiv : A.Obj ≃ RMod R
  homEquiv : ∀ (M N : A.Obj), A.Hom M N ≃ RModHom (objEquiv M) (objEquiv N)
  map_comp : ∀ {L M N : A.Obj} (g : A.Hom M N) (f : A.Hom L M) (x : (objEquiv L).carrier),
    (homEquiv L N (A.comp g f)).toFun x = (homEquiv M N g).toFun ((homEquiv L M f).toFun x)
  map_id : ∀ (M : A.Obj) (x : (objEquiv M).carrier),
    (homEquiv M M (A.id M)).toFun x = x
  map_zero : ∀ (M N : A.Obj) (x : (objEquiv M).carrier),
    (homEquiv M N (A.zero M N)).toFun x = (objEquiv N).zero
  map_add : ∀ {M N : A.Obj} (f g : A.Hom M N) (x : (objEquiv M).carrier),
    (homEquiv M N (A.add f g)).toFun x =
      (objEquiv N).add ((homEquiv M N f).toFun x) ((homEquiv M N g).toFun x)

/-- Main theorem for MO 450027:
    1. Annihilator Galois connection characterizing composition-orthogonal ideal pairs
       in every abelian category A.
    2. Faithful embedding of torsion pairs into composition-orthogonal ideal pairs,
       exact characterization via idempotence/factorization/object-recovery and
       short exact sequences with id_K in J and id_Q in I.
    3. Module-category theory: for every commutative ring R, there is an abelian category
       Mod(R) equipped with an explicit additive-category isomorphism to R-modules, in which
       every element r in R defines the explicit r-annihilation ideal orthogonal pair (I_r, J_r);
       whenever r != 0 and r^2 = 0 (witnessed by a concrete ring such as Z/4Z), (I_r, J_r) is
       strictly non-trivial, nilpotent of index 2 (not idempotent), has zero identity-generated
       subideal, and does NOT arise from any torsion pair in Mod(R).
    4. Positive witness in Ab = Mod(Z): the classical (torsion, torsion-free) torsion pair
       induces a strictly non-trivial idempotent ideal orthogonal pair whose two ideals
       nonetheless have a non-zero intersection. -/
theorem main :
    -- Part 1: Annihilator Galois connection & characterization in every abelian category A
    (∀ (A : AbCat.{u}),
      (∀ (I : CatIdeal A), ∃ R : CatIdeal A, ∀ X Y f, R.mem X Y f ↔ rightAnnMem I X Y f) ∧
      (∀ (J : CatIdeal A), ∃ L : CatIdeal A, ∀ X Y f, L.mem X Y f ↔ leftAnnMem J X Y f) ∧
      (∀ (I J : CatIdeal A),
        IsIdealOrthPair I J ↔
          ((∀ X Y psi, J.mem X Y psi ↔ rightAnnMem I X Y psi) ∧
           (∀ Y Z phi, I.mem Y Z phi ↔ leftAnnMem J Y Z phi))) ∧
      (∀ (I : CatIdeal A),
        ∃ (Ibar Jbar : CatIdeal A),
          IsIdealOrthPair Ibar Jbar ∧
          IdealSub I Ibar ∧
          (∀ X Y psi, Jbar.mem X Y psi ↔ rightAnnMem I X Y psi))) ∧
    -- Part 2: Torsion pairs embed faithfully into ideal orthogonal pairs, with exact converse
    (∀ (A : AbCat.{u}),
      (∀ (P : TorsionPair A),
        IsIdealOrthPair (genByObjId P.F) (genByObjId P.T) ∧
        (∀ X Y (f : A.Hom X Y), (genByObjId P.T).mem X Y f ↔ FactorsThrough P.T f) ∧
        (∀ X Y (f : A.Hom X Y), (genByObjId P.F).mem X Y f ↔ FactorsThrough P.F f) ∧
        IdealEq (idealProd (genByObjId P.T) (genByObjId P.T)) (genByObjId P.T) ∧
        IdealEq (idealProd (genByObjId P.F) (genByObjId P.F)) (genByObjId P.F) ∧
        (∀ X : A.Obj, (genByObjId P.T).mem X X (A.id X) ↔ P.T X) ∧
        (∀ X : A.Obj, (genByObjId P.F).mem X X (A.id X) ↔ P.F X)) ∧
      (∀ (I J : CatIdeal A),
        IsIdealOrthPair I J ->
        ((∃ P : TorsionPair A, IdealEq I (genByObjId P.F) ∧ IdealEq J (genByObjId P.T)) ↔
         (∀ X : A.Obj, ∃ (K Q : A.Obj) (i : A.Hom K X) (q : A.Hom X Q),
           IsShortExact i q ∧ J.mem K K (A.id K) ∧ I.mem Q Q (A.id Q))))) ∧
    -- Part 3: Module categories Mod(R) & strict separation from torsion pairs via square-zero r
    (∃ (ModCat : (R : CommRingData) -> AbCat.{0})
       (isoMod : ∀ R : CommRingData, IsModCat R (ModCat R)),
      (∀ (R : CommRingData) (r : R.α),
        ∃ (Ir Jr : CatIdeal (ModCat R)),
          (∀ M N g, Ir.mem M N g ↔
            ∀ x : ((isoMod R).objEquiv M).carrier,
              ((isoMod R).objEquiv M).smul r x = ((isoMod R).objEquiv M).zero ->
              ((isoMod R).homEquiv M N g).toFun x = ((isoMod R).objEquiv N).zero) ∧
          (∀ M N f, Jr.mem M N f ↔
            ∀ x : ((isoMod R).objEquiv M).carrier,
              ((isoMod R).objEquiv N).smul r (((isoMod R).homEquiv M N f).toFun x) =
                ((isoMod R).objEquiv N).zero) ∧
          IsIdealOrthPair Ir Jr ∧
          ((r ≠ R.zero ∧ R.mul r r = R.zero) ->
            ¬ IdealEq Ir (zeroIdeal (ModCat R)) ∧
            ¬ IdealEq Jr (zeroIdeal (ModCat R)) ∧
            ¬ IdealEq Ir (topIdeal (ModCat R)) ∧
            ¬ IdealEq Jr (topIdeal (ModCat R)) ∧
            IdealEq (idealProd Ir Ir) (zeroIdeal (ModCat R)) ∧
            IdealEq (genByObjId (fun M => Ir.mem M M ((ModCat R).id M))) (zeroIdeal (ModCat R)) ∧
            ¬ ∃ P : TorsionPair (ModCat R), IdealEq Ir (genByObjId P.F) ∧ IdealEq Jr (genByObjId P.T))) ∧
      (∃ (R : CommRingData) (r : R.α), r ≠ R.zero ∧ R.mul r r = R.zero) ∧
      -- Part 4: Positive non-trivial torsion-pair witness in Ab = Mod(Z) with non-zero intersection
      (∃ (P : TorsionPair (ModCat ZRing)),
        (∀ M : (ModCat ZRing).Obj, P.T M ↔
          ∀ x : ((isoMod ZRing).objEquiv M).carrier,
            ∃ n : Nat, 0 < n ∧ ((isoMod ZRing).objEquiv M).smul (Int.ofNat n) x =
              ((isoMod ZRing).objEquiv M).zero) ∧
        (∀ M : (ModCat ZRing).Obj, P.F M ↔
          ∀ (x : ((isoMod ZRing).objEquiv M).carrier) (n : Nat),
            0 < n -> ((isoMod ZRing).objEquiv M).smul (Int.ofNat n) x =
              ((isoMod ZRing).objEquiv M).zero ->
            x = ((isoMod ZRing).objEquiv M).zero) ∧
        ¬ IdealEq (genByObjId P.F) (zeroIdeal (ModCat ZRing)) ∧
        ¬ IdealEq (genByObjId P.T) (zeroIdeal (ModCat ZRing)) ∧
        ¬ IdealEq (genByObjId P.F) (topIdeal (ModCat ZRing)) ∧
        ¬ IdealEq (genByObjId P.T) (topIdeal (ModCat ZRing)) ∧
        ¬ IdealEq (idealInter (genByObjId P.F) (genByObjId P.T)) (zeroIdeal (ModCat ZRing)))) := by
  sorry

end OMA.S_mo_450027
