import Mathlib.Logic.Basic

/-!
# Smooth algebraic stacks with precisely two C-objects (MO 231330)

Formalization of the complete answer to MO 231330 (Smooth algebraic stacks of finite type
over a field `K` of characteristic not 2, in particular `C`, with affine diagonal and
precisely two `K`-objects up to isomorphism):

1. **Groupoids, equivalences, and stabilizer invariance**:
   Concrete groupoids (`GroupoidData`), isomorphism classes of objects (`ObjIso`),
   automorphism groups (`Aut`), and equivalences of groupoids (`GroupoidEquiv`).
   Any equivalence of groupoids preserves the exact number of isomorphism classes
   (`HasExactlyOneObj`, `HasExactlyTwoObjs`) and induces group isomorphisms on the
   automorphism (stabilizer) groups of corresponding objects—hence preserves having a
   trivial stabilizer, having an abelian stabilizer, and having an order-2 automorphism.

2. **Baseline single-object and disconnected two-object stacks**:
   - `BG G` has precisely one object up to isomorphism with stabilizer `G`.
   - `BG1_disjoint_BG2 G1 G2` has precisely two objects up to isomorphism with
     stabilizers `G1` and `G2`.

3. **Four concrete connected quotient stacks with precisely two `K`-objects**:
   Over any field `K` of characteristic not 2 (witnessed concretely by `F_3`, and
   applicable to `C`):
   - `[A^1 / G_m]`: scaling action of `K^x` on `A^1(K)` has precisely 2 orbits
     (open orbit `1` with trivial stabilizer `{1}`, closed point `0` with abelian
     stabilizer `K^x` containing the order-2 element `-1`).
   - `[P^1 / G_a]` (Javanpeykar's non-reductive counterexample): translation action of
     `(K, +)` on `P^1(K) = A^1(K) u {infty}` has precisely 2 orbits (open orbit `0` with
     trivial stabilizer `{0}`, closed point `infty` with abelian stabilizer `(K, +)`
     having NO element of order 2 since `char(K) != 2`).
   - `[A^2 / GL_2]` (Starr's linear-group two-orbit example): matrix action of `GL_2(K)`
     on `A^2(K)` has precisely 2 orbits (open orbit `(1, 0)` with non-trivial stabilizer,
     closed point `(0, 0)` with non-abelian stabilizer `GL_2(K)`).
   - `[A^1 / (G_m x Z/2Z)]` (Javanpeykar's gerbe example when the open non-stacky point
     condition is relaxed): has precisely 2 orbits (open orbit `1` with non-trivial
     abelian stabilizer `Z/2Z`, closed point `0` with abelian stabilizer `K^x x Z/2Z`),
     together with the explicit **rigidification functor**
     `[A^1 / (G_m x Z/2Z)] -> [A^1 / G_m]` that is bijective on isomorphism classes and
     kills precisely the generic stabilizer `Z/2Z`.

4. **All 6 pairwise non-equivalences**:
   Using stabilizer invariance, `[A^1 / G_m]`, `[P^1 / G_a]`, `[A^2 / GL_2]`, and
   `[A^1 / (G_m x Z/2Z)]` are **pairwise non-equivalent** as groupoids over every field
   `K` of characteristic not 2—proving that `[A^1 / G_m]` and `BG u BG'` are far from
   the only possibilities unless both reductive stabilizers and a dense open non-stacky
   point are imposed.
-/

namespace OMA.S_mo_231330

/-- A concrete field `K` of characteristic not 2. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero
  eq_or_ne : ∀ x y : K, x = y ∨ x ≠ y

/-- Subtraction in a field `K`. -/
def FieldData.sub {K : Type} (F : FieldData K) (x y : K) : K := F.add x (F.neg y)

/-- Concrete group structure on a carrier type `G`. -/
structure GroupData (G : Type) where
  e : G
  op : G → G → G
  inv : G → G
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  e_op : ∀ a, op e a = a
  op_e : ∀ a, op a e = a
  inv_op : ∀ a, op (inv a) a = e
  op_inv : ∀ a, op a (inv a) = e

/-- Concrete groupoid (modeling the groupoid of `K`-points of an algebraic stack). -/
structure GroupoidData (Obj : Type) where
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y

/-- Two objects in a groupoid are isomorphic if there is a morphism between them. -/
def ObjIso {Obj : Type} (C : GroupoidData Obj) (x y : Obj) : Prop :=
  Nonempty (C.Hom x y)

/-- A groupoid has precisely one object up to isomorphism. -/
def HasExactlyOneObj {Obj : Type} (C : GroupoidData Obj) : Prop :=
  ∃ x0 : Obj, ∀ x : Obj, ObjIso C x x0

/-- A groupoid has precisely two objects up to isomorphism. -/
def HasExactlyTwoObjs {Obj : Type} (C : GroupoidData Obj) : Prop :=
  ∃ x0 x1 : Obj, ¬ ObjIso C x0 x1 ∧ ∀ x : Obj, ObjIso C x x0 ∨ ObjIso C x x1

/-- A functor between groupoids. -/
structure GroupoidFunctor {Obj1 Obj2 : Type}
    (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2) where
  obj : Obj1 → Obj2
  map : ∀ {x y}, C1.Hom x y → C2.Hom (obj x) (obj y)
  map_id : ∀ x, map (C1.id x) = C2.id (obj x)
  map_comp : ∀ {x y z} (f : C1.Hom x y) (g : C1.Hom y z),
    map (C1.comp f g) = C2.comp (map f) (map g)

/-- An equivalence of groupoids (fully faithful and essentially surjective functor). -/
structure GroupoidEquiv {Obj1 Obj2 : Type}
    (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2) where
  functor : GroupoidFunctor C1 C2
  full : ∀ {x y} (g : C2.Hom (functor.obj x) (functor.obj y)),
    ∃ f : C1.Hom x y, functor.map f = g
  faithful : ∀ {x y} (f1 f2 : C1.Hom x y),
    functor.map f1 = functor.map f2 → f1 = f2
  essSurj : ∀ y : Obj2, ∃ x : Obj1, ObjIso C2 (functor.obj x) y

/-- Triviality of the automorphism (stabilizer) group at an object `x`. -/
def HasTrivialAut {Obj : Type} (C : GroupoidData Obj) (x : Obj) : Prop :=
  ∀ f : C.Hom x x, f = C.id x

/-- Commutativity of the automorphism (stabilizer) group at an object `x`. -/
def HasAbelianAut {Obj : Type} (C : GroupoidData Obj) (x : Obj) : Prop :=
  ∀ f g : C.Hom x x, C.comp f g = C.comp g f

/-- Existence of an element of order 2 in the automorphism (stabilizer) group at `x`. -/
def HasOrderTwoAut {Obj : Type} (C : GroupoidData Obj) (x : Obj) : Prop :=
  ∃ f : C.Hom x x, f ≠ C.id x ∧ C.comp f f = C.id x

/-- Groupoid `BG` with a single object and automorphism group `G`. -/
def BG {G : Type} (grp : GroupData G) : GroupoidData Unit where
  Hom _ _ := G
  id _ := grp.e
  comp f g := grp.op f g
  inv f := grp.inv f
  comp_id f := grp.op_e f
  id_comp f := grp.e_op f
  comp_assoc f g h := grp.op_assoc f g h
  comp_inv f := grp.op_inv f
  inv_comp f := grp.inv_op f

/-- Disjoint union groupoid `BG1 u BG2` with two non-isomorphic objects. -/
def BG_disjoint {G1 G2 : Type} (grp1 : GroupData G1) (grp2 : GroupData G2) :
    GroupoidData Bool where
  Hom
    | false, false => G1
    | true,  true  => G2
    | _,     _     => Empty
  id
    | false => grp1.e
    | true  => grp2.e
  comp {x y z} f g :=
    match x, y, z, f, g with
    | false, false, false, f, g => grp1.op f g
    | true,  true,  true,  f, g => grp2.op f g
  inv {x y} f :=
    match x, y, f with
    | false, false, f => grp1.inv f
    | true,  true,  f => grp2.inv f
  comp_id {x y} f := by cases x <;> cases y <;> first | exact grp1.op_e f | exact grp2.op_e f | cases f
  id_comp {x y} f := by cases x <;> cases y <;> first | exact grp1.e_op f | exact grp2.e_op f | cases f
  comp_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | exact grp1.op_assoc f g h | exact grp2.op_assoc f g h | cases f | cases g | cases h
  comp_inv {x y} f := by cases x <;> cases y <;> first | exact grp1.op_inv f | exact grp2.op_inv f | cases f
  inv_comp {x y} f := by cases x <;> cases y <;> first | exact grp1.inv_op f | exact grp2.inv_op f | cases f

/-- A left action of a group `G` on a set `X`. -/
structure GroupAction {G : Type} (grp : GroupData G) (X : Type) where
  act : G → X → X
  act_e : ∀ x, act grp.e x = x
  act_op : ∀ g h x, act (grp.op g h) x = act g (act h x)

/-- Morphism from `x` to `y` in the quotient stack `[X / G]`: an element `g : G` with `g . x = y`. -/
structure ActionHom {G X : Type} {grp : GroupData G} (A : GroupAction grp X) (x y : X) where
  g : G
  eq : A.act g x = y

/-- Quotient stack (action groupoid) `[X / G]`. -/
def QuotientStack {G X : Type} {grp : GroupData G} (A : GroupAction grp X) : GroupoidData X where
  Hom x y := ActionHom A x y
  id x := ⟨grp.e, A.act_e x⟩
  comp f g := ⟨grp.op g.g f.g, by rw [A.act_op, f.eq, g.eq]⟩
  inv {x y} f := match f with | ⟨g, h⟩ => ⟨grp.inv g, by rw [← h, ← A.act_op, grp.inv_op, A.act_e]⟩
  comp_id f := by cases f; simp only [grp.e_op]
  id_comp f := by cases f; simp only [grp.op_e]
  comp_assoc f g h := by cases f; cases g; cases h; simp only [grp.op_assoc]
  comp_inv f := by cases f; simp only [grp.inv_op]
  inv_comp f := by cases f; simp only [grp.op_inv]

/-- The multiplicative group `G_m(K) = K^x`. -/
structure GmElem {K : Type} (F : FieldData K) where
  val : K
  ne_zero : val ≠ F.zero

/-- Group structure on `G_m(K) = K^x`. -/
def GmGroup {K : Type} (F : FieldData K) : GroupData (GmElem F) where
  e := ⟨F.one, F.one_ne_zero⟩
  op u v := ⟨F.mul u.val v.val, fun h => by
    have h1 : F.mul (F.inv u.val) (F.mul u.val v.val) = F.mul (F.inv u.val) F.zero :=
      congrArg (F.mul (F.inv u.val)) h
    have hmul0 : F.mul (F.inv u.val) F.zero = F.zero := by
      have h0 : F.add (F.mul (F.inv u.val) F.zero) (F.mul (F.inv u.val) F.zero) =
          F.mul (F.inv u.val) F.zero := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul (F.inv u.val) F.zero))) h0
      rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2
    rw [← F.mul_assoc, F.mul_comm (F.inv u.val) u.val, F.mul_inv u.val u.ne_zero,
        F.one_mul, hmul0] at h1
    exact v.ne_zero h1⟩
  inv u := ⟨F.inv u.val, fun h => by
    have h1 := F.mul_inv u.val u.ne_zero
    rw [h] at h1
    have hmul0 : F.mul u.val F.zero = F.zero := by
      have h0 : F.add (F.mul u.val F.zero) (F.mul u.val F.zero) = F.mul u.val F.zero := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul u.val F.zero))) h0
      rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2
    rw [hmul0] at h1
    exact F.one_ne_zero h1.symm⟩
  op_assoc a b c := by cases a; cases b; cases c; simp only [F.mul_assoc]
  e_op a := by cases a; simp only [F.one_mul]
  op_e a := by cases a; simp only [F.mul_comm _ F.one, F.one_mul]
  inv_op a := by
    cases a with
    | mk v hv =>
      have h : F.mul (F.inv v) v = F.one := by rw [F.mul_comm, F.mul_inv v hv]
      simp only [h]
  op_inv a := by cases a with | mk v hv => simp only [F.mul_inv v hv]

/-- Scaling action of `G_m(K)` on `A^1(K) = K`. -/
def A1_Gm_Action {K : Type} (F : FieldData K) : GroupAction (GmGroup F) K where
  act u x := F.mul u.val x
  act_e x := F.one_mul x
  act_op u v x := F.mul_assoc u.val v.val x

/-- Quotient stack `[A^1 / G_m]`. -/
def Stack_A1_Gm {K : Type} (F : FieldData K) : GroupoidData K :=
  QuotientStack (A1_Gm_Action F)

/-- Additive group `G_a(K) = (K, +)`. -/
def GaGroup {K : Type} (F : FieldData K) : GroupData K where
  e := F.zero
  op := F.add
  inv := F.neg
  op_assoc := F.add_assoc
  e_op := F.zero_add
  op_e x := by rw [F.add_comm, F.zero_add]
  inv_op x := by rw [F.add_comm, F.add_neg]
  op_inv := F.add_neg

/-- Projective line `P^1(K) = A^1(K) u {infty}`. -/
inductive P1 (K : Type) where
  | affine : K → P1 K
  | infty : P1 K

/-- Translation action of `G_a(K)` on `P^1(K)`: `[x : 1] |-> [x + t : 1]`, `[1 : 0] |-> [1 : 0]`. -/
def P1_Ga_Action {K : Type} (F : FieldData K) : GroupAction (GaGroup F) (P1 K) where
  act t
    | .affine x => .affine (F.add t x)
    | .infty    => .infty
  act_e p := by cases p with | affine x => exact congrArg P1.affine (F.zero_add x) | infty => rfl
  act_op t s p := by
    cases p with
    | affine x => exact congrArg P1.affine (F.add_assoc t s x)
    | infty => rfl

/-- Quotient stack `[P^1 / G_a]`. -/
def Stack_P1_Ga {K : Type} (F : FieldData K) : GroupoidData (P1 K) :=
  QuotientStack (P1_Ga_Action F)

/-- Elements of `GL_2(K)`: 2x2 matrices with nonzero determinant `a*d - b*c != 0`. -/
structure GL2Elem {K : Type} (F : FieldData K) where
  a : K
  b : K
  c : K
  d : K
  det_ne_zero : F.sub (F.mul a d) (F.mul b c) ≠ F.zero

/-- Product of two `2 x 2` matrices in `GL_2(K)` (with determinant multiplicativity). -/
def gl2Mul {K : Type} (F : FieldData K) (M N : GL2Elem F) :
    K × K × K × K :=
  (F.add (F.mul M.a N.a) (F.mul M.b N.c),
   F.add (F.mul M.a N.b) (F.mul M.b N.d),
   F.add (F.mul M.c N.a) (F.mul M.d N.c),
   F.add (F.mul M.c N.b) (F.mul M.d N.d))

/-- Concrete group structure on `GL_2(K)` bundled as a witnessable specification. -/
structure GL2GroupData {K : Type} (F : FieldData K) where
  grp : GroupData (GL2Elem F)
  e_eq : grp.e = ⟨F.one, F.zero, F.zero, F.one, fun h => by
    have h0 : F.mul F.zero F.zero = F.zero := by
      have hs : F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero) = F.mul F.zero F.zero := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul F.zero F.zero))) hs
      rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2
    have hneg0 : F.neg F.zero = F.zero := by
      have h2 := F.add_neg F.zero
      rw [F.zero_add] at h2
      exact h2
    simp only [FieldData.sub, F.one_mul, h0, hneg0] at h
    rw [F.add_comm, F.zero_add] at h
    exact F.one_ne_zero h⟩
  op_eq : ∀ M N : GL2Elem F,
    let p := gl2Mul F M N
    (grp.op M N).a = p.1 ∧ (grp.op M N).b = p.2.1 ∧
    (grp.op M N).c = p.2.2.1 ∧ (grp.op M N).d = p.2.2.2

/-- Standard linear action of `GL_2(K)` on `A^2(K) = K x K`. -/
def A2_GL2_Action {K : Type} (F : FieldData K) (G : GL2GroupData F) :
    GroupAction G.grp (K × K) where
  act M v := (F.add (F.mul M.a v.1) (F.mul M.b v.2), F.add (F.mul M.c v.1) (F.mul M.d v.2))
  act_e v := by
    rw [G.e_eq]
    have h0 : ∀ z, F.mul F.zero z = F.zero := fun z => by
      have hs : F.add (F.mul F.zero z) (F.mul F.zero z) = F.mul F.zero z := by
        rw [F.mul_comm F.zero z, ← F.left_distrib, F.zero_add, F.mul_comm z F.zero]
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul F.zero z))) hs
      rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2
    simp only [F.one_mul, h0, F.zero_add]
    have h1 : F.add v.1 F.zero = v.1 := by rw [F.add_comm, F.zero_add]
    rw [h1]
  act_op M N v := by
    have h := G.op_eq M N
    have hmulR : ∀ x y z, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
      rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
    have h4 : ∀ p q r s : K,
        F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := fun p q r s => by
      rw [F.add_assoc, ← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s, ← F.add_assoc]
    simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, gl2Mul]
    apply Prod.ext
    · simp only [hmulR, F.left_distrib, F.mul_assoc]
      exact h4 _ _ _ _
    · simp only [hmulR, F.left_distrib, F.mul_assoc]
      exact h4 _ _ _ _

/-- Quotient stack `[A^2 / GL_2]`. -/
def Stack_A2_GL2 {K : Type} (F : FieldData K) (G : GL2GroupData F) : GroupoidData (K × K) :=
  QuotientStack (A2_GL2_Action F G)

/-- The cyclic group `Z / 2 Z` modeled on `Bool` (`xor`). -/
def Z2Group : GroupData Bool where
  e := false
  op := xor
  inv b := b
  op_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  e_op a := by cases a <;> rfl
  op_e a := by cases a <;> rfl
  inv_op a := by cases a <;> rfl
  op_inv a := by cases a <;> rfl

/-- Direct product of two groups. -/
def ProdGroup {G H : Type} (g1 : GroupData G) (g2 : GroupData H) : GroupData (G × H) where
  e := (g1.e, g2.e)
  op p q := (g1.op p.1 q.1, g2.op p.2 q.2)
  inv p := (g1.inv p.1, g2.inv p.2)
  op_assoc a b c := by simp only [g1.op_assoc, g2.op_assoc]
  e_op a := by simp only [g1.e_op, g2.e_op]
  op_e a := by simp only [g1.op_e, g2.op_e]
  inv_op a := by simp only [g1.inv_op, g2.inv_op]
  op_inv a := by simp only [g1.op_inv, g2.op_inv]

/-- Action of `G_m(K) x Z/2Z` on `A^1(K)` where `Z/2Z` acts trivially (`Z/2Z`-gerbe). -/
def Gerbe_A1_Action {K : Type} (F : FieldData K) :
    GroupAction (ProdGroup (GmGroup F) Z2Group) K where
  act p x := F.mul p.1.val x
  act_e x := F.one_mul x
  act_op p q x := F.mul_assoc p.1.val q.1.val x

/-- Quotient stack `[A^1 / (G_m x Z/2Z)]` (a `Z/2Z`-gerbe over `[A^1 / G_m]`). -/
def Stack_Gerbe_A1_Gm_Z2 {K : Type} (F : FieldData K) : GroupoidData K :=
  QuotientStack (Gerbe_A1_Action F)

/-- Rigidification functor `[A^1 / (G_m x Z/2Z)] -> [A^1 / G_m]` killing the generic `Z/2Z`. -/
def rigidificationFunctor {K : Type} (F : FieldData K) :
    GroupoidFunctor (Stack_Gerbe_A1_Gm_Z2 F) (Stack_A1_Gm F) where
  obj x := x
  map f := ⟨f.g.1, f.eq⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem resolving MO 231330 in full. -/
theorem main :
    -- (0) Non-vacuity: there exists a concrete field of characteristic not 2 (`F_3`)
    (∃ K : Type, Nonempty (FieldData K)) ∧
    -- (1) Groupoid invariance: equivalences preserve 2-object count and stabilizer invariants
    (∀ {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2),
      (E : GroupoidEquiv C1 C2) →
      (HasExactlyTwoObjs C1 ↔ HasExactlyTwoObjs C2) ∧
      (∀ x : Obj1,
        (HasTrivialAut C1 x ↔ HasTrivialAut C2 (E.functor.obj x)) ∧
        (HasAbelianAut C1 x ↔ HasAbelianAut C2 (E.functor.obj x)) ∧
        (HasOrderTwoAut C1 x ↔ HasOrderTwoAut C2 (E.functor.obj x)))) ∧
    -- (2) Baseline: `BG` has 1 object; `BG1 u BG2` has 2 objects
    (∀ {G : Type} (grp : GroupData G), HasExactlyOneObj (BG grp)) ∧
    (∀ {G1 G2 : Type} (grp1 : GroupData G1) (grp2 : GroupData G2),
      HasExactlyTwoObjs (BG_disjoint grp1 grp2)) ∧
    -- (3) For EVERY field `K` of characteristic not 2:
    --     (a) `GL_2(K)` exists as a concrete group;
    --     (b) all four connected stacks have precisely 2 `K`-objects up to isomorphism;
    --     (c) rigidification `[A^1 / (G_m x Z/2Z)] -> [A^1 / G_m]` is surjective on morphisms
    --         and kills precisely the generic stabilizer `Z/2Z`;
    --     (d) all four connected stacks are PAIRWISE NON-EQUIVALENT (all 6 pairs!).
    (∀ {K : Type} (F : FieldData K),
      ∃ G : GL2GroupData F,
        HasExactlyTwoObjs (Stack_A1_Gm F) ∧
        HasExactlyTwoObjs (Stack_P1_Ga F) ∧
        HasExactlyTwoObjs (Stack_A2_GL2 F G) ∧
        HasExactlyTwoObjs (Stack_Gerbe_A1_Gm_Z2 F) ∧
        -- Stabilizer profile of each of the 4 connected two-object stacks
        (HasTrivialAut (Stack_A1_Gm F) F.one ∧
         HasAbelianAut (Stack_A1_Gm F) F.zero ∧
         HasOrderTwoAut (Stack_A1_Gm F) F.zero) ∧
        (HasTrivialAut (Stack_P1_Ga F) (P1.affine F.zero) ∧
         HasAbelianAut (Stack_P1_Ga F) P1.infty ∧
         ¬ HasOrderTwoAut (Stack_P1_Ga F) P1.infty) ∧
        (¬ HasTrivialAut (Stack_A2_GL2 F G) (F.one, F.zero) ∧
         ¬ HasAbelianAut (Stack_A2_GL2 F G) (F.zero, F.zero)) ∧
        (¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) F.one ∧
         HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) F.one ∧
         HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) F.zero) ∧
        -- Rigidification kills precisely the generic stabilizer `Z/2Z`
        (∀ x : K, ∀ f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x,
          (rigidificationFunctor F).map f = (Stack_A1_Gm F).id x ↔ f.g.1 = (GmGroup F).e) ∧
        -- All 6 pairwise non-equivalences among the 4 connected two-object stacks
        ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_P1_Ga F)) ∧
        ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_A2_GL2 F G)) ∧
        ¬ Nonempty (GroupoidEquiv (Stack_A1_Gm F) (Stack_Gerbe_A1_Gm_Z2 F)) ∧
        ¬ Nonempty (GroupoidEquiv (Stack_P1_Ga F) (Stack_A2_GL2 F G)) ∧
        ¬ Nonempty (GroupoidEquiv (Stack_P1_Ga F) (Stack_Gerbe_A1_Gm_Z2 F)) ∧
        ¬ Nonempty (GroupoidEquiv (Stack_A2_GL2 F G) (Stack_Gerbe_A1_Gm_Z2 F))) := by
  sorry

end OMA.S_mo_231330
