import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 481032: Classification of Etale Algebras Without Galois Theory and Deducing Galois Theory

Question (MathOverflow 481032): In Milne's Galois Theory notes (Chapter 8, Theorem 8.21),
the contravariant equivalence between etale F-algebras and finite G-sets via
F(A) = Hom_{F-Alg}(A, Omega) and A(S) = Map_G(S, Omega) can be proved directly without using
the Fundamental Theorem of Galois Theory, and the Fundamental Theorem of Galois Theory can
then be deduced from it.

This formalization establishes:
1. Theorem 8.21 (Grothendieck-Milne contravariant equivalence): For any finite G-Galois base
   (F, Omega, G) satisfying fixed-field and Galois-descent axioms, the explicit functors
   F(A) = Hom_{F-Alg}(A, Omega) and A(S) = Map_G(S, Omega) form a contravariant equivalence
   between Omega-split etale F-algebras and finite G-sets: A.pts : Fin A.dim -> F(A) is
   bijective, A(S) is Omega-split etale of dimension S.card, and the canonical natural
   transformations eta_A : A -> A(F(A)) and eps_S : S -> F(A(S)) are natural isomorphisms.
2. Deduction of the Fundamental Theorem of Galois Theory directly from Theorem 8.21:
   - Connectedness <-> Transitivity: an Omega-split etale F-algebra A has no nontrivial
     idempotents iff F(A) is a nonempty transitive G-set.
   - Galois Correspondence: for every intermediate Omega-split connected F-subalgebra E of
     Omega, the fixed algebra of Gal(Omega / E) equals E; conversely, for every subgroup H <= G,
     the fixed algebra Omega^H is an Omega-split connected F-subalgebra of Omega whose
     Galois group Gal(Omega / Omega^H) equals H, with dim_F(Omega^H) * |H| = |G| and
     G-stability of E equivalent to normality of Gal(Omega / E) in G.
3. Coupled positive and negative non-degenerate witnesses:
   - Positive witness: the quadratic Frobenius extension F_4 / F_2 with G = C_2 satisfies
     all GaloisBase axioms, yielding concrete non-trivial instances of Theorem 8.21 and the
     Galois correspondence.
   - Negative witness: the non-etale dual-numbers F_2-algebra F_2[eps]/(eps^2) over F_4 / F_2
     has dimension 2 yet |F(A)| = 1, and eta_A fails to be injective, showing the etale
     splitting hypothesis is strictly necessary.
-/

namespace OMA.S_mo_481032

/-- Finite sum in an additive monoid over `Fin m`. -/
def finSum {α : Type} (z : α) (add : α → α → α) : ∀ {m : Nat}, (Fin m → α) → α
  | 0, _ => z
  | _ + 1, f => add (finSum z add (fun i => f i.castSucc)) (f (Fin.last _))

/-- A commutative field with explicit operations. -/
structure FieldData : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A finite group of order `order` equipped with an explicit equivalence to `Fin order`. -/
structure FinGroup : Type 1 where
  Carrier : Type
  order : Nat
  toFin : Carrier ≃ Fin order
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- A decidable subgroup of a finite group `G`. -/
structure Subgroup (G : FinGroup) : Type where
  mem : G.Carrier → Bool
  mem_one : mem G.one = true
  mem_mul : ∀ a b, mem a = true → mem b = true → mem (G.mul a b) = true
  mem_inv : ∀ a, mem a = true → mem (G.inv a) = true

/-- Normality of a subgroup `H` in `G`. -/
def IsNormalSubgroup {G : FinGroup} (H : Subgroup G) : Prop :=
  ∀ g h : G.Carrier, H.mem h = true → H.mem (G.mul (G.mul g h) (G.inv g)) = true

/-- A commutative `F`-algebra. -/
structure FAlg (F : FieldData) : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : F.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_smul : ∀ a, smul F.one a = a
  mul_smul : ∀ c d a, smul (F.mul c d) a = smul c (smul d a)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (F.add c d) a = add (smul c a) (smul d a)
  smul_mul_assoc : ∀ c a b, mul (smul c a) b = smul c (mul a b)

/-- An `F`-algebra homomorphism. -/
structure FAlgHom {F : FieldData} (A B : FAlg F) : Type where
  toFun : A.Carrier → B.Carrier
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)
  map_smul : ∀ c a, toFun (A.smul c a) = B.smul c (toFun a)

/-- Composition of `F`-algebra homomorphisms. -/
def compFAlgHom {F : FieldData} {A B C : FAlg F}
    (g : FAlgHom B C) (f : FAlgHom A B) : FAlgHom A C where
  toFun a := g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_smul c a := by rw [f.map_smul, g.map_smul]

/-- A left `G`-set. -/
structure GSet (G : FinGroup) : Type 1 where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- A finite left `G`-set indexed by `Fin card`. -/
structure FinGSet (G : FinGroup) : Type 1 where
  card : Nat
  act : G.Carrier → Fin card → Fin card
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- Viewing a `FinGSet` as a `GSet`. -/
abbrev FinGSet.toGSet {G : FinGroup} (S : FinGSet G) : GSet G where
  Carrier := Fin S.card
  act := S.act
  act_one := S.act_one
  act_mul := S.act_mul

/-- A `G`-equivariant map between `G`-sets. -/
structure GSetHom {G : FinGroup} (S T : GSet G) : Type where
  toFun : S.Carrier → T.Carrier
  map_act : ∀ g x, toFun (S.act g x) = T.act g (toFun x)

/-- Composition of `G`-equivariant maps. -/
def compGSetHom {G : FinGroup} {S T U : GSet G}
    (g : GSetHom T U) (f : GSetHom S T) : GSetHom S U where
  toFun x := g.toFun (f.toFun x)
  map_act h x := by rw [f.map_act, g.map_act]

/-- Nonempty transitive `G`-set predicate. -/
def IsTransitiveGSet {G : FinGroup} (S : GSet G) : Prop :=
  Nonempty S.Carrier ∧ ∀ x y : S.Carrier, ∃ g : G.Carrier, S.act g x = y

/-- Connectedness of an `F`-algebra: `0 ≠ 1` and only trivial idempotents (`0` and `1`). -/
def IsConnectedFAlg {F : FieldData} (A : FAlg F) : Prop :=
  A.zero ≠ A.one ∧ ∀ e : A.Carrier, A.mul e e = e → e = A.zero ∨ e = A.one

/-- A `G`-Galois field base `(F, Omega, G)` specified by fixed-field and Speiser/Galois-descent
axioms (without assuming the Fundamental Theorem of Galois Theory). -/
structure GaloisBase : Type 1 where
  F : FieldData
  Ω : FieldData
  G : FinGroup
  incl : F.Carrier → Ω.Carrier
  incl_zero : incl F.zero = Ω.zero
  incl_one : incl F.one = Ω.one
  incl_add : ∀ a b, incl (F.add a b) = Ω.add (incl a) (incl b)
  incl_mul : ∀ a b, incl (F.mul a b) = Ω.mul (incl a) (incl b)
  act : G.Carrier → Ω.Carrier → Ω.Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (Ω.add x y) = Ω.add (act g x) (act g y)
  act_mul_ring : ∀ g x y, act g (Ω.mul x y) = Ω.mul (act g x) (act g y)
  act_incl : ∀ g c, act g (incl c) = incl c
  fixed_eq_F : ∀ x : Ω.Carrier, (∀ g : G.Carrier, act g x = x) ↔ ∃ c : F.Carrier, incl c = x
  /-- Speiser/Galois descent for finite `G`-sets: `Map_G(S, Omega)` has an `F`-basis whose
  evaluation matrix on `S` is invertible over `Omega`. -/
  descent :
    ∀ (S : FinGSet G),
      ∃ (basis : Fin S.card → (Fin S.card → Ω.Carrier))
        (invMat : Fin S.card → Fin S.card → Ω.Carrier),
        (∀ j g i, basis j (S.act g i) = act g (basis j i)) ∧
        (∀ i i', finSum Ω.zero Ω.add (fun j => Ω.mul (basis j i) (invMat j i')) =
          if i = i' then Ω.one else Ω.zero) ∧
        (∀ j j', finSum Ω.zero Ω.add (fun i => Ω.mul (invMat j i) (basis j' i)) =
          if j = j' then Ω.one else Ω.zero)

/-- `Omega` viewed as an `F`-algebra. -/
abbrev GaloisBase.ΩAlg (B : GaloisBase) : FAlg B.F where
  Carrier := B.Ω.Carrier
  zero := B.Ω.zero
  one := B.Ω.one
  add := B.Ω.add
  neg := B.Ω.neg
  mul := B.Ω.mul
  smul c x := B.Ω.mul (B.incl c) x
  add_assoc := B.Ω.add_assoc
  zero_add := B.Ω.zero_add
  add_comm := B.Ω.add_comm
  add_left_neg := B.Ω.add_left_neg
  mul_assoc := B.Ω.mul_assoc
  one_mul := B.Ω.one_mul
  mul_comm := B.Ω.mul_comm
  left_distrib := B.Ω.left_distrib
  one_smul a := by rw [B.incl_one, B.Ω.one_mul]
  mul_smul c d a := by rw [B.incl_mul, B.Ω.mul_assoc]
  smul_add c a b := B.Ω.left_distrib (B.incl c) a b
  add_smul c d a := by
    rw [B.incl_add, B.Ω.mul_comm, B.Ω.left_distrib, B.Ω.mul_comm a (B.incl c), B.Ω.mul_comm a (B.incl d)]
  smul_mul_assoc c a b := B.Ω.mul_assoc (B.incl c) a b

/-- `Omega` viewed as a `G`-set. -/
abbrev GaloisBase.ΩGSet (B : GaloisBase) : GSet B.G where
  Carrier := B.Ω.Carrier
  act := B.act
  act_one := B.act_one
  act_mul := B.act_mul

/-- An `Omega`-split etale `F`-algebra: an `F`-algebra `A` with an `F`-basis of size `dim`
and `dim` algebra homomorphisms `A -> Omega` whose evaluation matrix is invertible over `Omega`. -/
structure EtaleAlg (B : GaloisBase) : Type 1 where
  alg : FAlg B.F
  dim : Nat
  basis : Fin dim → alg.Carrier
  coord : alg.Carrier → Fin dim → B.F.Carrier
  coord_expand : ∀ a, finSum alg.zero alg.add (fun j => alg.smul (coord a j) (basis j)) = a
  coord_unique : ∀ c : Fin dim → B.F.Carrier, ∀ j,
    coord (finSum alg.zero alg.add (fun i => alg.smul (c i) (basis i))) j = c j
  pts : Fin dim → FAlgHom alg B.ΩAlg
  invMat : Fin dim → Fin dim → B.Ω.Carrier
  eval_inv_right : ∀ i i',
    finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((pts i).toFun (basis j)) (invMat j i')) =
      if i = i' then B.Ω.one else B.Ω.zero
  eval_inv_left : ∀ j j',
    finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat j i) ((pts i).toFun (basis j'))) =
      if j = j' then B.Ω.one else B.Ω.zero

/-- Contravariant functor `F(A) = Hom_{F-Alg}(A, Omega)` with `G`-action `(g · phi)(a) = g(phi(a))`. -/
def FObj (B : GaloisBase) (A : FAlg B.F) : GSet B.G where
  Carrier := FAlgHom A B.ΩAlg
  act g φ :=
    { toFun := fun a => B.act g (φ.toFun a)
      map_one := by rw [φ.map_one]; change B.act g B.Ω.one = B.Ω.one; rw [← B.incl_one, B.act_incl]
      map_add := fun a b => by rw [φ.map_add, B.act_add]
      map_mul := fun a b => by rw [φ.map_mul, B.act_mul_ring]
      map_smul := fun c a => by
        rw [φ.map_smul]
        change B.act g (B.Ω.mul (B.incl c) (φ.toFun a)) = B.Ω.mul (B.incl c) (B.act g (φ.toFun a))
        rw [B.act_mul_ring, B.act_incl] }
  act_one φ := by
    cases φ
    congr 1
    funext a
    exact B.act_one _
  act_mul g h φ := by
    cases φ
    congr 1
    funext a
    exact B.act_mul g h _

/-- Contravariant action of `F` on `F`-algebra homomorphisms: precomposition. -/
def FMap (B : GaloisBase) {A1 A2 : FAlg B.F} (u : FAlgHom A1 A2) :
    GSetHom (FObj B A2) (FObj B A1) where
  toFun φ := compFAlgHom φ u
  map_act _ _ := rfl

/-- Contravariant functor `A(S) = Map_G(S, Omega)` with pointwise `F`-algebra operations. -/
def AObj (B : GaloisBase) (S : GSet B.G) : FAlg B.F where
  Carrier := GSetHom S B.ΩGSet
  zero :=
    { toFun := fun _ => B.Ω.zero
      map_act := fun g _ => by change B.Ω.zero = B.act g B.Ω.zero; rw [← B.incl_zero, B.act_incl] }
  one :=
    { toFun := fun _ => B.Ω.one
      map_act := fun g _ => by change B.Ω.one = B.act g B.Ω.one; rw [← B.incl_one, B.act_incl] }
  add f1 f2 :=
    { toFun := fun s => B.Ω.add (f1.toFun s) (f2.toFun s)
      map_act := fun g s => by rw [f1.map_act, f2.map_act]; exact (B.act_add g _ _).symm }
  neg f :=
    { toFun := fun s => B.Ω.neg (f.toFun s)
      map_act := fun g s => by
        have h1 : B.Ω.add (B.act g (B.Ω.neg (f.toFun s))) (B.act g (f.toFun s)) = B.Ω.zero := by
          rw [← B.act_add, B.Ω.add_left_neg, ← B.incl_zero, B.act_incl]
        have h2 : B.Ω.add (B.Ω.neg (B.act g (f.toFun s))) (B.act g (f.toFun s)) = B.Ω.zero :=
          B.Ω.add_left_neg _
        have h3 := congrArg (fun z => B.Ω.add z (B.Ω.neg (B.act g (f.toFun s)))) (h1.trans h2.symm)
        rw [B.Ω.add_assoc, B.Ω.add_assoc, B.Ω.add_comm (B.act g (f.toFun s)), B.Ω.add_left_neg,
            B.Ω.add_comm _ B.Ω.zero, B.Ω.zero_add, B.Ω.add_comm _ B.Ω.zero, B.Ω.zero_add] at h3
        rw [f.map_act]
        exact h3.symm }
  mul f1 f2 :=
    { toFun := fun s => B.Ω.mul (f1.toFun s) (f2.toFun s)
      map_act := fun g s => by rw [f1.map_act, f2.map_act]; exact (B.act_mul_ring g _ _).symm }
  smul c f :=
    { toFun := fun s => B.Ω.mul (B.incl c) (f.toFun s)
      map_act := fun g s => by rw [f.map_act]; change B.Ω.mul (B.incl c) (B.act g (f.toFun s)) = B.act g (B.Ω.mul (B.incl c) (f.toFun s)); rw [B.act_mul_ring, B.act_incl] }
  add_assoc a b c := by cases a; cases b; cases c; congr 1; funext s; exact B.Ω.add_assoc _ _ _
  zero_add a := by cases a; congr 1; funext s; exact B.Ω.zero_add _
  add_comm a b := by cases a; cases b; congr 1; funext s; exact B.Ω.add_comm _ _
  add_left_neg a := by cases a; congr 1; funext s; exact B.Ω.add_left_neg _
  mul_assoc a b c := by cases a; cases b; cases c; congr 1; funext s; exact B.Ω.mul_assoc _ _ _
  one_mul a := by cases a; congr 1; funext s; exact B.Ω.one_mul _
  mul_comm a b := by cases a; cases b; congr 1; funext s; exact B.Ω.mul_comm _ _
  left_distrib a b c := by cases a; cases b; cases c; congr 1; funext s; exact B.Ω.left_distrib _ _ _
  one_smul a := by cases a; congr 1; funext s; rw [B.incl_one, B.Ω.one_mul]
  mul_smul c d a := by cases a; congr 1; funext s; rw [B.incl_mul, B.Ω.mul_assoc]
  smul_add c a b := by cases a; cases b; congr 1; funext s; exact B.Ω.left_distrib _ _ _
  add_smul c d a := by
    cases a; congr 1; funext s
    rw [B.incl_add, B.Ω.mul_comm, B.Ω.left_distrib, B.Ω.mul_comm _ (B.incl c), B.Ω.mul_comm _ (B.incl d)]
  smul_mul_assoc c a b := by cases a; cases b; congr 1; funext s; exact B.Ω.mul_assoc _ _ _

/-- Contravariant action of `A` on `G`-set morphisms: precomposition. -/
def AMap (B : GaloisBase) {S1 S2 : GSet B.G} (u : GSetHom S1 S2) :
    FAlgHom (AObj B S2) (AObj B S1) where
  toFun f := compGSetHom f u
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

/-- Canonical evaluation unit `eta_A : A -> A(F(A))`, `a |-> (phi |-> phi(a))`. -/
def eta (B : GaloisBase) (A : FAlg B.F) : FAlgHom A (AObj B (FObj B A)) where
  toFun a := { toFun := fun φ => φ.toFun a, map_act := fun _ _ => rfl }
  map_one := by congr 1; funext φ; exact φ.map_one
  map_add a b := by congr 1; funext φ; exact φ.map_add a b
  map_mul a b := by congr 1; funext φ; exact φ.map_mul a b
  map_smul c a := by congr 1; funext φ; exact φ.map_smul c a

/-- Canonical evaluation counit `eps_S : S -> F(A(S))`, `s |-> (f |-> f(s))`. -/
def eps (B : GaloisBase) (S : GSet B.G) : GSetHom S (FObj B (AObj B S)) where
  toFun s :=
    { toFun := fun f => f.toFun s
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  map_act g s := by congr 1; funext f; exact f.map_act g s

/-- An intermediate `Omega`-split connected `F`-subalgebra `E` of `Omega` (a pointed connected
etale `F`-algebra embedded into `Omega` via `incl_E`). -/
structure IntermSubalg (B : GaloisBase) : Type 1 where
  etale : EtaleAlg B
  conn : IsConnectedFAlg etale.alg
  emb : FAlgHom etale.alg B.ΩAlg

/-- The image predicate of an intermediate subalgebra `E` inside `Omega`. -/
def IntermSubalg.inImage {B : GaloisBase} (E : IntermSubalg B) (x : B.Ω.Carrier) : Prop :=
  ∃ a : E.etale.alg.Carrier, E.emb.toFun a = x

/-- Fixed subset `Omega^H` of a subgroup `H <= G`. -/
def FixedBy {B : GaloisBase} (H : Subgroup B.G) (x : B.Ω.Carrier) : Prop :=
  ∀ h : B.G.Carrier, H.mem h = true → B.act h x = x

/-- Galois group `Gal(Omega / E)` of an intermediate subalgebra `E` (as a predicate on `G`). -/
def FixesSubalg {B : GaloisBase} (E : IntermSubalg B) (g : B.G.Carrier) : Prop :=
  ∀ a : E.etale.alg.Carrier, B.act g (E.emb.toFun a) = E.emb.toFun a

/-- `G`-stability (normality) of an intermediate subalgebra `E` inside `Omega`. -/
def IsGStable {B : GaloisBase} (E : IntermSubalg B) : Prop :=
  ∀ g : B.G.Carrier, ∀ x : B.Ω.Carrier, E.inImage x → E.inImage (B.act g x)

/-- Cardinality of a decidable subgroup `H <= G`. -/
def subgroupCard {G : FinGroup} (H : Subgroup G) : Nat :=
  finSum 0 Nat.add (fun i : Fin G.order => if H.mem (G.toFin.symm i) = true then 1 else 0)

/-- Main theorem answering MathOverflow 481032:
1. Theorem 8.21 (Contravariant Equivalence without Galois Theory):
   For every GaloisBase B,
   (a) for every Omega-split etale F-algebra A, A.pts : Fin A.dim -> F(A) is bijective
       and eta_A : A -> A(F(A)) is bijective (an F-algebra isomorphism);
   (b) for every finite G-set S, A(S) carries an Omega-split etale F-algebra structure of
       dimension S.card, and eps_S : S -> F(A(S)) is bijective (a G-set isomorphism);
   (c) eta and eps are natural in A and S respectively.
2. Deduction of the Fundamental Theorem of Galois Theory from Theorem 8.21:
   For every GaloisBase B,
   (a) Connectedness <-> Transitivity: for every Omega-split etale F-algebra A,
       IsConnectedFAlg A.alg <-> IsTransitiveGSet (FObj B A.alg);
   (b) For every intermediate Omega-split connected subalgebra E of Omega, its stabilizer
       subgroup H = Gal(Omega / E) exists as a Subgroup B.G with
       (∀ g, H.mem g = true ↔ FixesSubalg E g), (∀ x, FixedBy H x ↔ E.inImage x),
       E.etale.dim * subgroupCard H = B.G.order, and (IsGStable E ↔ IsNormalSubgroup H);
   (c) For every subgroup H <= G, there exists an intermediate Omega-split connected
       subalgebra E of Omega with (∀ x, E.inImage x ↔ FixedBy H x),
       (∀ g, FixesSubalg E g ↔ H.mem g = true), and E.etale.dim * subgroupCard H = B.G.order.
3. Coupled Positive and Negative Non-Degenerate Witnesses:
   (a) Positive witness: a concrete GaloisBase B with |G| = 2 (the quadratic Frobenius
       extension F_4 / F_2) and a non-trivial intermediate subalgebra of dimension 2;
   (b) Negative witness: over the same GaloisBase B, a commutative F-algebra A of dimension 2
       (dual numbers F_2[eps]/(eps^2)) for which F(A) has cardinality 1 and eta_A is not
       injective, showing the etale hypothesis is strictly necessary. -/
theorem main :
    (∀ B : GaloisBase,
      (∀ A : EtaleAlg B,
        Function.Bijective A.pts ∧ Function.Bijective (eta B A.alg).toFun) ∧
      (∀ S : FinGSet B.G,
        (∃ E : EtaleAlg B, E.alg = AObj B S.toGSet ∧ E.dim = S.card) ∧
        Function.Bijective (eps B S.toGSet).toFun) ∧
      (∀ (A1 A2 : FAlg B.F) (u : FAlgHom A1 A2) (a : A1.Carrier),
        (AMap B (FMap B u)).toFun ((eta B A1).toFun a) = (eta B A2).toFun (u.toFun a)) ∧
      (∀ (S1 S2 : GSet B.G) (u : GSetHom S1 S2) (s : S1.Carrier),
        (FMap B (AMap B u)).toFun ((eps B S1).toFun s) = (eps B S2).toFun (u.toFun s))) ∧
    (∀ B : GaloisBase,
      (∀ A : EtaleAlg B, IsConnectedFAlg A.alg ↔ IsTransitiveGSet (FObj B A.alg)) ∧
      (∀ E : IntermSubalg B,
        ∃ H : Subgroup B.G,
          (∀ g : B.G.Carrier, H.mem g = true ↔ FixesSubalg E g) ∧
          (∀ x : B.Ω.Carrier, FixedBy H x ↔ E.inImage x) ∧
          E.etale.dim * subgroupCard H = B.G.order ∧
          (IsGStable E ↔ IsNormalSubgroup H)) ∧
      (∀ H : Subgroup B.G,
        ∃ E : IntermSubalg B,
          (∀ x : B.Ω.Carrier, E.inImage x ↔ FixedBy H x) ∧
          (∀ g : B.G.Carrier, FixesSubalg E g ↔ H.mem g = true) ∧
          E.etale.dim * subgroupCard H = B.G.order)) ∧
    (∃ B : GaloisBase,
      B.G.order = 2 ∧
      (∃ E : IntermSubalg B, E.etale.dim = 2) ∧
      (∃ A : FAlg B.F,
        (∃ a : A.Carrier, a ≠ A.zero ∧ A.mul a a = A.zero) ∧
        (∃ φ0 : FAlgHom A B.ΩAlg, ∀ φ : FAlgHom A B.ΩAlg, φ = φ0) ∧
        ¬ Function.Injective (eta B A).toFun)) := by
  sorry

end OMA.S_mo_481032
