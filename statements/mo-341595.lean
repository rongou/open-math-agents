import Mathlib.Init

namespace OMA.S_mo_341595

/-!
# Do DG Schemes Have Derived Points? (MO-341595)

Over a base field `k`, let `K` be a field over `k` and `X` a connective dg (derived) scheme
in the sense of Toen-Vezzosi, with classical truncation `t_0(X)` and reduced locus
`X^0 = (t_0(X))_{red}`. Is the simplicial mapping space `Map_Δ(Spec K, X)` discrete and
equivalent to `X^0(K)`, or can it have nontrivial topology?

The answer is **YES for connective dg schemes** (`Map_Δ(Spec K, X)` is discrete and
equivalent to `t_0(X)(K) ≃ X^0(K)`), while **nontrivial topology does appear** as soon as
one leaves connective dg schemes (either to non-connective dg algebras with positive
cohomological degrees, or to stacks such as `BG`):
1. **Truncation adjunction & reduction invariance (`part1_derived_scheme_points_discrete_and_reduced`)**:
   - **(1A)** In any simplicial-mapping-space adjunction `i ⊣ t_0` between classical schemes
     and connective derived schemes, `Map_Δ(i(T), X)` is homotopically discrete (bijective at
     every simplicial level to the classical set `Hom(T, t_0(X))`) for every classical `T`.
   - **(1B)** For every commutative ring `A` and every integral domain (in particular field)
     `K`, every ring homomorphism `A → K` annihilates the nilradical `Nil(A)` and factors
     uniquely through the reduced quotient `A_{red} = A / Nil(A)`, yielding a canonical
     bijection `RingHom A K ≃ RingHom A_{red} K` (`t_0(X)(K) ≃ X^0(K)`).
2. **Connective dg-algebra / chain-complex discreteness (`part2_connective_chain_maps_discrete`)**:
   For any connective chain complex `A` (`A_n` for `n ≥ 0`) and any discrete target `K`
   concentrated in degree `0` (`K_n = 0` for `n ≥ 1`), any two chain-homotopic maps
   `f ~ g : A → K` are strictly equal (`f = g`), and `ChainHom A K` is in canonical
   bijection with `{ φ : A_0 → K_0 // φ ∘ d_1 = 0 } = Hom(H_0(A), K_0)`.
3. **Boundary witnesses with nontrivial topology (`part3_nontrivial_topology_beyond_connective_schemes`)**:
   - **(3A)** Non-connective (`Z`-graded) chain complexes exhibit a nonzero self-homotopy
     of the zero map `0 ~ 0` into a discrete target `K` (modeling `π_1 ≠ 0` for `deg(η) = +1`).
   - **(3B)** The groupoid of `K`-points of the classifying stack `B(ℤ/2ℤ)` has a single
     object with nontrivial automorphism group (`π_1 ≅ ℤ/2ℤ ≠ 0`).
-/

/-! ## Commutative Rings, Nilradical, and Reduced Quotients -/

structure CommRingData where
  car : Type
  zero : car
  one : car
  add : car → car → car
  neg : car → car
  mul : car → car → car
  add_assoc : ∀ a b c : car, add (add a b) c = add a (add b c)
  zero_add : ∀ a : car, add zero a = a
  add_zero : ∀ a : car, add a zero = a
  add_comm : ∀ a b : car, add a b = add b a
  add_left_neg : ∀ a : car, add (neg a) a = zero
  mul_assoc : ∀ a b c : car, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : car, mul one a = a
  mul_one : ∀ a : car, mul a one = a
  mul_comm : ∀ a b : car, mul a b = mul b a
  left_distrib : ∀ a b c : car, mul a (add b c) = add (mul a b) (mul a c)

structure DomainData extends CommRingData where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : car, mul a b = zero → a = zero ∨ b = zero

structure RingHomData (A B : CommRingData) where
  fn : A.car → B.car
  map_zero : fn A.zero = B.zero
  map_one : fn A.one = B.one
  map_add : ∀ x y : A.car, fn (A.add x y) = B.add (fn x) (fn y)
  map_mul : ∀ x y : A.car, fn (A.mul x y) = B.mul (fn x) (fn y)

def ringPow (A : CommRingData) (a : A.car) : Nat → A.car
  | 0 => A.one
  | n + 1 => A.mul a (ringPow A a n)

def IsNilpotent (A : CommRingData) (a : A.car) : Prop :=
  ∃ n : Nat, ringPow A a n = A.zero

def NilRel (A : CommRingData) (a b : A.car) : Prop :=
  IsNilpotent A (A.add a (A.neg b))

def RedQuot (A : CommRingData) : Type :=
  Quot (NilRel A)

def FactorsThroughRed {A : CommRingData} {K : DomainData}
    (φ : RingHomData A K.toCommRingData) (ψ : RedQuot A → K.car) : Prop :=
  ∀ a : A.car, ψ (Quot.mk (NilRel A) a) = φ.fn a

/-! ## Simplicial Mapping Spaces and Truncation Adjunction -/

structure SimpSet where
  obj : Nat → Type
  face : ∀ (n : Nat), Fin (n + 2) → obj (n + 1) → obj n
  deg : ∀ (n : Nat), Fin (n + 1) → obj n → obj (n + 1)

def constSimpSet (A : Type) : SimpSet where
  obj _ := A
  face _ _ x := x
  deg _ _ x := x

structure SimpLevelBijection (K L : SimpSet) where
  toFun : ∀ n : Nat, K.obj n → L.obj n
  invFun : ∀ n : Nat, L.obj n → K.obj n
  left_inv : ∀ (n : Nat) (x : K.obj n), invFun n (toFun n x) = x
  right_inv : ∀ (n : Nat) (y : L.obj n), toFun n (invFun n y) = y
  comm_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : K.obj (n + 1)),
    toFun n (K.face n i x) = L.face n i (toFun (n + 1) x)
  comm_deg : ∀ (n : Nat) (i : Fin (n + 1)) (x : K.obj n),
    toFun (n + 1) (K.deg n i x) = L.deg n i (toFun n x)

structure DerivedTruncationAdj where
  SchObj : Type
  SchHom : SchObj → SchObj → Type
  DSchObj : Type
  Map : DSchObj → DSchObj → SimpSet
  incl : SchObj → DSchObj
  t0 : DSchObj → SchObj
  -- Adjunction i ⊣ t_0 on simplicial mapping spaces
  adj_equiv : ∀ (T : SchObj) (X : DSchObj),
    SimpLevelBijection (Map (incl T) X) (constSimpSet (SchHom T (t0 X)))

def IsDiscreteSimpSet (K : SimpSet) : Prop :=
  ∀ (n : Nat) (i : Fin (n + 1)),
    (∀ x y : K.obj n, K.deg n i x = K.deg n i y → x = y) ∧
    (∀ y : K.obj (n + 1), ∃ x : K.obj n, K.deg n i x = y)

/-! ## Connective Chain Complexes and Homotopies into a Discrete Target -/

structure AbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  add_assoc : ∀ x y z : car, add (add x y) z = add x (add y z)
  zero_add : ∀ x : car, add zero x = x
  add_zero : ∀ x : car, add x zero = x
  add_comm : ∀ x y : car, add x y = add y x
  add_left_neg : ∀ x : car, add (neg x) x = zero

structure AbHom (G H : AbGrp) where
  fn : G.car → H.car
  map_zero : fn G.zero = H.zero
  map_add : ∀ x y : G.car, fn (G.add x y) = H.add (fn x) (fn y)

structure ConnChain where
  obj : Nat → AbGrp
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ (n : Nat) (x : (obj (n + 2)).car), (d n).fn ((d (n + 1)).fn x) = (obj n).zero

def IsDiscreteConnChain (K : ConnChain) : Prop :=
  ∀ (n : Nat) (x : (K.obj (n + 1)).car), x = (K.obj (n + 1)).zero

structure ConnChainMap (A B : ConnChain) where
  level : ∀ n : Nat, AbHom (A.obj n) (B.obj n)
  comm : ∀ (n : Nat) (x : (A.obj (n + 1)).car),
    (level n).fn ((A.d n).fn x) = (B.d n).fn ((level (n + 1)).fn x)

structure ConnChainHomotopy {A B : ConnChain} (f g : ConnChainMap A B) where
  s : ∀ n : Nat, AbHom (A.obj n) (B.obj (n + 1))
  htpy0 : ∀ x : (A.obj 0).car,
    (B.obj 0).add ((f.level 0).fn x) ((B.obj 0).neg ((g.level 0).fn x)) =
      (B.d 0).fn ((s 0).fn x)
  htpySucc : ∀ (n : Nat) (x : (A.obj (n + 1)).car),
    (B.obj (n + 1)).add ((f.level (n + 1)).fn x) ((B.obj (n + 1)).neg ((g.level (n + 1)).fn x)) =
      (B.obj (n + 1)).add ((B.d (n + 1)).fn ((s (n + 1)).fn x)) ((s n).fn ((A.d n).fn x))

/-! ## Non-Connective Z-Graded Self-Homotopy and Stacky Groupoid B(Z/2Z) -/

structure ZChain where
  obj : Int → AbGrp
  d : ∀ n : Int, AbHom (obj (n + 1)) (obj n)

structure ZChainSelfHtpy (A B : ZChain) where
  s : ∀ n : Int, AbHom (A.obj n) (B.obj (n + 1))
  -- Self-homotopy of the zero map 0 ~ 0: d ∘ s + s ∘ d = 0
  zero_htpy : ∀ (n : Int) (x : (A.obj (n + 1)).car),
    (B.obj (n + 1)).add ((B.d (n + 1)).fn ((s (n + 1)).fn x)) ((s n).fn ((A.d n).fn x)) =
      (B.obj (n + 1)).zero

structure Groupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  inv : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  hom_inv : ∀ {X Y : Obj} (f : Hom X Y), comp f (inv f) = id Y
  inv_hom : ∀ {X Y : Obj} (f : Hom X Y), comp (inv f) f = id X

/-! ## Main Theorem Statement -/

def part1_derived_scheme_points_discrete_and_reduced : Prop :=
  -- (1A) Simplicial mapping space Map_Δ(i T, X) is discrete (all degeneracies are bijections)
  (∀ (D : DerivedTruncationAdj) (T : D.SchObj) (X : D.DSchObj),
    IsDiscreteSimpSet (D.Map (D.incl T) X)) ∧
  -- (1B) Field/domain points of t_0(X) factor uniquely through the reduced locus X^0 = A/Nil(A)
  (∀ (A : CommRingData) (K : DomainData) (φ : RingHomData A K.toCommRingData),
    (∀ a : A.car, IsNilpotent A a → φ.fn a = K.zero) ∧
    (∃ ψ : RedQuot A → K.car,
      FactorsThroughRed φ ψ ∧
      ∀ ψ' : RedQuot A → K.car, FactorsThroughRed φ ψ' → ψ' = ψ))

def part2_connective_chain_maps_discrete : Prop :=
  -- (2A) Chain homotopy into a discrete connective target implies strict equality
  (∀ (A K : ConnChain), IsDiscreteConnChain K →
    ∀ (f g : ConnChainMap A K),
      Nonempty (ConnChainHomotopy f g) →
      ∀ (n : Nat) (x : (A.obj n).car), (f.level n).fn x = (g.level n).fn x) ∧
  -- (2B) Chain maps A → K correspond bijectively to H_0-cocycles { φ : A_0 → K_0 | φ ∘ d_1 = 0 }
  (∀ (A K : ConnChain), IsDiscreteConnChain K →
    ∀ (φ : AbHom (A.obj 0) (K.obj 0)),
      (∀ x : (A.obj 1).car, φ.fn ((A.d 0).fn x) = (K.obj 0).zero) →
      ∃ f : ConnChainMap A K,
        (∀ x : (A.obj 0).car, (f.level 0).fn x = φ.fn x) ∧
        (∀ g : ConnChainMap A K,
          (∀ x : (A.obj 0).car, (g.level 0).fn x = φ.fn x) →
          ∀ (n : Nat) (x : (A.obj n).car), (g.level n).fn x = (f.level n).fn x))

def part3_nontrivial_topology_beyond_connective_schemes : Prop :=
  -- (3A) Non-connective Z-graded dg-modules exhibit a nonzero self-homotopy of 0 ~ 0 into discrete K
  (∃ (A B : ZChain) (h : ZChainSelfHtpy A B) (x : (A.obj (-1)).car),
    (h.s (-1)).fn x ≠ (B.obj 0).zero) ∧
  -- (3B) Stacky classifying groupoid B(Z/2Z) has a single object with nontrivial π_1
  (∃ (G : Groupoid) (pt : G.Obj) (g : G.Hom pt pt),
    (∀ x : G.Obj, x = pt) ∧ g ≠ G.id pt)

theorem main :
    part1_derived_scheme_points_discrete_and_reduced ∧
    part2_connective_chain_maps_discrete ∧
    part3_nontrivial_topology_beyond_connective_schemes := by
  sorry

end OMA.S_mo_341595
