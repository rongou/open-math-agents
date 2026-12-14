import Mathlib.Init

namespace OMA.S_mo_446376

/-!
# Derived Pushforward of a Projection as Integration Along the Fibers (MO-446376)

Why is the derived pushforward `Rπ_{Y*} : D^b(X × Y) → D^b(Y)` along a projection
`π_Y : X × Y → Y` regarded as integration along the fibers?

We formalize three complementary mathematical justifications (and refine the discrete-fiber
approximation from the question):
1. **Exact discrete-fiber sheaf pushforward & direct-product refinement**:
   For a discrete space `X`, any topological space `Y`, and any sheaf of abelian groups `G`
   on `X × Y`, the canonical restriction homomorphism
   `Γ(U, π_{Y*} G) = G(X × U) → ∏_{x ∈ X} G({x} × U)`
   is a bijective homomorphism of abelian groups. For finite `X` this coincides with the
   direct sum `⨁_{x ∈ X}`, whereas for infinite discrete `X = Nat` the subgroup of
   finitely supported sections `⨁_{n ∈ Nat} Int` is strictly smaller than `∏_{n ∈ Nat} Int`.
2. **Derived-category integral calculus (Fubini, Projection Formula, Base Change, and
   Fourier-Mukai kernel convolution)**:
   In any categorical pullback-pushforward-tensor calculus satisfying Fubini
   (`π_{Z*} ∘ π_{YZ*} ≅ π_{Z*} ∘ π_{XZ*}`), the projection formula
   (`f_*(F ⊗ f^* E) ≅ f_*(F) ⊗ E`), and base change along Cartesian projection squares,
   the Fourier-Mukai integral transform `Φ_P(A) := π_{Y*}(π_X^* A ⊗ P)` obeys the exact
   kernel-convolution composition law `Φ_Q(Φ_P(A)) ≅ Φ_{Q ★ P}(A)` where
   `Q ★ P := π_{XZ*}(π_{XY}^* P ⊗ π_{YZ}^* Q)`.
3. **Concrete non-degenerate fiber-summation model**:
   Over finite discrete spaces `Fin n` with integer-valued functions, pointwise product,
   pullback, and explicit summation along fibers, the Fourier-Mukai composition law
   `Φ_Q(Φ_P(A)) = Φ_{Q ★ P}(A)` holds strictly, with an explicit nonzero witness on
   `Fin 2 × Fin 2 × Fin 2`.
-/

/-! ## Abelian Groups and Homomorphisms -/

structure RawAbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

structure AbHom (G H : RawAbGrp) where
  fn : G.car → H.car

def IsAbHom {G H : RawAbGrp} (f : AbHom G H) : Prop :=
  ∀ x y : G.car, f.fn (G.add x y) = H.add (f.fn x) (f.fn y)

def intAbGrp : RawAbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg

def prodAbGrp {I : Type} (F : I → RawAbGrp) : RawAbGrp where
  car := ∀ i : I, (F i).car
  zero i := (F i).zero
  add f g i := (F i).add (f i) (g i)
  neg f i := (F i).neg (f i)

def HasFiniteSupportNat (s : Nat → Int) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → s n = 0

/-! ## Topological Spaces, Product Topology, and Sheaves of Abelian Groups -/

structure TopSpace where
  car : Type
  IsOpen : (car → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (car → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

def discreteTop (X : Type) : TopSpace where
  car := X
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

def prodTop (X Y : TopSpace) : TopSpace where
  car := X.car × Y.car
  IsOpen W := ∀ p : X.car × Y.car, W p →
    ∃ (U : X.car → Prop) (V : Y.car → Prop),
      X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q : X.car × Y.car, U q.1 → V q.2 → W q
  isOpen_univ _p _ :=
    ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter _W1 _W2 h1 h2 p hp :=
    match h1 p hp.1, h2 p hp.2 with
    | ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩, ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩ =>
      ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
        X.isOpen_inter U1 U2 hU1 hU2, Y.isOpen_inter V1 V2 hV1 hV2,
        ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
        fun q hqU hqV => ⟨hsub1 q hqU.1 hqV.1, hsub2 q hqU.2 hqV.2⟩⟩
  isOpen_sUnion _S hS p hp :=
    match hp with
    | ⟨W, hWS, hWp⟩ =>
      match hS W hWS p hWp with
      | ⟨U, V, hU, hV, hpU, hpV, hsub⟩ =>
        ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hWS, hsub q hqU hqV⟩⟩

structure ContMap (X Y : TopSpace) where
  fn : X.car → Y.car
  cont : ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (fn x))

def projYMap (X Y : TopSpace) : ContMap (prodTop X Y) Y where
  fn p := p.2
  cont V hV _p hp :=
    ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hqV => hqV⟩

def OpenSet (Z : TopSpace) : Type :=
  { U : Z.car → Prop // Z.IsOpen U }

def preimageOpen {X Y : TopSpace} (f : ContMap X Y) (U : OpenSet Y) : OpenSet X :=
  ⟨fun x => U.1 (f.fn x), f.cont U.1 U.2⟩

def sliceOpen (X : Type) (Y : TopSpace) (x : X) (U : OpenSet Y) :
    OpenSet (prodTop (discreteTop X) Y) :=
  ⟨fun p => p.1 = x ∧ U.1 p.2,
   fun _p hp =>
     ⟨fun x' => x' = x, U.1, trivial, U.2, hp.1, hp.2, fun _ h1 h2 => ⟨h1, h2⟩⟩⟩

structure SheafAb (Z : TopSpace) where
  sec : OpenSet Z → RawAbGrp
  res : ∀ {U V : OpenSet Z}, (∀ z, V.1 z → U.1 z) → AbHom (sec U) (sec V)
  res_hom : ∀ {U V : OpenSet Z} (h : ∀ z, V.1 z → U.1 z), IsAbHom (res h)
  res_id : ∀ (U : OpenSet Z) (s : (sec U).car), (res (fun _ hz => hz)).fn s = s
  res_comp : ∀ {U V W : OpenSet Z} (hUV : ∀ z, V.1 z → U.1 z) (hVW : ∀ z, W.1 z → V.1 z)
    (s : (sec U).car),
    (res hVW).fn ((res hUV).fn s) = (res (fun z hz => hUV z (hVW z hz))).fn s
  -- Sheaf separation (locality)
  locality : ∀ {I : Type} (U : OpenSet Z) (Ui : I → OpenSet Z)
    (hsub : ∀ i z, (Ui i).1 z → U.1 z)
    (_hcov : ∀ z, U.1 z → ∃ i, (Ui i).1 z)
    (s t : (sec U).car),
    (∀ i, (res (hsub i)).fn s = (res (hsub i)).fn t) → s = t
  -- Sheaf gluing
  gluing : ∀ {I : Type} (U : OpenSet Z) (Ui : I → OpenSet Z)
    (hsub : ∀ i z, (Ui i).1 z → U.1 z)
    (_hcov : ∀ z, U.1 z → ∃ i, (Ui i).1 z)
    (si : ∀ i : I, (sec (Ui i)).car),
    (∀ (i j : I) (W : OpenSet Z)
      (hi : ∀ z, W.1 z → (Ui i).1 z) (hj : ∀ z, W.1 z → (Ui j).1 z),
      (res hi).fn (si i) = (res hj).fn (si j)) →
    ∃ s : (sec U).car, ∀ i : I, (res (hsub i)).fn s = si i

def discreteFiberResMap (X : Type) (Y : TopSpace)
    (G : SheafAb (prodTop (discreteTop X) Y)) (U : OpenSet Y) :
    AbHom (G.sec (preimageOpen (projYMap (discreteTop X) Y) U))
          (prodAbGrp (fun x : X => G.sec (sliceOpen X Y x U))) where
  fn s x :=
    (G.res (U := preimageOpen (projYMap (discreteTop X) Y) U)
           (V := sliceOpen X Y x U)
           (fun _ hp => hp.2)).fn s

/-! ## Derived-Category Integral Calculus (Fubini, Projection Formula, Base Change) -/

structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure CatIso.{u} (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

structure IntegralCalculus where
  Space : Type
  prod : Space → Space → Space
  D : Space → Cat.{1}
  -- Projections for binary products
  pi1 : ∀ X Y : Space, (D X).Obj → (D (prod X Y)).Obj
  pi2 : ∀ X Y : Space, (D Y).Obj → (D (prod X Y)).Obj
  push2 : ∀ X Y : Space, (D (prod X Y)).Obj → (D Y).Obj
  push2_map : ∀ {X Y : Space} {A B : (D (prod X Y)).Obj},
    (D (prod X Y)).Hom A B → (D Y).Hom (push2 X Y A) (push2 X Y B)
  push2_map_id : ∀ {X Y : Space} (A : (D (prod X Y)).Obj),
    push2_map (X := X) (Y := Y) ((D (prod X Y)).id A) = (D Y).id (push2 X Y A)
  push2_map_comp : ∀ {X Y : Space} {A B C : (D (prod X Y)).Obj}
    (g : (D (prod X Y)).Hom B C) (f : (D (prod X Y)).Hom A B),
    push2_map (X := X) (Y := Y) ((D (prod X Y)).comp g f) =
      (D Y).comp (push2_map g) (push2_map f)
  -- Tensor product on each D(S)
  tensor : ∀ {S : Space}, (D S).Obj → (D S).Obj → (D S).Obj
  tensor_map : ∀ {S : Space} {A1 A2 B1 B2 : (D S).Obj},
    (D S).Hom A1 A2 → (D S).Hom B1 B2 → (D S).Hom (tensor A1 B1) (tensor A2 B2)
  tensor_map_id : ∀ {S : Space} (A B : (D S).Obj),
    tensor_map ((D S).id A) ((D S).id B) = (D S).id (tensor A B)
  tensor_map_comp : ∀ {S : Space} {A1 A2 A3 B1 B2 B3 : (D S).Obj}
    (g1 : (D S).Hom A2 A3) (f1 : (D S).Hom A1 A2)
    (g2 : (D S).Hom B2 B3) (f2 : (D S).Hom B1 B2),
    tensor_map ((D S).comp g1 f1) ((D S).comp g2 f2) =
      (D S).comp (tensor_map g1 g2) (tensor_map f1 f2)
  tensor_assoc : ∀ {S : Space} (A B C : (D S).Obj),
    CatIso (D S) (tensor (tensor A B) C) (tensor A (tensor B C))
  -- Triple product projections & pushforwards on X × Y × Z
  piXY : ∀ X Y Z : Space, (D (prod X Y)).Obj → (D (prod (prod X Y) Z)).Obj
  piYZ : ∀ X Y Z : Space, (D (prod Y Z)).Obj → (D (prod (prod X Y) Z)).Obj
  piXZ : ∀ X Y Z : Space, (D (prod X Z)).Obj → (D (prod (prod X Y) Z)).Obj
  pushXZ : ∀ X Y Z : Space, (D (prod (prod X Y) Z)).Obj → (D (prod X Z)).Obj
  pushXZ_map : ∀ {X Y Z : Space} {A B : (D (prod (prod X Y) Z)).Obj},
    (D (prod (prod X Y) Z)).Hom A B → (D (prod X Z)).Hom (pushXZ X Y Z A) (pushXZ X Y Z B)
  pushXZ_map_id : ∀ {X Y Z : Space} (A : (D (prod (prod X Y) Z)).Obj),
    pushXZ_map (X := X) (Y := Y) (Z := Z) ((D (prod (prod X Y) Z)).id A) =
      (D (prod X Z)).id (pushXZ X Y Z A)
  pushXZ_map_comp : ∀ {X Y Z : Space} {A B C : (D (prod (prod X Y) Z)).Obj}
    (g : (D (prod (prod X Y) Z)).Hom B C) (f : (D (prod (prod X Y) Z)).Hom A B),
    pushXZ_map (X := X) (Y := Y) (Z := Z) ((D (prod (prod X Y) Z)).comp g f) =
      (D (prod X Z)).comp (pushXZ_map g) (pushXZ_map f)
  pushYZ : ∀ X Y Z : Space, (D (prod (prod X Y) Z)).Obj → (D (prod Y Z)).Obj
  pushYZ_map : ∀ {X Y Z : Space} {A B : (D (prod (prod X Y) Z)).Obj},
    (D (prod (prod X Y) Z)).Hom A B → (D (prod Y Z)).Hom (pushYZ X Y Z A) (pushYZ X Y Z B)
  pushYZ_map_id : ∀ {X Y Z : Space} (A : (D (prod (prod X Y) Z)).Obj),
    pushYZ_map (X := X) (Y := Y) (Z := Z) ((D (prod (prod X Y) Z)).id A) =
      (D (prod Y Z)).id (pushYZ X Y Z A)
  pushYZ_map_comp : ∀ {X Y Z : Space} {A B C : (D (prod (prod X Y) Z)).Obj}
    (g : (D (prod (prod X Y) Z)).Hom B C) (f : (D (prod (prod X Y) Z)).Hom A B),
    pushYZ_map (X := X) (Y := Y) (Z := Z) ((D (prod (prod X Y) Z)).comp g f) =
      (D (prod Y Z)).comp (pushYZ_map g) (pushYZ_map f)
  -- Compatibility of iterated pullbacks: piXY^* (pi1^* A) ≅ piXZ^* (pi1^* A)
  pull_compat : ∀ (X Y Z : Space) (A : (D X).Obj),
    CatIso (D (prod (prod X Y) Z)) (piXY X Y Z (pi1 X Y A)) (piXZ X Y Z (pi1 X Z A))
  -- Monoidality of pullback piXY^*
  piXY_tensor : ∀ (X Y Z : Space) (A B : (D (prod X Y)).Obj),
    CatIso (D (prod (prod X Y) Z))
      (piXY X Y Z (tensor A B)) (tensor (piXY X Y Z A) (piXY X Y Z B))
  -- Base Change along the Cartesian square (X × Y × Z → Y × Z) / (X × Y → Y)
  base_change : ∀ (X Y Z : Space) (F : (D (prod X Y)).Obj),
    CatIso (D (prod Y Z)) (pi1 Y Z (push2 X Y F)) (pushYZ X Y Z (piXY X Y Z F))
  -- Projection Formula along π_{YZ} : X × Y × Z → Y × Z
  proj_formula_YZ : ∀ (X Y Z : Space) (F : (D (prod (prod X Y) Z)).Obj) (Q : (D (prod Y Z)).Obj),
    CatIso (D (prod Y Z))
      (tensor (pushYZ X Y Z F) Q) (pushYZ X Y Z (tensor F (piYZ X Y Z Q)))
  -- Projection Formula along π_{XZ} : X × Y × Z → X × Z
  proj_formula_XZ : ∀ (X Y Z : Space) (E : (D (prod X Z)).Obj) (G : (D (prod (prod X Y) Z)).Obj),
    CatIso (D (prod X Z))
      (tensor E (pushXZ X Y Z G)) (pushXZ X Y Z (tensor (piXZ X Y Z E) G))
  -- Fubini Theorem: π_{Z*} ∘ π_{YZ*} ≅ π_{Z*} ∘ π_{XZ*}
  fubini : ∀ (X Y Z : Space) (H : (D (prod (prod X Y) Z)).Obj),
    CatIso (D Z) (push2 Y Z (pushYZ X Y Z H)) (push2 X Z (pushXZ X Y Z H))

def fourierMukai (IC : IntegralCalculus) {X Y : IC.Space}
    (P : (IC.D (IC.prod X Y)).Obj) (A : (IC.D X).Obj) : (IC.D Y).Obj :=
  IC.push2 X Y (IC.tensor (IC.pi1 X Y A) P)

def kernelConv (IC : IntegralCalculus) {X Y Z : IC.Space}
    (Q : (IC.D (IC.prod Y Z)).Obj) (P : (IC.D (IC.prod X Y)).Obj) :
    (IC.D (IC.prod X Z)).Obj :=
  IC.pushXZ X Y Z (IC.tensor (IC.piXY X Y Z P) (IC.piYZ X Y Z Q))

/-! ## Concrete Finite-Fiber Summation Functions -/

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => Int.add (sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨m, Nat.lt_succ_self m⟩)

def finFM {m n : Nat} (P : Fin m × Fin n → Int) (A : Fin m → Int) : Fin n → Int :=
  fun y => sumFin (fun x : Fin m => Int.mul (A x) (P (x, y)))

def finConv {m n k : Nat} (Q : Fin n × Fin k → Int) (P : Fin m × Fin n → Int) :
    Fin m × Fin k → Int :=
  fun xz => sumFin (fun y : Fin n => Int.mul (P (xz.1, y)) (Q (y, xz.2)))

/-! ## Main Theorem Statement -/

def part1_discrete_fiber_sheaf_pushforward : Prop :=
  -- (1A) Exact discrete-fiber isomorphism: Γ(U, π_{Y*} G) = G(X × U) ≃ ∏_{x ∈ X} G({x} × U)
  (∀ (X : Type) (Y : TopSpace) (G : SheafAb (prodTop (discreteTop X) Y)) (U : OpenSet Y),
    let f := discreteFiberResMap X Y G U
    IsAbHom f ∧
    (∀ s t, f.fn s = f.fn t → s = t) ∧
    (∀ si, ∃ s, f.fn s = si)) ∧
  -- (1B) Refinement for infinite discrete X = Nat: direct sum ⨁_{n ∈ Nat} Int is strictly
  -- smaller than Γ(pt, π_{Y*} Z) ≃ ∏_{n ∈ Nat} Int
  (∃ s : (prodAbGrp (fun _ : Nat => intAbGrp)).car,
    ¬ HasFiniteSupportNat s)

def part2_fourier_mukai_integral_calculus : Prop :=
  ∀ (IC : IntegralCalculus) (X Y Z : IC.Space)
    (P : (IC.D (IC.prod X Y)).Obj)
    (Q : (IC.D (IC.prod Y Z)).Obj)
    (A : (IC.D X).Obj),
    Nonempty (CatIso (IC.D Z)
      (fourierMukai IC Q (fourierMukai IC P A))
      (fourierMukai IC (kernelConv IC Q P) A))

def part3_concrete_finite_fiber_summation_model : Prop :=
  -- (3A) Exact Fubini, projection formula, and kernel convolution for finite fiber summation
  (∀ (m n k : Nat) (P : Fin m × Fin n → Int) (Q : Fin n × Fin k → Int) (A : Fin m → Int)
     (z : Fin k),
    finFM Q (finFM P A) z = finFM (finConv Q P) A z) ∧
  -- (3B) Non-degenerate concrete witness on Fin 2 × Fin 2 × Fin 2 with nonzero integral
  (∃ (P Q : Fin 2 × Fin 2 → Int) (A : Fin 2 → Int),
    finFM Q (finFM P A) ⟨0, Nat.zero_lt_succ 1⟩ = finFM (finConv Q P) A ⟨0, Nat.zero_lt_succ 1⟩ ∧
    finFM (finConv Q P) A ⟨0, Nat.zero_lt_succ 1⟩ ≠ 0)

theorem main :
    part1_discrete_fiber_sheaf_pushforward ∧
    part2_fourier_mukai_integral_calculus ∧
    part3_concrete_finite_fiber_summation_model := by
  sorry

end OMA.S_mo_446376
