import Mathlib.Data.Int.Basic

/-!
# Polyhedral Homology Invariance Under Subdivision (MO 414412)

Formalization of MathOverflow 414412:
Do the polyhedral homologies of a polyhedron (polycomplex) coincide with the
polyhedral homologies of any of its subdivisions?

We formalize:
1. Finitely supported free abelian groups `FreeAb α` and linear maps `LinMap`.
2. Polycomplexes `Polycomplex` with oriented polytopes `OrientedCell P n`,
   orientation-reversing involution `negOrient`, a thin groupoid of affine
   isomorphisms `Iso` with functorial orientation transport `isoSign` (encoding
   no non-trivial automorphisms), and the quotient polyhedral chain complex
   `PolyQuot P n = FreeAb (OrientedCell P n) / (~)` modulo `negOrient X ~ -X`
   and `X ~ f(X)`, together with its canonical isomorphism `PolyChainComplex P`
   identifying `PolyQuot P n ≅ FreeAb (CellClass P n)`.
3. Augmented free chain complexes `AugChainComplex Basis`, homology groups
   `Homology`, chain homotopies, and the general Acyclic Carrier Theorem.
4. Polyhedral subdivisions `Subdivision P P' CP CP'` with minimal-carrier map
   `carr`, acyclic closed-polytope carriers in `P` and subdivided-polytope
   carriers in `P'`, and the subdivision chain map `sd`.
5. Main theorem (`main`):
   - (1) Quotient chain complex isomorphism `PolyQuot P n ≅ FreeAb (CellClass P n)`,
   - (2) General Acyclic Carrier Theorem (existence and uniqueness up to chain
         homotopy),
   - (3) Polyhedral homology invariance under arbitrary subdivisions
         (`sd` is a chain homotopy equivalence inducing homology group
         isomorphisms `H_n(P) ≅ H_n(P')` in every degree `n`),
   - (4) Concrete non-degenerate witness (`P`, `P'`, `Subdivision P P' CP CP'`)
         with a non-trivial thin-groupoid identification, non-trivial `H_0` and
         `H_1` on both `P` and `P'`, and the induced homology isomorphism.
-/

namespace OMA.S_mo_414412

/-- Finitely supported integer-valued functions on `α`. -/
def IsFinSupp {α : Type} (f : α → Int) : Prop :=
  ∃ s : List α, ∀ a, f a ≠ 0 → a ∈ s

/-- Free abelian group on `α`, modeled as finitely supported functions `α → Int`. -/
abbrev FreeAb (α : Type) : Type :=
  { f : α → Int // IsFinSupp f }

/-- Zero element of `FreeAb α`. -/
def FreeAb.zero {α : Type} : FreeAb α :=
  ⟨fun _ => 0, ⟨[], fun _ h => absurd rfl h⟩⟩

/-- Addition in `FreeAb α`. -/
def FreeAb.add {α : Type} (x y : FreeAb α) : FreeAb α :=
  ⟨fun a => x.1 a + y.1 a,
    let ⟨sx, hx⟩ := x.2
    let ⟨sy, hy⟩ := y.2
    ⟨sx ++ sy, fun a h => by
      by_cases hxa : x.1 a = 0
      · have hya : y.1 a ≠ 0 := by intro h0; exact h (by simp [hxa, h0])
        exact List.mem_append_right sx (hy a hya)
      · exact List.mem_append_left sy (hx a hxa)⟩⟩

/-- Negation in `FreeAb α`. -/
def FreeAb.neg {α : Type} (x : FreeAb α) : FreeAb α :=
  ⟨fun a => -x.1 a,
    let ⟨sx, hx⟩ := x.2
    ⟨sx, fun a h => hx a (fun h0 => h (by simp [h0]))⟩⟩

/-- Subtraction in `FreeAb α`. -/
def FreeAb.sub {α : Type} (x y : FreeAb α) : FreeAb α :=
  FreeAb.add x (FreeAb.neg y)

/-- Basis element `single a` in `FreeAb α`. -/
noncomputable def FreeAb.single {α : Type} (a : α) : FreeAb α :=
  ⟨fun b => @ite _ (b = a) (Classical.propDecidable _) 1 0,
    ⟨[a], fun b h => by
      by_cases hba : b = a
      · subst hba; exact List.mem_cons_self
      · exfalso; exact h (by simp [hba])⟩⟩

/-- Additive homomorphism between free abelian groups. -/
structure LinMap (α β : Type) where
  toFun : FreeAb α → FreeAb β
  map_zero : toFun FreeAb.zero = FreeAb.zero
  map_add : ∀ x y, toFun (FreeAb.add x y) = FreeAb.add (toFun x) (toFun y)

/-- Additive homomorphism from a free abelian group to `Int`. -/
structure IntLinMap (α : Type) where
  toFun : FreeAb α → Int
  map_zero : toFun FreeAb.zero = 0
  map_add : ∀ x y, toFun (FreeAb.add x y) = toFun x + toFun y

/-- Composition of linear maps. -/
def LinMap.comp {α β γ : Type} (g : LinMap β γ) (f : LinMap α β) : LinMap α γ where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

/-- Identity linear map. -/
def LinMap.id (α : Type) : LinMap α α where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

/-- A chain `x : FreeAb α` is supported on a predicate `S : α → Prop`. -/
def InSub {α : Type} (S : α → Prop) (x : FreeAb α) : Prop :=
  ∀ a, x.1 a ≠ 0 → S a

/-- Non-negatively graded free augmented chain complex on basis `Basis`. -/
structure AugChainComplex (Basis : Nat → Type) where
  d : (n : Nat) → LinMap (Basis (n + 1)) (Basis n)
  d_comp_d : ∀ (n : Nat) (x : FreeAb (Basis (n + 2))),
    (d n).toFun ((d (n + 1)).toFun x) = FreeAb.zero
  aug : IntLinMap (Basis 0)
  aug_single : ∀ b : Basis 0, aug.toFun (FreeAb.single b) = 1
  aug_comp_d : ∀ x : FreeAb (Basis 1), aug.toFun ((d 0).toFun x) = 0

/-- Chain map between augmented chain complexes. -/
structure ChainMap {B₁ B₂ : Nat → Type} (C : AugChainComplex B₁) (D : AugChainComplex B₂) where
  f : (n : Nat) → LinMap (B₁ n) (B₂ n)
  comm : ∀ (n : Nat) (x : FreeAb (B₁ (n + 1))),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Augmentation preservation for a chain map. -/
def ChainMap.PreservesAug {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} (φ : ChainMap C D) : Prop :=
  ∀ x : FreeAb (B₁ 0), D.aug.toFun ((φ.f 0).toFun x) = C.aug.toFun x

/-- Composition of chain maps. -/
def ChainMap.comp {B₁ B₂ B₃ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} {E : AugChainComplex B₃}
    (ψ : ChainMap D E) (φ : ChainMap C D) : ChainMap C E where
  f n := LinMap.comp (ψ.f n) (φ.f n)
  comm n x := by
    change (E.d n).toFun ((ψ.f (n + 1)).toFun ((φ.f (n + 1)).toFun x)) =
      (ψ.f n).toFun ((φ.f n).toFun ((C.d n).toFun x))
    rw [ψ.comm, φ.comm]

/-- Identity chain map. -/
def ChainMap.id {B : Nat → Type} (C : AugChainComplex B) : ChainMap C C where
  f n := LinMap.id (B n)
  comm _ _ := rfl

/-- Chain homotopy from `φ` to `ψ` (`d H + H d = ψ - φ`). -/
structure ChainHomotopy {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} (φ ψ : ChainMap C D) where
  H : (n : Nat) → LinMap (B₁ n) (B₂ (n + 1))
  homotopy_zero : ∀ x : FreeAb (B₁ 0),
    (D.d 0).toFun ((H 0).toFun x) = FreeAb.sub ((ψ.f 0).toFun x) ((φ.f 0).toFun x)
  homotopy_succ : ∀ (n : Nat) (x : FreeAb (B₁ (n + 1))),
    FreeAb.add ((D.d (n + 1)).toFun ((H (n + 1)).toFun x))
      ((H n).toFun ((C.d n).toFun x)) =
    FreeAb.sub ((ψ.f (n + 1)).toFun x) ((φ.f (n + 1)).toFun x)

/-- Cycle predicate in degree `n` of an augmented chain complex `C`. -/
def IsCycle {B : Nat → Type} (C : AugChainComplex B) : (n : Nat) → FreeAb (B n) → Prop
  | 0, _ => True
  | n + 1, z => (C.d n).toFun z = FreeAb.zero

/-- Boundary predicate in degree `n` of an augmented chain complex `C`. -/
def IsBoundary {B : Nat → Type} (C : AugChainComplex B) (n : Nat) (z : FreeAb (B n)) : Prop :=
  ∃ w : FreeAb (B (n + 1)), (C.d n).toFun w = z

/-- Cycle subtype in degree `n`. -/
abbrev Cycle {B : Nat → Type} (C : AugChainComplex B) (n : Nat) : Type :=
  { z : FreeAb (B n) // IsCycle C n z }

/-- Homologous equivalence relation on cycles in degree `n`. -/
def Homologous {B : Nat → Type} (C : AugChainComplex B) (n : Nat) (z₁ z₂ : Cycle C n) : Prop :=
  IsBoundary C n (FreeAb.sub z₁.1 z₂.1)

/-- Degree-`n` homology group `H_n(C) = Ker(d_n) / Im(d_{n+1})`. -/
abbrev Homology {B : Nat → Type} (C : AugChainComplex B) (n : Nat) : Type :=
  Quot (Homologous C n)

/-- Zero homology class in `H_n(C)`. -/
def Homology.zero {B : Nat → Type} (C : AugChainComplex B) (n : Nat) : Homology C n :=
  Quot.mk (Homologous C n) ⟨FreeAb.zero, by cases n <;> simp [IsCycle, (C.d _).map_zero]⟩

/-- Addition of cycles. -/
def Cycle.add {B : Nat → Type} {C : AugChainComplex B} {n : Nat}
    (z₁ z₂ : Cycle C n) : Cycle C n :=
  ⟨FreeAb.add z₁.1 z₂.1, by
    cases n with
    | zero => trivial
    | succ m =>
      change (C.d m).toFun (FreeAb.add z₁.1 z₂.1) = FreeAb.zero
      rw [(C.d m).map_add, z₁.2, z₂.2]
      apply Subtype.ext; funext a; exact Int.add_zero 0⟩

/-- A chain map `φ` induces a homology group isomorphism `H_n(C) ≅ H_n(D)` in degree `n`. -/
def InducedHomologyIso {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} (φ : ChainMap C D) (n : Nat) : Prop :=
  ∃ (fwd : Homology C n → Homology D n) (bwd : Homology D n → Homology C n),
    (∀ z : Cycle C n, fwd (Quot.mk _ z) = Quot.mk _ ⟨(φ.f n).toFun z.1, by
      cases n with
      | zero => trivial
      | succ m =>
        change (D.d m).toFun ((φ.f (m + 1)).toFun z.1) = FreeAb.zero
        rw [φ.comm, z.2, (φ.f m).map_zero]⟩) ∧
    (∀ z₁ z₂ : Cycle C n,
      fwd (Quot.mk _ (Cycle.add z₁ z₂)) =
      Quot.mk _ (Cycle.add ⟨(φ.f n).toFun z₁.1, by
        cases n with
        | zero => trivial
        | succ m =>
          change (D.d m).toFun ((φ.f (m + 1)).toFun z₁.1) = FreeAb.zero
          rw [φ.comm, z₁.2, (φ.f m).map_zero]⟩
        ⟨(φ.f n).toFun z₂.1, by
        cases n with
        | zero => trivial
        | succ m =>
          change (D.d m).toFun ((φ.f (m + 1)).toFun z₂.1) = FreeAb.zero
          rw [φ.comm, z₂.2, (φ.f m).map_zero]⟩)) ∧
    (∀ h : Homology C n, bwd (fwd h) = h) ∧
    (∀ h : Homology D n, fwd (bwd h) = h)

/-- Acyclicity of a graded predicate `M` inside `D` (vanishing reduced homology `H̃_*(M) = 0`). -/
def IsAcyclicPred {B : Nat → Type} (D : AugChainComplex B)
    (M : (k : Nat) → B k → Prop) : Prop :=
  (∃ y : FreeAb (B 0), InSub (M 0) y ∧ D.aug.toFun y = 1) ∧
  (∀ z : FreeAb (B 0), InSub (M 0) z → D.aug.toFun z = 0 →
    ∃ y : FreeAb (B 1), InSub (M 1) y ∧ (D.d 0).toFun y = z) ∧
  (∀ (n : Nat) (z : FreeAb (B (n + 1))), InSub (M (n + 1)) z →
    (D.d n).toFun z = FreeAb.zero →
    ∃ y : FreeAb (B (n + 2)), InSub (M (n + 2)) y ∧ (D.d (n + 1)).toFun y = z)

/-- An acyclic carrier from `C` to `D`. -/
structure AcyclicCarrier {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) where
  carrier : (n : Nat) → B₁ n → (k : Nat) → B₂ k → Prop
  acyclic : ∀ (n : Nat) (b : B₁ n), IsAcyclicPred D (carrier n b)
  monotone : ∀ (n : Nat) (b : B₁ (n + 1)) (b' : B₁ n),
    ((C.d n).toFun (FreeAb.single b)).1 b' ≠ 0 →
    ∀ (k : Nat) (d : B₂ k), carrier n b' k d → carrier (n + 1) b k d

/-- A chain map `φ : C → D` is carried by `K`. -/
def ChainMap.CarriedBy {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} (K : AcyclicCarrier C D) (φ : ChainMap C D) : Prop :=
  ∀ (n : Nat) (b : B₁ n), InSub (K.carrier n b n) ((φ.f n).toFun (FreeAb.single b))

/-- A chain homotopy `H` is carried by `K`. -/
def ChainHomotopy.CarriedBy {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁}
    {D : AugChainComplex B₂} {φ ψ : ChainMap C D}
    (K : AcyclicCarrier C D) (ht : ChainHomotopy φ ψ) : Prop :=
  ∀ (n : Nat) (b : B₁ n),
    InSub (K.carrier n b (n + 1)) ((ht.H n).toFun (FreeAb.single b))

/-- A polycomplex `P` (functor from a small thin groupoid to convex polytopes):
    graded polytopes `Cell n`, thin-groupoid affine isomorphism equivalence relation `Iso`
    with functorial orientation transport `isoSign` (encoding no non-trivial automorphisms),
    face partial order `FaceLe` compatible with `Iso`, and `Iso`-equivariant boundary
    operator `bdry` on oriented cells with `bdry² = 0` and `aug ∘ bdry = 0`. -/
structure Polycomplex where
  Cell : Nat → Type
  Iso : {n : Nat} → Cell n → Cell n → Prop
  iso_refl : ∀ {n} (x : Cell n), Iso x x
  iso_symm : ∀ {n} {x y : Cell n}, Iso x y → Iso y x
  iso_trans : ∀ {n} {x y z : Cell n}, Iso x y → Iso y z → Iso x z
  isoSign : {n : Nat} → (x y : Cell n) → Iso x y → Bool
  isoSign_zero : ∀ (x y : Cell 0) (h : Iso x y), isoSign x y h = false
  isoSign_refl : ∀ {n} (x : Cell n), isoSign x x (iso_refl x) = false
  isoSign_trans : ∀ {n} {x y z : Cell n} (hxy : Iso x y) (hyz : Iso y z),
    isoSign x z (iso_trans hxy hyz) = xor (isoSign x y hxy) (isoSign y z hyz)
  FaceLe : (Σ n : Nat, Cell n) → (Σ m : Nat, Cell m) → Prop
  face_refl : ∀ c, FaceLe c c
  face_trans : ∀ {a b c}, FaceLe a b → FaceLe b c → FaceLe a c
  face_iso : ∀ {n m} {x x' : Cell n} {y y' : Cell m},
    Iso x x' → Iso y y' → FaceLe ⟨n, x⟩ ⟨m, y⟩ → FaceLe ⟨n, x'⟩ ⟨m, y'⟩
  bdry : (n : Nat) → Cell (n + 1) → FreeAb (Cell n × Bool)
  bdry_face : ∀ (n : Nat) (x : Cell (n + 1)) (y : Cell n) (b : Bool),
    (bdry n x).1 (y, b) ≠ 0 → FaceLe ⟨n, y⟩ ⟨n + 1, x⟩
  bdry_iso : ∀ (n : Nat) (x y : Cell (n + 1)) (h : Iso x y),
    ∀ (f : Cell n × Bool → Int),
      (∀ (u v : Cell n) (huv : Iso u v) (b : Bool),
        f (v, xor b (isoSign u v huv)) = f (u, b)) →
      (∀ (u : Cell n) (b : Bool), f (u, !b) = -f (u, b)) →
      ∀ (s : List (Cell n × Bool)),
        (∀ p, (bdry n x).1 p ≠ 0 → p ∈ s) →
        (∀ p, (bdry n y).1 p ≠ 0 → p ∈ s) →
        s.Nodup →
        (s.foldl (fun acc p => acc + (bdry n y).1 p * f p) 0) =
        (if isoSign x y h then -1 else 1) *
          (s.foldl (fun acc p => acc + (bdry n x).1 p * f p) 0)
  bdry_sq : ∀ (n : Nat) (x : Cell (n + 2)) (f : Cell n × Bool → Int),
      (∀ (u v : Cell n) (huv : Iso u v) (b : Bool),
        f (v, xor b (isoSign u v huv)) = f (u, b)) →
      (∀ (u : Cell n) (b : Bool), f (u, !b) = -f (u, b)) →
      ∀ (sx : List (Cell (n + 1) × Bool)) (sy : List (Cell n × Bool)),
        (∀ p, (bdry (n + 1) x).1 p ≠ 0 → p ∈ sx) → sx.Nodup →
        (∀ p ∈ sx, ∀ q, (bdry n p.1).1 q ≠ 0 → q ∈ sy) → sy.Nodup →
        sx.foldl (fun acc p => acc + (bdry (n + 1) x).1 p *
          (if p.2 then -1 else 1) *
          (sy.foldl (fun acc2 q => acc2 + (bdry n p.1).1 q * f q) 0)) 0 = 0
  bdry_aug : ∀ (x : Cell 1) (s : List (Cell 0 × Bool)),
      (∀ p, (bdry 0 x).1 p ≠ 0 → p ∈ s) → s.Nodup →
      s.foldl (fun acc p => acc + (bdry 0 x).1 p * (if p.2 then -1 else 1)) 0 = 0

/-- Oriented `n`-dimensional polytopes `P_n` of `P`. -/
abbrev OrientedCell (P : Polycomplex) (n : Nat) : Type :=
  P.Cell n × Bool

/-- Orientation-reversing involution `¬` on `P_n`. -/
def negOrient {P : Polycomplex} {n : Nat} (p : OrientedCell P n) : OrientedCell P n :=
  (p.1, !p.2)

/-- Isomorphism classes of `n`-polytopes in `P`. -/
abbrev CellClass (P : Polycomplex) (n : Nat) : Type :=
  Quot (@Polycomplex.Iso P n)

/-- Quotient relation on `FreeAb (OrientedCell P n)` generated by `¬X ~ -X` and `X ~ f(X)`. -/
inductive PolyRel (P : Polycomplex) (n : Nat) :
    FreeAb (OrientedCell P n) → FreeAb (OrientedCell P n) → Prop
  | refl (x) : PolyRel P n x x
  | symm {x y} : PolyRel P n x y → PolyRel P n y x
  | trans {x y z} : PolyRel P n x y → PolyRel P n y z → PolyRel P n x z
  | add_congr {x₁ x₂ y₁ y₂} :
      PolyRel P n x₁ x₂ → PolyRel P n y₁ y₂ →
      PolyRel P n (FreeAb.add x₁ y₁) (FreeAb.add x₂ y₂)
  | neg_orient (p : OrientedCell P n) :
      PolyRel P n (FreeAb.single (negOrient p)) (FreeAb.neg (FreeAb.single p))
  | iso_ident (x y : P.Cell n) (h : P.Iso x y) (b : Bool) :
      PolyRel P n (FreeAb.single (x, b)) (FreeAb.single (y, xor b (P.isoSign x y h)))

/-- The quotient polyhedral chain group `C_n(P) = FreeAb(P_n) / ~`. -/
abbrev PolyQuot (P : Polycomplex) (n : Nat) : Type :=
  Quot (PolyRel P n)

/-- Induced face partial order on isomorphism classes of cells of `P`. -/
def ClassFaceLe (P : Polycomplex) (c₁ : Σ n : Nat, CellClass P n)
    (c₂ : Σ m : Nat, CellClass P m) : Prop :=
  ∃ (x : P.Cell c₁.1) (y : P.Cell c₂.1),
    Quot.mk _ x = c₁.2 ∧ Quot.mk _ y = c₂.2 ∧ P.FaceLe ⟨c₁.1, x⟩ ⟨c₂.1, y⟩

/-- A polyhedral chain complex associated to `P` on the basis `CellClass P`,
    together with a quotient isomorphism `PolyQuot P n ≅ FreeAb (CellClass P n)`. -/
structure PolyChainComplex (P : Polycomplex) where
  chain : AugChainComplex (CellClass P)
  quotToChain : ∀ n, PolyQuot P n → FreeAb (CellClass P n)
  chainToQuot : ∀ n, FreeAb (CellClass P n) → PolyQuot P n
  left_inv : ∀ n q, chainToQuot n (quotToChain n q) = q
  right_inv : ∀ n x, quotToChain n (chainToQuot n x) = x
  map_add : ∀ n x y,
    quotToChain n (Quot.mk _ (FreeAb.add x y)) =
    FreeAb.add (quotToChain n (Quot.mk _ x)) (quotToChain n (Quot.mk _ y))
  d_compat : ∀ n (x : P.Cell (n + 1)),
    (chain.d n).toFun (quotToChain (n + 1) (Quot.mk _ (FreeAb.single (x, false)))) =
    quotToChain n (Quot.mk _ (P.bdry n x))
  d_face : ∀ (n : Nat) (c : CellClass P (n + 1)) (c' : CellClass P n),
    ((chain.d n).toFun (FreeAb.single c)).1 c' ≠ 0 →
    ClassFaceLe P ⟨n, c'⟩ ⟨n + 1, c⟩

/-- A subdivision `P'` of a polycomplex `P`, with minimal-carrier map `carr`,
    acyclic closed-cell carriers in `P` and subdivided-cell carriers in `P'`,
    and the subdivision chain map `sd`. -/
structure Subdivision (P P' : Polycomplex)
    (CP : PolyChainComplex P) (CP' : PolyChainComplex P') where
  carr : (n : Nat) → CellClass P' n → Σ m : Nat, CellClass P m
  carr_monotone : ∀ (n : Nat) (c' : CellClass P' (n + 1)) (d' : CellClass P' n),
    ClassFaceLe P' ⟨n, d'⟩ ⟨n + 1, c'⟩ →
    ClassFaceLe P (carr n d') (carr (n + 1) c')
  closedCellAcyclic : ∀ (m : Nat) (c : CellClass P m),
    IsAcyclicPred CP.chain (fun k b => ClassFaceLe P ⟨k, b⟩ ⟨m, c⟩)
  subdivCellAcyclic : ∀ (m : Nat) (c : CellClass P m),
    IsAcyclicPred CP'.chain (fun k b => ClassFaceLe P (carr k b) ⟨m, c⟩)
  sd : ChainMap CP.chain CP'.chain
  sd_aug : sd.PreservesAug
  sd_carried : ∀ (m : Nat) (c : CellClass P m),
    InSub (fun b => ClassFaceLe P (carr m b) ⟨m, c⟩) ((sd.f m).toFun (FreeAb.single c))

/-- Main Theorem (MO 414412):
    (1) Every polycomplex `P` admits a polyhedral chain complex `PolyChainComplex P`
        identifying `FreeAb (OrientedCell P n) / (~)` with `FreeAb (CellClass P n)`.
    (2) General Acyclic Carrier Theorem: existence and uniqueness up to chain homotopy.
    (3) Subdivision Invariance: for any subdivision `Subdivision P P' CP CP'`, `sd` is
        a chain homotopy equivalence inducing homology isomorphisms `H_n(P) ≅ H_n(P')`
        in every degree `n`.
    (4) Non-Degenerate Witness: concrete `P`, `P'`, and `Subdivision P P' CP CP'` with
        a non-trivial thin-groupoid gluing and non-trivial `H_0` and `H_1` on both `P`
        and `P'`. -/
theorem main :
    (∀ P : Polycomplex, Nonempty (PolyChainComplex P)) ∧
    (∀ {B₁ B₂ : Nat → Type} (C : AugChainComplex B₁) (D : AugChainComplex B₂)
      (K : AcyclicCarrier C D),
      (∃ φ : ChainMap C D, φ.PreservesAug ∧ φ.CarriedBy K) ∧
      (∀ (φ ψ : ChainMap C D),
        φ.PreservesAug → ψ.PreservesAug → φ.CarriedBy K → ψ.CarriedBy K →
        ∃ ht : ChainHomotopy φ ψ, ht.CarriedBy K)) ∧
    (∀ (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
      (S : Subdivision P P' CP CP'),
      ∃ φ : ChainMap CP'.chain CP.chain,
        φ.PreservesAug ∧
        Nonempty (ChainHomotopy (ChainMap.id CP.chain) (ChainMap.comp φ S.sd)) ∧
        Nonempty (ChainHomotopy (ChainMap.id CP'.chain) (ChainMap.comp S.sd φ)) ∧
        ∀ n : Nat, InducedHomologyIso S.sd n) ∧
    (∃ (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
      (S : Subdivision P P' CP CP'),
      (∃ x y : P.Cell 0, x ≠ y ∧ P.Iso x y) ∧
      (∃ z0 : Cycle CP.chain 0,
        Quot.mk (Homologous CP.chain 0) z0 ≠ Homology.zero CP.chain 0 ∧
        Quot.mk (Homologous CP'.chain 0) ⟨(S.sd.f 0).toFun z0.1, trivial⟩ ≠
          Homology.zero CP'.chain 0) ∧
      (∃ z1 : Cycle CP.chain 1,
        Quot.mk (Homologous CP.chain 1) z1 ≠ Homology.zero CP.chain 1 ∧
        Quot.mk (Homologous CP'.chain 1)
          ⟨(S.sd.f 1).toFun z1.1, by
            change (CP'.chain.d 0).toFun ((S.sd.f 1).toFun z1.1) = FreeAb.zero
            rw [S.sd.comm, z1.2, (S.sd.f 0).map_zero]⟩ ≠
          Homology.zero CP'.chain 1) ∧
      ∀ n : Nat, InducedHomologyIso S.sd n) := by
  sorry

end OMA.S_mo_414412
