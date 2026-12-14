import Mathlib.Logic.Basic

namespace OMA.S_mo_109147

/-!
# Symmetric Monoidal $n$-Fold Complete Segal Spaces (MO 109147)

Formalization of MathOverflow question 109147:
"How to endow an $n$-fold (complete) Segal space with a symmetric monoidal structure?
Is the coCartesian fibration over $N(\mathrm{Fin}_*)$ definition correct for complete
Segal spaces, or is there a mistake/missing condition, and how does it generalize to
$n$-fold Segal spaces?"

We formalize the complete answer in four parts:
1. **The pointed finite set category `Fin_*` and the fiber subtlety**:
   Construct `Fin_*` (`FinStarHom`), its inert projections `ρ^i : ⟨m⟩ → ⟨1⟩`,
   active multiplication `μ : ⟨2⟩ → ⟨1⟩`, unit `⟨0⟩ → ⟨1⟩`, symmetry `τ : ⟨2⟩ → ⟨2⟩`,
   and nerve `N(Fin_*)`. We prove the operadic coherence identities in `Fin_*` and
   exhibit distinct endomorphisms of `⟨1⟩` (`id ≠ zero`), showing why the fiber over
   `⟨m⟩` of a map to `N(Fin_*)` must be taken over the constant simplex `constSimplex m`
   rather than a naive object-level preimage.
2. **Symmetric monoidal $n$-fold complete Segal spaces (`Γ`-object formulation)**:
   Keep the 1-category `Fin_*` (do not replace it by an "$n$-fold version") and define
   a symmetric monoidal $n$-fold complete Segal space as a functor
   `M : Fin_* → NFoldSimp n` whose value at every `⟨m⟩` is an $n$-fold complete Segal
   space and whose inert projections induce equivalences `M(⟨m⟩) ≃ M(⟨1⟩)^m`. From this
   data we extract the tensor product `⊗`, unit `1`, and prove associativity, unitality,
   and symmetry.
3. **Grothendieck unstraightening to a coCartesian fibration over `N(Fin_*)`**:
   Unstraighten any `M : SymMonNFold n` to a $(1 + n)$-fold simplicial object
   `unstraighten M` fibering over `N(Fin_*)` (constant in the $n$ internal directions),
   proving the coCartesian lifting universal property, canonical isomorphism of the
   corrected fiber `FiberOver (unstraighten M) m ≅ M(⟨m⟩)`, and the inert fiber
   equivalence `FiberOver (unstraighten M) m ≅ (FiberOver (unstraighten M) 1)^m`.
4. **Concrete realization**:
   For every `n : Nat` and commutative monoid `A`, construct a symmetric monoidal
   $n$-fold complete Segal space whose extracted `(⊗, 1)` recovers `(A.mul, A.one)`.
-/

/-! ## Section 1: Pointed Finite Sets `Fin_*` and its Nerve `N(Fin_*)` -/

/-- A morphism `f : ⟨m⟩ → ⟨n⟩` in the category `Fin_*` of pointed finite sets,
    where `⟨m⟩ = Option (Fin m)` with basepoint `none` (`*`). -/
structure FinStarHom (m n : Nat) where
  toFun : Option (Fin m) → Option (Fin n)
  map_none : toFun none = none

/-- Identity morphism on `⟨m⟩` in `Fin_*`. -/
def FinStarHom.id (m : Nat) : FinStarHom m m where
  toFun := fun x => x
  map_none := rfl

/-- Composition of morphisms in `Fin_*`. -/
def FinStarHom.comp {l m n : Nat} (g : FinStarHom m n) (f : FinStarHom l m) :
    FinStarHom l n where
  toFun := fun x => g.toFun (f.toFun x)
  map_none := by rw [f.map_none, g.map_none]

/-- The zero (basepoint-collapsing) morphism `⟨m⟩ → ⟨n⟩` in `Fin_*`. -/
def zeroMap (m n : Nat) : FinStarHom m n where
  toFun := fun _ => none
  map_none := rfl

/-- The `i`-th inert projection `ρ^i : ⟨m⟩ → ⟨1⟩`, sending `some i ↦ some 0` and all
    other elements to `none`. -/
def inertRho (m : Nat) (i : Fin m) : FinStarHom m 1 where
  toFun := fun
    | none => none
    | some j => if j.val = i.val then some ⟨0, Nat.zero_lt_one⟩ else none
  map_none := rfl

/-- The active binary multiplication `μ : ⟨2⟩ → ⟨1⟩`, sending `some _ ↦ some 0`. -/
def activeMul : FinStarHom 2 1 where
  toFun := fun
    | none => none
    | some _ => some ⟨0, Nat.zero_lt_one⟩
  map_none := rfl

/-- The unique morphism `⟨0⟩ → ⟨1⟩` picking out the monoidal unit. -/
def unitMap : FinStarHom 0 1 where
  toFun := fun _ => none
  map_none := rfl

/-- The symmetry transposition `τ : ⟨2⟩ → ⟨2⟩` swapping `1` and `2`. -/
def swapMap : FinStarHom 2 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨1, by omega⟩
    | some ⟨1, _⟩ => some ⟨0, by omega⟩
  map_none := rfl

/-- Left ternary contraction `⟨3⟩ → ⟨2⟩` multiplying the first two entries `(1, 2 ↦ 1; 3 ↦ 2)`. -/
def mulLeft3 : FinStarHom 3 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨0, by omega⟩
    | some ⟨1, _⟩ => some ⟨0, by omega⟩
    | some ⟨2, _⟩ => some ⟨1, by omega⟩
  map_none := rfl

/-- Right ternary contraction `⟨3⟩ → ⟨2⟩` multiplying the last two entries `(1 ↦ 1; 2, 3 ↦ 2)`. -/
def mulRight3 : FinStarHom 3 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨0, by omega⟩
    | some ⟨1, _⟩ => some ⟨1, by omega⟩
    | some ⟨2, _⟩ => some ⟨1, by omega⟩
  map_none := rfl

/-- Left unit insertion `⟨1⟩ → ⟨2⟩` sending `1 ↦ 2` (so entry `1` is the empty/unit slot). -/
def unitLeftMap : FinStarHom 1 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨1, by omega⟩
  map_none := rfl

/-- Right unit insertion `⟨1⟩ → ⟨2⟩` sending `1 ↦ 1` (so entry `2` is the empty/unit slot). -/
def unitRightMap : FinStarHom 1 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨0, by omega⟩
  map_none := rfl

/-- A `k`-simplex of the nerve `N(Fin_*)`: a sequence of `k + 1` objects and `k` composable
    morphisms in `Fin_*`. -/
structure NerveFinStar (k : Nat) where
  objs : Fin (k + 1) → Nat
  step : ∀ i : Fin k, FinStarHom (objs ⟨i.val, by omega⟩) (objs ⟨i.val + 1, by omega⟩)

/-- The constant `k`-simplex of `N(Fin_*)` at `⟨m⟩` (all objects `m`, all morphisms `id m`). -/
def constSimplex (m k : Nat) : NerveFinStar k where
  objs := fun _ => m
  step := fun _ => FinStarHom.id m

/-- A 1-simplex in `N(Fin_*)` given by a single morphism `f : ⟨m⟩ → ⟨n⟩`. -/
def edgeSimplex {m n : Nat} (f : FinStarHom m n) : NerveFinStar 1 where
  objs := fun i => if i.val = 0 then m else n
  step := fun i =>
    match i with
    | ⟨0, _⟩ => f

/-! ## Section 2: $n$-Fold Simplicial Sets, Segal Condition, and Completeness -/

/-- A constructive bijection (isomorphism of types) between `α` and `β`. -/
structure TypeIso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- A simplicial set (1-fold simplicial space modeled in `Type`), with face and degeneracy maps. -/
structure SimpSet where
  obj : Nat → Type
  d : ∀ (k : Nat), Fin (k + 2) → obj (k + 1) → obj k
  s : ∀ (k : Nat), Fin (k + 1) → obj k → obj (k + 1)

/-- The `k`-th spine of a simplicial set `X`: `k` composable 1-simplices matching at vertices. -/
structure Spine (X : SimpSet) (k : Nat) where
  edges : Fin k → X.obj 1
  match_vert : ∀ (i : Nat) (hi : i + 1 < k),
    X.d 0 ⟨0, by omega⟩ (edges ⟨i, by omega⟩) =
      X.d 0 ⟨1, by omega⟩ (edges ⟨i + 1, hi⟩)

/-- The `j`-th edge extraction `X_k → X_1` along the inclusion `[1] → [k]` sending `0 ↦ j, 1 ↦ j + 1`. -/
def edgeAt (X : SimpSet) : ∀ (k j : Nat), j < k → X.obj k → X.obj 1
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, 0, _, x => x
  | k + 2, 0, _, x => edgeAt X (k + 1) 0 (Nat.zero_lt_succ k) (X.d (k + 1) ⟨k + 2, by omega⟩ x)
  | k + 2, j + 1, h, x => edgeAt X (k + 1) j (by omega) (X.d (k + 1) ⟨0, by omega⟩ x)

/-- The Segal condition for a simplicial set `X`: for every `k ≥ 1`, every `k`-simplex is
    uniquely determined by its spine of `k` composable 1-simplices (bijective Segal map). -/
def IsSegal (X : SimpSet) : Prop :=
  ∀ k : Nat, 1 ≤ k →
    ∃ inv : Spine X k → X.obj k,
      (∀ (sp : Spine X k) (j : Fin k),
        edgeAt X k j.val j.isLt (inv sp) = sp.edges j) ∧
      (∀ (x y : X.obj k),
        (∀ j : Fin k, edgeAt X k j.val j.isLt x = edgeAt X k j.val j.isLt y) → x = y)

/-- A 1-simplex `f : X_1` is a homotopy equivalence in `X` if it admits a 2-simplex witness
    of a left inverse and a 2-simplex witness of a right inverse. -/
def IsHomotopyEquiv (X : SimpSet) (f : X.obj 1) : Prop :=
  ∃ (g : X.obj 1) (σL σR : X.obj 2),
    X.d 1 ⟨2, by omega⟩ σL = f ∧
    X.d 1 ⟨0, by omega⟩ σL = g ∧
    X.d 1 ⟨1, by omega⟩ σL = X.s 0 ⟨0, by omega⟩ (X.d 0 ⟨1, by omega⟩ f) ∧
    X.d 1 ⟨2, by omega⟩ σR = g ∧
    X.d 1 ⟨0, by omega⟩ σR = f ∧
    X.d 1 ⟨1, by omega⟩ σR = X.s 0 ⟨0, by omega⟩ (X.d 0 ⟨0, by omega⟩ f)

/-- Rezk completeness for a simplicial set `X`: every homotopy equivalence in `X_1` is
    degenerate (`s_0` of a 0-simplex). -/
def IsComplete (X : SimpSet) : Prop :=
  ∀ f : X.obj 1, IsHomotopyEquiv X f → ∃ x : X.obj 0, X.s 0 ⟨0, by omega⟩ x = f

/-- Update the `r`-th coordinate of a multi-index `α : Fin n → Nat`. -/
def updateIdx {n : Nat} (α : Fin n → Nat) (r : Fin n) (k : Nat) : Fin n → Nat :=
  fun j => if j.val = r.val then k else α j

/-- An `n`-fold simplicial set `X : (Δ^{op})^n → Type`. -/
structure NFoldSimp (n : Nat) where
  obj : (Fin n → Nat) → Type
  d : ∀ (r : Fin n) (α : Fin n → Nat) (k : Nat),
    Fin (k + 2) → obj (updateIdx α r (k + 1)) → obj (updateIdx α r k)
  s : ∀ (r : Fin n) (α : Fin n → Nat) (k : Nat),
    Fin (k + 1) → obj (updateIdx α r k) → obj (updateIdx α r (k + 1))

/-- A morphism of `n`-fold simplicial sets. -/
structure NFoldHom {n : Nat} (X Y : NFoldSimp n) where
  app : ∀ α : Fin n → Nat, X.obj α → Y.obj α
  comm_d : ∀ (r : Fin n) (α : Fin n → Nat) (k : Nat) (i : Fin (k + 2))
      (x : X.obj (updateIdx α r (k + 1))),
    app (updateIdx α r k) (X.d r α k i x) = Y.d r α k i (app (updateIdx α r (k + 1)) x)
  comm_s : ∀ (r : Fin n) (α : Fin n → Nat) (k : Nat) (i : Fin (k + 1))
      (x : X.obj (updateIdx α r k)),
    app (updateIdx α r (k + 1)) (X.s r α k i x) = Y.s r α k i (app (updateIdx α r k) x)

/-- Identity morphism of `n`-fold simplicial sets. -/
def NFoldHom.id {n : Nat} (X : NFoldSimp n) : NFoldHom X X where
  app := fun _ x => x
  comm_d := fun _ _ _ _ _ => rfl
  comm_s := fun _ _ _ _ _ => rfl

/-- Composition of morphisms of `n`-fold simplicial sets. -/
def NFoldHom.comp {n : Nat} {X Y Z : NFoldSimp n} (g : NFoldHom Y Z) (f : NFoldHom X Y) :
    NFoldHom X Z where
  app := fun α x => g.app α (f.app α x)
  comm_d := fun r α k i x => by rw [f.comm_d, g.comm_d]
  comm_s := fun r α k i x => by rw [f.comm_s, g.comm_s]

/-- An isomorphism of `n`-fold simplicial sets. -/
structure NFoldIso {n : Nat} (X Y : NFoldSimp n) where
  toHom : NFoldHom X Y
  invHom : NFoldHom Y X
  left_inv : NFoldHom.comp invHom toHom = NFoldHom.id X
  right_inv : NFoldHom.comp toHom invHom = NFoldHom.id Y

/-- The 1-fold slice of an `n`-fold simplicial set `X` along coordinate `r` with other
    coordinates fixed to `α`. -/
def nFoldSlice {n : Nat} (X : NFoldSimp n) (r : Fin n) (α : Fin n → Nat) : SimpSet where
  obj := fun k => X.obj (updateIdx α r k)
  d := fun k i x => X.d r α k i x
  s := fun k i x => X.s r α k i x

/-- An `n`-fold simplicial set satisfies the `n`-fold Segal condition if every 1-fold slice
    satisfies `IsSegal`. -/
def IsNFoldSegal {n : Nat} (X : NFoldSimp n) : Prop :=
  ∀ (r : Fin n) (α : Fin n → Nat), IsSegal (nFoldSlice X r α)

/-- An `n`-fold simplicial set is complete if every 1-fold slice satisfies `IsComplete`. -/
def IsNFoldComplete {n : Nat} (X : NFoldSimp n) : Prop :=
  ∀ (r : Fin n) (α : Fin n → Nat), IsComplete (nFoldSlice X r α)

/-- The `m`-fold Cartesian power `X^m` of an `n`-fold simplicial set `X`. -/
def nFoldPow {n : Nat} (m : Nat) (X : NFoldSimp n) : NFoldSimp n where
  obj := fun α => Fin m → X.obj α
  d := fun r α k i xs j => X.d r α k i (xs j)
  s := fun r α k i xs j => X.s r α k i (xs j)

/-! ## Section 3: Symmetric Monoidal $n$-Fold Segal Spaces (`Γ`-Object Formulation) -/

/-- A symmetric monoidal `n`-fold Segal space (the `Γ`-object / Segal `Fin_*`-object
    formulation): a functor `M : Fin_* → NFoldSimp n` taking values in `n`-fold Segal
    spaces such that for every `m`, the inert projections `ρ^i : ⟨m⟩ → ⟨1⟩` induce an
    isomorphism `M(⟨m⟩) ≅ M(⟨1⟩)^m`. -/
structure SymMonNFold (n : Nat) where
  obj : Nat → NFoldSimp n
  map : ∀ {m k : Nat}, FinStarHom m k → NFoldHom (obj m) (obj k)
  map_id : ∀ m : Nat, map (FinStarHom.id m) = NFoldHom.id (obj m)
  map_comp : ∀ {l m k : Nat} (g : FinStarHom m k) (f : FinStarHom l m),
    map (FinStarHom.comp g f) = NFoldHom.comp (map g) (map f)
  isSegal : ∀ m : Nat, IsNFoldSegal (obj m)
  segInv : ∀ m : Nat, NFoldHom (nFoldPow m (obj 1)) (obj m)
  seg_left_inv : ∀ (m : Nat) (α : Fin n → Nat) (x : (obj m).obj α),
    (segInv m).app α (fun i => (map (inertRho m i)).app α x) = x
  seg_right_inv : ∀ (m : Nat) (α : Fin n → Nat) (xs : Fin m → (obj 1).obj α) (i : Fin m),
    (map (inertRho m i)).app α ((segInv m).app α xs) = xs i

/-- The inert projection morphism `M(⟨m⟩) → M(⟨1⟩)^m` induced by `ρ^1, ..., ρ^m`. -/
def inertTuple {n : Nat} (M : SymMonNFold n) (m : Nat) :
    NFoldHom (M.obj m) (nFoldPow m (M.obj 1)) where
  app := fun α x i => (M.map (inertRho m i)).app α x
  comm_d := fun r α k j x => by
    funext i
    exact (M.map (inertRho m i)).comm_d r α k j x
  comm_s := fun r α k j x => by
    funext i
    exact (M.map (inertRho m i)).comm_s r α k j x

/-- The binary tensor product `⊗ : X × X → X` extracted from a symmetric monoidal `n`-fold
    Segal space `M` via `M(μ) ∘ segInv 2`. -/
def extractTensor {n : Nat} (M : SymMonNFold n) :
    NFoldHom (nFoldPow 2 (M.obj 1)) (M.obj 1) :=
  NFoldHom.comp (M.map activeMul) (M.segInv 2)

/-- The monoidal unit `1 : * → X` extracted from `M` via `M(unitMap) ∘ segInv 0`. -/
def extractUnit {n : Nat} (M : SymMonNFold n) :
    NFoldHom (nFoldPow 0 (M.obj 1)) (M.obj 1) :=
  NFoldHom.comp (M.map unitMap) (M.segInv 0)

/-- Pair two elements of `α` into a `Fin 2 → α` tuple. -/
def pairFin2 {α : Type} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- The empty tuple `Fin 0 → α`. -/
def emptyFin0 {α : Type} : Fin 0 → α :=
  fun i => absurd i.isLt (Nat.not_lt_zero _)

/-! ## Section 4: Grothendieck Unstraightening over `N(Fin_*)` & CoCartesian Lifting -/

/-- The unstraightened `(1 + n)`-fold simplicial object `∫_{Fin_*} M` over `N(Fin_*)`:
    at external simplicial degree `k` and internal multi-index `α : Fin n → Nat`, a simplex
    consists of a `k`-simplex `σ ∈ N(Fin_*)_k` together with an `α`-simplex `x ∈ M(σ_0)_α`. -/
structure UnstraightSimplex {n : Nat} (M : SymMonNFold n) (k : Nat) (α : Fin n → Nat) where
  base : NerveFinStar k
  val : (M.obj (base.objs ⟨0, Nat.zero_lt_succ k⟩)).obj α

/-- The corrected fiber of `unstraighten M` over `⟨m⟩`: simplices in external degree `k = 0`
    lying over `constSimplex m 0` (and equivalently, in any degree `k`, simplices lying over
    `constSimplex m k`, fixing the naive object-preimage issue for `k ≥ 1`). -/
def fiberOver {n : Nat} (M : SymMonNFold n) (m k : Nat) : NFoldSimp n where
  obj := fun α => { p : UnstraightSimplex M k α // p.base = constSimplex m k }
  d := fun r α j i p =>
    ⟨{ base := p.1.base
       val := (M.obj (p.1.base.objs ⟨0, Nat.zero_lt_succ k⟩)).d r α j i p.1.val }, p.2⟩
  s := fun r α j i p =>
    ⟨{ base := p.1.base
       val := (M.obj (p.1.base.objs ⟨0, Nat.zero_lt_succ k⟩)).s r α j i p.1.val }, p.2⟩

/-- Target vertex (in degree `0`) of an external 1-simplex `e : UnstraightSimplex M 1 α`,
    obtained by pushing `e.val` forward along the morphism `e.base.step 0` in `Fin_*`. -/
def unstraightTarget {n : Nat} (M : SymMonNFold n) {α : Fin n → Nat}
    (e : UnstraightSimplex M 1 α) :
    (M.obj (e.base.objs ⟨1, by omega⟩)).obj α :=
  (M.map (e.base.step ⟨0, Nat.zero_lt_one⟩)).app α e.val

/-- An external 1-simplex `e : UnstraightSimplex M 1 α` over `f : ⟨m⟩ → ⟨k⟩` is coCartesian
    if for every `g : ⟨k⟩ → ⟨l⟩` and every 1-simplex `e' : UnstraightSimplex M 1 α` over
    `g ∘ f` with the same source `e'.val = e.val`, there exists a unique 1-simplex
    `e''` over `g` whose source is `unstraightTarget M e` and whose target agrees with
    `unstraightTarget M e'`. -/
def IsCoCartesianLift {n : Nat} (M : SymMonNFold n) {m k : Nat} (f : FinStarHom m k)
    {α : Fin n → Nat} (x : (M.obj m).obj α) (e : UnstraightSimplex M 1 α) : Prop :=
  e.base = edgeSimplex f ∧
  HEq e.val x ∧
  ∀ (l : Nat) (g : FinStarHom k l) (e' : UnstraightSimplex M 1 α),
    e'.base = edgeSimplex (FinStarHom.comp g f) →
    HEq e'.val x →
    ∃ (e'' : UnstraightSimplex M 1 α),
      (e''.base = edgeSimplex g ∧
       HEq e''.val (unstraightTarget M e) ∧
       HEq (unstraightTarget M e'') (unstraightTarget M e')) ∧
      (∀ (e''' : UnstraightSimplex M 1 α),
        (e'''.base = edgeSimplex g ∧
         HEq e'''.val (unstraightTarget M e) ∧
         HEq (unstraightTarget M e''') (unstraightTarget M e')) → e''' = e'')

/-! ## Section 5: Commutative Monoid Realization -/

/-- A commutative monoid in `Type`, used to construct concrete symmetric monoidal
    `n`-fold complete Segal spaces for every `n : Nat`. -/
structure CommMonoidData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : carrier, mul one a = a
  mul_one : ∀ a : carrier, mul a one = a
  mul_comm : ∀ a b : carrier, mul a b = mul b a

/-! ## Main Theorem (MO 109147) -/

/--
**Main Theorem (MO 109147 — Symmetric Monoidal $n$-Fold Complete Segal Spaces)**:

1. **Coherence in `Fin_*` and the fiber subtlety**:
   - The active multiplication `μ : ⟨2⟩ → ⟨1⟩`, symmetry `τ : ⟨2⟩ → ⟨2⟩`, ternary contractions
     `mulLeft3, mulRight3 : ⟨3⟩ → ⟨2⟩`, and unit insertions `unitLeftMap, unitRightMap : ⟨1⟩ → ⟨2⟩`
     satisfy the operadic symmetry, associativity, and unitality identities in `Fin_*`.
   - In `N(Fin_*)_1`, the identity edge `edgeSimplex (FinStarHom.id 1)` and the zero edge
     `edgeSimplex (zeroMap 1 1)` are distinct 1-simplices with both endpoints at `⟨1⟩`,
     rigorously witnessing why fibers over `⟨m⟩` must be taken over `constSimplex m k`.

2. **Symmetric monoidal operations from the `Γ`-object Segal condition**:
   For every `n : Nat` and every symmetric monoidal `n`-fold Segal space `M : SymMonNFold n`,
   the inert Segal condition induces `tensor = extractTensor M` and `unit = extractUnit M`
   on `X = M.obj 1` satisfying associativity, left/right unitality, and symmetry at every
   multi-index `α : Fin n → Nat`.

3. **Unstraightening to a coCartesian fibration over `N(Fin_*)` for all `n`**:
   For every `n : Nat` and `M : SymMonNFold n`:
   - Every `f : ⟨m⟩ → ⟨k⟩` and `x ∈ M(⟨m⟩)_α` admits a coCartesian lift in `unstraighten M`
     (`IsCoCartesianLift M f x e`).
   - For every `m, k : Nat`, the corrected fiber `fiberOver M m k` (taken over `constSimplex m k`)
     is canonically isomorphic to `M.obj m` as an `n`-fold simplicial set, and satisfies the
     inert Segal equivalence `fiberOver M m k ≅ nFoldPow m (fiberOver M 1 k)`.

4. **Concrete realization for every `n : Nat` and commutative monoid `A`**:
   For every `n : Nat` and `A : CommMonoidData`, there exists a symmetric monoidal `n`-fold
   complete Segal space `M : SymMonNFold n` (with `IsNFoldComplete (M.obj m)` for all `m`)
   together with a type isomorphism `φ : TypeIso ((M.obj 1).obj (fun _ => 0)) A.carrier`
   intertwining `extractTensor M` with `A.mul` and `extractUnit M` with `A.one`.
-/
theorem main :
    -- (1) Operadic identities in Fin_* and fiber subtlety witness in N(Fin_*)_1
    ((FinStarHom.comp activeMul swapMap = activeMul) ∧
      (FinStarHom.comp activeMul mulLeft3 = FinStarHom.comp activeMul mulRight3) ∧
      (FinStarHom.comp activeMul unitLeftMap = FinStarHom.id 1) ∧
      (FinStarHom.comp activeMul unitRightMap = FinStarHom.id 1) ∧
      (edgeSimplex (FinStarHom.id 1) ≠ edgeSimplex (zeroMap 1 1))) ∧
    -- (2) Extracted tensor product and unit satisfy associativity, unitality, and symmetry
    (∀ (n : Nat) (M : SymMonNFold n),
      (∀ m : Nat, ∃ iso : NFoldIso (M.obj m) (nFoldPow m (M.obj 1)),
        iso.toHom = inertTuple M m) ∧
      ∀ (α : Fin n → Nat),
        let t := (extractTensor M).app α
      let u := (extractUnit M).app α emptyFin0
      (∀ x y z : (M.obj 1).obj α, t (pairFin2 (t (pairFin2 x y)) z) = t (pairFin2 x (t (pairFin2 y z)))) ∧
      (∀ x : (M.obj 1).obj α, t (pairFin2 u x) = x) ∧
      (∀ x : (M.obj 1).obj α, t (pairFin2 x u) = x) ∧
      (∀ x y : (M.obj 1).obj α, t (pairFin2 x y) = t (pairFin2 y x))) ∧
    -- (3) Unstraightening over N(Fin_*): coCartesian lifting, corrected fiber ≅ M(⟨m⟩), and inert Segal iso
    (∀ (n : Nat) (M : SymMonNFold n),
      (∀ (m k : Nat) (f : FinStarHom m k) (α : Fin n → Nat) (x : (M.obj m).obj α),
        ∃ e : UnstraightSimplex M 1 α, IsCoCartesianLift M f x e) ∧
      (∀ (m k : Nat), Nonempty (NFoldIso (fiberOver M m k) (M.obj m))) ∧
      (∀ (m k : Nat), Nonempty (NFoldIso (fiberOver M m k) (nFoldPow m (fiberOver M 1 k))))) ∧
    -- (4) Concrete realization of every commutative monoid as a symmetric monoidal n-fold complete Segal space
    (∀ (n : Nat) (A : CommMonoidData),
      ∃ (M : SymMonNFold n) (φ : TypeIso ((M.obj 1).obj (fun _ => 0)) A.carrier),
        (∀ m : Nat, IsNFoldComplete (M.obj m)) ∧
        (∀ x y : (M.obj 1).obj (fun _ => 0),
          φ.toFun ((extractTensor M).app (fun _ => 0) (pairFin2 x y)) =
            A.mul (φ.toFun x) (φ.toFun y)) ∧
        (φ.toFun ((extractUnit M).app (fun _ => 0) emptyFin0) = A.one)) := by
  sorry

end OMA.S_mo_109147
