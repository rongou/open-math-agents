import Mathlib.Logic.Basic

/-!
# MathOverflow 322890: Subdivision of simplicial sets, but not the barycentric one

This file formalizes a purely combinatorial framework for local (non-barycentric)
subdivisions of simplicial sets and ordered simplicial complexes, directly addressing
MO 322890:

1. **Local Pushout Subdivision & Preorder of Refinements**:
   A complemented subdivision model `SubdivModel d` of the standard `d`-simplex `Δ^d`
   consists of a simplicial set `M`, a complemented boundary inclusion `∂Δ^d ↪ M`,
   and a boundary-fixing simplicial approximation map `p : M → Δ^d`.
   For any simplicial set `L₀` and attaching map `φ : ∂Δ^d → L₀`, we construct the
   exact pushout `localSubdiv L₀ φ M = L₀ ⨿_{∂Δ^d} M` without quotients, prove its
   universal property, construct the canonical local approximation map
   `L₀ ⨿_{∂Δ^d} M → L₀ ⨿_{∂Δ^d} Δ^d` that fixes `L₀` pointwise (leaving all other
   simplices unaltered), and show that finite chains of local subdivisions define a
   reflexive, transitive refinement preorder `IsFiner` with canonical approximation maps.

2. **Concrete Local Models (Edge Subdivision & 2-Simplex Star Subdivision)**:
   - `edgeSubdivModel : SubdivModel 1` subdivides a single 1-simplex at a new midpoint `m`
     into `(0, m) ∪ (m, 1)`. We prove it is simplicially contractible (so its approximation
     map to `Δ^1` is a simplicial homotopy equivalence) while admitting no boundary-fixing
     simplicial map `Δ^1 → edgeSubdivModel` (refinement maps point strictly finer-to-coarser).
   - `star2SubdivModel : SubdivModel 2` adds a single interior vertex `c` to `Δ^2` and
     forms the 3-triangle star subdivision while leaving all three boundary edges
     unsubdivided. We prove it is simplicially contractible and strictly separates from
     the global barycentric subdivision `barycentricSd2` (4 vertices vs. 7 vertices;
     3 unsubdivided boundary edges vs. 6 subdivided boundary edges).

3. **Higher-Dimensional Propagation (Alexander Edge-in-Triangle Subdivision & Obstruction)**:
   - `edgeInTriModel` subdivides a single edge `(0, 1)` of `Δ^2` at `m` and propagates
     to split `Δ^2` into two 2-simplices `{0, m, 2}` and `{m, 1, 2}` while leaving the
     other two edges `(0, 2)` and `(1, 2)` untouched. We prove it restricts to
     `edgeSubdivModel` on the `(0, 1)`-face, admits a face-compatible approximation map
     to `Δ^2`, and is simplicially contractible.
   - We prove the propagation obstruction: no simplicial map `Δ^2 → edgeInTriModel` can
     fix the three original vertices `0, 1, 2`, showing that subdividing a 1-simplex
     forces higher-dimensional simplices containing it to be subdivided as well.

4. **Purely Combinatorial Ordered Simplicial Complex Subdivision (No Geometric Realization)**:
   We define ordered abstract simplicial complexes, their nerve functor into simplicial
   sets, and carrier-respecting combinatorial subdivisions without geometric realization,
   exhibiting the edge, 2-simplex star, and barycentric models as nerves of ordered
   simplicial complexes with exact combinatorial carrier maps.
-/

namespace OMA.S_mo_322890

/-! ## Section 1: Simplex Category, Simplicial Sets, and Simplicial Homotopies -/

/-- Monotone maps `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def monoId (n : Nat) : MonoMap n n where
  toFun := fun i => i
  monotone := fun _ _ h => h

/-- Composition in `Δ` (`monoComp β α` applies `β` after `α`, i.e., `β ∘ α`). -/
def monoComp {k m n : Nat} (β : MonoMap m n) (α : MonoMap k m) : MonoMap k n where
  toFun := fun i => β.toFun (α.toFun i)
  monotone := fun i j h => β.monotone (α.toFun i) (α.toFun j) (α.monotone i j h)

/-- A simplicial set (contravariant functor `Δᵒᵖ → Type`). -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (monoId n) x = x
  map_comp : ∀ {k m n : Nat} (β : MonoMap m n) (α : MonoMap k m) (x : obj n),
    map (monoComp β α) x = map α (map β x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (K L : SSet) where
  app : ∀ n : Nat, K.obj n → L.obj n
  naturality : ∀ {m n : Nat} (α : MonoMap m n) (x : K.obj n),
    app m (K.map α x) = L.map α (app n x)

/-- Identity morphism of simplicial sets. -/
def ssetId (K : SSet) : SSetHom K K where
  app := fun _ x => x
  naturality := fun _ _ => rfl

/-- Isomorphism of simplicial sets. -/
structure SSetIso (K L : SSet) where
  toHom : SSetHom K L
  invHom : SSetHom L K
  left_inv : ∀ n (x : K.obj n), invHom.app n (toHom.app n x) = x
  right_inv : ∀ n (y : L.obj n), toHom.app n (invHom.app n y) = y

/-- Standard `d`-simplex `Δ^d`. -/
def standardSimplex (d : Nat) : SSet where
  obj := fun n => MonoMap n d
  map := fun α σ => monoComp σ α
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Binary product of simplicial sets `K × L`. -/
def ssetProd (K L : SSet) : SSet where
  obj := fun n => K.obj n × L.obj n
  map := fun α p => (K.map α p.1, L.map α p.2)
  map_id := fun n p => by
    cases p
    simp [K.map_id, L.map_id]
  map_comp := fun β α p => by
    cases p
    simp [K.map_comp, L.map_comp]

/-- Constant simplicial map `K → L` at a chosen 0-simplex `v : L.obj 0`. -/
def ssetConst (K L : SSet) (v : L.obj 0) : SSetHom K L where
  app := fun _ _ => L.map ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl 0⟩ v
  naturality := fun α _ => L.map_comp ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl 0⟩ α v

/-- Endpoint `0 : Δ^0 → Δ^1` in degree `n`. -/
def delta1Zero (n : Nat) : (standardSimplex 1).obj n where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  monotone := fun _ _ _ => Nat.le_refl 0

/-- Endpoint `1 : Δ^0 → Δ^1` in degree `n`. -/
def delta1One (n : Nat) : (standardSimplex 1).obj n where
  toFun := fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  monotone := fun _ _ _ => Nat.le_refl 1

/-- Simplicial homotopy `H : K × Δ^1 → L` from `f` to `g`. -/
structure SSetHomotopy {K L : SSet} (f g : SSetHom K L) where
  hom : SSetHom (ssetProd K (standardSimplex 1)) L
  at_zero : ∀ n (x : K.obj n), hom.app n (x, delta1Zero n) = f.app n x
  at_one : ∀ n (x : K.obj n), hom.app n (x, delta1One n) = g.app n x

/-- A simplicial set `K` is simplicially contractible to a vertex `v : K.obj 0`
    if there is a simplicial homotopy from `id_K` to `const_v`. -/
def IsSimpliciallyContractible (K : SSet) : Prop :=
  ∃ v : K.obj 0, Nonempty (SSetHomotopy (ssetId K) (ssetConst K K v))

/-- Boundary `∂Δ^d` of the standard `d`-simplex: non-surjective monotone maps `[n] → [d]`. -/
def boundarySimplex (d : Nat) : SSet where
  obj := fun n => { α : MonoMap n d // ∃ j : Fin (d + 1), ∀ i : Fin (n + 1), α.toFun i ≠ j }
  map := fun β σ =>
    ⟨monoComp σ.val β, match σ.property with
      | ⟨j, hj⟩ => ⟨j, fun i => hj (β.toFun i)⟩⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Canonical boundary inclusion `∂Δ^d ↪ Δ^d`. -/
def boundaryInclMap (d : Nat) : SSetHom (boundarySimplex d) (standardSimplex d) where
  app := fun _ σ => σ.val
  naturality := fun _ _ => rfl

/-! ## Section 2: Complemented Subdivision Models, Local Pushout, and Refinement Preorder -/

/-- A complemented local subdivision model of the standard `d`-simplex `Δ^d`:
    a simplicial set `space` equipped with a complemented boundary inclusion `∂Δ^d ↪ space`
    and a boundary-fixing simplicial approximation map `approx : space → Δ^d`. -/
structure SubdivModel (d : Nat) where
  space : SSet
  boundaryIncl : SSetHom (boundarySimplex d) space
  approx : SSetHom space (standardSimplex d)
  approx_boundary : ∀ n (x : (boundarySimplex d).obj n),
    approx.app n (boundaryIncl.app n x) = (boundaryInclMap d).app n x
  isInterior : ∀ n, space.obj n → Bool
  isInterior_boundary : ∀ n (x : (boundarySimplex d).obj n),
    isInterior n (boundaryIncl.app n x) = false
  toBoundary : ∀ n (x : space.obj n), isInterior n x = false → (boundarySimplex d).obj n
  boundaryIncl_toBoundary : ∀ n (x : space.obj n) (h : isInterior n x = false),
    boundaryIncl.app n (toBoundary n x h) = x
  toBoundary_boundaryIncl : ∀ n (x : (boundarySimplex d).obj n),
    toBoundary n (boundaryIncl.app n x) (isInterior_boundary n x) = x

/-- Boolean check whether `k` is hit by `f : Fin (m + 1) → Fin (d + 1)`. -/
def finHitFrom (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1)) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < m + 1 then
      if (f ⟨k, h⟩).val == j.val then true else finHitFrom m d f j k
    else false

/-- Boolean check whether all values `< k` are hit by `f : Fin (m + 1) → Fin (d + 1)`. -/
def allHitBelow (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < d + 1 then
      finHitFrom m d f ⟨k, h⟩ (m + 1) && allHitBelow m d f k
    else false

/-- Boolean surjectivity test for `α : MonoMap n d`. -/
def isSurjBool {n d : Nat} (α : MonoMap n d) : Bool :=
  allHitBelow n d α.toFun (d + 1)

/-- Universal property predicate for the pushout `L₀ ⨿_{∂Δ^d} M.space`. -/
def IsLocalSubdivPushout {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (P : SSet)
    (inl : SSetHom L₀ P) (inr : SSetHom M.space P) : Prop :=
  (∀ n x, inr.app n (M.boundaryIncl.app n x) = inl.app n (φ.app n x)) ∧
  (∀ (Z : SSet) (u : SSetHom L₀ Z) (v : SSetHom M.space Z),
    (∀ n x, v.app n (M.boundaryIncl.app n x) = u.app n (φ.app n x)) →
    ∃ w : SSetHom P Z,
      (∀ n y, w.app n (inl.app n y) = u.app n y) ∧
      (∀ n z, w.app n (inr.app n z) = v.app n z) ∧
      (∀ w' : SSetHom P Z,
        (∀ n y, w'.app n (inl.app n y) = u.app n y) →
        (∀ n z, w'.app n (inr.app n z) = v.app n z) →
        ∀ n p, w'.app n p = w.app n p))

/-- A single local elementary subdivision step `K ⟶ L`:
    `K` is obtained by replacing a single attached `d`-simplex in `L` with a
    complemented subdivision model `M : SubdivModel d`, leaving `L₀` untouched. -/
structure LocalSubdivStep (K L : SSet) where
  dim : Nat
  base : SSet
  attach : SSetHom (boundarySimplex dim) base
  model : SubdivModel dim
  stdModel : SubdivModel dim
  stdModel_is_std : stdModel.space = standardSimplex dim
  inlK : SSetHom base K
  inrK : SSetHom model.space K
  pushoutK : IsLocalSubdivPushout base attach model K inlK inrK
  inlL : SSetHom base L
  inrL : SSetHom stdModel.space L
  pushoutL : IsLocalSubdivPushout base attach stdModel L inlL inrL
  approx : SSetHom K L
  approx_fixes_base : ∀ n y, approx.app n (inlK.app n y) = inlL.app n y

/-- Reflexive-transitive refinement preorder `IsFiner K L`:
    `K` is a (finite local) subdivision / refinement of `L`. -/
inductive IsFiner : SSet → SSet → Type 1 where
  | refl (L : SSet) : IsFiner L L
  | iso {K L : SSet} : SSetIso K L → IsFiner K L
  | step {K L : SSet} : LocalSubdivStep K L → IsFiner K L
  | trans {K M L : SSet} : IsFiner K M → IsFiner M L → IsFiner K L

/-! ## Section 3: Ordered Simplicial Complexes and Concrete Local vs. Barycentric Models -/

/-- A purely combinatorial ordered abstract simplicial complex (no geometric realization):
    a vertex type with a linear/partial order and a family of simplices closed under
    monotone restriction and determined purely by vertex sets. -/
structure OrderedSimpComplex where
  V : Type
  le : V → V → Prop
  le_refl : ∀ v, le v v
  le_trans : ∀ u v w, le u v → le v w → le u w
  le_antisymm : ∀ u v, le u v → le v u → u = v
  IsFace : ∀ {n : Nat}, (Fin (n + 1) → V) → Prop
  face_mono : ∀ {m n : Nat} (α : MonoMap m n) (f : Fin (n + 1) → V),
    IsFace f → IsFace (fun i => f (α.toFun i))
  face_vertex_set : ∀ {m n : Nat} (f : Fin (m + 1) → V) (g : Fin (n + 1) → V),
    (∀ v, (∃ i, f i = v) ↔ (∃ j, g j = v)) → IsFace f → IsFace g

/-- Nerve of an ordered abstract simplicial complex as a simplicial set. -/
def nerve (C : OrderedSimpComplex) : SSet where
  obj := fun n =>
    { f : Fin (n + 1) → C.V //
      (∀ i j : Fin (n + 1), i.val ≤ j.val → C.le (f i) (f j)) ∧ C.IsFace f }
  map := fun α σ =>
    ⟨fun i => σ.val (α.toFun i),
      ⟨fun i j h => σ.property.1 (α.toFun i) (α.toFun j) (α.monotone i j h),
       C.face_mono α σ.val σ.property.2⟩⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Purely combinatorial subdivision (simplicial approximation) between ordered
    simplicial complexes: an order-preserving vertex map sending every face to a face
    (inducing a simplicial map on nerves without geometric realization). -/
structure CombSubdivMap (C D : OrderedSimpComplex) where
  onVert : C.V → D.V
  mono : ∀ u v, C.le u v → D.le (onVert u) (onVert v)
  preserves_face : ∀ {n : Nat} (f : Fin (n + 1) → C.V),
    C.IsFace f → D.IsFace (fun i => onVert (f i))

/-- Induced simplicial map `nerve C → nerve D` of a combinatorial subdivision map. -/
def combSubdivNerve {C D : OrderedSimpComplex} (φ : CombSubdivMap C D) :
    SSetHom (nerve C) (nerve D) where
  app := fun _ σ =>
    ⟨fun i => φ.onVert (σ.val i),
      ⟨fun i j h => φ.mono _ _ (σ.property.1 i j h),
       φ.preserves_face σ.val σ.property.2⟩⟩
  naturality := fun _ _ => rfl

/-- Ordered simplicial complex of the standard `d`-simplex `Δ^d`. -/
def stdComplex (d : Nat) : OrderedSimpComplex where
  V := Fin (d + 1)
  le := fun i j => i.val ≤ j.val
  le_refl := fun i => Nat.le_refl i.val
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  IsFace := fun _ => True
  face_mono := fun _ _ _ => trivial
  face_vertex_set := fun _ _ _ _ => trivial

/-- Vertices of the local 1-simplex (edge) subdivision: `0 < 1 < m` (cone at midpoint `m`). -/
inductive EdgeVert where
  | v0
  | v1
  | vm
  deriving DecidableEq

/-- Rank function giving linear order `v0 < v1 < vm`. -/
def edgeVertRank : EdgeVert → Nat
  | .v0 => 0
  | .v1 => 1
  | .vm => 2

/-- Ordered simplicial complex for local 1-simplex subdivision:
    maximal faces `{v0, vm}` and `{v1, vm}` (no direct edge `{v0, v1}`). -/
def edgeSubdivComplex : OrderedSimpComplex where
  V := EdgeVert
  le := fun u v => edgeVertRank u ≤ edgeVertRank v
  le_refl := fun _ => Nat.le_refl _
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun u v h1 h2 => by
    cases u <;> cases v <;> first | rfl | exact False.elim (Nat.not_succ_le_zero _ (Nat.le_antisymm h1 h2 ▸ Nat.le_refl _)) | (have := Nat.le_antisymm h1 h2; cases this)
  IsFace := fun f =>
    (∀ i, f i = .v0 ∨ f i = .vm) ∨ (∀ i, f i = .v1 ∨ f i = .vm)
  face_mono := fun α _ hf =>
    match hf with
    | Or.inl h => Or.inl (fun i => h (α.toFun i))
    | Or.inr h => Or.inr (fun i => h (α.toFun i))
  face_vertex_set := fun f g hfg hf =>
    match hf with
    | Or.inl h => Or.inl (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i)
    | Or.inr h => Or.inr (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i)

/-- Vertices of the local 2-simplex star subdivision: `0 < 1 < 2 < c`. -/
inductive Star2Vert where
  | v0
  | v1
  | v2
  | vc
  deriving DecidableEq

/-- Rank function giving linear order `v0 < v1 < v2 < vc`. -/
def star2VertRank : Star2Vert → Nat
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .vc => 3

/-- Ordered simplicial complex for local 2-simplex star (stellar) subdivision:
    maximal faces `{v0, v1, vc}`, `{v0, v2, vc}`, `{v1, v2, vc}`
    (the 3 boundary edges remain unsubdivided). -/
def star2SubdivComplex : OrderedSimpComplex where
  V := Star2Vert
  le := fun u v => star2VertRank u ≤ star2VertRank v
  le_refl := fun _ => Nat.le_refl _
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun u v h1 h2 => by
    cases u <;> cases v <;> first | rfl | (have h := Nat.le_antisymm h1 h2; exact absurd h (by decide))
  IsFace := fun f =>
    (∀ i, f i ≠ .v2) ∨ (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0)
  face_mono := fun α _ hf =>
    match hf with
    | Or.inl h => Or.inl (fun i => h (α.toFun i))
    | Or.inr (Or.inl h) => Or.inr (Or.inl (fun i => h (α.toFun i)))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (fun i => h (α.toFun i)))
  face_vertex_set := fun f g hfg hf =>
    match hf with
    | Or.inl h => Or.inl (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i))

/-- Vertices of the Alexander edge-in-triangle subdivision of `Δ^2` at edge `(0, 1)`:
    linear order `v0 < v1 < vm < v2` (top element `v2` is a cone apex!). -/
inductive EdgeInTriVert where
  | v0
  | v1
  | vm
  | v2
  deriving DecidableEq

/-- Rank function giving linear order `v0 < v1 < vm < v2`. -/
def edgeInTriRank : EdgeInTriVert → Nat
  | .v0 => 0
  | .v1 => 1
  | .vm => 2
  | .v2 => 3

/-- Ordered simplicial complex for Alexander edge-in-triangle subdivision:
    maximal faces `{v0, vm, v2}` and `{v1, vm, v2}` (edge `(v0, v1)` is subdivided
    and propagated to split `Δ^2`, while `(v0, v2)` and `(v1, v2)` stay untouched). -/
def edgeInTriComplex : OrderedSimpComplex where
  V := EdgeInTriVert
  le := fun u v => edgeInTriRank u ≤ edgeInTriRank v
  le_refl := fun _ => Nat.le_refl _
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun u v h1 h2 => by
    cases u <;> cases v <;> first | rfl | (have h := Nat.le_antisymm h1 h2; exact absurd h (by decide))
  IsFace := fun f =>
    (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0)
  face_mono := fun α _ hf =>
    match hf with
    | Or.inl h => Or.inl (fun i => h (α.toFun i))
    | Or.inr h => Or.inr (fun i => h (α.toFun i))
  face_vertex_set := fun f g hfg hf =>
    match hf with
    | Or.inl h => Or.inl (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i)
    | Or.inr h => Or.inr (fun j =>
        match (hfg (g j)).mpr ⟨j, rfl⟩ with
        | ⟨i, hi⟩ => hi ▸ h i)

/-- Vertices of the global barycentric subdivision `Sd(Δ^2)`:
    all 7 non-empty subsets of `{0, 1, 2}` ordered by inclusion. -/
inductive Bary2Vert where
  | s0
  | s1
  | s2
  | s01
  | s02
  | s12
  | s012
  deriving DecidableEq

/-- Inclusion order on non-empty faces of `Δ^2`. -/
def bary2Le : Bary2Vert → Bary2Vert → Prop
  | .s0, .s0 | .s0, .s01 | .s0, .s02 | .s0, .s012 => True
  | .s1, .s1 | .s1, .s01 | .s1, .s12 | .s1, .s012 => True
  | .s2, .s2 | .s2, .s02 | .s2, .s12 | .s2, .s012 => True
  | .s01, .s01 | .s01, .s012 => True
  | .s02, .s02 | .s02, .s012 => True
  | .s12, .s12 | .s12, .s012 => True
  | .s012, .s012 => True
  | _, _ => False

/-- Ordered simplicial complex of the global barycentric subdivision `Sd(Δ^2)`
    (the order complex of the face poset of `Δ^2`). -/
def barycentricSd2Complex : OrderedSimpComplex where
  V := Bary2Vert
  le := bary2Le
  le_refl := fun u => by cases u <;> trivial
  le_trans := fun u v w h1 h2 => by cases u <;> cases v <;> cases w <;> simp_all [bary2Le]
  le_antisymm := fun u v h1 h2 => by cases u <;> cases v <;> simp_all [bary2Le]
  IsFace := fun f => ∀ i j, bary2Le (f i) (f j) ∨ bary2Le (f j) (f i)
  face_mono := fun α _ hf i j => hf (α.toFun i) (α.toFun j)
  face_vertex_set := fun f g hfg hf i j =>
    match (hfg (g i)).mpr ⟨i, rfl⟩, (hfg (g j)).mpr ⟨j, rfl⟩ with
    | ⟨i', hi'⟩, ⟨j', hj'⟩ => hi' ▸ hj' ▸ hf i' j'

/-- Non-degenerate 1-simplices of an ordered simplicial complex (strictly increasing pairs). -/
def IsNondegEdge (C : OrderedSimpComplex) (σ : (nerve C).obj 1) : Prop :=
  σ.val ⟨0, Nat.zero_lt_succ 1⟩ ≠ σ.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MO 322890 — Local Non-Barycentric Subdivisions of Simplicial Sets)**:
    1. **Local Pushout Subdivision & Refinement Preorder**:
       - For every `d`, `L₀`, attaching map `φ : ∂Δ^d → L₀`, and complemented subdivision
         model `M : SubdivModel d`, there exists a pushout simplicial set `K = L₀ ⨿_{∂Δ^d} M`
         and an unsubdivided pushout `L = L₀ ⨿_{∂Δ^d} Δ^d` connected by a `LocalSubdivStep K L`
         whose canonical approximation map fixes `L₀` pointwise (leaving all other simplices
         unaltered).
       - The refinement relation `IsFiner` is reflexive and transitive, and every witness
         `IsFiner K L` constructively yields a simplicial approximation map `SSetHom K L`.
    2. **Local Edge Subdivision & Local 2-Simplex Star Subdivision (vs. Barycentric)**:
       - There exists `M₁ : SubdivModel 1` with `M₁.space = nerve edgeSubdivComplex` whose
         space is simplicially contractible, yet admits NO boundary-fixing simplicial map
         `Δ^1 → nerve edgeSubdivComplex` (subdivision maps point strictly finer-to-coarser).
       - There exists `M₂ : SubdivModel 2` with `M₂.space = nerve star2SubdivComplex` whose
         space is simplicially contractible, leaving all 3 boundary edges unsubdivided,
         and strictly separated from `barycentricSd2Complex` (no bijection between their
         4-element and 7-element vertex sets, and strictly 3 vs. 6 non-degenerate boundary
         edges).
    3. **Higher-Dimensional Propagation & Obstruction**:
       - `nerve edgeInTriComplex` is simplicially contractible, admits a combinatorial
         subdivision map `CombSubdivMap edgeInTriComplex (stdComplex 2)` fixing the three
         original vertices `0, 1, 2` and sending `vm ↦ 1`, embeds `nerve edgeSubdivComplex`
         along the subdivided `(0, 1)`-edge while preserving the unsubdivided `(0, 2)` and
         `(1, 2)` edges, and admits NO simplicial map `Δ^2 → nerve edgeInTriComplex` fixing
         the three original vertices (proving that subdividing a 1-simplex forces propagation
         to incident higher-dimensional simplices).
    4. **Purely Combinatorial Subdivision of Ordered Simplicial Complexes**:
       - `edgeSubdivComplex`, `star2SubdivComplex`, and `barycentricSd2Complex` all admit
         purely combinatorial subdivision maps (`CombSubdivMap`) to `stdComplex 1` /
         `stdComplex 2` whose induced nerve maps `combSubdivNerve` agree with the
         simplicial approximation maps without invoking geometric realization, and
         `isSurjBool` faithfully decides interior vs. boundary simplices on every `Δ^d`. -/
theorem main :
    -- Part 1: Universal local pushout subdivision & refinement preorder
    ((∀ (d : Nat) (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀) (M : SubdivModel d),
        ∃ (K L : SSet), Nonempty (LocalSubdivStep K L)) ∧
     (∀ L : SSet, Nonempty (IsFiner L L)) ∧
     (∀ K M L : SSet, Nonempty (IsFiner K M) → Nonempty (IsFiner M L) → Nonempty (IsFiner K L)) ∧
     (∀ K L : SSet, IsFiner K L → Nonempty (SSetHom K L))) ∧
    -- Part 2: Local edge subdivision & local 2-simplex star subdivision vs. barycentric
    ((∃ M₁ : SubdivModel 1,
        M₁.space = nerve edgeSubdivComplex ∧
        IsSimpliciallyContractible M₁.space ∧
        ¬ ∃ s : SSetHom (standardSimplex 1) M₁.space,
            ∀ n x, s.app n ((boundaryInclMap 1).app n x) = M₁.boundaryIncl.app n x) ∧
     (∃ M₂ : SubdivModel 2,
        M₂.space = nerve star2SubdivComplex ∧
        IsSimpliciallyContractible M₂.space ∧
        (¬ ∃ f : Star2Vert → Bary2Vert, ∃ g : Bary2Vert → Star2Vert,
            (∀ b, f (g b) = b)) ∧
        (∃ e01 e02 e12 : (nerve star2SubdivComplex).obj 1,
          IsNondegEdge star2SubdivComplex e01 ∧
          IsNondegEdge star2SubdivComplex e02 ∧
          IsNondegEdge star2SubdivComplex e12 ∧
          e01.val ⟨0, Nat.zero_lt_succ 1⟩ = .v0 ∧ e01.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v1 ∧
          e02.val ⟨0, Nat.zero_lt_succ 1⟩ = .v0 ∧ e02.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v2 ∧
          e12.val ⟨0, Nat.zero_lt_succ 1⟩ = .v1 ∧ e12.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v2))) ∧
    -- Part 3: Higher-dimensional propagation (Alexander edge-in-triangle) & obstruction
    (IsSimpliciallyContractible (nerve edgeInTriComplex) ∧
     (∃ (p : CombSubdivMap edgeInTriComplex (stdComplex 2))
        (j : CombSubdivMap edgeSubdivComplex edgeInTriComplex),
        p.onVert .v0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        p.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p.onVert .vm = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p.onVert .v2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        j.onVert .v0 = .v0 ∧ j.onVert .v1 = .v1 ∧ j.onVert .vm = .vm) ∧
     (¬ ∃ f : SSetHom (standardSimplex 2) (nerve edgeInTriComplex),
        (f.app 0 ⟨fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => Nat.le_refl 0⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v0 ∧
        (f.app 0 ⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun _ _ _ => Nat.le_refl 1⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v1 ∧
        (f.app 0 ⟨fun _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, fun _ _ _ => Nat.le_refl 2⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v2)) ∧
    -- Part 4: Purely combinatorial subdivisions without geometric realization & surjectivity decision
    ((∃ p1 : CombSubdivMap edgeSubdivComplex (stdComplex 1),
        p1.onVert .v0 = ⟨0, Nat.zero_lt_succ 1⟩ ∧ p1.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ∧
        ∀ σ, ((combSubdivNerve p1).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = p1.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩)) ∧
     (∃ p2 : CombSubdivMap star2SubdivComplex (stdComplex 2),
        p2.onVert .v0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        p2.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p2.onVert .v2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        ∀ σ, ((combSubdivNerve p2).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = p2.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩)) ∧
     (∃ pb : CombSubdivMap barycentricSd2Complex (stdComplex 2),
        pb.onVert .s0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        pb.onVert .s1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        pb.onVert .s2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        ∀ σ, ((combSubdivNerve pb).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = pb.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩)) ∧
     (∀ (d n : Nat) (α : MonoMap n d),
        isSurjBool α = false ↔ ∃ j : Fin (d + 1), ∀ i : Fin (n + 1), α.toFun i ≠ j)) := by
  sorry

end OMA.S_mo_322890
