import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Removing a Simplicial Subset from a Simplicial Set (MO 127561)

Formalizes the resolution of MathOverflow 127561:
Given an inclusion of simplicial sets `B ⊆ X`, construct a simplicial set whose geometric
realization has the homotopy type of `|X| \ |B|`, functorially on strict morphisms of pairs
and equivariantly for `G`-simplicial sets (including removing the nontrivial-stabilizer locus).

When `B` is a full simplicial subset of `X`, the complementary simplicial subset
`complSubSSet B` (simplices having no vertex in `B_0`) satisfies:
1. `|complSubSSet B|` is a strong deformation retract of `|X| \ |B|` via the canonical
   inclusion `i`, a continuous retraction `r`, and a continuous homotopy `H` on
   `(|X| \ |B|) × [0, 1]`.
2. For any abstract simplicial complex `K` and any subcomplex `L ⊆ K`, the barycentric
   subdivision `sdComplex K` makes `sdSub L` a full simplicial subset, so the construction
   applies unconditionally after subdivision.
3. The assignment `(X, B) ↦ complSubSSet B` is functorial on strict morphisms of pairs
   (simplicial maps satisfying `v ∈ B_0 ↔ f_0(v) ∈ C_0`).
4. For any group `G` acting simplicially on `X`:
   - the nontrivial-stabilizer locus `nonTrivStabSub A` is a `G`-invariant simplicial subset
     of `X`, and `G` acts freely on `complSubSSet (nonTrivStabSub A)` in every degree;
   - for every `G`-invariant full simplicial subset `B`, `complSubSSet B` is `G`-invariant
     and the strong deformation retraction `(i, r, H)` between `|X| \ |B|` and
     `|complSubSSet B|` is `G`-equivariant.
-/

namespace OMA.S_mo_127561

/-- Order-preserving map `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : ℕ) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j, i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Δ`. -/
def MonoMap.id (n : ℕ) : MonoMap n n where
  toFun := _root_.id
  mono := fun _ _ h => h

/-- Composition of morphisms in `Δ`. -/
def MonoMap.comp {k m n : ℕ} (g : MonoMap m n) (f : MonoMap k m) : MonoMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun _ _ h => g.mono _ _ (f.mono _ _ h)

/-- Constant map `[0] → [n]` selecting vertex `i`. -/
def MonoMap.const {n : ℕ} (i : Fin (n + 1)) : MonoMap 0 n where
  toFun := fun _ => i
  mono := fun _ _ _ => le_refl i

/-- A simplicial set `X : Δᵒᵖ → Type`. -/
structure SSet where
  obj : ℕ → Type
  map : ∀ {m n : ℕ}, MonoMap m n → obj n → obj m
  map_id : ∀ {n : ℕ} (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {k m n : ℕ} (g : MonoMap m n) (f : MonoMap k m) (x : obj n),
    map (MonoMap.comp g f) x = map f (map g x)

/-- The `i`-th vertex of an `n`-simplex `x` in `X`. -/
def SSet.vertex (X : SSet) {n : ℕ} (x : X.obj n) (i : Fin (n + 1)) : X.obj 0 :=
  X.map (MonoMap.const i) x

/-- A morphism of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : ℕ, X.obj n → Y.obj n
  natural : ∀ {m n : ℕ} (α : MonoMap m n) (x : X.obj n),
    app m (X.map α x) = Y.map α (app n x)

/-- Identity morphism of simplicial sets. -/
def SSetHom.id (X : SSet) : SSetHom X X where
  app := fun _ x => x
  natural := fun _ _ => rfl

/-- Composition of morphisms of simplicial sets. -/
def SSetHom.comp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  natural := fun α x => by rw [f.natural, g.natural]

/-- A simplicial subset of `X`. -/
structure SubSSet (X : SSet) where
  mem : ∀ n : ℕ, X.obj n → Prop
  closed : ∀ {m n : ℕ} (α : MonoMap m n) (x : X.obj n), mem n x → mem m (X.map α x)

/-- A simplicial subset viewed as a simplicial set in its own right. -/
def SubSSet.toSSet {X : SSet} (B : SubSSet X) : SSet where
  obj := fun n => { x : X.obj n // B.mem n x }
  map := fun α x => ⟨X.map α x.1, B.closed α x.1 x.2⟩
  map_id := fun x => Subtype.ext (X.map_id x.1)
  map_comp := fun g f x => Subtype.ext (X.map_comp g f x.1)

/-- Canonical inclusion morphism `B ↪ X`. -/
def SubSSet.inclHom {X : SSet} (B : SubSSet X) : SSetHom B.toSSet X where
  app := fun _ x => x.1
  natural := fun _ _ => rfl

/-- A simplicial subset `B ⊆ X` is full if a simplex belongs to `B` iff all its vertices do. -/
def IsFullSubSSet {X : SSet} (B : SubSSet X) : Prop :=
  ∀ (n : ℕ) (x : X.obj n), B.mem n x ↔ ∀ i : Fin (n + 1), B.mem 0 (X.vertex x i)

/-- The complementary simplicial subset of `B` in `X`: simplices with no vertex in `B_0`. -/
def complSubSSet {X : SSet} (B : SubSSet X) : SubSSet X where
  mem := fun _ x => ∀ i, ¬ B.mem 0 (X.vertex x i)
  closed := fun α x hx i => by
    have hcomp : MonoMap.comp α (MonoMap.const i) = MonoMap.const (α.toFun i) := by
      cases α; rfl
    change ¬ B.mem 0 (X.map (MonoMap.const i) (X.map α x))
    rw [← X.map_comp, hcomp]
    exact hx (α.toFun i)

/-- The standard topological `n`-simplex `Δⁿ ⊆ ℝⁿ⁺¹`. -/
abbrev StdSimplex (n : ℕ) : Type :=
  { t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 }

/-- Pushforward of barycentric coordinates along a monotone map `α : [m] → [n]`. -/
noncomputable def pushSimplex {m n : ℕ} (α : MonoMap m n) (t : StdSimplex m) : StdSimplex n :=
  ⟨fun j => ∑ i ∈ Finset.univ.filter (fun i => α.toFun i = j), t.1 i,
   ⟨fun j => Finset.sum_nonneg (fun i _ => t.2.1 i), by
     dsimp only
     rw [Finset.sum_fiberwise_of_maps_to (g := α.toFun) (fun _ _ => Finset.mem_univ _)]
     exact t.2.2⟩⟩

/-- Disjoint union `∐_n X_n × Δⁿ` before taking the geometric realization quotient. -/
abbrev RawReal (X : SSet) : Type :=
  Σ n : ℕ, X.obj n × StdSimplex n

/-- Generating relation for geometric realization: `(x, α_* t) ~ (α^* x, t)`. -/
inductive GeomRel (X : SSet) : RawReal X → RawReal X → Prop
  | step {m n : ℕ} (α : MonoMap m n) (x : X.obj n) (t : StdSimplex m) :
      GeomRel X ⟨n, x, pushSimplex α t⟩ ⟨m, X.map α x, t⟩

/-- The geometric realization `|X|` of a simplicial set `X`. -/
def GeomReal (X : SSet) : Type :=
  Quot (GeomRel X)

/-- Quotient topology on `|X|` induced from discrete `X_n` times Euclidean `Δⁿ`. -/
instance instTopologicalSpaceGeomReal (X : SSet) : TopologicalSpace (GeomReal X) :=
  TopologicalSpace.coinduced (Quot.mk (GeomRel X))
    (@instTopologicalSpaceSigma ℕ (fun n => X.obj n × StdSimplex n)
      (fun n => @instTopologicalSpaceProd (X.obj n) (StdSimplex n) ⊥ inferInstance))

/-- Induced map `|f| : |X| → |Y|` on geometric realizations. -/
def GeomReal.map {X Y : SSet} (f : SSetHom X Y) : GeomReal X → GeomReal Y :=
  Quot.lift (fun p => Quot.mk (GeomRel Y) ⟨p.1, f.app p.1 p.2.1, p.2.2⟩) (by
    intro a b h
    cases h with
    | step α x t =>
      change Quot.mk (GeomRel Y) ⟨_, f.app _ x, pushSimplex α t⟩ =
        Quot.mk (GeomRel Y) ⟨_, f.app _ (X.map α x), t⟩
      rw [f.natural]
      exact Quot.sound (GeomRel.step α (f.app _ x) t))

/-- The subspace `|B| ⊆ |X|` given by the image of `|B| → |X|`. -/
def realizeSubSet {X : SSet} (B : SubSSet X) : Set (GeomReal X) :=
  Set.range (GeomReal.map B.inclHom)

/-- The topological complement `|X| \ |B|` with the subspace topology. -/
abbrev RealCompl (X : SSet) (B : SubSSet X) : Type :=
  { p : GeomReal X // p ∉ realizeSubSet B }

/-- The closed unit interval `[0, 1] ⊆ ℝ`. -/
abbrev UnitI : Type :=
  Set.Icc (0 : ℝ) 1

/-- An abstract simplicial complex on vertex type `V`. -/
structure SimplicialComplex (V : Type) where
  faces : Set (Finset V)
  nonempty : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ {σ τ : Finset V}, σ ∈ faces → τ ⊆ σ → τ.Nonempty → τ ∈ faces

/-- A subcomplex of an abstract simplicial complex `K`. -/
structure SubComplex {V : Type} (K : SimplicialComplex V) where
  faces : Set (Finset V)
  subset : faces ⊆ K.faces
  down_closed : ∀ {σ τ : Finset V}, σ ∈ faces → τ ⊆ σ → τ.Nonempty → τ ∈ faces

/-- Barycentric subdivision `sd(K)` as the nerve of the face poset `(K, ⊆)`. -/
def sdComplex {V : Type} (K : SimplicialComplex V) : SSet where
  obj := fun n =>
    { c : Fin (n + 1) → Finset V // (∀ i, c i ∈ K.faces) ∧ ∀ i j, i ≤ j → c i ⊆ c j }
  map := fun α c =>
    ⟨fun i => c.1 (α.toFun i),
     ⟨fun i => c.2.1 (α.toFun i), fun _ _ h => c.2.2 _ _ (α.mono _ _ h)⟩⟩
  map_id := fun _ => Subtype.ext rfl
  map_comp := fun _ _ _ => Subtype.ext rfl

/-- The barycentric subdivision of a subcomplex `L ⊆ K` as a simplicial subset of `sd(K)`. -/
def sdSub {V : Type} {K : SimplicialComplex V} (L : SubComplex K) : SubSSet (sdComplex K) where
  mem := fun _ c => ∀ i, c.1 i ∈ L.faces
  closed := fun α _ hc i => hc (α.toFun i)

/-- A strict morphism of pairs `(X, B) → (Y, C)`: preserves and reflects membership in `B_0`. -/
structure StrictPairHom {X Y : SSet} (B : SubSSet X) (C : SubSSet Y) extends SSetHom X Y where
  strict_vert : ∀ v : X.obj 0, C.mem 0 (app 0 v) ↔ B.mem 0 v

/-- Identity strict morphism of pairs. -/
def StrictPairHom.id {X : SSet} (B : SubSSet X) : StrictPairHom B B where
  toSSetHom := SSetHom.id X
  strict_vert := fun _ => Iff.rfl

/-- Composition of strict morphisms of pairs. -/
def StrictPairHom.comp {X Y Z : SSet} {B : SubSSet X} {C : SubSSet Y} {D : SubSSet Z}
    (g : StrictPairHom C D) (f : StrictPairHom B C) : StrictPairHom B D where
  toSSetHom := SSetHom.comp g.toSSetHom f.toSSetHom
  strict_vert := fun v => (g.strict_vert (f.app 0 v)).trans (f.strict_vert v)

/-- Induced simplicial map on complementary simplicial subsets for a strict morphism of pairs. -/
def complHom {X Y : SSet} {B : SubSSet X} {C : SubSSet Y} (f : StrictPairHom B C) :
    SSetHom (complSubSSet B).toSSet (complSubSSet C).toSSet where
  app := fun n x =>
    ⟨f.app n x.1, fun i => by
      change ¬ C.mem 0 (Y.map (MonoMap.const i) (f.app n x.1))
      rw [← f.natural]
      exact (f.strict_vert (X.vertex x.1 i)).not.mpr (x.2 i)⟩
  natural := fun α x => Subtype.ext (f.natural α x.1)

/-- A simplicial action of a group `G` on a simplicial set `X`. -/
structure SSetAction (G : Type) [Group G] (X : SSet) where
  act : G → SSetHom X X
  act_one : act 1 = SSetHom.id X
  act_mul : ∀ g h : G, act (g * h) = SSetHom.comp (act g) (act h)

/-- A simplicial subset `B ⊆ X` is `G`-invariant. -/
def IsInvariantSub {G : Type} [Group G] {X : SSet} (A : SSetAction G X) (B : SubSSet X) : Prop :=
  ∀ (g : G) (n : ℕ) (x : X.obj n), B.mem n x → B.mem n ((A.act g).app n x)

/-- Restricted action of `g ∈ G` on a `G`-invariant simplicial subset. -/
def subActHom {G : Type} [Group G] {X : SSet} (A : SSetAction G X) (B : SubSSet X)
    (hInv : IsInvariantSub A B) (g : G) : SSetHom B.toSSet B.toSSet where
  app := fun n x => ⟨(A.act g).app n x.1, hInv g n x.1 x.2⟩
  natural := fun α x => Subtype.ext ((A.act g).natural α x.1)

/-- The simplicial subset of simplices with nontrivial stabilizer under a `G`-action. -/
def nonTrivStabSub {G : Type} [Group G] {X : SSet} (A : SSetAction G X) : SubSSet X where
  mem := fun n x => ∃ g : G, g ≠ 1 ∧ (A.act g).app n x = x
  closed := fun α x ⟨g, hg, hfix⟩ =>
    ⟨g, hg, by rw [(A.act g).natural, hfix]⟩

/-- The group `G` acts freely on every degree of a simplicial subset `B ⊆ X`. -/
def ActsFreelyOn {G : Type} [Group G] {X : SSet} (A : SSetAction G X) (B : SubSSet X) : Prop :=
  ∀ (g : G) (n : ℕ) (x : X.obj n), B.mem n x → (A.act g).app n x = x → g = 1

/-- Main theorem for MO 127561:
1. For any simplicial set `X` and full simplicial subset `B`, `|complSubSSet B|` is a strong
   deformation retract of `|X| \ |B|` along the canonical inclusion.
2. Barycentric subdivision `sdComplex K` makes every subcomplex `sdSub L` full.
3. `complHom` is functorial on strict morphisms of pairs (preserving identities and composition).
4. For any `G`-simplicial set `X`: `nonTrivStabSub A` is `G`-invariant and `G` acts freely on
   `complSubSSet (nonTrivStabSub A)`; and for any `G`-invariant full `B`, `complSubSSet B` is
   `G`-invariant and the strong deformation retraction `|X| \ |B| ≃ |complSubSSet B|` is
   `G`-equivariant. -/
theorem main :
    (∀ (X : SSet) (B : SubSSet X), IsFullSubSSet B →
      ∃ (i : GeomReal (complSubSSet B).toSSet → RealCompl X B)
        (r : RealCompl X B → GeomReal (complSubSSet B).toSSet)
        (H : RealCompl X B × UnitI → RealCompl X B),
        (∀ q, (i q).1 = GeomReal.map (complSubSSet B).inclHom q) ∧
        Continuous i ∧ Continuous r ∧ Continuous H ∧
        (∀ q, r (i q) = q) ∧
        (∀ p, H (p, ⟨0, le_refl 0, zero_le_one⟩) = p) ∧
        (∀ p, H (p, ⟨1, zero_le_one, le_refl 1⟩) = i (r p)) ∧
        (∀ q u, H (i q, u) = i q)) ∧
    (∀ (V : Type) (K : SimplicialComplex V) (L : SubComplex K),
      IsFullSubSSet (sdSub L)) ∧
    ((∀ (X : SSet) (B : SubSSet X),
        complHom (StrictPairHom.id B) = SSetHom.id (complSubSSet B).toSSet) ∧
     (∀ (X Y Z : SSet) (B : SubSSet X) (C : SubSSet Y) (D : SubSSet Z)
        (g : StrictPairHom C D) (f : StrictPairHom B C),
        complHom (StrictPairHom.comp g f) = SSetHom.comp (complHom g) (complHom f))) ∧
    (∀ (G : Type) [Group G] (X : SSet) (A : SSetAction G X),
      IsInvariantSub A (nonTrivStabSub A) ∧
      ActsFreelyOn A (complSubSSet (nonTrivStabSub A)) ∧
      ∀ (B : SubSSet X), IsFullSubSSet B → IsInvariantSub A B →
        ∃ (hInvC : IsInvariantSub A (complSubSSet B))
          (i : GeomReal (complSubSSet B).toSSet → RealCompl X B)
          (r : RealCompl X B → GeomReal (complSubSSet B).toSSet)
          (H : RealCompl X B × UnitI → RealCompl X B),
          (∀ q, (i q).1 = GeomReal.map (complSubSSet B).inclHom q) ∧
          Continuous i ∧ Continuous r ∧ Continuous H ∧
          (∀ q, r (i q) = q) ∧
          (∀ p, H (p, ⟨0, le_refl 0, zero_le_one⟩) = p) ∧
          (∀ p, H (p, ⟨1, zero_le_one, le_refl 1⟩) = i (r p)) ∧
          (∀ q u, H (i q, u) = i q) ∧
          (∀ (g : G) (q : GeomReal (complSubSSet B).toSSet),
            (i (GeomReal.map (subActHom A (complSubSSet B) hInvC g) q)).1 =
              GeomReal.map (A.act g) (i q).1) ∧
          (∀ (g : G) (p p' : RealCompl X B),
            p'.1 = GeomReal.map (A.act g) p.1 →
              r p' = GeomReal.map (subActHom A (complSubSSet B) hInvC g) (r p)) ∧
          (∀ (g : G) (p p' : RealCompl X B) (u : UnitI),
            p'.1 = GeomReal.map (A.act g) p.1 →
              (H (p', u)).1 = GeomReal.map (A.act g) (H (p, u)).1)) := by
  sorry

end OMA.S_mo_127561
