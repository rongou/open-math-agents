import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_mo_375449

universe u

/-- A topological groupoid structure on unit space `Obj` and arrow space `Mor`. -/
structure TopGroupoid (Obj Mor : Type u) [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] where
  src : Mor → Obj
  rng : Mor → Obj
  inv : Mor → Mor
  src_inv : ∀ g, src (inv g) = rng g
  rng_inv : ∀ g, rng (inv g) = src g
  inv_inv : ∀ g, inv (inv g) = g

/-- A compact open patch `U ⊆ Y` on which the anchor map `p : Y → Obj` is injective
with compact open image `p '' U`. -/
structure LocalPatch {Obj Y : Type u} [TopologicalSpace Obj] [TopologicalSpace Y]
    (p : Y → Obj) where
  carrier : Set Y
  isCompact_carrier : IsCompact carrier
  isOpen_carrier : IsOpen carrier
  isOpen_image : IsOpen (p '' carrier)
  injOn : Set.InjOn p carrier

/-- A typed `G`-simplicial complex `(Y, Δ)` of dimension at most `n`
(MathOverflow 375449). -/
structure TypedGSimplicialComplex {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] (G : TopGroupoid Obj Mor) (Y T : Type u)
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T] (n : ℕ) where
  p : Y → Obj
  continuous_p : Continuous p
  /-- Local homeomorphism condition on the anchor map `p : Y → G^{(0)}`. -/
  local_patch : ∀ y : Y, ∃ U : LocalPatch p, y ∈ U.carrier
  /-- Groupoid action of `G` on the vertex space `Y` along `p`. -/
  act : ∀ (g : Mor) (y : Y), p y = G.src g → Y
  p_act : ∀ (g : Mor) (y : Y) (hy : p y = G.src g), p (act g y hy) = G.rng g
  act_inv : ∀ (g : Mor) (y : Y) (hy : p y = G.src g),
    act (G.inv g) (act g y hy) ((p_act g y hy).trans (G.src_inv g).symm) = y
  /-- Collection `Δ` of finite non-empty simplices of dimension at most `n`. -/
  simplices : Set (Finset Y)
  simplex_nonempty : ∀ σ ∈ simplices, σ.Nonempty
  simplex_card_le : ∀ σ ∈ simplices, σ.card ≤ n + 1
  simplex_in_fiber : ∀ σ ∈ simplices, ∃ x : Obj, ∀ y ∈ σ, p y = x
  simplex_downward : ∀ σ ∈ simplices, ∀ τ : Finset Y, τ.Nonempty → τ ⊆ σ → τ ∈ simplices
  /-- `G`-invariance of the simplex family `Δ`. -/
  simplex_act : ∀ (g : Mor) (σ : Finset Y), σ ∈ simplices →
    (∀ y ∈ σ, p y = G.src g) →
    ∃ σ' ∈ simplices,
      (∀ y ∈ σ', p y = G.rng g) ∧
      (∀ y (hy : p y = G.src g), y ∈ σ ↔ act g y hy ∈ σ')
  /-- Typing map `τ : Y → T` into discrete `T`: continuous, `G`-invariant, and injective
  on each simplex. -/
  typeMap : Y → T
  continuous_typeMap : Continuous typeMap
  typeMap_inv : ∀ (g : Mor) (y : Y) (hy : p y = G.src g), typeMap (act g y hy) = typeMap y
  typeMap_inj : ∀ σ ∈ simplices, Set.InjOn typeMap (σ : Set Y)

/-- Points of the geometric realization `|Δ|` of a `G`-simplicial complex:
barycentric weight functions `η : Y → ℝ` supported on a simplex `supp ∈ Δ`. -/
structure GeomRealization {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n) where
  val : Y → ℝ
  supp : Finset Y
  base : Obj
  supp_mem : supp ∈ K.simplices
  supp_fiber : ∀ y ∈ supp, K.p y = base
  pos_of_mem : ∀ y ∈ supp, 0 < val y
  zero_of_not_mem : ∀ y, y ∉ supp → val y = 0
  sum_eq_one : ∑ y ∈ supp, val y = 1

/-- Weight of a geometric realization point `η ∈ |Δ|` on a local patch `U ⊆ Y`. -/
noncomputable def patchWeight {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} {K : TypedGSimplicialComplex G Y T n}
    (U : LocalPatch K.p) (η : GeomRealization K) : ℝ :=
  letI := Classical.decPred (· ∈ U.carrier)
  ∑ y ∈ η.supp, if y ∈ U.carrier then η.val y else 0

/-- Standard topology on the geometric realization `|Δ|`: the coarsest topology making
the basepoint map `base : |Δ| → G^{(0)}` and all local-patch evaluation maps
`patchWeight U : |Δ| → ℝ` continuous. -/
noncomputable instance instGeomTopology {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n) :
    TopologicalSpace (GeomRealization K) :=
  TopologicalSpace.induced GeomRealization.base (inferInstance : TopologicalSpace Obj) ⊓
    ⨅ U : LocalPatch K.p,
      TopologicalSpace.induced (patchWeight U) (inferInstance : TopologicalSpace ℝ)

/-- Graph of the groupoid action of `g ∈ G` on `|Δ|`: `η' = g · η`. -/
def IsGAct {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n)
    (g : Mor) (η η' : GeomRealization K) : Prop :=
  η.base = G.src g ∧
  η'.base = G.rng g ∧
  ∀ (y : Y) (hy : K.p y = G.src g), η'.val (K.act g y hy) = η.val y

/-- The `j`-skeleton `Z_j ⊆ |Δ|` consisting of points whose support has at most `j + 1` vertices. -/
def skeleton {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n) (j : ℕ) :
    Set (GeomRealization K) :=
  { η | η.supp.card ≤ j + 1 }

/-- The `j`-stratum `Z_j \ Z_{j-1}` (with `Z_{-1} = ∅`), i.e., the open `j`-simplices. -/
def stratum {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n) (j : ℕ) :
    Set (GeomRealization K) :=
  match j with
  | 0 => skeleton K 0
  | m + 1 => skeleton K (m + 1) \ skeleton K m

/-- The open standard `j`-simplex `σ̊_j = { t : Fin (j + 1) → ℝ | (∀ i, 0 < t i) ∧ ∑ t = 1 }`. -/
abbrev OpenSimplex (j : ℕ) : Type :=
  { t : Fin (j + 1) → ℝ // (∀ i : Fin (j + 1), 0 < t i) ∧ ∑ i : Fin (j + 1), t i = 1 }

/-- The subspace `Σ_j ⊆ |Δ|` of barycenters (centers) of `j`-simplices. -/
def Barycenters {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
    {n : ℕ} (K : TypedGSimplicialComplex G Y T n) (j : ℕ) :
    Set (GeomRealization K) :=
  { η | η.supp.card = j + 1 ∧ ∀ y ∈ η.supp, η.val y = ((j + 1 : ℕ) : ℝ)⁻¹ }

/-- **Skeleton decomposition of a typed `G`-simplicial complex (MathOverflow 375449).**

For any typed `G`-simplicial complex `K = (Y, Δ)` of dimension at most `n`:
1. The skeleta `Z_0 ⊆ Z_1 ⊆ ⋯ ⊆ Z_n = |Δ|` form an increasing filtration of `|Δ|` by closed
   `G`-invariant subsets (where `G` acts uniquely on fibers of `base`).
2. Every point `η` in the `j`-stratum `Z_j \ Z_{j-1}` has `Card(supp(η)) = j + 1`.
3. For every `j ≤ n`, there is a `G`-equivariant homeomorphism
   `Φ_j : (Z_j \ Z_{j-1}) ≃ₜ σ̊_j × Σ_j` between the `j`-stratum and the product of the open
   standard `j`-simplex with the subspace `Σ_j` of barycenters of `j`-simplices. -/
theorem main :
    ∀ {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
      [TopologicalSpace Mor] (G : TopGroupoid Obj Mor)
      [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
      (n : ℕ) (K : TypedGSimplicialComplex G Y T n),
      (∀ (g : Mor) (η : GeomRealization K), η.base = G.src g →
        ∃! η' : GeomRealization K, IsGAct K g η η') ∧
      (∀ j : ℕ, skeleton K j ⊆ skeleton K (j + 1)) ∧
      (skeleton K n = Set.univ) ∧
      (∀ j : ℕ, IsClosed (skeleton K j)) ∧
      (∀ j : ℕ, ∀ (g : Mor) (η η' : GeomRealization K),
        IsGAct K g η η' → η ∈ skeleton K j → η' ∈ skeleton K j) ∧
      (∀ j : ℕ, ∀ η ∈ stratum K j, η.supp.card = j + 1) ∧
      (∀ j : ℕ, j ≤ n →
        ∃ Φ : (stratum K j) ≃ₜ (OpenSimplex j × Barycenters K j),
          ∀ (g : Mor) (η η' : stratum K j),
            IsGAct K g η.1 η'.1 →
              (Φ η').1 = (Φ η).1 ∧ IsGAct K g (Φ η).2.1 (Φ η').2.1) := by
  sorry

end OMA.S_mo_375449
