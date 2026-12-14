import Mathlib.Logic.Basic

/-!
# MathOverflow 393256: When is the dual block decomposition a CW decomposition?

For a simplicial complex `K` (e.g. a triangulated homology manifold), Munkres's dual block
decomposition assigns to each simplex `σ ∈ K` the closed dual block `D̄(σ)` in the barycentric
subdivision `sd K` (chains `σ₁ ≻ ⋯ ≻ σₖ` with `σₖ ⊇ σ`), its boundary `Ḋ(σ)` (chains with
`σₖ ≻ σ`), and the open dual block `D(σ) = D̄(σ) \ Ḋ(σ)` (chains with `σₖ = σ`).

We formalize the exact combinatorial resolution of both parts of the question:
1. **Dual Block Structure**: `D̄(σ) = D(σ) ⊔ Ḋ(σ)` is a disjoint union; the open dual blocks
   `{D(σ) | σ ∈ K}` partition `sd K`; `Ḋ(σ) = ⋃_{τ ≻ σ} D̄(τ)` lies in the lower-dimensional
   dual skeleton; `D̄(σ) = ⋂_{v ∈ σ} D̄(v)`; and `D̄(σ) = Ḋ(σ) * σ̂` is the cone on `Ḋ(σ)`.
2. **Exact Link Isomorphism & Barycenter Link Join**: For every `σ ∈ K`, there is a canonical
   simplicial isomorphism `Ḋ(σ) ≅ sd(Lk(σ, K))` (induced by `τ ↦ τ \ σ` and `η ↦ σ ∪ η`),
   and `Lk(σ̂, sd K) = Ḋ(σ) * sd(∂σ)`. Hence `D̄(σ) ≅ c * sd(Lk(σ, K))` is a closed ball with
   sphere boundary if and only if `Lk(σ, K)` is a sphere (guaranteed for PL triangulations).
3. **Double Suspension Obstruction**: For any simplicial complex `L`, the double suspension
   `Σ² L = S⁰ * S⁰ * L` contains the suspension edge `e` whose link `Lk(e, Σ² L)` is
   simplicially isomorphic to `L`, and hence `Ḋ(e) ≅ sd(L)`. Thus when `L` is a non-sphere
   homology 3-sphere (e.g. Poincaré's `H³`, where `Σ² H³ ≅ S⁵` is a non-PL triangulated
   5-manifold), `Ḋ(e)` is not a sphere and the dual block decomposition is not a CW decomposition.
4. **Explicit PL Witness (`∂Δ² ≅ S¹`)**: Every vertex link in `∂Δ²` is a 0-sphere (2 vertices,
   no edges), every edge link is empty (`S⁻¹`), and every closed dual block of a vertex is a
   subdivided 1-cell with 2-point boundary.
-/

namespace OMA.S_mo_393256

/-- Subset relation on Boolean-valued simplices `σ τ : V → Bool`. -/
def sSubset {V : Type} (σ τ : V → Bool) : Prop :=
  ∀ v, σ v = true → τ v = true

/-- Strict face relation `σ ≺ τ` (`τ` has `σ` as a proper face). -/
def sStrict {V : Type} (σ τ : V → Bool) : Prop :=
  sSubset σ τ ∧ ∃ v, τ v = true ∧ σ v = false

/-- Nonemptiness of a simplex. -/
def sNonempty {V : Type} (σ : V → Bool) : Prop :=
  ∃ v, σ v = true

/-- Disjointness of two simplices. -/
def sDisjoint {V : Type} (σ τ : V → Bool) : Prop :=
  ∀ v, σ v = true → τ v = false

/-- Union of two simplices. -/
def sUnion {V : Type} (σ τ : V → Bool) : V → Bool :=
  fun v => σ v || τ v

/-- Set difference `τ \ σ` of two simplices. -/
def sDiff {V : Type} (τ σ : V → Bool) : V → Bool :=
  fun v => τ v && !(σ v)

/-- Abstract simplicial complex on vertex type `V`, encoded by its nonempty faces. -/
structure SimpComplex (V : Type) where
  mem : (V → Bool) → Prop
  nonempty : ∀ σ, mem σ → sNonempty σ
  down_closed : ∀ {σ τ}, mem τ → sNonempty σ → sSubset σ τ → mem σ

/-- Strictly descending chain `σ₁ ≻ σ₂ ≻ ⋯ ≻ σₖ` of simplices. -/
def IsStrictDesc {V : Type} : List (V → Bool) → Prop
  | [] => True
  | [_] => True
  | σ :: τ :: rest => sStrict τ σ ∧ IsStrictDesc (τ :: rest)

/-- Simplices of the barycentric subdivision `sd K`: nonempty strictly descending chains in `K`. -/
def IsSdSimplex {V : Type} (K : SimpComplex V) (c : List (V → Bool)) : Prop :=
  c ≠ [] ∧ (∀ σ, σ ∈ c → K.mem σ) ∧ IsStrictDesc c

/-- Last (smallest) simplex of a chain `σ₁ ≻ ⋯ ≻ σₖ`. -/
def chainLast {V : Type} : List (V → Bool) → Option (V → Bool)
  | [] => none
  | [σ] => some σ
  | _ :: rest => chainLast rest

/-- Closed dual block `D̄(σ)` in `sd K`: chains whose simplices all contain `σ`. -/
def InClosedDual {V : Type} (K : SimpComplex V) (σ : V → Bool) (c : List (V → Bool)) : Prop :=
  IsSdSimplex K c ∧ ∀ τ, τ ∈ c → sSubset σ τ

/-- Dual block boundary `Ḋ(σ)` in `sd K`: chains whose simplices all strictly contain `σ`. -/
def InDualBdry {V : Type} (K : SimpComplex V) (σ : V → Bool) (c : List (V → Bool)) : Prop :=
  IsSdSimplex K c ∧ ∀ τ, τ ∈ c → sStrict σ τ

/-- Open dual block `D(σ)` in `sd K`: chains whose smallest simplex is `σ`. -/
def InOpenDual {V : Type} (K : SimpComplex V) (σ : V → Bool) (c : List (V → Bool)) : Prop :=
  IsSdSimplex K c ∧ chainLast c = some σ

/-- Barycentric subdivision of the boundary `∂σ`: chains whose simplices are all proper faces of `σ`. -/
def InSdBdry {V : Type} (K : SimpComplex V) (σ : V → Bool) (c : List (V → Bool)) : Prop :=
  IsSdSimplex K c ∧ ∀ τ, τ ∈ c → sStrict τ σ

/-- Link of a simplex `σ` in `K`: nonempty simplices `η` disjoint from `σ` with `σ ∪ η ∈ K`. -/
def linkComplex {V : Type} (K : SimpComplex V) (σ : V → Bool) : SimpComplex V where
  mem := fun η => K.mem η ∧ sDisjoint σ η ∧ K.mem (sUnion σ η)
  nonempty := fun _ h => K.nonempty _ h.1
  down_closed := fun {η₁ η₂} h₂ hne hsub => by
    refine ⟨K.down_closed h₂.1 hne hsub, ?_, ?_⟩
    · intro v hσ
      cases hη₁ : η₁ v with
      | false => rfl
      | true => exact absurd (hsub v hη₁) (by rw [h₂.2.1 v hσ]; intro h; cases h)
    · refine K.down_closed h₂.2.2 ?_ ?_
      · rcases hne with ⟨v, hv⟩
        exact ⟨v, by unfold sUnion; rw [hv]; cases σ v <;> rfl⟩
      · intro v hv
        unfold sUnion at hv ⊢
        cases hσ : σ v with
        | true => rfl
        | false =>
          rw [hσ] at hv
          exact hsub v hv

/-- Map from chains in `Ḋ(σ)` to chains in `sd(Lk(σ, K))` via `τ ↦ τ \ σ`. -/
def dualToLink {V : Type} (σ : V → Bool) (c : List (V → Bool)) : List (V → Bool) :=
  c.map (fun τ => sDiff τ σ)

/-- Map from chains in `sd(Lk(σ, K))` to chains in `Ḋ(σ)` via `η ↦ σ ∪ η`. -/
def linkToDual {V : Type} (σ : V → Bool) (c : List (V → Bool)) : List (V → Bool) :=
  c.map (fun η => sUnion σ η)

/-- Suspension of a simplicial complex `L` on `V`: `Σ L = S⁰ * L` on `Sum Bool V`. -/
def suspComplex {V : Type} (L : SimpComplex V) : SimpComplex (Sum Bool V) where
  mem := fun σ =>
    sNonempty σ ∧
    ¬ (σ (Sum.inl false) = true ∧ σ (Sum.inl true) = true) ∧
    (sNonempty (fun v => σ (Sum.inr v)) → L.mem (fun v => σ (Sum.inr v)))
  nonempty := fun _ h => h.1
  down_closed := fun {σ τ} hτ hne hsub => by
    refine ⟨hne, ?_, ?_⟩
    · intro hboth
      exact hτ.2.1 ⟨hsub _ hboth.1, hsub _ hboth.2⟩
    · intro hneV
      have hτV : sNonempty (fun v => τ (Sum.inr v)) := by
        rcases hneV with ⟨v, hv⟩
        exact ⟨v, hsub (Sum.inr v) hv⟩
      exact L.down_closed (hτ.2.2 hτV) hneV (fun v hv => hsub (Sum.inr v) hv)

/-- Double suspension `Σ² L = Σ(Σ L)` on `Sum Bool (Sum Bool V)`. -/
def doubleSuspComplex {V : Type} (L : SimpComplex V) : SimpComplex (Sum Bool (Sum Bool V)) :=
  suspComplex (suspComplex L)

/-- The canonical 1-simplex (edge) joining the outer pole `inl false` and inner pole `inr (inl false)`
in the double suspension `Σ² L`. -/
def doubleSuspEdge {V : Type} : Sum Bool (Sum Bool V) → Bool
  | Sum.inl false => true
  | Sum.inr (Sum.inl false) => true
  | _ => false

/-- Embed a simplex `η` of `L` into `Σ² L` on the base vertices `inr (inr v)`. -/
def embedInDoubleSusp {V : Type} (η : V → Bool) : Sum Bool (Sum Bool V) → Bool
  | Sum.inr (Sum.inr v) => η v
  | _ => false

/-- Project a simplex of `Σ² L` onto its `V`-coordinates. -/
def projFromDoubleSusp {V : Type} (σ : Sum Bool (Sum Bool V) → Bool) : V → Bool :=
  fun v => σ (Sum.inr (Sum.inr v))

/-- Singleton simplex `{v}` on `Fin 3`. -/
def fin3Single (v : Fin 3) : Fin 3 → Bool :=
  fun x => decide (x = v)

/-- Boundary of the 2-simplex `∂Δ² ≅ S¹`: all nonempty proper subsets of `Fin 3`. -/
def bdDelta2 : SimpComplex (Fin 3) where
  mem := fun σ => sNonempty σ ∧ ∃ v : Fin 3, σ v = false
  nonempty := fun _ h => h.1
  down_closed := fun {σ τ} hτ hne hsub => by
    refine ⟨hne, ?_⟩
    rcases hτ.2 with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    cases hσv : σ v with
    | false => rfl
    | true => exact absurd (hsub v hσv) (by rw [hv]; intro h; cases h)

/-- Main theorem resolving MathOverflow 393256. -/
theorem main :
    -- Part 1: Munkres dual block decomposition structure (partition, skeleton, intersection, cone)
    (∀ (V : Type) (K : SimpComplex V),
      -- (1a) Closed dual block splits disjointly into open dual block and dual boundary
      (∀ σ c, InOpenDual K σ c → InClosedDual K σ c) ∧
      (∀ σ c, InDualBdry K σ c → InClosedDual K σ c) ∧
      (∀ σ c, ¬ (InOpenDual K σ c ∧ InDualBdry K σ c)) ∧
      (∀ σ c, InClosedDual K σ c → ¬ InDualBdry K σ c → InOpenDual K σ c) ∧
      -- (1b) Open dual blocks partition all simplices of sd K
      (∀ c, IsSdSimplex K c →
        ∃ σ, K.mem σ ∧ InOpenDual K σ c ∧ ∀ σ', InOpenDual K σ' c → σ' = σ) ∧
      -- (1c) Dual boundary equals the union of closed dual blocks of proper cofaces
      (∀ σ c, InDualBdry K σ c ↔ ∃ τ, K.mem τ ∧ sStrict σ τ ∧ InClosedDual K τ c) ∧
      -- (1d) Vertex-intersection characterization D̄(σ) = ⋂_{v ∈ σ} D̄(v)
      (∀ (eqb : V → V → Bool), (∀ x y, eqb x y = true ↔ x = y) →
        ∀ σ c, IsSdSimplex K c →
          (InClosedDual K σ c ↔ ∀ v, σ v = true → InClosedDual K (eqb v) c)) ∧
      -- (1e) Cone structure D̄(σ) = Ḋ(σ) * σ̂
      (∀ σ, K.mem σ →
        (∀ c, InDualBdry K σ c → InOpenDual K σ (c ++ [σ])) ∧
        (∀ c, InOpenDual K σ c → c = [σ] ∨ ∃ c', InDualBdry K σ c' ∧ c = c' ++ [σ]))) ∧
    -- Part 2: Exact isomorphism Ḋ(σ) ≅ sd(Lk(σ, K)) and join Lk(σ̂, sd K) = Ḋ(σ) * sd(∂σ)
    (∀ (V : Type) (K : SimpComplex V) (σ : V → Bool), K.mem σ →
      (∀ c, InDualBdry K σ c → IsSdSimplex (linkComplex K σ) (dualToLink σ c)) ∧
      (∀ c, IsSdSimplex (linkComplex K σ) c → InDualBdry K σ (linkToDual σ c)) ∧
      (∀ c, InDualBdry K σ c → linkToDual σ (dualToLink σ c) = c) ∧
      (∀ c, IsSdSimplex (linkComplex K σ) c → dualToLink σ (linkToDual σ c) = c) ∧
      (∀ c,
        (IsSdSimplex K c ∧ (∀ τ, τ ∈ c → τ ≠ σ) ∧
          ∃ c_hi c_lo, c = c_hi ++ c_lo ∧ IsSdSimplex K (c_hi ++ σ :: c_lo)) ↔
        (∃ c_hi c_lo, c = c_hi ++ c_lo ∧ (c_hi ≠ [] ∨ c_lo ≠ []) ∧
          (c_hi = [] ∨ InDualBdry K σ c_hi) ∧
          (c_lo = [] ∨ InSdBdry K σ c_lo)))) ∧
    -- Part 3: Double suspension obstruction: Lk(e, Σ² L) ≅ L and Ḋ(e) ≅ sd(L)
    (∀ (V : Type) (L : SimpComplex V),
      (doubleSuspComplex L).mem doubleSuspEdge ∧
      (∀ η, L.mem η → (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η)) ∧
      (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ → L.mem (projFromDoubleSusp τ)) ∧
      (∀ η : V → Bool, projFromDoubleSusp (embedInDoubleSusp η) = η) ∧
      (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ →
        embedInDoubleSusp (projFromDoubleSusp τ) = τ) ∧
      (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
        IsSdSimplex L ((dualToLink doubleSuspEdge c).map projFromDoubleSusp)) ∧
      (∀ c, IsSdSimplex L c →
        InDualBdry (doubleSuspComplex L) doubleSuspEdge
          (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))) ∧
      (∀ c, IsSdSimplex L c →
        ((dualToLink doubleSuspEdge
          (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))).map projFromDoubleSusp) = c) ∧
      (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
        linkToDual doubleSuspEdge
          (((dualToLink doubleSuspEdge c).map projFromDoubleSusp).map embedInDoubleSusp) = c)) ∧
    -- Part 4: Explicit PL witness ∂Δ² ≅ S¹
    ((∀ v : Fin 3,
        bdDelta2.mem (fin3Single v) ∧
        ∀ η, (linkComplex bdDelta2 (fin3Single v)).mem η ↔
          ∃ w : Fin 3, w ≠ v ∧ η = fin3Single w) ∧
     (∀ e : Fin 3 → Bool, bdDelta2.mem e → (∃ u v : Fin 3, u ≠ v ∧ e u = true ∧ e v = true) →
        ∀ η, ¬ (linkComplex bdDelta2 e).mem η)) := by
  sorry

end OMA.S_mo_393256
