import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spin Networks as Functionals on Connections Modulo Gauge Transformations (MO 376563)

Given a finite oriented graph `Γ` on vertex set `V` and edge set `E`, a gauge group `G`, and
a commutative ring `R`:
- A connection `A ∈ 𝒜 = E → G` assigns a parallel transport element `A e ∈ G` to each edge.
- A gauge transformation `g ∈ 𝒢 = V → G` acts on `𝒜` by
  `(g · A)(e) = g (tgt e) * A e * (g (src e))⁻¹`,
  yielding the moduli space `𝒜 / 𝒢` (`ModuliSpace Γ G`).
- A spin network `sn` with edge dimensions `d : E → ℕ` labels each edge `e` by a
  finite-dimensional representation `ρ_e : G →* Matrix (Fin (d e)) (Fin (d e)) R` and each
  vertex `v` by a `G`-intertwiner
  `ι_v : ⨂_{tgt e = v} R^{d e} → ⨂_{src e = v} R^{d e}`.

Concretely, the spin network evaluates on a connection `A` by contracting the parallel
transport matrices `ρ_e (A e)` with the vertex intertwiners `ι_v` over all edge-endpoint
indices:
`Ψ(A) = ∑_α ∑_β (∏_e ρ_e(A e)_{β e, α e}) (∏_v ι_v(α|_{Out v}, β|_{In v}))`.

The main theorem establishes four concrete properties of this evaluation:
1. Gauge invariance `Ψ(g · A) = Ψ(A)` and canonical descent to `𝒜 / 𝒢`.
2. Equivalence with the operator trace `Tr((⨂_v ι_v) ∘ (⨂_e ρ_e(A e)))` on the global edge
   state space.
3. Existence of the basis-changed spin network under simultaneous conjugation by invertible
   edge matrices `P e, Q e` and strict invariance of `Ψ(A)` under such basis changes.
4. Specialization to the Wilson loop trace `Tr(ρ(A))` on a single-vertex, single-loop graph
   with identity intertwiner.
-/

namespace OMA.S_mo_376563

/-- An oriented graph structure on vertex type `V` and edge type `E`. -/
structure OrientedGraph (V E : Type) where
  src : E → V
  tgt : E → V

/-- Edges incoming to a vertex `v`. -/
abbrev InEdge {V E : Type} (Γ : OrientedGraph V E) (v : V) : Type :=
  {e : E // Γ.tgt e = v}

/-- Edges outgoing from a vertex `v`. -/
abbrev OutEdge {V E : Type} (Γ : OrientedGraph V E) (v : V) : Type :=
  {e : E // Γ.src e = v}

/-- Space of connections `𝒜 = E → G` on `Γ` (parallel transport along each edge). -/
abbrev Connection (E : Type) (G : Type*) : Type _ :=
  E → G

/-- Group of gauge transformations `𝒢 = V → G` on `Γ`. -/
abbrev GaugeTrans (V : Type) (G : Type*) : Type _ :=
  V → G

/-- Gauge action `(g · A)(e) = g (tgt e) * A e * (g (src e))⁻¹`. -/
def gaugeAct {V E : Type} {G : Type*} [Group G]
    (Γ : OrientedGraph V E) (g : GaugeTrans V G) (A : Connection E G) : Connection E G :=
  fun e => g (Γ.tgt e) * A e * (g (Γ.src e))⁻¹

/-- Gauge equivalence relation on connections. -/
def GaugeEquiv {V E : Type} {G : Type*} [Group G]
    (Γ : OrientedGraph V E) (A₁ A₂ : Connection E G) : Prop :=
  ∃ g : GaugeTrans V G, gaugeAct Γ g A₁ = A₂

/-- The moduli space `𝒜 / 𝒢` of connections modulo gauge transformations. -/
def ModuliSpace {V E : Type} (Γ : OrientedGraph V E) (G : Type*) [Group G] : Type _ :=
  Quot (GaugeEquiv Γ (G := G))

/-- Multi-index indexing the standard basis of `⨂_{e ∈ E} R^{d e}`. -/
abbrev EdgeIdx {E : Type} (d : E → ℕ) : Type :=
  ∀ e : E, Fin (d e)

/-- Multi-index indexing the incoming tensor product `⨂_{tgt e = v} R^{d e}` at vertex `v`. -/
abbrev InIdx {V E : Type} (Γ : OrientedGraph V E) (d : E → ℕ) (v : V) : Type :=
  ∀ e : InEdge Γ v, Fin (d e.1)

/-- Multi-index indexing the outgoing tensor product `⨂_{src e = v} R^{d e}` at vertex `v`. -/
abbrev OutIdx {V E : Type} (Γ : OrientedGraph V E) (d : E → ℕ) (v : V) : Type :=
  ∀ e : OutEdge Γ v, Fin (d e.1)

/-- Restriction of a global edge multi-index to edges incoming to `v`. -/
def restrictIn {V E : Type} {Γ : OrientedGraph V E} {d : E → ℕ}
    (v : V) (β : EdgeIdx d) : InIdx Γ d v :=
  fun e => β e.1

/-- Restriction of a global edge multi-index to edges outgoing from `v`. -/
def restrictOut {V E : Type} {Γ : OrientedGraph V E} {d : E → ℕ}
    (v : V) (α : EdgeIdx d) : OutIdx Γ d v :=
  fun e => α e.1

/-- A spin network on `Γ` for gauge group `G` over a commutative ring `R` with edge
representation dimensions `d`: each edge `e` carries a `d e`-dimensional representation
`rep e`, and each vertex `v` carries a `G`-equivariant intertwining matrix `intertwiner v`
from incoming to outgoing edge spaces. -/
structure SpinNetwork {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (Γ : OrientedGraph V E) (G : Type*) [Group G] (R : Type*) [CommRing R] (d : E → ℕ) where
  rep : ∀ e : E, G →* Matrix (Fin (d e)) (Fin (d e)) R
  intertwiner : ∀ v : V, Matrix (OutIdx Γ d v) (InIdx Γ d v) R
  intertwines : ∀ (v : V) (h : G) (α : OutIdx Γ d v) (β : InIdx Γ d v),
    ∑ α' : OutIdx Γ d v, (∏ e : OutEdge Γ v, rep e.1 h (α e) (α' e)) * intertwiner v α' β =
    ∑ β' : InIdx Γ d v, intertwiner v α β' * (∏ e : InEdge Γ v, rep e.1 h (β' e) (β e))

/-- Concrete evaluation of a spin network on a connection `A ∈ 𝒜` by contracting all parallel
transport matrices with all vertex intertwiners. -/
def spinNetworkEval {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : OrientedGraph V E} {G : Type*} [Group G] {R : Type*} [CommRing R] {d : E → ℕ}
    (sn : SpinNetwork Γ G R d) (A : Connection E G) : R :=
  ∑ α : EdgeIdx d, ∑ β : EdgeIdx d,
    (∏ e : E, sn.rep e (A e) (β e) (α e)) *
    (∏ v : V, sn.intertwiner v (restrictOut v α) (restrictIn v β))

/-- Global parallel transport operator `⨂_e ρ_e(A e)` on the edge state space. -/
def transportMatrix {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : OrientedGraph V E} {G : Type*} [Group G] {R : Type*} [CommRing R] {d : E → ℕ}
    (sn : SpinNetwork Γ G R d) (A : Connection E G) :
    Matrix (EdgeIdx d) (EdgeIdx d) R :=
  fun β α => ∏ e : E, sn.rep e (A e) (β e) (α e)

/-- Global vertex intertwiner operator `⨂_v ι_v` on the edge state space. -/
def intertwinerMatrix {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : OrientedGraph V E} {G : Type*} [Group G] {R : Type*} [CommRing R] {d : E → ℕ}
    (sn : SpinNetwork Γ G R d) :
    Matrix (EdgeIdx d) (EdgeIdx d) R :=
  fun α β => ∏ v : V, sn.intertwiner v (restrictOut v α) (restrictIn v β)

/-- The single-vertex, single-loop graph `Γ_loop`. -/
def loopGraph : OrientedGraph Unit Unit where
  src := fun _ => ()
  tgt := fun _ => ()

/-- Predicate stating that `sn'` is obtained from `sn` by simultaneous basis change via
invertible edge matrices `P e` with inverses `Q e`. -/
def IsBasisConjugate {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : OrientedGraph V E} {G : Type*} [Group G] {R : Type*} [CommRing R] {d : E → ℕ}
    (sn sn' : SpinNetwork Γ G R d)
    (P Q : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R) : Prop :=
  (∀ e g, sn'.rep e g = P e * sn.rep e g * Q e) ∧
  (∀ v α β, sn'.intertwiner v α β =
    ∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
      (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) *
      sn.intertwiner v α' β' *
      (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)))

/-- Concrete evaluation of spin networks on `𝒜 / 𝒢`:
1. `spinNetworkEval` is gauge-invariant and descends canonically to `ModuliSpace Γ G`.
2. It equals the matrix trace `Tr(intertwinerMatrix sn * transportMatrix sn A)`.
3. For any simultaneous basis change `(P, Q)` on edge representations, a conjugate spin
   network `sn'` exists and every such `sn'` defines the exact same functional on `𝒜`.
4. On `loopGraph` with representation `ρ` and identity intertwiner, a spin network exists
   and evaluates to the Wilson loop trace `Tr(ρ(A ()))`. -/
theorem main :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (Γ : OrientedGraph V E) (G : Type) [Group G] (R : Type) [CommRing R]
        (d : E → ℕ) (sn : SpinNetwork Γ G R d),
      (∀ (g : GaugeTrans V G) (A : Connection E G),
        spinNetworkEval sn (gaugeAct Γ g A) = spinNetworkEval sn A) ∧
      (∃ f : ModuliSpace Γ G → R, ∀ A : Connection E G,
        f (Quot.mk _ A) = spinNetworkEval sn A) ∧
      (∀ A : Connection E G,
        spinNetworkEval sn A = Matrix.trace (intertwinerMatrix sn * transportMatrix sn A)) ∧
      (∀ (P Q : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R),
        (∀ e, P e * Q e = 1) → (∀ e, Q e * P e = 1) →
        (∃ sn' : SpinNetwork Γ G R d, IsBasisConjugate sn sn' P Q) ∧
        (∀ sn' : SpinNetwork Γ G R d, IsBasisConjugate sn sn' P Q →
          ∀ A : Connection E G, spinNetworkEval sn' A = spinNetworkEval sn A))) ∧
    (∀ (G : Type) [Group G] (R : Type) [CommRing R] (n : ℕ)
        (ρ : G →* Matrix (Fin n) (Fin n) R),
      ∃ sn : SpinNetwork loopGraph G R (fun _ => n),
        (∀ g, sn.rep () g = ρ g) ∧
        (∀ α β, sn.intertwiner () α β = if α ⟨(), rfl⟩ = β ⟨(), rfl⟩ then 1 else 0) ∧
        (∀ A : Connection Unit G, spinNetworkEval sn A = Matrix.trace (ρ (A ())))) := by
  sorry

end OMA.S_mo_376563
