import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

namespace OMA.S_mo_405861

/-!
# Explicit Construction of the Drinfeld Double for Quasi-Bialgebras

Following Dijkgraaf--Pasquier--Roche (1990) and Hausser--Nill (1999), the Drinfeld center
of the monoidal category of finite-dimensional representations of the twisted group
quasi-bialgebra associated to a finite group `G` and a normalized 3-cocycle
`ω : G → G → G → Kˣ` is explicitly realized by the twisted quantum double `D^ω(G)`.

Here we construct `D^ω(G)` explicitly on the basis `G × G` (representing `e_g ⊗ δ_x`)
over any commutative ring `K` and finite group `G`, together with its twisted product,
unit, twisted comultiplication `Δ`, counit `ε`, Drinfeld associator `Φ` and inverse
`Φ⁻¹`, and universal `R`-matrix `R`, and prove all quasi-triangular quasi-bialgebra
axioms (associativity, multiplicativity of `Δ`, counitality, quasi-coassociativity,
quasi-cocommutativity, both Drinfeld hexagon axioms, and the quasi-Yang--Baxter equation),
together with a concrete non-trivial witness on `ℤˣ` (isomorphic to `ℤ/2ℤ`) over `ℤ`
whose associator is non-trivial and for which the untwisted hexagon axioms strictly fail.
-/

/-- A normalized 3-cocycle `ω : G → G → G → Kˣ` on a group `G` with values in `Kˣ`. -/
def IsNormThreeCocycle {G K : Type*} [Group G] [CommRing K] (ω : G → G → G → Kˣ) : Prop :=
  (∀ x y z w : G, ω y z w * ω x (y * z) w * ω x y z = ω (x * y) z w * ω x y (z * w)) ∧
  (∀ x y : G, ω 1 x y = 1 ∧ ω x 1 y = 1 ∧ ω x y 1 = 1)

/-- The Dijkgraaf--Pasquier--Roche 2-cocycle twist `θ_x(g, h)` for multiplication in `D^ω(G)`. -/
def dprTheta {G K : Type*} [Group G] [CommRing K] (ω : G → G → G → Kˣ) (x g h : G) : Kˣ :=
  ω x g h * ω g h ((g * h)⁻¹ * x * (g * h)) * (ω g (g⁻¹ * x * g) h)⁻¹

/-- The Dijkgraaf--Pasquier--Roche 2-cocycle twist `γ_g(x, y)` for comultiplication in `D^ω(G)`. -/
def dprGamma {G K : Type*} [Group G] [CommRing K] (ω : G → G → G → Kˣ) (g x y : G) : Kˣ :=
  ω x y g * ω g (g⁻¹ * x * g) (g⁻¹ * y * g) * (ω x g (g⁻¹ * y * g))⁻¹

/-- Explicit twisted multiplication on `D^ω(G)` represented as functions `G × G → K`. -/
def dprMul {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f₁ f₂ : G × G → K) : G × G → K :=
  fun p => ∑ g : G,
    f₁ (g, p.2) * f₂ (g⁻¹ * p.1, g⁻¹ * p.2 * g) * (dprTheta ω p.2 g (g⁻¹ * p.1) : K)

/-- Multiplicative unit `1 = ∑_x (e_1 ⊗ δ_x)` of `D^ω(G)`. -/
def dprOne {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : G × G → K :=
  fun p => if p.1 = 1 then 1 else 0

/-- Tensor-square multiplication on `D^ω(G) ⊗ D^ω(G)` represented as `(G × G) × (G × G) → K`. -/
def dprMul2 {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (F₁ F₂ : (G × G) × (G × G) → K) : (G × G) × (G × G) → K :=
  fun q => ∑ g₁ : G, ∑ g₂ : G,
    F₁ ((g₁, q.1.2), (g₂, q.2.2)) *
    F₂ ((g₁⁻¹ * q.1.1, g₁⁻¹ * q.1.2 * g₁), (g₂⁻¹ * q.2.1, g₂⁻¹ * q.2.2 * g₂)) *
    (dprTheta ω q.1.2 g₁ (g₁⁻¹ * q.1.1) : K) *
    (dprTheta ω q.2.2 g₂ (g₂⁻¹ * q.2.1) : K)

/-- Multiplicative unit `1 ⊗ 1` of `D^ω(G) ⊗ D^ω(G)`. -/
def dprOne2 {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : (G × G) × (G × G) → K :=
  fun q => if q.1.1 = 1 ∧ q.2.1 = 1 then 1 else 0

/-- Tensor-cube multiplication on `D^ω(G) ⊗ D^ω(G) ⊗ D^ω(G)`. -/
def dprMul3 {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ)
    (T₁ T₂ : (G × G) × (G × G) × (G × G) → K) : (G × G) × (G × G) × (G × G) → K :=
  fun t => ∑ g₁ : G, ∑ g₂ : G, ∑ g₃ : G,
    T₁ ((g₁, t.1.2), (g₂, t.2.1.2), (g₃, t.2.2.2)) *
    T₂ ((g₁⁻¹ * t.1.1, g₁⁻¹ * t.1.2 * g₁),
        (g₂⁻¹ * t.2.1.1, g₂⁻¹ * t.2.1.2 * g₂),
        (g₃⁻¹ * t.2.2.1, g₃⁻¹ * t.2.2.2 * g₃)) *
    (dprTheta ω t.1.2 g₁ (g₁⁻¹ * t.1.1) : K) *
    (dprTheta ω t.2.1.2 g₂ (g₂⁻¹ * t.2.1.1) : K) *
    (dprTheta ω t.2.2.2 g₃ (g₃⁻¹ * t.2.2.1) : K)

/-- Multiplicative unit `1 ⊗ 1 ⊗ 1` of `D^ω(G) ⊗ D^ω(G) ⊗ D^ω(G)`. -/
def dprOne3 {G K : Type*} [Group G] [DecidableEq G] [CommRing K] :
    (G × G) × (G × G) × (G × G) → K :=
  fun t => if t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = 1 then 1 else 0

/-- Explicit twisted comultiplication `Δ : D^ω(G) → D^ω(G) ⊗ D^ω(G)`. -/
def dprDelta {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : (G × G) × (G × G) → K :=
  fun q => if q.1.1 = q.2.1 then f (q.1.1, q.1.2 * q.2.2) * (dprGamma ω q.1.1 q.1.2 q.2.2 : K) else 0

/-- Opposite comultiplication `Δ^op : D^ω(G) → D^ω(G) ⊗ D^ω(G)`. -/
def dprDeltaOp {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : (G × G) × (G × G) → K :=
  fun q => dprDelta ω f (q.2, q.1)

/-- Counit `ε : D^ω(G) → K` defined by `ε(e_g ⊗ δ_x) = δ_{x, 1}`, i.e. `ε(f) = ∑_g f(g, 1)`. -/
def dprEps {G K : Type*} [Group G] [Fintype G] [CommRing K] (f : G × G → K) : K :=
  ∑ g : G, f (g, 1)

/-- Left counit contraction `(ε ⊗ id)(Δ(f))`. -/
def dprEpsLeft {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : G × G → K :=
  fun p => ∑ g : G, dprDelta ω f ((g, 1), p)

/-- Right counit contraction `(id ⊗ ε)(Δ(f))`. -/
def dprEpsRight {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : G × G → K :=
  fun p => ∑ g : G, dprDelta ω f (p, (g, 1))

/-- Iterated comultiplication `(Δ ⊗ id)(Δ(f))` in `D^ω(G)^{⊗ 3}`. -/
def dprDeltaL {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.1.1 = t.2.1.1 then
      dprDelta ω f ((t.1.1, t.1.2 * t.2.1.2), t.2.2) * (dprGamma ω t.1.1 t.1.2 t.2.1.2 : K)
    else 0

/-- Iterated comultiplication `(id ⊗ Δ)(Δ(f))` in `D^ω(G)^{⊗ 3}`. -/
def dprDeltaR {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (f : G × G → K) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.2.1.1 = t.2.2.1 then
      dprDelta ω f (t.1, (t.2.1.1, t.2.1.2 * t.2.2.2)) * (dprGamma ω t.2.1.1 t.2.1.2 t.2.2.2 : K)
    else 0

/-- Permuted Drinfeld associator `Φ_{σ}` with `Φ = ∑ ω(x, y, z)⁻¹ (1, x) ⊗ (1, y) ⊗ (1, z)`. -/
def dprPhiPerm {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (perm : G × G × G → G × G × G) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = 1 then
      let q := perm (t.1.2, t.2.1.2, t.2.2.2)
      ((ω q.1 q.2.1 q.2.2)⁻¹ : Kˣ)
    else 0

/-- Permuted inverse Drinfeld associator `Φ_{σ}⁻¹ = ∑ ω(σ(x, y, z)) (1, x) ⊗ (1, y) ⊗ (1, z)`. -/
def dprPhiInvPerm {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) (perm : G × G × G → G × G × G) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = 1 then
      let q := perm (t.1.2, t.2.1.2, t.2.2.2)
      (ω q.1 q.2.1 q.2.2 : K)
    else 0

/-- Universal `R`-matrix `R = ∑_{a, b} (e_1 ⊗ δ_a) ⊗ (e_a ⊗ δ_b)` of `D^ω(G)`. -/
def dprR {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : (G × G) × (G × G) → K :=
  fun q => if q.1.1 = 1 ∧ q.2.1 = q.1.2 then 1 else 0

/-- `R₁₂ = R ⊗ 1` in `D^ω(G)^{⊗ 3}`. -/
def dprR12 {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : (G × G) × (G × G) × (G × G) → K :=
  fun t => if t.1.1 = 1 ∧ t.2.1.1 = t.1.2 ∧ t.2.2.1 = 1 then 1 else 0

/-- `R₁₃` in `D^ω(G)^{⊗ 3}`. -/
def dprR13 {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : (G × G) × (G × G) × (G × G) → K :=
  fun t => if t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = t.1.2 then 1 else 0

/-- `R₂₃ = 1 ⊗ R` in `D^ω(G)^{⊗ 3}`. -/
def dprR23 {G K : Type*} [Group G] [DecidableEq G] [CommRing K] : (G × G) × (G × G) × (G × G) → K :=
  fun t => if t.1.1 = 1 ∧ t.2.1.1 = 1 ∧ t.2.2.1 = t.2.1.2 then 1 else 0

/-- `(Δ ⊗ id)(R)` in `D^ω(G)^{⊗ 3}`. -/
def dprDeltaL_R {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.1.1 = t.2.1.1 then
      dprR ((t.1.1, t.1.2 * t.2.1.2), t.2.2) * (dprGamma ω t.1.1 t.1.2 t.2.1.2 : K)
    else 0

/-- `(id ⊗ Δ)(R)` in `D^ω(G)^{⊗ 3}`. -/
def dprDeltaR_R {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    (ω : G → G → G → Kˣ) : (G × G) × (G × G) × (G × G) → K :=
  fun t =>
    if t.2.1.1 = t.2.2.1 then
      dprR (t.1, (t.2.1.1, t.2.1.2 * t.2.2.2)) * (dprGamma ω t.2.1.1 t.2.1.2 t.2.2.2 : K)
    else 0

/-- Non-trivial normalized 3-cocycle on `ℤˣ` (isomorphic to `ℤ/2ℤ`) with `ω(1, 1, 1) = -1`. -/
def z2Cocycle (a b c : ℤˣ) : ℤˣ :=
  if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

/-- Basis element `e_g ⊗ δ_x` in `D^ω(G)`. -/
def dprBasis {G K : Type*} [DecidableEq G] [CommRing K] (g x : G) : G × G → K :=
  fun p => if p = (g, x) then 1 else 0

theorem main :
    (∀ (G K : Type) [Group G] [Fintype G] [DecidableEq G] [CommRing K]
      (ω : G → G → G → Kˣ), IsNormThreeCocycle ω →
      -- (1) Associative unital algebra structure on D^ω(G)
      (∀ f g h : G × G → K, dprMul ω (dprMul ω f g) h = dprMul ω f (dprMul ω g h)) ∧
      (∀ f : G × G → K, dprMul ω dprOne f = f ∧ dprMul ω f dprOne = f) ∧
      -- (2) Multiplicativity of Δ and ε, and counitality
      (∀ f g : G × G → K, dprDelta ω (dprMul ω f g) = dprMul2 ω (dprDelta ω f) (dprDelta ω g)) ∧
      (dprDelta ω (dprOne : G × G → K) = dprOne2) ∧
      (∀ f g : G × G → K, dprEps (dprMul ω f g) = dprEps f * dprEps g) ∧
      (dprEps (dprOne : G × G → K) = 1) ∧
      (∀ f : G × G → K, dprEpsLeft ω f = f ∧ dprEpsRight ω f = f) ∧
      -- (3) Invertibility of the Drinfeld associator Φ and quasi-coassociativity
      (dprMul3 ω (dprPhiPerm ω id) (dprPhiInvPerm ω id) = dprOne3 ∧
       dprMul3 ω (dprPhiInvPerm ω id) (dprPhiPerm ω id) = dprOne3) ∧
      (∀ f : G × G → K,
        dprMul3 ω (dprDeltaR ω f) (dprPhiPerm ω id) =
        dprMul3 ω (dprPhiPerm ω id) (dprDeltaL ω f)) ∧
      -- (4) Quasi-cocommutativity R · Δ(f) = Δ^op(f) · R
      (∀ f : G × G → K,
        dprMul2 ω dprR (dprDelta ω f) = dprMul2 ω (dprDeltaOp ω f) dprR) ∧
      -- (5) Both Drinfeld quasi-triangular hexagon axioms
      (dprDeltaL_R ω =
        dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.1, t.2.1)))
          (dprMul3 ω dprR13
            (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.1, t.2.2, t.2.1)))
              (dprMul3 ω dprR23 (dprPhiPerm ω id))))) ∧
      (dprDeltaR_R ω =
        dprMul3 ω (dprPhiInvPerm ω (fun t => (t.2.1, t.2.2, t.1)))
          (dprMul3 ω dprR13
            (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.1, t.1, t.2.2)))
              (dprMul3 ω dprR12 (dprPhiInvPerm ω id))))) ∧
      -- (6) Quasi-Yang--Baxter equation (qYBE)
      (dprMul3 ω dprR12
        (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.1, t.2.1)))
          (dprMul3 ω dprR13
            (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.1, t.2.2, t.2.1)))
              (dprMul3 ω dprR23 (dprPhiPerm ω id))))) =
       dprMul3 ω (dprPhiPerm ω (fun t => (t.2.2, t.2.1, t.1)))
        (dprMul3 ω dprR23
          (dprMul3 ω (dprPhiInvPerm ω (fun t => (t.2.1, t.2.2, t.1)))
            (dprMul3 ω dprR13
              (dprMul3 ω (dprPhiPerm ω (fun t => (t.2.1, t.1, t.2.2))) dprR12)))))) ∧
    -- (7) Non-trivial quasi-triangular quasi-bialgebra witness on Z/2Z over ℤ
    (IsNormThreeCocycle z2Cocycle ∧
     dprPhiPerm z2Cocycle id ≠ dprOne3 ∧
     dprDeltaL_R z2Cocycle ≠ dprMul3 z2Cocycle dprR13 dprR23 ∧
     dprDeltaR_R z2Cocycle ≠ dprMul3 z2Cocycle dprR13 dprR12 ∧
     dprMul z2Cocycle
       (dprBasis (K := ℤ) (-1 : ℤˣ) (-1 : ℤˣ))
       (dprBasis (K := ℤ) (-1 : ℤˣ) (-1 : ℤˣ)) =
       fun p => -dprBasis (K := ℤ) (1 : ℤˣ) (-1 : ℤˣ) p) := by
  sorry

end OMA.S_mo_405861
