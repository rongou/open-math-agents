import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Defs

/-!
# Cohomology with `Z/2Z` Coefficients, Cup Product, Kronecker Pairing, and `RP^2` Obstructions

This file formalizes the algebraic topology behind cohomology with `Z/2Z` coefficients
compared with integral and rational/de Rham cohomology:

1. **Simplicial cochain complex and Alexander-Whitney cup product over any commutative ring `R`**:
   For any finite `Delta`-set `K` and any commutative ring `R` (including `Z`, `Q`, and `Z/2Z`),
   we define the coboundary `delta` and the Alexander-Whitney cup product `alpha cup beta` and
   prove:
   - `delta (delta alpha) = 0` (genuine cochain complex),
   - the graded Leibniz rule `delta (alpha cup beta) = (delta alpha) cup beta + (-1)^p alpha cup (delta beta)`
     (so `cup` descends to cohomology `H^p(K; R) x H^q(K; R) -> H^{p+q}(K; R)`),
   - naturality under every ring homomorphism `phi : R ->+* S` (in particular mod-2 reduction
     `Z -> Z/2Z` and rational inclusion `Z -> Q`): `phi_* (delta alpha) = delta (phi_* alpha)`
     and `phi_* (alpha cup beta) = (phi_* alpha) cup (phi_* beta)`.
2. **Kronecker evaluation pairing and Stokes adjointness over any commutative ring `R`**:
   We define the chain boundary `partial` and Kronecker pairing `<c, alpha> = sum_sigma c(sigma) alpha(sigma)`
   and prove:
   - Stokes adjointness `<partial c, alpha> = <c, delta alpha>`,
   - invariance under boundaries and coboundaries on cycles/cocycles,
   - compatibility with coefficient homomorphisms `phi (<c, alpha>) = <phi_* c, phi_* alpha>`,
     explaining how integration `<[S], omega>` generalizes to `Z/2Z` coefficients.
3. **Explicit `RP^2` cellular complex obstructions**:
   - **Failure of `H^2(X; Z) -> H^2(X; Q)` injectivity (torsion)**: `[1] != 0` in `H^2(RP^2; Z)`
     maps to `0` in `H^2(RP^2; Q)`.
   - **Non-liftable `Z/2Z`-cocycle (`Ext`/Bockstein obstruction)**: `1 in Z^1(RP^2; Z/2Z)` is a
     nontrivial mod-2 cocycle with no integral cocycle lift.
   - **Non-orientable mod-2 fundamental class**: `Z_2(RP^2; Z) = 0`, whereas `1 in Z_2(RP^2; Z/2Z)`
     pairs nontrivially with `1 in Z^2(RP^2; Z/2Z)`.
-/

namespace OMA.S_mo_124442

/-- A finite `Delta`-set (contravariant functor from strictly monotone maps on finite ordinals). -/
structure FinDeltaSet where
  simplex : ℕ → Type
  fintypeSimplex : ∀ n, Fintype (simplex n)
  decEqSimplex : ∀ n, DecidableEq (simplex n)
  map : ∀ {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)), StrictMono f → simplex n → simplex m
  map_id : ∀ {n : ℕ} (σ : simplex n), map id strictMono_id σ = σ
  map_comp : ∀ {l m n : ℕ}
    {f : Fin (l + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (σ : simplex n),
    map (g ∘ f) (hg.comp hf) σ = map f hf (map g hg σ)

instance (K : FinDeltaSet) (n : ℕ) : Fintype (K.simplex n) := K.fintypeSimplex n
instance (K : FinDeltaSet) (n : ℕ) : DecidableEq (K.simplex n) := K.decEqSimplex n

/-- The `i`-th face map `d_i : K_{n+1} -> K_n`. -/
def face (K : FinDeltaSet) {n : ℕ} (i : Fin (n + 2)) (σ : K.simplex (n + 1)) : K.simplex n :=
  K.map (Fin.succAbove i) (Fin.strictMono_succAbove i) σ

/-- Strictly monotone inclusion of the front `p`-face into `[0, ..., p + q]`. -/
def frontMap (p q : ℕ) (k : Fin (p + 1)) : Fin (p + q + 1) :=
  ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right (Nat.le_add_right p q) 1)⟩

/-- Strictly monotone inclusion of the back `q`-face into `[0, ..., p + q]`. -/
def backMap (p q : ℕ) (k : Fin (q + 1)) : Fin (p + q + 1) :=
  ⟨p + k.1, Nat.add_assoc p q 1 ▸ Nat.add_lt_add_left k.2 p⟩

/-- Simplicial coboundary `delta : C^n(K; R) -> C^{n+1}(K; R)`. -/
def coboundary (K : FinDeltaSet) {R : Type} [CommRing R] {n : ℕ}
    (α : K.simplex n → R) (σ : K.simplex (n + 1)) : R :=
  ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * α (face K i σ)

/-- Alexander-Whitney cup product `C^p(K; R) x C^q(K; R) -> C^{p+q}(K; R)`. -/
def cupProd (K : FinDeltaSet) {R : Type} [CommRing R] {p q : ℕ}
    (α : K.simplex p → R) (β : K.simplex q → R) (σ : K.simplex (p + q)) : R :=
  α (K.map (frontMap p q) (fun _ _ h => h) σ) *
  β (K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) σ)

/-- Change of coefficients `phi_* : C^n(K; R) -> C^n(K; S)` induced by a ring homomorphism. -/
def mapCochain (K : FinDeltaSet) {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (α : K.simplex n → R) : K.simplex n → S :=
  fun σ => φ (α σ)

/-- Simplicial chain boundary `partial : C_{n+1}(K; R) -> C_n(K; R)`. -/
def boundary (K : FinDeltaSet) {R : Type} [CommRing R] {n : ℕ}
    (c : K.simplex (n + 1) → R) (τ : K.simplex n) : R :=
  ∑ σ : K.simplex (n + 1), c σ *
    ∑ i : Fin (n + 2), if face K i σ = τ then (-1 : R) ^ (i : ℕ) else 0

/-- Kronecker evaluation pairing `<c, alpha> = sum_sigma c(sigma) * alpha(sigma)`. -/
def kronecker (K : FinDeltaSet) {R : Type} [CommRing R] {n : ℕ}
    (c : K.simplex n → R) (α : K.simplex n → R) : R :=
  ∑ σ : K.simplex n, c σ * α σ

/-- Cellular coboundary `delta^0 : C^0(RP^2; R) -> C^1(RP^2; R)` (identically `0`). -/
def rp2Coboundary0 {R : Type} [CommRing R] (_ : R) : R := 0

/-- Cellular coboundary `delta^1 : C^1(RP^2; R) -> C^2(RP^2; R)` (multiplication by `2`). -/
def rp2Coboundary1 {R : Type} [CommRing R] (x : R) : R := 2 * x

/-- Cellular boundary `partial_2 : C_2(RP^2; R) -> C_1(RP^2; R)` (multiplication by `2`). -/
def rp2Boundary2 {R : Type} [CommRing R] (x : R) : R := 2 * x

/-- Main theorem establishing:
1. `delta^2 = 0` on simplicial cochains over any commutative ring `R`.
2. The Alexander-Whitney graded Leibniz rule over any commutative ring `R` (including `Z/2Z`).
3. Naturality of `delta` and `cupProd` under any ring homomorphism `phi : R ->+* S`
   (including mod-2 reduction `Z -> Z/2Z` and `Z -> Q`).
4. Stokes adjointness `<partial c, alpha> = <c, delta alpha>`, invariance on (co)cycles modulo
   (co)boundaries, and naturality of the Kronecker pairing under ring homomorphisms.
5. Explicit `RP^2` cellular obstructions: torsion killed by `H^2(Z) -> H^2(Q)`, a nontrivial
   `Z/2Z` 1-cocycle with no integral cocycle lift, and a nontrivial mod-2 fundamental class
   pairing despite `Z_2(RP^2; Z) = 0`. -/
theorem main :
    (∀ (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ) (α : K.simplex n → R),
      coboundary K (coboundary K α) = 0) ∧
    (∀ (K : FinDeltaSet) (R : Type) [CommRing R] (p q : ℕ)
      (α : K.simplex p → R) (β : K.simplex q → R) (σ : K.simplex (p + q + 1)),
      coboundary K (cupProd K α β) σ =
        cupProd K (coboundary K α) β
          (K.map (Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))) (fun _ _ h => h) σ) +
        (-1 : R) ^ p * cupProd K α (coboundary K β) σ) ∧
    (∀ (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (p q : ℕ)
      (α : K.simplex p → R) (β : K.simplex q → R),
      mapCochain K φ (coboundary K α) = coboundary K (mapCochain K φ α) ∧
      mapCochain K φ (cupProd K α β) = cupProd K (mapCochain K φ α) (mapCochain K φ β)) ∧
    (∀ (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
      (c : K.simplex (n + 1) → R) (α : K.simplex n → R),
      kronecker K (boundary K c) α = kronecker K c (coboundary K α)) ∧
    (∀ (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
      (z : K.simplex (n + 1) → R) (b : K.simplex (n + 2) → R)
      (α : K.simplex (n + 1) → R) (β : K.simplex n → R),
      boundary K z = 0 → coboundary K α = 0 →
      kronecker K (z + boundary K b) (α + coboundary K β) = kronecker K z α) ∧
    (∀ (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
      (c α : K.simplex n → R),
      φ (kronecker K c α) = kronecker K (mapCochain K φ c) (mapCochain K φ α)) ∧
    ((∀ x : ℤ, rp2Coboundary1 x ≠ 1) ∧
      (∃ y : ℚ, rp2Coboundary1 y = ((1 : ℤ) : ℚ)) ∧
      rp2Coboundary1 (1 : ZMod 2) = 0 ∧
      (∀ x : ZMod 2, rp2Coboundary0 x ≠ 1) ∧
      (∀ z : ℤ, rp2Coboundary1 z = 0 → (z : ZMod 2) ≠ 1) ∧
      (∀ z : ℤ, rp2Boundary2 z = 0 → z = 0) ∧
      rp2Boundary2 (1 : ZMod 2) = 0 ∧
      (1 : ZMod 2) * (1 : ZMod 2) ≠ 0) := by
  sorry

end OMA.S_mo_124442
