import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# Exhaustion of restrictions of holomorphic representations (MO-330522)

We answer the question in the negative using the concrete Hermitian symmetric pair
`(G, G') = (SU(2, 1), S(U(1) × U(1, 1)))` at the level of unitarizable Harish-Chandra
Lie algebra representations:
1. `𝔤' = 𝔰(𝔲(1) ⊕ 𝔲(1, 1)) ⊂ 𝔤 = 𝔰𝔲(2, 1)` is a reductive Hermitian subalgebra
   containing the center `ℂ · Z₀` of `𝔨_ℂ`, with `(𝔭')⁺ ⊂ 𝔭⁺` and `(𝔭')⁻ ⊂ 𝔭⁻`.
2. We construct an explicit infinite-dimensional irreducible unitary holomorphic
   (highest-weight) representation `τ` of `𝔤'` on `ℕ →₀ ℂ` with highest weight
   `(3, -2, -1)`, whose highest-weight vector `e₀` has `Z₀`-eigenvalue `+3`.
3. For every complex vector space `V` with a positive-definite Hermitian inner product
   and every unitary holomorphic (highest-weight) representation `ρ` of `𝔰𝔲(2, 1)` on `V`,
   every nonzero `Z₀`-eigenvector of `V` has real `Z₀`-eigenvalue `≤ 0`.
4. Consequently, no nonzero `𝔤'_ℂ`-equivariant linear map exists from `τ` into any
   unitary holomorphic representation of `𝔰𝔲(2, 1)` (in particular, `τ` does not embed
   into the restriction of any irreducible unitary holomorphic representation of `G`).
-/

namespace OMA.S_mo_330522

abbrev Mat3 := Fin 3 → Fin 3 → ℂ

def matMul3 (A B : Mat3) : Mat3 :=
  fun i k => A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

def lieBracket3 (A B : Mat3) : Mat3 :=
  matMul3 A B - matMul3 B A

def isSl3 (X : Mat3) : Prop :=
  X 0 0 + X 1 1 + X 2 2 = 0

def sigJ : Fin 3 → ℂ
  | 0 => 1
  | 1 => 1
  | 2 => -1

def sigmaSu21 (X : Mat3) : Mat3 :=
  fun i j => -(sigJ i * sigJ j) * starRingEnd ℂ (X j i)

def isSu21 (X : Mat3) : Prop :=
  isSl3 X ∧ sigmaSu21 X = X

def isKC (X : Mat3) : Prop :=
  isSl3 X ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0

def isPPlus (X : Mat3) : Prop :=
  isSl3 X ∧ X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 0 ∧
    X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 2 2 = 0

def isPMinus (X : Mat3) : Prop :=
  isSl3 X ∧ X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = 0 ∧
    X 1 1 = 0 ∧ X 1 2 = 0 ∧ X 2 2 = 0

def isGPrimeC (X : Mat3) : Prop :=
  isSl3 X ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = 0 ∧ X 2 0 = 0

def isGPrime (X : Mat3) : Prop :=
  isGPrimeC X ∧ sigmaSu21 X = X

def Z0 : Mat3 :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then -2
    else 0

def Emat (a b : Fin 3) : Mat3 :=
  fun i j => if i = a ∧ j = b then 1 else 0

def Hdiag (h0 h1 h2 : ℂ) : Mat3 :=
  fun i j =>
    if i = 0 ∧ j = 0 then h0
    else if i = 1 ∧ j = 1 then h1
    else if i = 2 ∧ j = 2 then h2
    else 0

def isHermitianIP {V : Type*} [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) : Prop :=
  (∀ u v w, ip u (v + w) = ip u v + ip u w) ∧
  (∀ u (c : ℂ) v, ip u (c • v) = c * ip u v) ∧
  (∀ u v, ip v u = starRingEnd ℂ (ip u v)) ∧
  (∀ u, (ip u u).im = 0 ∧ 0 ≤ (ip u u).re ∧ (ip u u = 0 ↔ u = 0))

def isLieRepOn {V : Type*} [AddCommGroup V] [Module ℂ V]
    (sub : Mat3 → Prop) (ρ : Mat3 → V → V) : Prop :=
  (∀ X Y, sub X → sub Y → ∀ u, ρ (X + Y) u = ρ X u + ρ Y u) ∧
  (∀ (c : ℂ) X, sub X → ∀ u, ρ (c • X) u = c • ρ X u) ∧
  (∀ X, sub X → ∀ u v, ρ X (u + v) = ρ X u + ρ X v) ∧
  (∀ X, sub X → ∀ (c : ℂ) u, ρ X (c • u) = c • ρ X u) ∧
  (∀ X Y, sub X → sub Y → ∀ u, ρ (lieBracket3 X Y) u = ρ X (ρ Y u) - ρ Y (ρ X u))

def isUnitaryRepOn {V : Type*} [AddCommGroup V] [Module ℂ V]
    (subC subR : Mat3 → Prop) (ip : V → V → ℂ) (ρ : Mat3 → V → V) : Prop :=
  isHermitianIP ip ∧
  isLieRepOn subC ρ ∧
  (∀ X, subR X → ∀ u v, ip (ρ X u) v = -ip u (ρ X v))

def isUnitaryHoloSu21 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ip : V → V → ℂ) (ρ : Mat3 → V → V) : Prop :=
  isUnitaryRepOn isSl3 isSu21 ip ρ ∧
  ∃ (v0 : V) (l0 l1 l2 : ℝ),
    v0 ≠ 0 ∧
    l0 + l1 + l2 = 0 ∧
    (∀ h0 h1 h2 : ℂ, h0 + h1 + h2 = 0 →
      ρ (Hdiag h0 h1 h2) v0 = (h0 * (l0 : ℂ) + h1 * (l1 : ℂ) + h2 * (l2 : ℂ)) • v0) ∧
    ρ (Emat 0 1) v0 = 0 ∧
    ρ (Emat 0 2) v0 = 0 ∧
    ρ (Emat 1 2) v0 = 0 ∧
    (∀ P : V → Prop,
      P 0 →
      (∀ u v, P u → P v → P (u + v)) →
      (∀ (c : ℂ) u, P u → P (c • u)) →
      P v0 →
      (∀ u, P u → P (ρ (Emat 1 0) u) ∧ P (ρ (Emat 2 0) u) ∧ P (ρ (Emat 2 1) u)) →
      ∀ u, P u)

def isIrredRepOn {V : Type*} [AddCommGroup V] [Module ℂ V]
    (subC : Mat3 → Prop) (ρ : Mat3 → V → V) : Prop :=
  (∃ v : V, v ≠ 0) ∧
  ∀ P : V → Prop,
    P 0 →
    (∀ u v, P u → P v → P (u + v)) →
    (∀ (c : ℂ) u, P u → P (c • u)) →
    (∀ X, subC X → ∀ u, P u → P (ρ X u)) →
    (∃ w : V, w ≠ 0 ∧ P w) →
    ∀ u, P u

noncomputable def τIp (u v : ℕ →₀ ℂ) : ℂ :=
  u.sum (fun k c => starRingEnd ℂ c * v k)

noncomputable def τBasisAct (X : Mat3) (k : ℕ) : ℕ →₀ ℂ :=
  Finsupp.single k (3 * X 0 0 + (-2 - (k : ℂ)) * X 1 1 + (-1 + (k : ℂ)) * X 2 2) +
  Finsupp.single (k + 1) (((k : ℂ) + 1) * X 2 1) +
  (match k with
   | 0 => 0
   | n + 1 => Finsupp.single n (-((n : ℂ) + 1) * X 1 2))

noncomputable def τAct (X : Mat3) (u : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  u.sum (fun k c => c • τBasisAct X k)

theorem main :
    ((∀ X Y, isGPrimeC X → isGPrimeC Y → isGPrimeC (lieBracket3 X Y)) ∧
      (∀ X, isGPrimeC X → isGPrimeC (sigmaSu21 X)) ∧
      isGPrimeC Z0 ∧
      (∀ X, isKC X → lieBracket3 Z0 X = 0) ∧
      (isGPrimeC (Emat 1 2) ∧ isPPlus (Emat 1 2)) ∧
      (isGPrimeC (Emat 2 1) ∧ isPMinus (Emat 2 1))) ∧
    (isUnitaryRepOn isGPrimeC isGPrime τIp τAct ∧
      isIrredRepOn isGPrimeC τAct ∧
      τAct (Emat 1 2) (Finsupp.single 0 (1 : ℂ)) = 0 ∧
      τAct Z0 (Finsupp.single 0 (1 : ℂ)) = (3 : ℂ) • Finsupp.single 0 (1 : ℂ)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (ρ : Mat3 → V → V),
      isUnitaryHoloSu21 ip ρ →
      ∀ (w : V) (c : ℝ), w ≠ 0 → ρ Z0 w = (c : ℂ) • w → c ≤ 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (ρ : Mat3 → V → V),
      isUnitaryHoloSu21 ip ρ →
      ∀ (Φ : (ℕ →₀ ℂ) → V),
        (∀ u v, Φ (u + v) = Φ u + Φ v) →
        (∀ (c : ℂ) u, Φ (c • u) = c • Φ u) →
        (∀ X, isGPrimeC X → ∀ u, Φ (τAct X u) = ρ X (Φ u)) →
        ∀ u, Φ u = 0) := by
  sorry

end OMA.S_mo_330522
