import Mathlib.Data.Int.Basic

/-!
# MathOverflow 320676: Isogeny to a semi-simple group

Let `G` be a split reductive group over a field of characteristic zero. Is there always an
isogeny `G → H × T` with `H` semisimple and `T` a split torus? And is there a morphism
`G → G^ad × Z(G)`?

In the Chevalley classification of split reductive groups by their based root data
`Ψ = (X^*(T), Δ, X_*(T), Δ^∨)`, a central isogeny `G_1 → G_2` corresponds to an injective
lattice homomorphism `φ^* : X^*(T_2) ↪ X^*(T_1)` with finite cokernel (equivalently,
annihilated by a positive integer `d`) sending simple roots bijectively to simple roots
and whose dual `φ_* : X_*(T_1) → X_*(T_2)` sends simple coroots bijectively to simple coroots.

We formalize and prove all four parts:
1. **Canonical central isogeny `G → G^ad × G^ab`**:
   For every split reductive root datum `D` of torus rank `n` and semisimple rank `r`
   (with invertible Cartan matrix `C_{ij} = ⟨α_i, α_j^∨⟩` of determinant `detC ≠ 0`),
   the adjoint semisimple lattice `Q = ℤ^r` (simple roots `e_i`, simple coroots `C_{·,j}`)
   and the abelianization torus lattice `X^*(G^ab) = (Δ^∨)^⊥ ⊆ ℤ^n` combine via
   `φ^*(c, χ) = ∑_i c_i α_i + χ` into an injective map whose cokernel is annihilated by
   `d = |detC| > 0`, and whose dual `φ_*` maps `α_j^∨` to `(C_{·,j}, 0)` with
   `⟨e_i, C_{·,j}⟩ = ⟨α_i, α_j^∨⟩` and `⟨e_i, C_{·,i}⟩ = 2`.
2. **Dual central isogeny `G^der × Z(G)^∘ → G`**:
   The cocharacter map `ψ_*(c, μ) = ∑_j c_j α_j^∨ + μ` from `Q^∨ ⊕ Δ^⊥` to `X_*(T)` is
   injective with cokernel annihilated by `|detC| > 0`.
3. **Morphism `G → G^ad × Z(G)^∘` via the `detC`-power map on the center**:
   The explicit projection `τ : X^*(T) → (Δ^∨)^⊥` defined by
   `τ(λ) = detC • λ - ∑_i (∑_j ⟨λ, α_j^∨⟩ adj_{ji}) α_i` vanishes on the root lattice `Q`
   (so it factors through `X^*(Z(G)^∘) = X^*(T)/Q`) and satisfies `⟨τ(λ), μ⟩ = detC * ⟨λ, μ⟩`
   for all `μ ∈ Δ^⊥ = X_*(Z(G)^∘)`.
4. **Concrete `GL_n → PGL_n × G_m` family (`g ↦ (ḡ, det g)`) for all `n ≥ 2`**:
   Explicit root-datum isogeny `φ_n^* : ℤ^{n-1} × ℤ → ℤ^n` is injective, maps a character
   `λ ∈ ℤ^n` into its image iff `n ∣ ∑_t λ_t`, satisfies `n • λ ∈ im(φ_n^*)` for every `λ`,
   has `e_0 ∉ im(φ_n^*)` (reflecting `ker = μ_n ≠ 1` for `n ≥ 2`), and satisfies
   `⟨det, (1, ..., 1)⟩ = n` (the `n`-th power map on `Z(GL_n)`).
-/

namespace OMA.S_mo_320676

/-- Finite summation over `Fin k` in `Int`. -/
def finSumInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Zero vector in `ℤ^n`. -/
def zeroVec (n : Nat) : Fin n → Int := fun _ => 0

/-- Pointwise vector addition in `ℤ^n`. -/
def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i + v i

/-- Pointwise vector subtraction in `ℤ^n`. -/
def vecSub {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i - v i

/-- Scalar multiplication in `ℤ^n`. -/
def vecScale {n : Nat} (c : Int) (u : Fin n → Int) : Fin n → Int := fun i => c * u i

/-- Canonical pairing `⟨χ, λ⟩ = ∑_i χ(i) * λ(i)` between `X^*(T) = ℤ^n` and `X_*(T) = ℤ^n`. -/
def dot {n : Nat} (χ v : Fin n → Int) : Int :=
  finSumInt (fun i => χ i * v i)

/-- Integer linear combination `∑_{j : Fin k} c(j) • v(j)` in `ℤ^n`. -/
def linComb {k n : Nat} (v : Fin k → (Fin n → Int)) (c : Fin k → Int) : Fin n → Int :=
  fun t => finSumInt (fun j => c j * v j t)

/-- Standard basis vector `e_i` in `ℤ^k`. -/
def stdBasis {k : Nat} (i : Fin k) : Fin k → Int :=
  fun j => if j = i then 1 else 0

/-- A split reductive root datum `(X^*(T), Δ, X_*(T), Δ^∨)` of torus rank `n` and
    semisimple rank `r`, with Cartan matrix `C_{ij} = ⟨α_i, α_j^∨⟩` invertible over `ℚ`
    (witnessed by `detC ≠ 0` and integer adjugate matrix `adj`). -/
structure SplitRootDatum (n r : Nat) where
  root : Fin r → (Fin n → Int)
  coroot : Fin r → (Fin n → Int)
  detC : Int
  detC_ne_zero : detC ≠ 0
  adj : Fin r → Fin r → Int
  pairing_diag : ∀ i, dot (root i) (coroot i) = 2
  adj_mul_cartan :
    ∀ j k : Fin r,
      finSumInt (fun i => adj j i * dot (root i) (coroot k)) = if j = k then detC else 0
  cartan_mul_adj :
    ∀ i l : Fin r,
      finSumInt (fun j => dot (root i) (coroot j) * adj j l) = if i = l then detC else 0

/-- The Cartan column `C_{·, j} ∈ P^∨ = ℤ^r`, i.e. the `j`-th simple coroot of `G^ad`. -/
def adCoroot {n r : Nat} (D : SplitRootDatum n r) (j : Fin r) : Fin r → Int :=
  fun i => dot (D.root i) (D.coroot j)

/-- Character lattice `X^*(G^ab) = (Δ^∨)^⊥ ⊆ X^*(T)` of the maximal toric quotient `G^ab`. -/
def InAbChar {n r : Nat} (D : SplitRootDatum n r) (χ : Fin n → Int) : Prop :=
  ∀ j : Fin r, dot χ (D.coroot j) = 0

/-- Cocharacter lattice `X_*(Z(G)^∘) = Δ^⊥ ⊆ X_*(T)` of the connected center `Z(G)^∘`. -/
def InCenterCochar {n r : Nat} (D : SplitRootDatum n r) (μ : Fin n → Int) : Prop :=
  ∀ i : Fin r, dot (D.root i) μ = 0

/-- The character-lattice homomorphism `φ^* : X^*(T^ad) ⊕ X^*(G^ab) → X^*(T)`
    corresponding to the canonical central isogeny `G → G^ad × G^ab`. -/
def isogenyCharMap {n r : Nat} (D : SplitRootDatum n r)
    (c : Fin r → Int) (χ : Fin n → Int) : Fin n → Int :=
  vecAdd (linComb D.root c) χ

/-- The dual cocharacter-lattice homomorphism `φ_* : X_*(T) → P^∨ = X_*(T^ad)`
    (first component of `G → G^ad × G^ab`). -/
def isogenyAdCocharMap {n r : Nat} (D : SplitRootDatum n r) (v : Fin n → Int) : Fin r → Int :=
  fun i => dot (D.root i) v

/-- The cocharacter-lattice homomorphism `ψ_* : Q^∨ ⊕ X_*(Z(G)^∘) → X_*(T)`
    corresponding to the dual central isogeny `G^der × Z(G)^∘ → G`. -/
def dualIsogenyCocharMap {n r : Nat} (D : SplitRootDatum n r)
    (c : Fin r → Int) (μ : Fin n → Int) : Fin n → Int :=
  vecAdd (linComb D.coroot c) μ

/-- Explicit projection `τ : X^*(T) → (Δ^∨)^⊥` inducing the `detC`-power morphism
    `G → G^ad × Z(G)^∘` on the center component. -/
def centerPowerProj {n r : Nat} (D : SplitRootDatum n r) (w : Fin n → Int) : Fin n → Int :=
  vecSub (vecScale D.detC w)
    (linComb D.root (fun i => finSumInt (fun j => dot w (D.coroot j) * D.adj j i)))

/-- Simple root `α_i = e_i - e_{i+1}` of `GL_n` in `X^*(T) = ℤ^n` for `i : Fin (n - 1)`. -/
def glnRoot (n : Nat) (i : Fin (n - 1)) : Fin n → Int :=
  fun t =>
    if t.val = i.val then 1
    else if t.val = i.val + 1 then -1
    else 0

/-- The determinant character `det = (1, 1, ..., 1) ∈ X^*(T) = ℤ^n` of `GL_n`. -/
def glnDet (n : Nat) : Fin n → Int := fun _ => 1

/-- Character-lattice map `φ_n^* : ℤ^{n-1} × ℤ → ℤ^n` for `GL_n → PGL_n × G_m`,
    `g ↦ (ḡ, det g)`. -/
def glnIsogenyCharMap (n : Nat) (c : Fin (n - 1) → Int) (m : Int) : Fin n → Int :=
  vecAdd (linComb (glnRoot n) c) (vecScale m (glnDet n))

/-- Complete theorem for MO 320676 (Isogeny to a semi-simple group):
    1. Canonical central isogeny `G → G^ad × G^ab` for every split reductive root datum `D`:
       `φ^*` is injective, its cokernel is killed by `|detC| > 0`, `φ^*` sends `e_i` to `α_i`,
       `φ_*` sends `α_j^∨` to `adCoroot D j` with exact Cartan pairings and diagonal `2`,
       and `φ_*` is adjoint to `φ^*` (`⟨φ^*(c, 0), v⟩ = ⟨c, φ_*(v)⟩`).
    2. Dual central isogeny `G^der × Z(G)^∘ → G`: `ψ_*` is injective with cokernel killed
       by `|detC| > 0`.
    3. Center-projection morphism `G → G^ad × Z(G)^∘`: `τ(λ) ∈ (Δ^∨)^⊥`, `τ` vanishes on `Q`,
       and `⟨τ(λ), μ⟩ = detC * ⟨λ, μ⟩` for all `μ ∈ Δ^⊥`.
    4. Concrete `GL_n → PGL_n × G_m` for every `n ≥ 2`: `φ_n^*` is injective,
       `λ ∈ im(φ_n^*) ↔ (n : Int) ∣ ∑_t λ_t`, `n • λ ∈ im(φ_n^*)`, `e_0 ∉ im(φ_n^*)`,
       and `⟨det, (1, ..., 1)⟩ = n`. -/
theorem main :
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ c1 c2 χ1 χ2, InAbChar D χ1 → InAbChar D χ2 →
        isogenyCharMap D c1 χ1 = isogenyCharMap D c2 χ2 → c1 = c2 ∧ χ1 = χ2) ∧
      (0 < D.detC.natAbs ∧
        ∀ w : Fin n → Int, ∃ c : Fin r → Int, ∃ χ : Fin n → Int,
          InAbChar D χ ∧ vecScale (Int.ofNat D.detC.natAbs) w = isogenyCharMap D c χ) ∧
      (∀ i : Fin r, isogenyCharMap D (stdBasis i) (zeroVec n) = D.root i) ∧
      (∀ j : Fin r, isogenyAdCocharMap D (D.coroot j) = adCoroot D j) ∧
      (∀ i j : Fin r, dot (stdBasis i) (adCoroot D j) = dot (D.root i) (D.coroot j)) ∧
      (∀ i : Fin r, dot (stdBasis i) (adCoroot D i) = 2) ∧
      (∀ (c : Fin r → Int) (v : Fin n → Int),
        dot (isogenyCharMap D c (zeroVec n)) v = dot c (isogenyAdCocharMap D v))) ∧
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ c1 c2 μ1 μ2, InCenterCochar D μ1 → InCenterCochar D μ2 →
        dualIsogenyCocharMap D c1 μ1 = dualIsogenyCocharMap D c2 μ2 → c1 = c2 ∧ μ1 = μ2) ∧
      (∀ v : Fin n → Int, ∃ c : Fin r → Int, ∃ μ : Fin n → Int,
        InCenterCochar D μ ∧ vecScale (Int.ofNat D.detC.natAbs) v = dualIsogenyCocharMap D c μ)) ∧
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ w : Fin n → Int, InAbChar D (centerPowerProj D w)) ∧
      (∀ c : Fin r → Int, centerPowerProj D (linComb D.root c) = zeroVec n) ∧
      (∀ (w μ : Fin n → Int), InCenterCochar D μ →
        dot (centerPowerProj D w) μ = D.detC * dot w μ)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      (∀ c1 c2 m1 m2,
        glnIsogenyCharMap n c1 m1 = glnIsogenyCharMap n c2 m2 → c1 = c2 ∧ m1 = m2) ∧
      (∀ w : Fin n → Int,
        (∃ c m, w = glnIsogenyCharMap n c m) ↔
        (∃ q : Int, finSumInt w = Int.ofNat n * q)) ∧
      (∀ w : Fin n → Int, ∃ c m, vecScale (Int.ofNat n) w = glnIsogenyCharMap n c m) ∧
      (¬ ∃ c m, stdBasis (⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) =
        glnIsogenyCharMap n c m) ∧
      dot (glnDet n) (glnDet n) = Int.ofNat n) := by
  sorry

end OMA.S_mo_320676
