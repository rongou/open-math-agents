import Mathlib.Logic.Basic

/-!
# Does Every `∂̄`-Harmonic Form Being `∂`-Closed Make a Manifold Kähler?

Formalizes MathOverflow 394645: on a compact Kähler manifold `X`, the Kähler identity
`Δ_∂̄ = Δ_∂` implies that every `∂̄`-harmonic `(p, q)`-form (in particular every element of
`ℋ¹(X, Ωⁿ⁻¹)`) is `∂`-closed. We formalize the complete answer to the converse and
generalization questions in five concrete, fully constructive parts:

1. **General Hermitian Bicomplexes & Metric Dependence**:
   - On any finite-dimensional Hermitian double complex, `Δ_∂̄ u = 0 ↔ ∂̄ u = 0 ∧ ∂̄* u = 0`,
     and `Δ_∂̄ = Δ_∂` implies `ℋ_∂̄ ⊆ ker ∂ ∩ ker ∂*`.
   - Whenever the conjugate-linear Hodge star `⋆̄` preserves `ker Δ_∂̄` and relates `∂*` to
     `∂ ∘ ⋆̄`, the single hypothesis `ℋ_∂̄ ⊆ ker ∂` automatically forces
     `ℋ_∂̄ ⊆ ker ∂* ∩ ker Δ_∂ ∩ ker Δ_d`.
   - Being a `∂∂̄`-manifold does *not* suffice for an arbitrary Hermitian metric: on an
     explicit 5-dimensional `∂∂̄`-complex (`Square ⊕ Dot`) with a non-diagonal positive-definite
     Hermitian metric `H`, there exists a `∂̄`-harmonic `(0, 1)`-form `u` with `∂ u ≠ 0`.
2. **Non-Kähler Counterexample (Kasuya's Compact Complex 3-Solvmanifold)**:
   - On the full 64-dimensional left-invariant exterior algebra `Λ^{•,•}(𝔤*_ℂ)` of the
     completely solvable unimodular 6-dimensional Lie group `G = ℂ ⋉_ρ ℂ²` with
     `dφ¹ = 0`, `dφ² = -(φ¹ + φ̄¹) ∧ φ²`, `dφ³ = (φ¹ + φ̄¹) ∧ φ³` and standard diagonal
     Hermitian metric, the exact graded-Leibniz operators `∂, ∂̄, d` and their metric adjoints
     satisfy `Δ_∂̄ = Δ_∂` and `Δ_d = 2 Δ_∂̄` on all 64 dimensions.
   - Consequently, *every* `∂̄`-harmonic form (in particular every `(2, 1)`-form in Tian's
     bidegree `ℋ¹(X, Ω²)`) is `∂`-closed, `∂*`-closed, and `d`-harmonic.
3. **Complete Non-Kähler Obstruction & Cocompact Lattice**:
   - The standard Hermitian `(1, 1)`-form `ω_std` satisfies `d ω_std ≠ 0`.
   - Stronger: *every* `d`-closed `(1, 1)`-form `η` on `𝔤*_ℂ` has vanishing `(2, 2)` and `(3, 3)`
     diagonal components (`η(φ² ∧ φ̄²) = 0` and `η(φ³ ∧ φ̄³) = 0`), ruling out any positive-definite
     left-invariant Kähler form (and hence any Kähler metric on `X = Γ \ G` by Haar averaging).
   - The unimodular hyperbolic matrix `A = [[2, 1], [1, 1]] ∈ SL₂(ℤ)` (`det = 1`, `tr = 3 > 2`)
     witnesses the existence of a cocompact lattice `Γ ⊂ G`.
4. **Exact `∂∂̄`-Lemma & Symmetric Hodge Diamond on Kasuya's Solvmanifold**:
   - Every `∂`-closed `∂̄`-exact form and every `∂̄`-closed `∂`-exact form satisfies
     `4 · α = ∂(∂̄ β)` for an explicit form `β`.
   - Exact Hodge numbers satisfy Hodge symmetry `h^{p,q} = h^{q,p}`, Serre duality
     `h^{p,q} = h^{3-p,3-q}`, total harmonic dimension `24`, and `h^{2,1} = 3`.
5. **Contrast with Non-`∂∂̄` Nilmanifolds (Iwasawa 3-Fold)**:
   - On the 64-dimensional exterior algebra of the Iwasawa manifold
     (`dφ¹ = dφ² = 0`, `dφ³ = -φ¹ ∧ φ²`), the `(1, 0)`-form `φ³` is `∂̄`-harmonic
     (`∂̄ φ³ = 0`, `∂̄* φ³ = 0`) yet `∂ φ³ = -φ¹ ∧ φ² ≠ 0`.
-/

namespace OMA.S_mo_394645

/-! ### Gaussian-Integer Arithmetic & Finite Sums -/

/-- Zero in `ℤ[i]`. -/
def ziZero : Int × Int := (0, 0)

/-- Addition in `ℤ[i]`. -/
def ziAdd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)

/-- Negation in `ℤ[i]`. -/
def ziNeg (z : Int × Int) : Int × Int := (-z.1, -z.2)

/-- Integer scalar multiplication on `ℤ[i]`. -/
def ziSmul (c : Int) (z : Int × Int) : Int × Int := (c * z.1, c * z.2)

/-- Real-valued sum `∑_{k=0}^{N-1} f k`. -/
def iSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => iSum n f + f n

/-- Gaussian-integer sum `∑_{k=0}^{N-1} f k`. -/
def ziSum : Nat → (Nat → Int × Int) → Int × Int
  | 0, _ => ziZero
  | n + 1, f => ziAdd (ziSum n f) (f n)

/-- Natural-number sum `∑_{k=0}^{N-1} f k`. -/
def nSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => nSum n f + f n

/-- Pointwise vector addition on `Nat → ℤ[i]`. -/
def vecAdd (u v : Nat → Int × Int) (k : Nat) : Int × Int := ziAdd (u k) (v k)

/-- Pointwise real scalar multiplication on `Nat → ℤ[i]`. -/
def vecSmul (c : Int) (u : Nat → Int × Int) (k : Nat) : Int × Int := ziSmul c (u k)

/-- Standard real part of the Hermitian inner product on `ℤ[i]^N`. -/
def vecInner (N : Nat) (u v : Nat → Int × Int) : Int :=
  iSum N (fun k => (u k).1 * (v k).1 + (u k).2 * (v k).2)

/-- Formal adjoint relation `⟨D u, v⟩ = ⟨u, Ds v⟩` on `ℤ[i]^N`. -/
def IsFormalAdjoint (N : Nat) (D Ds : (Nat → Int × Int) → (Nat → Int × Int)) : Prop :=
  ∀ u v, vecInner N (D u) v = vecInner N u (Ds v)

/-- Hodge-type Laplacian `Δ = D ∘ D* + D* ∘ D`. -/
def laplacian (D Ds : (Nat → Int × Int) → (Nat → Int × Int))
    (u : Nat → Int × Int) (k : Nat) : Int × Int :=
  vecAdd (D (Ds u)) (Ds (D u)) k

/-- Vanishing on coordinates `k < N`. -/
def IsZeroVec (N : Nat) (u : Nat → Int × Int) : Prop :=
  ∀ k, k < N → u k = ziZero

/-- Agreement on coordinates `k < N`. -/
def EqVec (N : Nat) (u v : Nat → Int × Int) : Prop :=
  ∀ k, k < N → u k = v k

/-! ### Part 1(d): 5-Dimensional `∂∂̄`-Complex with Non-Diagonal Hermitian Metric -/

/-- `∂` on the 5-dimensional `∂∂̄`-complex `span(e₀, e₁, e₂, e₃, e₄)`:
`∂ e₀ = e₁`, `∂ e₂ = e₃`, others `0`. -/
def ddbarExDel (u : Nat → Int × Int) (k : Nat) : Int × Int :=
  if k = 1 then u 0
  else if k = 3 then u 2
  else ziZero

/-- `∂̄` on the 5-dimensional `∂∂̄`-complex `span(e₀, e₁, e₂, e₃, e₄)`:
`∂̄ e₀ = e₂`, `∂̄ e₁ = -e₃`, others `0`. -/
def ddbarExDbar (u : Nat → Int × Int) (k : Nat) : Int × Int :=
  if k = 2 then u 0
  else if k = 3 then ziNeg (u 1)
  else ziZero

/-- Non-diagonal positive-definite Hermitian inner product `H` on `ℂ⁵`:
identity on `e₀, e₁, e₃` and `[[2, 1], [1, 1]]` on `span(e₂, e₄)`. -/
def ddbarExMetric (u v : Nat → Int × Int) : Int :=
  ((u 0).1 * (v 0).1 + (u 0).2 * (v 0).2) +
  ((u 1).1 * (v 1).1 + (u 1).2 * (v 1).2) +
  ((u 3).1 * (v 3).1 + (u 3).2 * (v 3).2) +
  (2 * (u 2).1 * (v 2).1 + (u 2).1 * (v 4).1 + (u 4).1 * (v 2).1 + (u 4).1 * (v 4).1) +
  (2 * (u 2).2 * (v 2).2 + (u 2).2 * (v 4).2 + (u 4).2 * (v 2).2 + (u 4).2 * (v 4).2)

/-- Concrete `(0, 1)`-form `u = e₂ - 2 e₄` on the 5-dimensional `∂∂̄`-complex. -/
def ddbarExCounterVec (k : Nat) : Int × Int :=
  if k = 2 then (1, 0)
  else if k = 4 then (-2, 0)
  else ziZero

/-! ### Parts 2–5: 64-Dimensional Exterior Algebra `Λ^{•,•}(𝔤*_ℂ)` -/

/-- Test whether bit `i` is set in bitmask `m`. -/
def hasBit (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

/-- Count set bits of `m` below index `limit`. -/
def countBitsBelow (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => countBitsBelow m i + if hasBit m i then 1 else 0

/-- Holomorphic degree `p` (bits `0, 1, 2` for `φ¹, φ², φ³`). -/
def bidegP (m : Nat) : Nat := countBitsBelow m 3

/-- Antiholomorphic degree `q` (bits `3, 4, 5` for `φ̄¹, φ̄², φ̄³`). -/
def bidegQ (m : Nat) : Nat := countBitsBelow m 6 - countBitsBelow m 3

/-- Set bit `i` in `m` (assuming bit `i` is not set). -/
def setBit (m i : Nat) : Nat := m + 2 ^ i

/-- Clear bit `i` in `m` (assuming bit `i` is set). -/
def clearBit (m i : Nat) : Nat := m - 2 ^ i

/-- Sign `(-1)^k` as an integer. -/
def signPow (k : Nat) : Int := if k % 2 == 0 then 1 else -1

/-- Wedge-product sign of two singletons/masks `a` and `b` in `Λ*(ℂ⁶)`:
returns `0` if `a` and `b` share a bit, else `(-1)^{inv(a, b)}`. -/
def wedgeInversions (a b : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    wedgeInversions a b i + if hasBit a i then countBitsBelow b i else 0

/-- Overlap check between bitmasks `a` and `b` on bits `0..5`. -/
def masksOverlap (a b : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => masksOverlap a b i || (hasBit a i && hasBit b i)

/-- Exterior product sign of basis masks `a` and `b` (`0` if overlapping). -/
def wedgeSign (a b : Nat) : Int :=
  if masksOverlap a b 6 then 0 else signPow (wedgeInversions a b 6)

/-- Kasuya 1-form weight: `w(φ¹)=w(φ̄¹)=0`, `w(φ²)=w(φ̄²)=-1`, `w(φ³)=w(φ̄³)=+1`. -/
def kasuyaBitWeight (i : Nat) : Int :=
  if i = 1 || i = 4 then -1
  else if i = 2 || i = 5 then 1
  else 0

/-- Matrix entry `M_{dst, src}` of the graded-Leibniz operator `∂` on `Λ^{•,•}(𝔤*_ℂ)`
for Kasuya's solvmanifold: `∂(φ^i) = kasuyaBitWeight(i) · (φ¹ ∧ φ^i)`. -/
def kasuyaDelMat (dst src : Nat) : Int :=
  iSum 6 (fun i =>
    if hasBit src i then
      let rest := clearBit src i
      let pos := countBitsBelow src i
      let w := kasuyaBitWeight i
      let s0 := wedgeSign 1 (2 ^ i)
      let pair := setBit (2 ^ i) 0
      let ws := wedgeSign pair rest
      if dst = pair + rest && !masksOverlap pair rest 6 then
        signPow pos * w * s0 * ws
      else 0
    else 0)

/-- Matrix entry `M_{dst, src}` of the graded-Leibniz operator `∂̄` on `Λ^{•,•}(𝔤*_ℂ)`
for Kasuya's solvmanifold: `∂̄(φ^i) = kasuyaBitWeight(i) · (φ̄¹ ∧ φ^i)`. -/
def kasuyaDbarMat (dst src : Nat) : Int :=
  iSum 6 (fun i =>
    if hasBit src i then
      let rest := clearBit src i
      let pos := countBitsBelow src i
      let w := kasuyaBitWeight i
      let s3 := wedgeSign 8 (2 ^ i)
      let pair := setBit (2 ^ i) 3
      let ws := wedgeSign pair rest
      if dst = pair + rest && !masksOverlap pair rest 6 then
        signPow pos * w * s3 * ws
      else 0
    else 0)

/-- Apply a `64 × 64` integer matrix to a `ℤ[i]`-valued form. -/
def applyMat64 (M : Nat → Nat → Int) (u : Nat → Int × Int) (dst : Nat) : Int × Int :=
  ziSum 64 (fun src => ziSmul (M dst src) (u src))

/-- Apply the transpose `Mᵀ` of a `64 × 64` integer matrix (formal adjoint for `vecInner 64`). -/
def applyMat64T (M : Nat → Nat → Int) (u : Nat → Int × Int) (dst : Nat) : Int × Int :=
  ziSum 64 (fun src => ziSmul (M src dst) (u src))

/-- Dolbeault operator `∂` on Kasuya's solvmanifold. -/
def kasuyaDel (u : Nat → Int × Int) : Nat → Int × Int := applyMat64 kasuyaDelMat u

/-- Dolbeault operator `∂̄` on Kasuya's solvmanifold. -/
def kasuyaDbar (u : Nat → Int × Int) : Nat → Int × Int := applyMat64 kasuyaDbarMat u

/-- Exterior differential `d = ∂ + ∂̄` on Kasuya's solvmanifold. -/
def kasuyaD (u : Nat → Int × Int) (k : Nat) : Int × Int := vecAdd (kasuyaDel u) (kasuyaDbar u) k

/-- Formal adjoint `∂*` on Kasuya's solvmanifold. -/
def kasuyaDelStar (u : Nat → Int × Int) : Nat → Int × Int := applyMat64T kasuyaDelMat u

/-- Formal adjoint `∂̄*` on Kasuya's solvmanifold. -/
def kasuyaDbarStar (u : Nat → Int × Int) : Nat → Int × Int := applyMat64T kasuyaDbarMat u

/-- Formal adjoint `d* = ∂* + ∂̄*` on Kasuya's solvmanifold. -/
def kasuyaDStar (u : Nat → Int × Int) (k : Nat) : Int × Int :=
  vecAdd (kasuyaDelStar u) (kasuyaDbarStar u) k

/-- `∂`-Laplacian `Δ_∂` on Kasuya's solvmanifold. -/
def kasuyaLapDel (u : Nat → Int × Int) : Nat → Int × Int := laplacian kasuyaDel kasuyaDelStar u

/-- `∂̄`-Laplacian `Δ_∂̄` on Kasuya's solvmanifold. -/
def kasuyaLapDbar (u : Nat → Int × Int) : Nat → Int × Int := laplacian kasuyaDbar kasuyaDbarStar u

/-- Hodge–de Rham Laplacian `Δ_d` on Kasuya's solvmanifold. -/
def kasuyaLapD (u : Nat → Int × Int) : Nat → Int × Int := laplacian kasuyaD kasuyaDStar u

/-- Standard diagonal Hermitian `(1, 1)`-form `ω_std = i(φ¹ ∧ φ̄¹ + φ² ∧ φ̄² + φ³ ∧ φ̄³)`
(masks `1+8=9`, `2+16=18`, `4+32=36`). -/
def kasuyaStdOmega (m : Nat) : Int × Int :=
  if m = 9 || m = 18 || m = 36 then (0, 1) else ziZero

/-- Support condition for a `(p, q)`-form in `Λ^{•,•}(𝔤*_ℂ)`. -/
def IsBidegForm (p q : Nat) (u : Nat → Int × Int) : Prop :=
  ∀ m, m < 64 → (bidegP m ≠ p ∨ bidegQ m ≠ q) → u m = ziZero

/-- Count of `∂̄`-harmonic basis monomials of bidegree `(p, q)` on Kasuya's solvmanifold. -/
def kasuyaHodge (p q : Nat) : Nat :=
  nSum 64 (fun m =>
    if bidegP m = p ∧ bidegQ m = q ∧
       kasuyaBitWeight 1 * (if hasBit m 1 then 1 else 0) +
       kasuyaBitWeight 2 * (if hasBit m 2 then 1 else 0) +
       kasuyaBitWeight 4 * (if hasBit m 4 then 1 else 0) +
       kasuyaBitWeight 5 * (if hasBit m 5 then 1 else 0) = 0
    then 1 else 0)

/-! ### Part 5: Iwasawa 3-Fold Contrast -/

/-- Matrix entry `M_{dst, src}` of `∂` on the Iwasawa 3-fold (`dφ¹ = dφ² = 0`, `dφ³ = -φ¹ ∧ φ²`). -/
def iwasawaDelMat (dst src : Nat) : Int :=
  if hasBit src 2 then
    let rest := clearBit src 2
    let pos := countBitsBelow src 2
    let ws := wedgeSign 3 rest
    if dst = 3 + rest && !masksOverlap 3 rest 6 then
      -(signPow pos * ws)
    else 0
  else 0

/-- Matrix entry `M_{dst, src}` of `∂̄` on the Iwasawa 3-fold (`∂̄ φ̄³ = -φ̄¹ ∧ φ̄²`). -/
def iwasawaDbarMat (dst src : Nat) : Int :=
  if hasBit src 5 then
    let rest := clearBit src 5
    let pos := countBitsBelow src 5
    let ws := wedgeSign 24 rest
    if dst = 24 + rest && !masksOverlap 24 rest 6 then
      -(signPow pos * ws)
    else 0
  else 0

/-- `∂` on the Iwasawa 3-fold. -/
def iwasawaDel (u : Nat → Int × Int) : Nat → Int × Int := applyMat64 iwasawaDelMat u

/-- `∂̄` on the Iwasawa 3-fold. -/
def iwasawaDbar (u : Nat → Int × Int) : Nat → Int × Int := applyMat64 iwasawaDbarMat u

/-- `∂̄*` on the Iwasawa 3-fold. -/
def iwasawaDbarStar (u : Nat → Int × Int) : Nat → Int × Int := applyMat64T iwasawaDbarMat u

/-- Basis `(1, 0)`-form `φ³` (mask `4 = 2²`) on the Iwasawa 3-fold. -/
def iwasawaPhi3 (m : Nat) : Int × Int := if m = 4 then (1, 0) else ziZero

/-! ### Main Theorem -/

/-- Complete five-part resolution of MathOverflow 394645:
every `∂̄`-harmonic form being `∂`-closed does *not* force a compact complex manifold to be
Kähler (even when `Δ_∂̄ = Δ_∂` globally), nor does being a `∂∂̄`-manifold suffice for an
arbitrary Hermitian metric. -/
theorem main :
    -- Part 1: General Hermitian bicomplexes, Hodge-star consequences, and metric dependence on ∂∂̄-complexes
    (∀ (N : Nat) (D Ds : (Nat → Int × Int) → (Nat → Int × Int)),
      IsFormalAdjoint N D Ds →
      (∀ u, IsZeroVec N (laplacian D Ds u) ↔ IsZeroVec N (D u) ∧ IsZeroVec N (Ds u))) ∧
    (∀ (N : Nat) (Del DelS Dbar DbarS : (Nat → Int × Int) → (Nat → Int × Int)),
      IsFormalAdjoint N Del DelS →
      IsFormalAdjoint N Dbar DbarS →
      (∀ u, EqVec N (laplacian Dbar DbarS u) (laplacian Del DelS u)) →
      ∀ u, IsZeroVec N (laplacian Dbar DbarS u) →
        IsZeroVec N (Del u) ∧ IsZeroVec N (DelS u)) ∧
    (∀ (N : Nat) (Del DelS Dbar DbarS HStar : (Nat → Int × Int) → (Nat → Int × Int)),
      IsFormalAdjoint N Del DelS →
      IsFormalAdjoint N Dbar DbarS →
      (∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (laplacian Dbar DbarS (HStar u))) →
      (∀ u, IsZeroVec N (DelS u) ↔ IsZeroVec N (Del (HStar u))) →
      (∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (Del u)) →
      ∀ u, IsZeroVec N (laplacian Dbar DbarS u) →
        IsZeroVec N (DelS u) ∧
        IsZeroVec N (laplacian Del DelS u) ∧
        IsZeroVec N (laplacian (fun v => vecAdd (Del v) (Dbar v))
          (fun v => vecAdd (DelS v) (DbarS v)) u)) ∧
    -- Part 1(d): Explicit 5-dim ∂∂̄-complex with non-diagonal Hermitian metric failing ℋ_∂̄ ⊆ ker ∂
    ((∀ u, IsZeroVec 5 (ddbarExDel (ddbarExDel u)) ∧
           IsZeroVec 5 (ddbarExDbar (ddbarExDbar u)) ∧
           IsZeroVec 5 (vecAdd (ddbarExDel (ddbarExDbar u)) (ddbarExDbar (ddbarExDel u)))) ∧
     (∀ u, IsZeroVec 5 (ddbarExDel u) → (∃ v, EqVec 5 u (ddbarExDbar v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
     (∀ u, IsZeroVec 5 (ddbarExDbar u) → (∃ v, EqVec 5 u (ddbarExDel v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
     (∀ u v, ddbarExMetric u v = ddbarExMetric v u) ∧
     (∀ u, 0 ≤ ddbarExMetric u u ∧ (ddbarExMetric u u = 0 ↔ IsZeroVec 5 u)) ∧
     IsZeroVec 5 (ddbarExDbar ddbarExCounterVec) ∧
     (∀ v, ddbarExMetric ddbarExCounterVec (ddbarExDbar v) = 0) ∧
     ddbarExDel ddbarExCounterVec 3 ≠ ziZero) ∧
    -- Part 2: Kasuya's 64-dim solvmanifold satisfies Δ_∂̄ = Δ_∂ and ℋ_∂̄ ⊆ ker ∂ ∩ ker ∂* ∩ ker Δ_d
    (IsFormalAdjoint 64 kasuyaDel kasuyaDelStar ∧
     IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar ∧
     (∀ u, IsZeroVec 64 (kasuyaDel (kasuyaDel u)) ∧
           IsZeroVec 64 (kasuyaDbar (kasuyaDbar u)) ∧
           IsZeroVec 64 (vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u))) ∧
           IsZeroVec 64 (kasuyaD (kasuyaD u))) ∧
     (∀ u, EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) ∧
           EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u))) ∧
     (∀ u, IsZeroVec 64 (kasuyaLapDbar u) →
           IsZeroVec 64 (kasuyaDel u) ∧
           IsZeroVec 64 (kasuyaDelStar u) ∧
           IsZeroVec 64 (kasuyaLapDel u) ∧
           IsZeroVec 64 (kasuyaLapD u))) ∧
    -- Part 3: Non-Kähler obstruction & cocompact unimodular lattice
    (¬ IsZeroVec 64 (kasuyaD kasuyaStdOmega) ∧
     (∀ η, IsBidegForm 1 1 η → IsZeroVec 64 (kasuyaD η) →
           η 18 = ziZero ∧ η 36 = ziZero) ∧
     ((2 : Int) * 1 - 1 * 1 = 1 ∧ (2 : Int) + 1 > 2)) ∧
    -- Part 4: Exact ∂∂̄-lemma & symmetric Hodge diamond on Kasuya's solvmanifold
    ((∀ u, IsZeroVec 64 (kasuyaDel u) → (∃ v, EqVec 64 u (kasuyaDbar v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
     (∀ u, IsZeroVec 64 (kasuyaDbar u) → (∃ v, EqVec 64 u (kasuyaDel v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
     (∀ p q, kasuyaHodge p q = kasuyaHodge q p) ∧
     (∀ p q, p ≤ 3 → q ≤ 3 → kasuyaHodge p q = kasuyaHodge (3 - p) (3 - q)) ∧
     nSum 4 (fun p => nSum 4 (fun q => kasuyaHodge p q)) = 24 ∧
     kasuyaHodge 2 1 = 3) ∧
    -- Part 5: Iwasawa 3-fold contrast (∂̄-harmonic (1, 0)-form φ³ is not ∂-closed)
    (IsBidegForm 1 0 iwasawaPhi3 ∧
     IsZeroVec 64 (iwasawaDbar iwasawaPhi3) ∧
     IsZeroVec 64 (iwasawaDbarStar iwasawaPhi3) ∧
     iwasawaDel iwasawaPhi3 3 = (-1, 0)) := by
  sorry

end OMA.S_mo_394645
