import Mathlib.Tactic.Ring

namespace OMA.S_mo_401946

/-!
# MathOverflow 401946: Specifying the Embedding `SU(5) ⊂ Spin(10)` via Representation Maps

We formalize the Lie-algebraic and spinor-representation structure of the embeddings
`SU(5) ↪ Spin(10)` over the Gaussian rationals `ℚ[i]`, answering all three questions
of MathOverflow 401946:

- **Algebraic setup**:
  - `G := ℚ × ℚ` models the Gaussian rationals `ℚ[i]`, with `su(5)` realized as
    traceless skew-Hermitian `5 × 5` matrices (`IsSu5`) and `so(10) ≅ spin(10)`
    as skew-symmetric `10 × 10` rational matrices (`IsSo10`).
  - The 10 Clifford generators `gamma μ` act on the 32-dimensional exterior algebra
    `⋀^* ℂ^5 ≅ ℂ^{32}` (indexed by 5-bit subsets `s : Fin 32`) via fermionic
    creation/annihilation operators, satisfying `{γ_μ, γ_ν} = 2 δ_{μν} I`.
  - The spinor representation `rhoSpin A = (1/4) ∑_{μ,ν} A_{μν} γ_μ γ_ν` splits
    according to subset parity (`popcount s % 2`) into the two 16-dimensional
    chiral half-spin representations `16_+ = ⋀^0 ⊕ ⋀^2 ⊕ ⋀^4` and
    `16_- = ⋀^1 ⊕ ⋀^3 ⊕ ⋀^5`.
  - The two embeddings `iotaB` (corresponding to eq.(b), `1 ⊕ 10 ⊕ 5̄ ↦ 16_+`)
    and `iotaA = iotaB ∘ conj` (corresponding to eq.(a), `5 ⊕ 10̄ ⊕ 1 ↦ 16_+`)
    are defined explicitly.

- **`Part1` (Faithfulness & Spinor Decompositions eq.(b) and eq.(a))**:
  1. `rhoSpin` restricted to `16_+` is a faithful Lie algebra homomorphism of `so(10)`.
     In particular, fixing an explicit representation homomorphism `ρ_1 = ρ_+ ∘ ι`
     on the *same* fixed vector space `16_+` uniquely determines `ι : su(5) ↪ so(10)`.
  2. For every `X ∈ su(5)`, `rhoSpin (iotaB X)` preserves the exterior degree
     `⋀^k ℂ^5` (`k = 0, ..., 5`) and equals the canonical exterior-power derivation
     `∑_{p,q} X_{pq} a_p† a_q` (realizing `1 ⊕ 10 ⊕ 5̄` on `16_+` and `5 ⊕ 10̄ ⊕ 1` on `16_-`).
  3. For every `X ∈ su(5)`, `rhoSpin (iotaA X)` preserves the exterior degree
     and equals `∑_{p,q} conj(X_{pq}) a_p† a_q` (realizing `1 ⊕ 10̄ ⊕ 5` on `16_+`).

- **`Part2` (Questions 1 & 2 — Non-uniqueness & Exact Moduli of Embeddings)**:
  1. Specifying only the representation decomposition eq.(b) (resp. eq.(a)) does
     **not** uniquely determine the embedding `SU(5) ↪ Spin(10)`:
     - There exists an explicit `g1 ∈ U(5) ⊂ SO(10)` conjugating `iotaB` (resp. `iotaA`)
       to a *distinct homomorphism* with the same image subgroup and equivalent `16_+` decomposition.
     - There exists an explicit `g2 ∈ SO(10) \ U(5)` with a `Spin(10)` lift `Sg2`
       preserving `16_+` such that `g2 · iotaB(su(5)) · g2ᵀ ≠ iotaB(su(5))`
       (a genuinely *different subgroup* of `Spin(10)`), while `Sg2` intertwines
       `rhoSpin (g2 A g2ᵀ) = Sg2 · rhoSpin A · Sg2⁻¹` on `16_+` (same for `iotaA`).
  2. Infinitesimal moduli classification in `so(10)`:
     - The centralizer of `iotaB(su(5))` (and `iotaA(su(5))`) in `so(10)` is
       precisely the 1-dimensional center `ℚ · J` (`dim = 1`, giving a `45 - 1 = 44`-dimensional
       family of conjugate homomorphisms).
     - The normalizer of `iotaB(su(5))` (and `iotaA(su(5))`) in `so(10)` is
       precisely the 25-dimensional subalgebra `u(5) = iotaB(su(5)) ⊕ ℚ · J`
       (giving the `45 - 25 = 20`-dimensional homogeneous space `SO(10)/U(5)` of
       distinct `SU(5)` subgroups).

- **`Part3` (Question 3 — Outer Automorphism of `SU(5)` and Its Action on `Spin(10)`)**:
  1. `iotaB` and `iotaA` are **not** equivalent by any `Spin(10)` conjugation, nor
     even by any `GL(16_+)` isomorphism: there is no invertible linear map on `16_+`
     intertwining `rhoSpin ∘ iotaB` and `rhoSpin ∘ iotaA` (witnessed by the 5th-power
     trace invariant on `H = diag(4i, -i, -i, -i, -i) ∈ su(5)`).
  2. Complex conjugation `X ↦ conj X` (the `ℤ/2` outer automorphism of `SU(5)`) is
     induced by conjugation by `C = diag(1,-1,1,-1,1,-1,1,-1,1,-1) ∈ O(10) \ SO(10)`
     (with `Cᵀ C = I`, `C² = I`, and `det C = (-1)^5 = -1`), which defines the unique
     nontrivial `ℤ/2` outer automorphism of `SO(10)` and `Spin(10)`.
  3. On `Spin(10)` spinors, `Ad_C` is implemented by the explicit Pin(10) element
     `gammaC = γ_1 γ_3 γ_5 γ_7 γ_9` (`gammaC² = I`), which **exchanges the two
     chiral half-spin representations `16_+ ↔ 16_-`** and satisfies
     `gammaC · rhoSpin A · gammaC = rhoSpin (C A C)` for all `A ∈ so(10)`, hence
     intertwining `rhoSpin ∘ iotaB` on `16_+` with `rhoSpin ∘ iotaA` on `16_-`
     (and vice versa).
-/

/-! ### Gaussian Rationals `G := ℚ × ℚ` -/

/-- Gaussian rationals `ℚ[i]` represented as pairs `(re, im)`. -/
abbrev G := ℚ × ℚ

/-- Addition in `ℚ[i]`. -/
def gAdd (x y : G) : G := (x.1 + y.1, x.2 + y.2)

/-- Negation in `ℚ[i]`. -/
def gNeg (x : G) : G := (-x.1, -x.2)

/-- Subtraction in `ℚ[i]`. -/
def gSub (x y : G) : G := (x.1 - y.1, x.2 - y.2)

/-- Multiplication in `ℚ[i]`. -/
def gMul (x y : G) : G := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Complex conjugation in `ℚ[i]`. -/
def gConj (x : G) : G := (x.1, -x.2)

/-- Embedding of `ℚ` into `ℚ[i]`. -/
def gOfRat (q : ℚ) : G := (q, 0)

/-- The imaginary unit `i ∈ ℚ[i]`. -/
def gI : G := (0, 1)

/-- Finite sum in `ℚ`. -/
def qSum : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => qSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite sum in `ℚ[i]`. -/
def gSum : (n : ℕ) → (Fin n → G) → G
  | 0, _ => (0, 0)
  | n + 1, f => gAdd (gSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

/-! ### Lie Algebras `su(5)` and `so(10)` -/

/-- `5 × 5` matrices over `ℚ[i]`. -/
abbrev CMat5 := Fin 5 → Fin 5 → G

/-- `10 × 10` matrices over `ℚ`. -/
abbrev Mat10 := Fin 10 → Fin 10 → ℚ

/-- `su(5)`: traceless skew-Hermitian `5 × 5` matrices over `ℚ[i]`. -/
def IsSu5 (X : CMat5) : Prop :=
  (∀ p q : Fin 5, X q p = gNeg (gConj (X p q))) ∧
  gSum 5 (fun p => X p p) = (0, 0)

/-- `so(10)`: skew-symmetric `10 × 10` matrices over `ℚ`. -/
def IsSo10 (A : Mat10) : Prop :=
  ∀ μ ν : Fin 10, A ν μ = -A μ ν

/-- Matrix multiplication for `Mat10`. -/
def mat10Mul (A B : Mat10) : Mat10 :=
  fun μ ν => qSum 10 (fun κ => A μ κ * B κ ν)

/-- Matrix addition for `Mat10`. -/
def mat10Add (A B : Mat10) : Mat10 :=
  fun μ ν => A μ ν + B μ ν

/-- Scalar multiplication for `Mat10`. -/
def mat10Smul (c : ℚ) (A : Mat10) : Mat10 :=
  fun μ ν => c * A μ ν

/-- Lie bracket `[A, B] = A B - B A` on `Mat10`. -/
def mat10Bracket (A B : Mat10) : Mat10 :=
  fun μ ν => mat10Mul A B μ ν - mat10Mul B A μ ν

/-- Matrix transpose for `Mat10`. -/
def mat10Transpose (A : Mat10) : Mat10 :=
  fun μ ν => A ν μ

/-- Identity matrix in `Mat10`. -/
def mat10Id : Mat10 :=
  fun μ ν => if μ = ν then 1 else 0

/-- Entrywise complex conjugation on `CMat5` (the `ℤ/2` outer automorphism of `su(5)`). -/
def cmat5Conj (X : CMat5) : CMat5 :=
  fun p q => gConj (X p q)

/-- Standard realification embedding `ι_b : su(5) ↪ so(10)` via `ℂ^5 ≅ ℝ^{10}`. -/
def iotaB (X : CMat5) : Mat10 :=
  fun μ ν =>
    let p : Fin 5 := ⟨μ.1 / 2, by omega⟩
    let q : Fin 5 := ⟨ν.1 / 2, by omega⟩
    if μ.1 % 2 = 0 then
      if ν.1 % 2 = 0 then (X p q).1 else -(X p q).2
    else
      if ν.1 % 2 = 0 then (X p q).2 else (X p q).1

/-- Conjugate embedding `ι_a : su(5) ↪ so(10)` defined by `ι_a(X) = ι_b(conj X)`. -/
def iotaA (X : CMat5) : Mat10 :=
  iotaB (cmat5Conj X)

/-- Standard orthogonal complex structure `J ∈ so(10)` generating the `u(1)` center of `u(5)`. -/
def matJ : Mat10 :=
  fun μ ν =>
    if μ.1 / 2 = ν.1 / 2 then
      if μ.1 % 2 = 0 ∧ ν.1 % 2 = 1 then -1
      else if μ.1 % 2 = 1 ∧ ν.1 % 2 = 0 then 1
      else 0
    else 0

/-- Diagonal matrix `diag(d_0, ..., d_9) ∈ Mat10`. -/
def diagMat10 (d : Fin 10 → ℚ) : Mat10 :=
  fun μ ν => if μ = ν then d μ else 0

/-- The complex conjugation matrix `C = diag(1,-1,1,-1,1,-1,1,-1,1,-1) ∈ O(10) \ SO(10)`. -/
def matC : Mat10 :=
  diagMat10 (fun μ => if μ.1 % 2 = 0 then 1 else -1)

/-- Product of diagonal entries of `matC` (its determinant `(-1)^5 = -1`). -/
def diagDet10 (d : Fin 10 → ℚ) : ℚ :=
  d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7 * d 8 * d 9

/-- Explicit element `g1 ∈ U(5) ⊂ SO(10)` swapping complex coordinates 0 and 1
    with a sign flip `(z_0, z_1) ↦ (z_1, -z_0)` (`det = +1`). -/
def matG1 : Mat10 :=
  fun μ ν =>
    if μ.1 = 0 ∧ ν.1 = 2 then 1
    else if μ.1 = 1 ∧ ν.1 = 3 then 1
    else if μ.1 = 2 ∧ ν.1 = 0 then -1
    else if μ.1 = 3 ∧ ν.1 = 1 then -1
    else if 4 ≤ μ.1 ∧ μ = ν then 1
    else 0

/-- Explicit element `g2 = diag(1,-1,1,-1,1,1,1,1,1,1) ∈ SO(10) \ U(5)` (`det = +1`). -/
def matG2 : Mat10 :=
  diagMat10 (fun μ => if μ.1 = 1 ∨ μ.1 = 3 then -1 else 1)

/-! ### Clifford Algebra `Cl(ℝ^{10})` and Chiral Half-Spin Representations `16_+ ⊕ 16_-` -/

/-- `32 × 32` matrices over `ℚ[i]` acting on `⋀^* ℂ^5`. -/
abbrev SMat := Fin 32 → Fin 32 → G

/-- Matrix multiplication on `SMat`. -/
def sMatMul (M N : SMat) : SMat :=
  fun s t => gSum 32 (fun u => gMul (M s u) (N u t))

/-- Lie bracket `[M, N] = M N - N M` on `SMat`. -/
def sMatBracket (M N : SMat) : SMat :=
  fun s t => gSub (sMatMul M N s t) (sMatMul N M s t)

/-- Identity matrix in `SMat`. -/
def sMatId : SMat :=
  fun s t => if s = t then (1, 0) else (0, 0)

/-- Number of bits set in `s : Fin 32` (exterior degree `k ∈ {0, ..., 5}`). -/
def bitCount (s : Fin 32) : ℕ :=
  (s.1 % 2) + ((s.1 / 2) % 2) + ((s.1 / 4) % 2) + ((s.1 / 8) % 2) + ((s.1 / 16) % 2)

/-- Chirality predicate: `true` on `16_+ = ⋀^even ℂ^5`, `false` on `16_- = ⋀^odd ℂ^5`. -/
def isEvenSpinor (s : Fin 32) : Prop :=
  bitCount s % 2 = 0

/-- Number of bits strictly below position `k` in `s : Fin 32` (Jordan–Wigner sign exponent). -/
def bitsBelow (s : Fin 32) (k : Fin 5) : ℕ :=
  (if 0 < k.1 then s.1 % 2 else 0) +
  (if 1 < k.1 then (s.1 / 2) % 2 else 0) +
  (if 2 < k.1 then (s.1 / 4) % 2 else 0) +
  (if 3 < k.1 then (s.1 / 8) % 2 else 0)

/-- Jordan–Wigner sign `(-1)^{bitsBelow s k} ∈ ℚ`. -/
def jwSign (s : Fin 32) (k : Fin 5) : ℚ :=
  if bitsBelow s k % 2 = 0 then 1 else -1

/-- Test whether bit `k` is set in `s : Fin 32`. -/
def hasBit (s : Fin 32) (k : Fin 5) : Bool :=
  (s.1 / (2 ^ k.1)) % 2 = 1

/-- Toggle bit `k` in `s : Fin 32`. -/
def toggleBit (s : Fin 32) (k : Fin 5) : Fin 32 :=
  ⟨if hasBit s k then s.1 - 2 ^ k.1 else s.1 + 2 ^ k.1, by
    have hall : ∀ (a : Fin 32) (b : Fin 5),
        (if hasBit a b then a.1 - 2 ^ b.1 else a.1 + 2 ^ b.1) < 32 := by decide
    exact hall s k⟩

/-- Fermionic creation operator `a_k†` on `⋀^* ℂ^5`. -/
def aDag (k : Fin 5) : SMat :=
  fun s t =>
    if hasBit t k = false ∧ s = toggleBit t k then gOfRat (jwSign t k) else (0, 0)

/-- Fermionic annihilation operator `a_k` on `⋀^* ℂ^5`. -/
def aAnn (k : Fin 5) : SMat :=
  fun s t =>
    if hasBit t k = true ∧ s = toggleBit t k then gOfRat (jwSign t k) else (0, 0)

/-- Clifford generator `γ_μ` (`μ : Fin 10`): `γ_{2k} = a_k† + a_k`, `γ_{2k+1} = i (a_k† - a_k)`. -/
def gammaMat (μ : Fin 10) : SMat :=
  let k : Fin 5 := ⟨μ.1 / 2, by omega⟩
  if μ.1 % 2 = 0 then
    fun s t => gAdd (aDag k s t) (aAnn k s t)
  else
    fun s t => gMul gI (gSub (aDag k s t) (aAnn k s t))

/-- Spinor Lie algebra representation `ρ_spin(A) = (1/4) ∑_{μ,ν} A_{μν} γ_μ γ_ν`. -/
def rhoSpin (A : Mat10) : SMat :=
  fun s t =>
    gMul (1 / 4, 0)
      (gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (A μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t))))

/-- Canonical exterior-power derivation `∑_{p,q} X_{pq} a_p† a_q` on `⋀^* ℂ^5`. -/
def extDeriv (X : CMat5) : SMat :=
  fun s t =>
    gSum 5 (fun p => gSum 5 (fun q => gMul (X p q) (sMatMul (aDag p) (aAnn q) s t)))

/-- Pin(10) lift of `matC`: `Γ_C = γ_1 γ_3 γ_5 γ_7 γ_9`. -/
def gammaC : SMat :=
  sMatMul (gammaMat 1)
    (sMatMul (gammaMat 3)
      (sMatMul (gammaMat 5)
        (sMatMul (gammaMat 7) (gammaMat 9))))

/-- Spin(10) lift of `matG2`: `S(g_2) = γ_1 γ_3`. -/
def spinG2 : SMat :=
  sMatMul (gammaMat 1) (gammaMat 3)

/-- Restriction of `M : SMat` to the `16_+` even half-spin block agrees with `N`. -/
def EqOnEven (M N : SMat) : Prop :=
  ∀ s t : Fin 32, isEvenSpinor s → isEvenSpinor t → M s t = N s t

/-- A matrix `M : SMat` preserves the chiral splitting `16_+ ⊕ 16_-`. -/
def PreservesChirality (M : SMat) : Prop :=
  ∀ s t : Fin 32, (isEvenSpinor s ↔ ¬isEvenSpinor t) → M s t = (0, 0)

/-- Invertible linear map on `16_+` (represented as a chirality-preserving `SMat` with inverse on `16_+`). -/
def IsEvenIntertwiner (P Pinv : SMat) (ρ1 ρ2 : CMat5 → SMat) : Prop :=
  PreservesChirality P ∧
  PreservesChirality Pinv ∧
  EqOnEven (sMatMul P Pinv) sMatId ∧
  EqOnEven (sMatMul Pinv P) sMatId ∧
  ∀ X : CMat5, IsSu5 X → EqOnEven (sMatMul P (ρ1 X)) (sMatMul (ρ2 X) P)

/-! ### The Three Main Theorems Answering MathOverflow 401946 -/

/-- **Part 1 (Faithfulness & Spinor Decompositions eq.(b) and eq.(a))**:
    1. `rhoSpin` preserves `16_+ ⊕ 16_-` and is a faithful Lie algebra homomorphism
       from `so(10)` into `End(16_+)` (hence fixing `ρ_+ ∘ ι` on `16_+` uniquely
       determines `ι : su(5) ↪ so(10)`).
    2. `iotaB` and `iotaA` embed `su(5)` into `so(10)` as Lie subalgebras.
    3. For every `X ∈ su(5)`, `rhoSpin (iotaB X) = extDeriv X` (preserving each
       `⋀^k ℂ^5` and realizing `1 ⊕ 10 ⊕ 5̄` on `16_+`, `5 ⊕ 10̄ ⊕ 1` on `16_-`),
       and `rhoSpin (iotaA X) = extDeriv (cmat5Conj X)` (realizing `1 ⊕ 10̄ ⊕ 5` on `16_+`). -/
def Part1 : Prop :=
  (∀ A : Mat10, IsSo10 A → PreservesChirality (rhoSpin A)) ∧
  (∀ A B : Mat10, IsSo10 A → IsSo10 B →
    sMatBracket (rhoSpin A) (rhoSpin B) = rhoSpin (mat10Bracket A B)) ∧
  (∀ A B : Mat10, IsSo10 A → IsSo10 B →
    EqOnEven (rhoSpin A) (rhoSpin B) → A = B) ∧
  (∀ X : CMat5, IsSu5 X → IsSo10 (iotaB X) ∧ IsSo10 (iotaA X)) ∧
  (∀ X : CMat5, IsSu5 X →
    rhoSpin (iotaB X) = extDeriv X ∧
    rhoSpin (iotaA X) = extDeriv (cmat5Conj X) ∧
    (∀ s t : Fin 32, bitCount s ≠ bitCount t →
      rhoSpin (iotaB X) s t = (0, 0) ∧ rhoSpin (iotaA X) s t = (0, 0)))

/-- **Part 2 (Questions 1 & 2 — Non-uniqueness & Exact Moduli Classification)**:
    1. `matG1 ∈ U(5) ⊂ SO(10)` is orthogonal and conjugates `iotaB` (and `iotaA`)
       into a *different homomorphism* with the same subgroup image.
    2. `matG2 ∈ SO(10) \ U(5)` is orthogonal with determinant `+1`, its Spin(10) lift
       `spinG2` preserves `16_+`, satisfies `spinG2² = -I`, and intertwines
       `rhoSpin (g2 A g2ᵀ) = spinG2 · rhoSpin A · (-spinG2)` for all `A ∈ so(10)`
       (so `g2 · iotaB · g2ᵀ` and `g2 · iotaA · g2ᵀ` have the exact same `16_+`
       decompositions eq.(b) and eq.(a)), yet `g2 · iotaB(su(5)) · g2ᵀ ≠ iotaB(su(5))`
       (distinct subgroups of `Spin(10)`).
    3. Exact infinitesimal moduli in `so(10)`:
       - Centralizer of `iotaB(su(5))` (and `iotaA(su(5))`) in `so(10)` is `ℚ · J` (`dim = 1`).
       - Normalizer of `iotaB(su(5))` (and `iotaA(su(5))`) in `so(10)` is
         `iotaB(su(5)) ⊕ ℚ · J` (`dim = 25`, yielding `dim SO(10)/U(5) = 20`). -/
def Part2 : Prop :=
  (mat10Mul (mat10Transpose matG1) matG1 = mat10Id ∧
   ∃ X : CMat5, IsSu5 X ∧
     mat10Mul matG1 (mat10Mul (iotaB X) (mat10Transpose matG1)) ≠ iotaB X ∧
     mat10Mul matG1 (mat10Mul (iotaA X) (mat10Transpose matG1)) ≠ iotaA X) ∧
  (mat10Mul (mat10Transpose matG2) matG2 = mat10Id ∧
   diagDet10 (fun μ => if μ.1 = 1 ∨ μ.1 = 3 then -1 else 1) = 1 ∧
   PreservesChirality spinG2 ∧
   sMatMul spinG2 spinG2 = (fun s t => gNeg (sMatId s t)) ∧
   (∀ A : Mat10, IsSo10 A →
     sMatMul spinG2 (rhoSpin A) =
       sMatMul (rhoSpin (mat10Mul matG2 (mat10Mul A matG2))) spinG2) ∧
   (∃ X : CMat5, IsSu5 X ∧
     ∀ Y : CMat5, IsSu5 Y →
       mat10Mul matG2 (mat10Mul (iotaB X) matG2) ≠ iotaB Y ∧
       mat10Mul matG2 (mat10Mul (iotaA X) matG2) ≠ iotaA Y)) ∧
  (∀ A : Mat10, IsSo10 A →
    ((∀ X : CMat5, IsSu5 X → mat10Bracket A (iotaB X) = fun _ _ => 0) ↔
      ∃ lam : ℚ, A = mat10Smul lam matJ)) ∧
  (∀ A : Mat10, IsSo10 A →
    ((∀ X : CMat5, IsSu5 X → ∃ Y : CMat5, IsSu5 Y ∧ mat10Bracket A (iotaB X) = iotaB Y) ↔
      ∃ X0 : CMat5, IsSu5 X0 ∧ ∃ lam : ℚ, A = mat10Add (iotaB X0) (mat10Smul lam matJ)))

/-- **Part 3 (Question 3 — Relationship Between eq.(a) and eq.(b) via Outer Automorphism)**:
    1. No `GL(16_+)` isomorphism (and hence no `Spin(10)` conjugation) intertwines
       `rhoSpin ∘ iotaB` and `rhoSpin ∘ iotaA` on `16_+`.
    2. `matC ∈ O(10) \ SO(10)` satisfies `Cᵀ C = I`, `C² = I`, `det C = -1`, and
       `C · iotaB(X) · C = iotaA(X)` for all `X ∈ su(5)`.
    3. Its Pin(10) lift `gammaC = γ_1 γ_3 γ_5 γ_7 γ_9` satisfies `gammaC² = I`,
       **exchanges `16_+` and `16_-`** (`gammaC s t = 0` whenever `s, t` have the same parity),
       and satisfies `gammaC · rhoSpin A · gammaC = rhoSpin (C A C)` for all `A ∈ so(10)`.
       In particular, `gammaC` intertwines `rhoSpin (iotaB X)` on `16_+` with
       `rhoSpin (iotaA X)` on `16_-` (and vice versa). -/
def Part3 : Prop :=
  (¬∃ P Pinv : SMat, IsEvenIntertwiner P Pinv (fun X => rhoSpin (iotaB X)) (fun X => rhoSpin (iotaA X))) ∧
  (mat10Mul (mat10Transpose matC) matC = mat10Id ∧
   mat10Mul matC matC = mat10Id ∧
   diagDet10 (fun μ => if μ.1 % 2 = 0 then 1 else -1) = -1 ∧
   ∀ X : CMat5, mat10Mul matC (mat10Mul (iotaB X) matC) = iotaA X) ∧
  (sMatMul gammaC gammaC = sMatId ∧
   (∀ s t : Fin 32, (isEvenSpinor s ↔ isEvenSpinor t) → gammaC s t = (0, 0)) ∧
   (∀ A : Mat10, IsSo10 A →
     sMatMul gammaC (sMatMul (rhoSpin A) gammaC) =
       rhoSpin (mat10Mul matC (mat10Mul A matC))) ∧
   (∀ X : CMat5, IsSu5 X →
     sMatMul gammaC (sMatMul (rhoSpin (iotaB X)) gammaC) = rhoSpin (iotaA X)))

/-- Main theorem for MathOverflow 401946: complete characterization of the embeddings
    `SU(5) ↪ Spin(10)` specified by the chiral spinor decompositions eq.(a) and eq.(b),
    their non-uniqueness and moduli in `SO(10)`/`Spin(10)`, and the action of the
    `ℤ/2` outer automorphism on `Spin(10)`. -/
theorem main : Part1 ∧ Part2 ∧ Part3 := by
  sorry

end OMA.S_mo_401946
