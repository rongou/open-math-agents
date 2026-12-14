import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs

/-!
# Hochschild and Topological Hochschild Homology of Azumaya Algebras

Formalization of MathOverflow 343804:
*Topological Hochschild homology of Azumaya algebra.*

For any Azumaya algebra `A` over a commutative ring `R` (in particular, Hamilton's
quaternions `H` over `R`, which split over `C` as `H ⊗_R C ≅ M_2(C)`), both Hochschild
homology and topological Hochschild homology agree with those of the base ring `R`
(neither detects the Brauer class, by Morita invariance and etale/fppf descent):
1. **Hamilton Quaternions `H(K)` as an Azumaya Algebra**: `H(K)` is an associative,
   unital, central algebra over any field `K` with `2 ≠ 0`; the enveloping algebra map
   `H ⊗_K H^op -> End_K(H)` is an explicit bijection; the separability idempotent
   `e = (1/4)(1 ⊗ 1 - i ⊗ i - j ⊗ j - k ⊗ k)` satisfies `μ(e) = 1` and `x · e = e · x`;
   and its explicit contracting homotopy `(s_0, s_1)` on the Hochschild complex
   `C_2(H) -> C_1(H) -> C_0(H)` proves `b_1 ∘ b_2 = 0`, `HH_0(H) ≅ K` (via reduced
   trace), and `HH_1(H) = 0`.
2. **Quadratic Etale / Complexification Splitting `H ⊗_K K[I]/(I^2+1) ≅ M_2(K[I]/(I^2+1))`**:
   explicit `K[I]/(I^2+1)`-algebra isomorphism splitting the quaternion algebra into
   `2 × 2` matrices, the Galois descent input reducing `THH(H)` to `THH(M_2(C)) ≃ THH(C)`.
3. **Exact Morita Invariance of the Hochschild Complex of `M_n(R)` (for all `n ≥ 1`)**:
   the generalized Dennis-Morita trace `Tr_* : C_*(M_n(R)) -> C_*(R)` and corner
   inclusion `ι_* : C_*(R) -> C_*(M_n(R))` are chain maps with `Tr_* ∘ ι_* = id`, and
   the explicit chain homotopy `(h_0, h_1)` satisfies `b_1 ∘ h_0 = id - ι_0 ∘ Tr_0` and
   `b_2 ∘ h_1 + h_0 ∘ b_1 = id`, yielding `HH_0(M_n(R)) ≅ R` and `HH_1(M_n(R)) = 0`.
-/

namespace OMA.S_mo_343804

/-! ### Part 1: Hamilton Quaternions `H(K)` and their Hochschild Complex -/

/-- Hamilton quaternion multiplication on `Fin 4 → K` with basis `(1, i, j, k)`. -/
def quatMul {K : Type*} [CommRing K] (x y : Fin 4 → K) : Fin 4 → K :=
  fun r =>
    if r.val = 0 then x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3
    else if r.val = 1 then x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2
    else if r.val = 2 then x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1
    else x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0

/-- Unit element `1 = (1, 0, 0, 0)` of `H(K)`. -/
def quatOne {K : Type*} [CommRing K] : Fin 4 → K :=
  fun r => if r.val = 0 then 1 else 0

/-- Standard basis element `e_a` of `H(K)` for `a : Fin 4`. -/
def quatBasis {K : Type*} [CommRing K] (a : Fin 4) : Fin 4 → K :=
  fun r => if r = a then 1 else 0

/-- Reduced trace `trd(a, b, c, d) = 2a` on `H(K)`. -/
def quatTrd {K : Type*} [CommRing K] (x : Fin 4 → K) : K :=
  2 * x 0

/-- Azumaya enveloping algebra map `H ⊗_K H^op → End_K(H)` represented on `Fin 4 → Fin 4 → K`. -/
def quatEnvel {K : Type*} [CommRing K] (T : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun r c =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      T a b * quatMul (quatMul (quatBasis a) (quatBasis c)) (quatBasis b) r

/-- Explicit inverse `End_K(H) → H ⊗_K H^op` to `quatEnvel` over a field with `2 ≠ 0`. -/
def quatEnvelInv {K : Type*} [Field K] (M : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun a b =>
    (4 : K)⁻¹ *
      ∑ r : Fin 4, ∑ c : Fin 4,
        M r c * quatMul (quatMul (quatBasis a) (quatBasis c)) (quatBasis b) r

/-- Separability idempotent `e = (1/4)(1 ⊗ 1 - i ⊗ i - j ⊗ j - k ⊗ k)` of `H(K)`. -/
def quatSepIdem {K : Type*} [Field K] : Fin 4 → Fin 4 → K :=
  fun a b =>
    if a = b then (if a.val = 0 then (4 : K)⁻¹ else -(4 : K)⁻¹) else 0

/-- Hochschild boundary `b_1 : C_1(H) → C_0(H)` sending `x ⊗ y ↦ x * y - y * x`. -/
def quatB1 {K : Type*} [CommRing K] (T : Fin 4 → Fin 4 → K) : Fin 4 → K :=
  fun r =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      T a b * (quatMul (quatBasis a) (quatBasis b) r - quatMul (quatBasis b) (quatBasis a) r)

/-- Hochschild boundary `b_2 : C_2(H) → C_1(H)` sending `x ⊗ y ⊗ z ↦ xy⊗z - x⊗yz + zx⊗y`. -/
def quatB2 {K : Type*} [CommRing K] (U : Fin 4 → Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun p q =>
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      U a b c *
        (quatMul (quatBasis a) (quatBasis b) p * (if c = q then 1 else 0) -
         (if a = p then 1 else 0) * quatMul (quatBasis b) (quatBasis c) q +
         quatMul (quatBasis c) (quatBasis a) p * (if b = q then 1 else 0))

/-- Contracting homotopy `s_0 : C_0(H) → C_1(H)` from the separability idempotent `e`. -/
def quatS0 {K : Type*} [Field K] (x : Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun p q =>
    ∑ a : Fin 4, ∑ u : Fin 4,
      x a * quatSepIdem u q * quatMul (quatBasis a) (quatBasis u) p

/-- Contracting homotopy `s_1 : C_1(H) → C_2(H)` from the separability idempotent `e`. -/
def quatS1 {K : Type*} [Field K] (T : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → Fin 4 → K :=
  fun p q s =>
    ∑ a : Fin 4, ∑ u : Fin 4,
      T a s * quatSepIdem u q * quatMul (quatBasis a) (quatBasis u) p

/-! ### Part 2: Quadratic Etale Splitting `H ⊗_K K[I]/(I^2+1) ≅ M_2(K[I]/(I^2+1))` -/

/-- Multiplication in the quadratic extension `K[I]/(I^2 + 1) = Fin 2 → K`. -/
def cplxMul {K : Type*} [CommRing K] (z w : Fin 2 → K) : Fin 2 → K :=
  fun r => if r.val = 0 then z 0 * w 0 - z 1 * w 1 else z 0 * w 1 + z 1 * w 0

/-- Quaternion multiplication extended linearly to `H ⊗_K K[I]/(I^2+1)`. -/
def quatCplxMul {K : Type*} [CommRing K] (x y : Fin 4 → Fin 2 → K) : Fin 4 → Fin 2 → K :=
  fun r =>
    if r.val = 0 then
      cplxMul (x 0) (y 0) - cplxMul (x 1) (y 1) - cplxMul (x 2) (y 2) - cplxMul (x 3) (y 3)
    else if r.val = 1 then
      cplxMul (x 0) (y 1) + cplxMul (x 1) (y 0) + cplxMul (x 2) (y 3) - cplxMul (x 3) (y 2)
    else if r.val = 2 then
      cplxMul (x 0) (y 2) - cplxMul (x 1) (y 3) + cplxMul (x 2) (y 0) + cplxMul (x 3) (y 1)
    else
      cplxMul (x 0) (y 3) + cplxMul (x 1) (y 2) - cplxMul (x 2) (y 1) + cplxMul (x 3) (y 0)

/-- `2 × 2` matrix multiplication over `K[I]/(I^2 + 1)`. -/
def cplxMatMul {K : Type*} [CommRing K] (A B : Fin 2 → Fin 2 → Fin 2 → K) :
    Fin 2 → Fin 2 → Fin 2 → K :=
  fun i j => cplxMul (A i 0) (B 0 j) + cplxMul (A i 1) (B 1 j)

/-- Splitting map `H ⊗_K K[I]/(I^2+1) → M_2(K[I]/(I^2+1))`:
    `(a, b, c, d) ↦ [[a + bI, c + dI], [-c + dI, a - bI]]`. -/
def quatCplxToMat2 {K : Type*} [CommRing K] (x : Fin 4 → Fin 2 → K) :
    Fin 2 → Fin 2 → Fin 2 → K :=
  let I : Fin 2 → K := fun r => if r.val = 0 then 0 else 1
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then x 0 + cplxMul I (x 1)
    else if i.val = 0 ∧ j.val = 1 then x 2 + cplxMul I (x 3)
    else if i.val = 1 ∧ j.val = 0 then -x 2 + cplxMul I (x 3)
    else x 0 - cplxMul I (x 1)

/-- Explicit inverse `M_2(K[I]/(I^2+1)) → H ⊗_K K[I]/(I^2+1)` when `2 ≠ 0`. -/
def mat2ToQuatCplx {K : Type*} [Field K] (A : Fin 2 → Fin 2 → Fin 2 → K) :
    Fin 4 → Fin 2 → K :=
  let negI : Fin 2 → K := fun r => if r.val = 0 then 0 else -1
  fun r =>
    if r.val = 0 then (2 : K)⁻¹ • (A 0 0 + A 1 1)
    else if r.val = 1 then (2 : K)⁻¹ • cplxMul negI (A 0 0 - A 1 1)
    else if r.val = 2 then (2 : K)⁻¹ • (A 0 1 - A 1 0)
    else (2 : K)⁻¹ • cplxMul negI (A 0 1 + A 1 0)

/-! ### Part 3: Exact Morita Invariance of the Hochschild Complex of `M_n(R)` -/

/-- Hochschild boundary `b_1 : C_1(M_n(R)) → C_0(M_n(R))` in the `E_{ab}` basis. -/
def matB1 {R : Type*} [CommRing R] {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun a d => ∑ b : Fin n, (T a b b d - T b d a b)

/-- Hochschild boundary `b_2 : C_2(M_n(R)) → C_1(M_n(R))` in the `E_{ab}` basis. -/
def matB2 {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → Fin n → R :=
  fun a d e f => ∑ b : Fin n, (U a b b d e f - U a d e b b f + U b d e f a b)

/-- Generalized Dennis-Morita trace `Tr_0 : C_0(M_n(R)) → R`. -/
def matTr0 {R : Type*} [CommRing R] {n : ℕ} (A : Fin n → Fin n → R) : R :=
  ∑ a : Fin n, A a a

/-- Generalized Dennis-Morita trace `Tr_1 : C_1(M_n(R)) → R`. -/
def matTr1 {R : Type*} [CommRing R] {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → R) : R :=
  ∑ a : Fin n, ∑ b : Fin n, T a b b a

/-- Generalized Dennis-Morita trace `Tr_2 : C_2(M_n(R)) → R`. -/
def matTr2 {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) : R :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a

/-- Corner inclusion `ι_0 : R → C_0(M_n(R))` (`r ↦ r E_{00}`). -/
def matIota0 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : R) : Fin n → Fin n → R :=
  let z0 : Fin n := ⟨0, hn⟩
  fun a b => if a = z0 ∧ b = z0 then r else 0

/-- Corner inclusion `ι_1 : R → C_1(M_n(R))` (`r ↦ r E_{00} ⊗ E_{00}`). -/
def matIota1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : R) :
    Fin n → Fin n → Fin n → Fin n → R :=
  let z0 : Fin n := ⟨0, hn⟩
  fun a b c d => if a = z0 ∧ b = z0 ∧ c = z0 ∧ d = z0 then r else 0

/-- Morita chain homotopy `h_0 : C_0(M_n(R)) → C_1(M_n(R))`. -/
def matH0 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → Fin n → R :=
  let z0 : Fin n := ⟨0, hn⟩
  fun a b c d => if b = z0 ∧ c = z0 then A a d else 0

/-- Morita chain homotopy `h_1 : C_1(M_n(R)) → C_2(M_n(R))`. -/
def matH1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R :=
  let z0 : Fin n := ⟨0, hn⟩
  fun p q r s u v => if q = z0 ∧ r = z0 then T p s u v else 0

/--
Main theorem (MO 343804): Azumaya algebra Hochschild / Morita invariance and quaternion splitting.
1. **Quaternions `H(K)` (`2 ≠ 0`)**: associative, unital, central; `quatEnvel` is an explicit
   bijection `H ⊗ H^op ≅ End_K(H)` (Azumaya property); `quatSepIdem` is a separability
   idempotent (`μ(e) = 1` and `x · e = e · x`); and on the Hochschild complex of `H(K)`,
   `b_1 ∘ b_2 = 0`, `trd ∘ b_1 = 0`, `b_1(s_0(x)) = x - x_0 · 1` (giving `HH_0(H) ≅ K`),
   and `b_2(s_1(T)) + s_0(b_1(T)) = T` (giving `HH_1(H) = 0`).
2. **Complexification splitting (`2 ≠ 0`)**: `quatCplxToMat2` and `mat2ToQuatCplx` form an
   explicit algebra isomorphism `H ⊗_K K[I]/(I^2+1) ≅ M_2(K[I]/(I^2+1))`.
3. **Morita invariance of `C_*(M_n(R))` (`n ≥ 1`)**: `b_1 ∘ b_2 = 0`, `Tr_0 ∘ b_1 = 0`,
   `Tr_1 ∘ b_2 = Tr_2` (chain map), `Tr_0 ∘ ι_0 = id`, `Tr_1 ∘ ι_1 = id`,
   `b_1 ∘ h_0 = id - ι_0 ∘ Tr_0` (giving `HH_0(M_n(R)) ≅ R`), and
   `b_2 ∘ h_1 + h_0 ∘ b_1 = id` (giving `HH_1(M_n(R)) = 0`).
-/
theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y z : Fin 4 → K, quatMul (quatMul x y) z = quatMul x (quatMul y z)) ∧
      (∀ x : Fin 4 → K, quatMul quatOne x = x ∧ quatMul x quatOne = x) ∧
      (∀ x : Fin 4 → K, (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔
        x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatEnvel (quatEnvelInv T) = T ∧ quatEnvelInv (quatEnvel T) = T) ∧
      ((fun r => ∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne) ∧
      (∀ x : Fin 4 → K, ∀ p q : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4,
          x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
        (∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q)) ∧
      (∀ U : Fin 4 → Fin 4 → Fin 4 → K, quatB1 (quatB2 U) = 0) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatTrd (quatB1 T) = 0) ∧
      (∀ x : Fin 4 → K, quatB1 (quatS0 x) = x - x 0 • quatOne) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatB2 (quatS1 T) + quatS0 (quatB1 T) = T)) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y : Fin 4 → Fin 2 → K,
        quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y)) ∧
      (∀ x : Fin 4 → Fin 2 → K, mat2ToQuatCplx (quatCplxToMat2 x) = x) ∧
      (∀ A : Fin 2 → Fin 2 → Fin 2 → K, quatCplxToMat2 (mat2ToQuatCplx A) = A)) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n),
      (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matB1 (matB2 U) = 0) ∧
      (∀ T : Fin n → Fin n → Fin n → Fin n → R, matTr0 (matB1 T) = 0) ∧
      (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matTr1 (matB2 U) = matTr2 U) ∧
      (∀ r : R, matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r) ∧
      (∀ A : Fin n → Fin n → R, matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A)) ∧
      (∀ T : Fin n → Fin n → Fin n → Fin n → R,
        matB2 (matH1 hn T) + matH0 hn (matB1 T) = T)) := by
  sorry

end OMA.S_mo_343804
