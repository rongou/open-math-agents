import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_mo_19103

open Finset

/-!
# Virtual Bundles with Compact Support, Chern-Weil Localization, and Koszul Thom Classes (MO 19103)

For a virtual vector bundle `E = (E₁, E₂, a)` over a closed manifold `M` with bundle map
`a : E₁ → E₂` that is an isomorphism on `M \ X` for a compact subset or submanifold `X ⊂ M`,
we formalize the algebraic core governing `Ch(E) = tr(exp(-∇₁²)) - tr(exp(-∇₂²))` and its
localization to `X`:
1. Gauge-pullback localization: on `M \ X`, pulling back `∇₂` by `a` conjugates curvature to
   `F₁' = a⁻¹ F₂ a`, forcing every homogeneous Chern character term
   `tr((-F₁')ⁿ) - tr((-F₂)ⁿ)` to vanish identically away from `X`.
2. Quillen superconnection supertrace: on `E₁ ⊕ E₂`, the `ℤ/2`-graded supertrace vanishes on
   even commutators and odd anticommutators, and for the Quillen odd operator `V = (0, b; a, 0)`
   satisfies `str((V²)ⁿ) = 0` for every `n ≥ 1`.
3. Explicit Koszul virtual bundle `(Λ^even Rᵐ, Λ^odd Rᵐ, e_v + ι_φ)`: the exterior wedge and
   interior contraction square to zero, swap even and odd parity, and satisfy the Clifford
   identity `(e_v + ι_φ)² = (∑ i, φ i * v i) • id`, yielding an explicit isomorphism away from
   the zero section `X`.
4. Grothendieck-Riemann-Roch / Thom factorization: the Chern character of the Koszul virtual
   bundle factors as `∏ i, (1 - u i)`, and for normal Chern roots `xᵢ` with inverse Todd
   factors `tᵢ` (`1 - uᵢ = xᵢ tᵢ`), factors into the Euler class times the inverse Todd class
   `(∏ i, x i) * (∏ i, t i)`.
-/

/-- The `ℤ/2`-graded supertrace on `2 × 2` block matrices of `r × r` matrices over `R`. -/
def superTrace {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R ×
         Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R) : R :=
  Matrix.trace M.1 - Matrix.trace M.2.2.2

/-- Multiplication of `2 × 2` block matrices of `r × r` matrices over `R`. -/
def blockMul {R : Type*} [CommRing R] {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R ×
           Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R ×
    Matrix (Fin r) (Fin r) R × Matrix (Fin r) (Fin r) R :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- Exterior multiplication `v ∧ -` on `Λ* Rᵐ ≃ (Finset (Fin m) → R)`. -/
def extWedge {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R)
    (ω : Finset (Fin m) → R) (S : Finset (Fin m)) : R :=
  ∑ i ∈ S, (-1 : R) ^ (S.filter (· < i)).card * v i * ω (S.erase i)

/-- Interior contraction `ι_φ` on `Λ* Rᵐ ≃ (Finset (Fin m) → R)`. -/
def extContract {R : Type*} [CommRing R] {m : ℕ} (φ : Fin m → R)
    (ω : Finset (Fin m) → R) (S : Finset (Fin m)) : R :=
  ∑ i ∈ (Finset.univ \ S), (-1 : R) ^ (S.filter (· < i)).card * φ i * ω (insert i S)

/-- The Koszul / Clifford bundle map `e_v + ι_φ` on `Λ* Rᵐ`. -/
def koszulOp {R : Type*} [CommRing R] {m : ℕ} (v φ : Fin m → R)
    (ω : Finset (Fin m) → R) (S : Finset (Fin m)) : R :=
  extWedge v ω S + extContract φ ω S

/-- The Chern character of the Koszul virtual bundle `Λ^even N - Λ^odd N` with
Chern-root exponentials `u : Fin m → R`. -/
def koszulCh {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R) : R :=
  ∑ S : Finset (Fin m), (-1 : R) ^ S.card * ∏ i ∈ S, u i

theorem main :
    (∀ {R : Type*} [CommRing R] {r : ℕ} (F₂ a a_inv : Matrix (Fin r) (Fin r) R),
      a * a_inv = 1 → a_inv * a = 1 →
      ∀ n : ℕ,
        (a_inv * F₂ * a) ^ n = a_inv * F₂ ^ n * a ∧
        Matrix.trace ((-(a_inv * F₂ * a)) ^ n) - Matrix.trace ((-F₂) ^ n) = 0) ∧
    (∀ {R : Type*} [CommRing R] {r : ℕ},
      (∀ P₁ S₁ P₂ S₂ : Matrix (Fin r) (Fin r) R,
        superTrace (blockMul (P₁, 0, 0, S₁) (P₂, 0, 0, S₂)) -
        superTrace (blockMul (P₂, 0, 0, S₂) (P₁, 0, 0, S₁)) = 0) ∧
      (∀ Q₁ R₁ Q₂ R₂ : Matrix (Fin r) (Fin r) R,
        superTrace (blockMul (0, Q₁, R₁, 0) (0, Q₂, R₂, 0)) +
        superTrace (blockMul (0, Q₂, R₂, 0) (0, Q₁, R₁, 0)) = 0) ∧
      (∀ a b : Matrix (Fin r) (Fin r) R,
        blockMul (0, b, a, 0) (0, b, a, 0) = (b * a, 0, 0, a * b) ∧
        ∀ n : ℕ, 1 ≤ n →
          superTrace ((b * a) ^ n, 0, 0, (a * b) ^ n) = 0)) ∧
    (∀ {R : Type*} [CommRing R] {m : ℕ} (v φ : Fin m → R) (ω : Finset (Fin m) → R),
      (∀ S : Finset (Fin m), extWedge v (extWedge v ω) S = 0) ∧
      (∀ S : Finset (Fin m), extContract φ (extContract φ ω) S = 0) ∧
      (∀ S : Finset (Fin m),
        koszulOp v φ (koszulOp v φ ω) S = (∑ i : Fin m, φ i * v i) * ω S) ∧
      ((∀ T : Finset (Fin m), T.card % 2 = 1 → ω T = 0) →
        ∀ T : Finset (Fin m), T.card % 2 = 0 → koszulOp v φ ω T = 0) ∧
      ((∀ T : Finset (Fin m), T.card % 2 = 0 → ω T = 0) →
        ∀ T : Finset (Fin m), T.card % 2 = 1 → koszulOp v φ ω T = 0)) ∧
    (∀ {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R),
      koszulCh u = ∏ i : Fin m, (1 - u i) ∧
      ∀ x t : Fin m → R, (∀ i : Fin m, 1 - u i = x i * t i) →
        koszulCh u = (∏ i : Fin m, x i) * (∏ i : Fin m, t i)) := by
  sorry

end OMA.S_mo_19103
