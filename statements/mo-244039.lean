import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# MathOverflow mo-244039: Multiplicativity of the analytic index (or of kernel bundle)

Formalization of the kernel bundle isomorphism `ker(D) ≅ ker(D₁) ⊗̂ ker(D₂)` and
multiplicativity of the analytic index for a product family of self-adjoint `ℤ₂`-graded
Dirac operators `D = D₁ ⊗ id + γ₁ ⊗ D₂`, together with the explicit canonical basis
isomorphism and the contrast with the ungraded tensor product operator `D₁ ⊗ D₂`.
-/

namespace OMA.S_mo_244039

/-- Matrix-vector application `(A u)_i = ∑_k A_{ik} u_k`. -/
def applyMat {K : Type} [CommRing K] {m : ℕ}
    (A : Fin m → Fin m → K) (u : Fin m → K) (i : Fin m) : K :=
  ∑ k : Fin m, A i k * u k

/-- Left tensor factor operator `(A ⊗ id)(X)_{ij} = ∑_k A_{ik} X_{kj}`. -/
def leftOp {K : Type} [CommRing K] {m n : ℕ}
    (A : Fin m → Fin m → K) (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) : K :=
  ∑ k : Fin m, A i k * X k j

/-- Right tensor factor operator `(id ⊗ B)(X)_{ij} = ∑_l B_{jl} X_{il}`. -/
def rightOp {K : Type} [CommRing K] {m n : ℕ}
    (B : Fin n → Fin n → K) (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) : K :=
  ∑ l : Fin n, B j l * X i l

/-- Graded product Dirac operator `D = D₁ ⊗ id + γ₁ ⊗ D₂` on the tensor product space. -/
def prodDirac {K : Type} [CommRing K] {m n : ℕ}
    (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) : K :=
  leftOp D₁ X i j + leftOp γ₁ (rightOp D₂ X) i j

/-- Standard Euclidean inner product `⟨X, Y⟩ = ∑_{i, j} X_{ij} Y_{ij}` on the tensor product. -/
def innerProd {K : Type} [CommRing K] {m n : ℕ}
    (X Y : Fin m → Fin n → K) : K :=
  ∑ i : Fin m, ∑ j : Fin n, X i j * Y i j

/-- Explicit canonical map `Φ : K^{r₁ × r₂} → K^{m × n}` induced by kernel bases `u` and `v`:
`Φ(C)_{ij} = ∑_{a, b} C_{ab} u_a(i) v_b(j)`. -/
def tensorBasisMap {K : Type} [CommRing K] {m n r₁ r₂ : ℕ}
    (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K)
    (C : Fin r₁ → Fin r₂ → K) (i : Fin m) (j : Fin n) : K :=
  ∑ a : Fin r₁, ∑ b : Fin r₂, C a b * u a i * v b j

/--
Main theorem for `mo-244039`:
1. **Laplacian splitting and norm-square identity**: For symmetric Dirac operators `D₁, D₂`
   and a symmetric grading involution `γ₁` anticommuting with `D₁`, the product Dirac operator
   `D = D₁ ⊗ id + γ₁ ⊗ D₂` satisfies `D² = D₁² ⊗ id + id ⊗ D₂²` and
   `⟨D X, D X⟩ = ⟨(D₁ ⊗ id) X, (D₁ ⊗ id) X⟩ + ⟨(id ⊗ D₂) X, (id ⊗ D₂) X⟩`.
2. **Kernel intersection characterization**: `D X = 0 ↔ (D₁ ⊗ id) X = 0 ∧ (id ⊗ D₂) X = 0`.
3. **Explicit `ℤ₂`-graded kernel isomorphism `ker(D) ≅ ker(D₁) ⊗̂ ker(D₂)`**:
   For any `ℤ₂`-homogeneous bases `u` of `ker(D₁)` and `v` of `ker(D₂)`, the explicit map
   `tensorBasisMap u v` is a bijection from `K^{r₁ × r₂}` onto `ker(D)` that intertwines
   the product grading `γ₁ ⊗ γ₂` with the graded tensor product signs `ε₁ a * ε₂ b`.
4. **Multiplicativity of the analytic index**:
   `(p₁ p₂ + q₁ q₂) - (p₁ q₂ + q₁ p₂) = (p₁ - q₁)(p₂ - q₂)`.
5. **Contrast with `D₁ ⊗ D₂` and family-level fiberwise isomorphism**:
   A rank-1 tensor `u ⊗ v` with `u ∈ ker(D₁) \ {0}` and `v ∉ ker(D₂)` lies in `ker(D₁ ⊗ D₂)`
   but not in `ker(D)`; and for families over `B₁ × B₂` with kernel bases on every fiber,
   the explicit isomorphism holds fiberwise at every `(b₁, b₂) ∈ B₁ × B₂`.
-/
theorem main :
    (∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
      (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
      (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
      (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0),
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
          fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j) ∧
      (∀ X : Fin m → Fin n → K,
        innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
          innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X)) ∧
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ X = 0 ↔ leftOp D₁ X = 0 ∧ rightOp D₂ X = 0))
    ∧
    (∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n r₁ r₂ : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ γ₂ : Fin n → Fin n → K)
      (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
      (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
      (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
      (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K)
      (ε₁ : Fin r₁ → K) (ε₂ : Fin r₂ → K)
      (hu_ker : ∀ a, applyMat D₁ (u a) = 0)
      (hu_indep : ∀ c : Fin r₁ → K, (∀ i, (∑ a : Fin r₁, c a * u a i) = 0) → c = 0)
      (hu_span : ∀ w : Fin m → K, applyMat D₁ w = 0 →
        ∃ c : Fin r₁ → K, ∀ i, w i = ∑ a : Fin r₁, c a * u a i)
      (hv_ker : ∀ b, applyMat D₂ (v b) = 0)
      (hv_indep : ∀ d : Fin r₂ → K, (∀ j, (∑ b : Fin r₂, d b * v b j) = 0) → d = 0)
      (hv_span : ∀ z : Fin n → K, applyMat D₂ z = 0 →
        ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b j)
      (hu_grad : ∀ a i, applyMat γ₁ (u a) i = ε₁ a * u a i)
      (hv_grad : ∀ b j, applyMat γ₂ (v b) j = ε₂ b * v b j),
      (∀ C : Fin r₁ → Fin r₂ → K, prodDirac D₁ γ₁ D₂ (tensorBasisMap u v C) = 0) ∧
      (∀ C₁ C₂ : Fin r₁ → Fin r₂ → K,
        tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
      (∀ X : Fin m → Fin n → K, prodDirac D₁ γ₁ D₂ X = 0 →
        ∃ C : Fin r₁ → Fin r₂ → K, tensorBasisMap u v C = X) ∧
      (∀ C : Fin r₁ → Fin r₂ → K,
        leftOp γ₁ (rightOp γ₂ (tensorBasisMap u v C)) =
          tensorBasisMap u v (fun a b => (ε₁ a * ε₂ b) * C a b)))
    ∧
    (∀ p₁ q₁ p₂ q₂ : ℤ,
      (p₁ * p₂ + q₁ * q₂) - (p₁ * q₂ + q₁ * p₂) = (p₁ - q₁) * (p₂ - q₂))
    ∧
    (∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (u : Fin m → K) (v : Fin n → K)
      (hu : applyMat D₁ u = 0) (hu_nz : u ≠ 0) (hv_nz : applyMat D₂ v ≠ 0),
      leftOp D₁ (rightOp D₂ (fun i j => u i * v j)) = 0 ∧
      prodDirac D₁ γ₁ D₂ (fun i j => u i * v j) ≠ 0)
    ∧
    (∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
      {B₁ B₂ : Type} {m n r₁ r₂ : ℕ}
      (D₁ γ₁ : B₁ → Fin m → Fin m → K) (D₂ : B₂ → Fin n → Fin n → K)
      (hD₁sym : ∀ b₁ i k, D₁ b₁ i k = D₁ b₁ k i)
      (hD₂sym : ∀ b₂ j l, D₂ b₂ j l = D₂ b₂ l j)
      (hγ₁sym : ∀ b₁ i k, γ₁ b₁ i k = γ₁ b₁ k i)
      (hγ₁inv : ∀ b₁ i k, (∑ r : Fin m, γ₁ b₁ i r * γ₁ b₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ b₁ i k,
        (∑ r : Fin m, D₁ b₁ i r * γ₁ b₁ r k) + (∑ r : Fin m, γ₁ b₁ i r * D₁ b₁ r k) = 0)
      (u : B₁ → Fin r₁ → Fin m → K) (v : B₂ → Fin r₂ → Fin n → K)
      (hu_ker : ∀ b₁ a, applyMat (D₁ b₁) (u b₁ a) = 0)
      (hu_indep : ∀ b₁ (c : Fin r₁ → K), (∀ i, (∑ a : Fin r₁, c a * u b₁ a i) = 0) → c = 0)
      (hu_span : ∀ b₁ (w : Fin m → K), applyMat (D₁ b₁) w = 0 →
        ∃ c : Fin r₁ → K, ∀ i, w i = ∑ a : Fin r₁, c a * u b₁ a i)
      (hv_ker : ∀ b₂ b, applyMat (D₂ b₂) (v b₂ b) = 0)
      (hv_indep : ∀ b₂ (d : Fin r₂ → K), (∀ j, (∑ b : Fin r₂, d b * v b₂ b j) = 0) → d = 0)
      (hv_span : ∀ b₂ (z : Fin n → K), applyMat (D₂ b₂) z = 0 →
        ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b₂ b j),
      ∀ (b₁ : B₁) (b₂ : B₂),
        (∀ C : Fin r₁ → Fin r₂ → K,
          prodDirac (D₁ b₁) (γ₁ b₁) (D₂ b₂) (tensorBasisMap (u b₁) (v b₂) C) = 0) ∧
        (∀ C₁ C₂ : Fin r₁ → Fin r₂ → K,
          tensorBasisMap (u b₁) (v b₂) C₁ = tensorBasisMap (u b₁) (v b₂) C₂ → C₁ = C₂) ∧
        (∀ X : Fin m → Fin n → K, prodDirac (D₁ b₁) (γ₁ b₁) (D₂ b₂) X = 0 →
          ∃ C : Fin r₁ → Fin r₂ → K, tensorBasisMap (u b₁) (v b₂) C = X)) := by
  sorry

end OMA.S_mo_244039
