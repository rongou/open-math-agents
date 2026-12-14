import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Commutative Products of Finite Spaces vs. UHF Matrix Algebras (mo-311079)

Replacing the commutative function algebra `C(Fin m) = (Fin m → K)` of a finite
space by the full matrix algebra `M_m(K)` and tensor-product pullbacks by unital
UHF amplifications `A ↦ A ⊗ I_k` yields the algebraic backbone of UHF C*-algebras.
This file formalizes:
1. Maximal abelian subalgebra (MASA), noncommutativity, and scalar center:
   `Matrix.diagonal : (Fin m → K) → M_m(K)` embeds `C(Fin m)` as a maximal abelian
   subalgebra of `M_m(K)`; for `m ≥ 2`, `M_m(K)` is noncommutative; and for `m ≥ 1`,
   the center of `M_m(K)` consists precisely of scalar multiples of `1`.
2. Functorial compatibility of commutative pullbacks and UHF matrix amplifications:
   the pullback `ι_{m,k} : (Fin m → K) →ₐ[K] (Fin m × Fin k → K)` and the UHF
   embedding `Φ_{m,k} : M_m(K) →ₐ[K] M_{Fin m × Fin k}(K)` (`A ↦ A ⊗ I_k`) are
   injective for `k ≥ 1`, commute with conjugate transpose (when `[StarRing K]`),
   and satisfy `Φ_{m,k} (Matrix.diagonal f) = Matrix.diagonal (ι_{m,k} f)`.
3. Unique normalized tracial state (`[CharZero K]`): for `m ≥ 1`, the normalized
   trace `τ_m(A) = (m : K)⁻¹ * Matrix.trace A` is tracial, normalized, preserved
   by every UHF amplification `Φ_{m,k}`, restricts to the uniform average on
   `Matrix.diagonal f`, and is the unique normalized `K`-linear trace on `M_m(K)`.
4. Simplicity and Glimm divisibility criterion (over any field `K`): for `m, n ≥ 1`,
   every unital `K`-algebra homomorphism `ψ : M_m(K) →ₐ[K] M_n(K)` is injective,
   and `Nonempty (M_m(K) →ₐ[K] M_n(K)) ↔ m ∣ n`.
-/

namespace OMA.S_mo_311079

theorem main :
    -- (1) Diagonal MASA, noncommutativity for m ≥ 2, and scalar center for m ≥ 1.
    (∀ (K : Type) [Field K] (m : ℕ),
      Function.Injective (Matrix.diagonal : (Fin m → K) → Matrix (Fin m) (Fin m) K) ∧
      (∀ A : Matrix (Fin m) (Fin m) K,
        (∀ f : Fin m → K, A * Matrix.diagonal f = Matrix.diagonal f * A) ↔
        ∃ g : Fin m → K, A = Matrix.diagonal g) ∧
      (2 ≤ m → ∃ A B : Matrix (Fin m) (Fin m) K, A * B ≠ B * A) ∧
      (1 ≤ m → ∀ A : Matrix (Fin m) (Fin m) K,
        (∀ B : Matrix (Fin m) (Fin m) K, A * B = B * A) ↔
        ∃ c : K, A = c • (1 : Matrix (Fin m) (Fin m) K))) ∧
    -- (2) Compatible commutative pullback and UHF matrix amplification A ↦ A ⊗ I_k.
    (∀ (K : Type) [Field K] [StarRing K] (m k : ℕ), 1 ≤ k →
      ∃ (ι : (Fin m → K) →ₐ[K] (Fin m × Fin k → K))
        (Φ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K),
        Function.Injective ι ∧
        Function.Injective Φ ∧
        (∀ f p, ι f p = f p.1) ∧
        (∀ A p q, Φ A p q = if p.2 = q.2 then A p.1 q.1 else 0) ∧
        (∀ f, Φ (Matrix.diagonal f) = Matrix.diagonal (ι f)) ∧
        (∀ A, Φ A.conjTranspose = (Φ A).conjTranspose)) ∧
    -- (3) Unique normalized tracial state compatible with UHF embeddings and uniform averages.
    (∀ (K : Type) [Field K] [CharZero K] (m : ℕ), 1 ≤ m →
      let τ : Matrix (Fin m) (Fin m) K → K := fun A => (m : K)⁻¹ * Matrix.trace A
      (∀ A B : Matrix (Fin m) (Fin m) K, τ (A * B) = τ (B * A)) ∧
      τ 1 = 1 ∧
      (∀ f : Fin m → K, τ (Matrix.diagonal f) = (m : K)⁻¹ * ∑ i : Fin m, f i) ∧
      (∀ (k : ℕ), 1 ≤ k →
        ∀ A : Matrix (Fin m) (Fin m) K,
          ((m * k : ℕ) : K)⁻¹ *
            Matrix.trace (fun (p q : Fin m × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) =
          τ A) ∧
      (∀ φ : Matrix (Fin m) (Fin m) K →ₗ[K] K,
        (∀ A B : Matrix (Fin m) (Fin m) K, φ (A * B) = φ (B * A)) → φ 1 = 1 → ∀ A, φ A = τ A)) ∧
    -- (4) Simplicity (automatic injectivity) and Glimm divisibility criterion m ∣ n.
    (∀ (K : Type) [Field K] (m n : ℕ), 1 ≤ m → 1 ≤ n →
      (∀ ψ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K,
        Function.Injective ψ) ∧
      (Nonempty (Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K) ↔ m ∣ n)) := by
  sorry

end OMA.S_mo_311079
