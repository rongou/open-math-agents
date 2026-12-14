import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_mo_234486

/-!
# Automorphism Group of the Lie Algebra of Operators (MO 234486)

Let `A` be an associative `K`-algebra equipped with the commutator bracket `[X, Y] = X Y - Y X`
(modelling both bounded operators `B(H)` on a Hilbert space and finite-dimensional matrix
algebras `M_n(K)`). We formalize the structure of the Lie automorphism group beyond inner
conjugations and its sharp dependence on finite vs. infinite dimension:

1. **General operator algebra Lie automorphisms**:
   - Inner conjugations `X ↦ U X U⁻¹` (`U ∈ Aˣ`) are bijective Lie automorphisms.
   - Negative anti-automorphisms `X ↦ -τ X` (for any bijective anti-multiplicative `τ`, such as
     transpose or adjoint) are bijective Lie automorphisms that fail to preserve `1` (`-1 ≠ 1` in
     characteristic zero on nontrivial `A`).
   - Central commutator-vanishing twists `centralTwist λ X = X + λ(X) • 1` (for any `K`-linear
     functional `λ : A →ₗ[K] K` vanishing on `[A, A]` with `1 + λ 1 ≠ 0`) are bijective Lie
     automorphisms obeying the group law
     `centralTwist λ₁ ∘ centralTwist λ₂ = centralTwist (λ₁ + λ₂ + λ₁ 1 • λ₂)` with explicit
     inverse `centralTwist (-(1 + λ 1)⁻¹ • λ)`.
   - **Infinite-dimensional / commutator-full collapse (Brown-Pearcy regime)**: Whenever every
     element of `A` is a finite sum of commutators, every commutator-vanishing functional `λ` is
     identically `0`, so the entire central-twist subgroup collapses to `{id}`.
   - **Antihermitian Lie subalgebra**: For any anti-multiplicative involution `σ` (`σ(X Y) = σ Y * σ X`,
     `σ(σ X) = X`), the antihermitian subspace `{X | σ X = -X}` is closed under `[X, Y]` and
     preserved by every unitary conjugation `X ↦ U X V` with `U V = V U = 1` and `σ U = V`.
2. **Finite-dimensional `M_n(K)` (every `n ≥ 2`) — nontrivial central twists & outer transpose**:
   - For every `c : K` with `1 + n * c ≠ 0`, `traceTwist c X = X + (c * tr X) • 1` is a bijective
     Lie automorphism of `M_n(K)`, and `traceTwist c = id ↔ c = 0` (nontrivial `Kˣ`-family of
     central twists in every finite dimension `n ≥ 2`).
   - **Sharp threshold at `n = 3` for the negative transpose `X ↦ -Xᵀ`**:
     - For `n = 2`, `-Xᵀ` is a product of inner conjugation and a central trace twist:
       there exists an invertible `U ∈ GL₂(K)` such that `-Xᵀ = U X U⁻¹ - tr(X) • 1` for all `X`.
     - For every `n ≥ 3`, `-Xᵀ` is genuinely outer: there exist NO two-sided inverse pair
       `U, V ∈ M_n(K)` (`U V = 1`, `V U = 1`) and NO scalar `c : K` such that
       `-Xᵀ = U X V + (c * tr X) • 1` for all `X ∈ M_n(K)`.
-/

/-- The commutator Lie bracket `[X, Y] = X Y - Y X` on an associative ring. -/
def lieBr {A : Type*} [Ring A] (X Y : A) : A :=
  X * Y - Y * X

/-- The central twist `X ↦ X + λ(X) • 1` induced by a `K`-linear functional `λ : A →ₗ[K] K`. -/
def centralTwist {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (lam : A →ₗ[K] K) (X : A) : A :=
  X + lam X • (1 : A)

/-- The finite-dimensional central trace twist `X ↦ X + (c * tr X) • I_n` on `M_n(K)`. -/
def traceTwist {K : Type*} [CommRing K] {n : ℕ} (c : K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  X + (c * X.trace) • (1 : Matrix (Fin n) (Fin n) K)

theorem main :
    (∀ {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A],
      (∀ (U V : A), U * V = 1 → V * U = 1 →
        (∀ X Y : A, lieBr (U * X * V) (U * Y * V) = U * lieBr X Y * V) ∧
        Function.Bijective (fun X : A => U * X * V)) ∧
      (∀ (τ : A →+ A),
        (∀ X Y : A, τ (X * Y) = τ Y * τ X) →
        τ 1 = 1 →
        Function.Bijective τ →
        (∀ X Y : A, lieBr (-τ X) (-τ Y) = -τ (lieBr X Y)) ∧
        Function.Bijective (fun X : A => -τ X) ∧
        (Nontrivial A → -τ 1 ≠ (1 : A))) ∧
      (∀ (lam : A →ₗ[K] K),
        (∀ X Y : A, lam (lieBr X Y) = 0) →
        1 + lam 1 ≠ 0 →
        (∀ X Y : A,
          lieBr (centralTwist lam X) (centralTwist lam Y) =
            centralTwist lam (lieBr X Y)) ∧
        (∀ X : A,
          centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X) ∧
        Function.Bijective (centralTwist lam)) ∧
      (∀ (lam₁ lam₂ : A →ₗ[K] K) (X : A),
        centralTwist lam₁ (centralTwist lam₂ X) =
          centralTwist (lam₁ + lam₂ + lam₁ 1 • lam₂) X) ∧
      ((∀ a : A, ∃ l : List (A × A), a = (l.map fun p => lieBr p.1 p.2).sum) →
        ∀ (lam : A →ₗ[K] K),
          (∀ X Y : A, lam (lieBr X Y) = 0) →
          lam = 0 ∧ ∀ X : A, centralTwist lam X = X) ∧
      (∀ (σ : A →+ A),
        (∀ X Y : A, σ (X * Y) = σ Y * σ X) →
        (∀ X Y : A, σ X = -X → σ Y = -Y → σ (lieBr X Y) = -lieBr X Y) ∧
        (∀ U V X : A, σ U = V → σ V = U → σ X = -X → σ (U * X * V) = -(U * X * V)))) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∀ c : K, 1 + (n : K) * c ≠ 0 →
        (∀ X Y : Matrix (Fin n) (Fin n) K,
          lieBr (traceTwist c X) (traceTwist c Y) = traceTwist c (lieBr X Y)) ∧
        Function.Bijective (traceTwist c (n := n)) ∧
        ((∀ X : Matrix (Fin n) (Fin n) K, traceTwist c X = X) ↔ c = 0)) ∧
      (∃ U V : Matrix (Fin 2) (Fin 2) K,
        U * V = 1 ∧ V * U = 1 ∧
        ∀ X : Matrix (Fin 2) (Fin 2) K,
          -X.transpose = traceTwist (-1 : K) (U * X * V)) ∧
      (3 ≤ n →
        ∀ (U V : Matrix (Fin n) (Fin n) K) (c : K),
          U * V = 1 → V * U = 1 →
          ¬ (∀ X : Matrix (Fin n) (Fin n) K, -X.transpose = traceTwist c (U * X * V)))) := by
  sorry

end OMA.S_mo_234486
