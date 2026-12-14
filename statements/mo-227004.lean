import Mathlib.Data.Matrix.Block

namespace OMA.S_mo_227004

/-!
# Algebraic K-Theory, Karoubi Completion, and Graded Splitting Obstructions (MO 227004)

For a faithful Karoubi-completion embedding `C ↪ C'` of pre-triangulated DG categories over `ℂ`,
the Cofinality Theorem in algebraic K-theory implies that `K_i(C) → K_i(C')` is an isomorphism
for every `i ≥ 1` and injective in degree `i = 0`. We formalize the complete algebraic theory
governing the non-existence of non-trivial splittings of `K_*(C) → K_*(C')` over `K_*(ℂ)`:
1. Explicit Karoubi (idempotent) completion of `Free(R)` over any ring `R`: block direct sums
   `karDirectSum` and complementary idempotents `karCompl` are idempotent, and every idempotent
   `e ∈ M_n(R)` splits the free object `1 ∈ M_n(R)` into `e ⊕ (1 - e)`.
2. Torsion-free rational-equivalence rigidity on `K_0`: for any injective rational equivalence
   `j : A →+ B` into a torsion-free abelian group `B`, any additive retraction `s : B →+ A`
   forces `j` to be surjective (hence an isomorphism; no non-trivial splitting exists).
3. Graded `K_*(ℂ)`-module splitting criterion under Cofinality: for any graded-equivariant map
   `f : M_* → N_*` that is injective in degree `0` and bijective in all degrees `i ≥ 1`:
   - every graded retraction is uniquely forced to be `(f_i)⁻¹` in all degrees `i ≥ 1`;
   - if `N_0` is torsion-free and `f_0` is a rational equivalence, any graded retraction forces
     `f_i` to be bijective in all degrees `i : ℕ`;
   - a degree-`0` `R_0`-equivariant retraction `s₀ : N_0 →+ M_0` extends to a graded `R_*`-module
     retraction if and only if every element of `ker(s₀)` is annihilated by all positive-degree
     actions `R_i` (`i ≥ 1`).
-/

/-- Block-diagonal direct sum of two matrices representing objects in the Karoubi completion
of `Free(R)`. -/
def karDirectSum {R : Type*} [Zero R] {n m : ℕ}
    (e₁ : Matrix (Fin n) (Fin n) R) (e₂ : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R :=
  Matrix.fromBlocks e₁ 0 0 e₂

/-- Complementary idempotent `1 - e` in `M_n(R)`. -/
def karCompl {R : Type*} [Ring R] {n : ℕ}
    (e : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  1 - e

/-- An abelian group `B` is torsion-free if `k • y = 0` with `k ≠ 0` implies `y = 0`. -/
def IsTorsionFreeGroup (B : Type*) [AddCommGroup B] : Prop :=
  ∀ (k : ℕ) (y : B), k ≠ 0 → k • y = 0 → y = 0

/-- An additive homomorphism `j : A →+ B` is a rational equivalence if it is injective and
every element of `B` has a non-zero positive integer multiple in the image of `j`. -/
def IsRationalEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B) : Prop :=
  Function.Injective j ∧ ∀ y : B, ∃ k : ℕ, k ≠ 0 ∧ ∃ x : A, k • y = j x

theorem main :
    (∀ {R : Type*} [Ring R] {n m : ℕ}
        (e₁ : Matrix (Fin n) (Fin n) R) (e₂ : Matrix (Fin m) (Fin m) R),
      e₁ * e₁ = e₁ → e₂ * e₂ = e₂ →
      karDirectSum e₁ e₂ * karDirectSum e₁ e₂ = karDirectSum e₁ e₂ ∧
      karCompl e₁ * karCompl e₁ = karCompl e₁ ∧
      e₁ * karCompl e₁ = 0 ∧ karCompl e₁ * e₁ = 0 ∧ e₁ + karCompl e₁ = 1) ∧
    (∀ {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B),
      IsTorsionFreeGroup B → IsRationalEquiv j →
      ∀ s : B →+ A, (∀ x : A, s (j x) = x) → Function.Bijective j) ∧
    (∀ {R M N : ℕ → Type*}
        [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
        (actM : ∀ i j, R i → M j → M (i + j))
        (actN : ∀ i j, R i → N j → N (i + j))
        (hactM0 : ∀ i j (r : R i), actM i j r 0 = 0)
        (hactN_add : ∀ i j (r : R i) (y₁ y₂ : N j), actN i j r (y₁ + y₂) = actN i j r y₁ + actN i j r y₂)
        (f : ∀ i, M i →+ N i),
      (∀ i j (r : R i) (x : M j), f (i + j) (actM i j r x) = actN i j r (f j x)) →
      Function.Injective (f 0) →
      (∀ i : ℕ, 1 ≤ i → Function.Bijective (f i)) →
      (∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
        ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y) ∧
      (IsTorsionFreeGroup (N 0) → IsRationalEquiv (f 0) →
        ∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
          ∀ i : ℕ, Function.Bijective (f i)) ∧
      (∀ s₀ : N 0 →+ M 0,
        (∀ x : M 0, s₀ (f 0 x) = x) →
        (∀ (r : R 0) (y : N 0), s₀ (actN 0 0 r y) = actM 0 0 r (s₀ y)) →
        ((∃ s : ∀ i, N i →+ M i,
            s 0 = s₀ ∧
            (∀ i x, s i (f i x) = x) ∧
            (∀ i j (r : R i) (y : N j), s (i + j) (actN i j r y) = actM i j r (s j y))) ↔
        (∀ i : ℕ, 1 ≤ i → ∀ (r : R i) (y : N 0), s₀ y = 0 → actN i 0 r y = 0)))) := by
  sorry

end OMA.S_mo_227004
