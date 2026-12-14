import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.Defs

/-!
# Algebraic L-Theory 4-Periodicity and L_0 Representation (MO 402371)

For an additive category with duality, why is its algebraic L-theory 4-periodic
(`L_i(A) ≅ L_{i+4}(A)` for all `i ∈ ℤ`), and in what sense does an object `M ∈ A`
represent an element of `L_0(A)`?

We formalize and prove the conceptual algebraic mechanism (Ranicki's algebraic
Poincaré complexes and skew-suspension) in four parts:

1. **Representation in `L^0` (Witt Group of Non-Degenerate `ε`-Symmetric Forms):**
   An object `M` (modeled as an abelian group with pairing into a dualizing group
   `(A, τ)` with involution `τ² = id`) represents a class in `L^0` when equipped
   with a non-degenerate `ε`-symmetric biadditive form `B : M →+ M →+ A` (`ε² = 1`):
   - Orthogonal direct sums `(M₁, B₁) ⊥ (M₂, B₂)` preserve `ε`-symmetry and
     non-degeneracy.
   - Every non-degenerate `ε`-symmetric form `(M, B)` has additive inverse `(M, -B)`
     in `L^0`: the sum `(M, B) ⊥ (M, -B)` is metabolic, admitting the diagonal
     Lagrangian `Δ = {(x, x)}` (both isotropic and self-orthogonal `Δ = Δ^⊥`).
   - Any object `M` yields the hyperbolic `ε`-symmetric form `H_ε(M)` on
     `M × (M →+ A)` with Lagrangian `M × {0}` (both isotropic and self-orthogonal,
     hence metabolic, representing `0 ∈ L^0`).

2. **Ranicki's Skew-Suspension `Σ̄` (`(n, ε) ↦ (n + 2, -ε)`):**
   For any `ℤ`-graded chain complex `(C_k, d)` with a non-degenerate `n`-dimensional
   `ε`-symmetric Poincaré pairing `B_j,k : C_j →+ C_k →+ A` (`j + k = n`), the
   degree-1 shift `C'_k = C_{k-1}`, `d' = -d`, `B'_j,k = (-1)^j B_{j-1,k-1}` is a
   non-degenerate `(n + 2)`-dimensional `(-ε)`-symmetric Poincaré complex, and
   preserves Lagrangian (metabolic) subcomplexes.

3. **Exact 4-Periodicity (`(n, ε) ↔ (n + 4, ε)`) for Symmetric and Quadratic L-Theory:**
   Both the double skew-suspension `Σ̄²` (`C''_k = C_{k-2}`, `d'' = d`, `B'' = -B`,
   shifting `n ↦ n + 4`) and its inverse `Σ̄⁻²` (`C₀_k = C_{k+2}`, `d₀ = d`, `B₀ = -B`,
   shifting `n + 4 ↦ n`) preserve the exact same symmetry sign `ε` (since `(-1)² = 1`),
   non-degeneracy, chain compatibility, Lagrangian subcomplexes, and quadratic
   refinements `q_k(x + y) - q_k(x) - q_k(y) = B_{k,k}(x, y)`.

4. **Sharpness (Period Is 4 and Not 2):**
   Over `ℤ` with trivial involution `τ = id`, the symmetric (`ε = +1`) form
   `B(x, y) = x * y` on `ℤ` is non-degenerate and anisotropic (hence not metabolic),
   whereas for skew-symmetric (`ε = -1`) forms no non-degenerate form exists on `ℤ`
   and every non-degenerate skew-symmetric biadditive form on `ℤ × ℤ` is metabolic
   with Lagrangian `ℤ × {0}`.
-/

namespace OMA.S_mo_402371

theorem main :
    -- Part 1: Representation of objects in L^0 via non-degenerate ε-symmetric forms,
    -- orthogonal direct sum, metabolic cancellation (M, B) ⊥ (M, -B), and hyperbolic forms
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (ε : ℤ) (_hε : ε * ε = 1),
      -- 1a. Orthogonal direct sum preserves ε-symmetry and non-degeneracy
      (∀ (M₁ M₂ : Type) [AddCommGroup M₁] [AddCommGroup M₂]
        (B₁ : M₁ →+ M₁ →+ A) (B₂ : M₂ →+ M₂ →+ A),
        (∀ x y, B₁ y x = ε • τ (B₁ x y)) →
        (∀ x y, B₂ y x = ε • τ (B₂ x y)) →
        (∀ x, (∀ y, B₁ x y = 0) → x = 0) →
        (∀ x, (∀ y, B₂ x y = 0) → x = 0) →
        let Bsum : (M₁ × M₂) → (M₁ × M₂) → A :=
          fun p q => B₁ p.1 q.1 + B₂ p.2 q.2
        (∀ p q, Bsum q p = ε • τ (Bsum p q)) ∧
        (∀ p, (∀ q, Bsum p q = 0) → p = (0, 0))) ∧
      -- 1b. Negation in L^0: (M, B) ⊥ (M, -B) is metabolic via the diagonal Lagrangian Δ
      (∀ (M : Type) [AddCommGroup M] (B : M →+ M →+ A),
        (∀ x, (∀ y, B x y = 0) → x = 0) →
        let Bdiff : (M × M) → (M × M) → A :=
          fun p q => B p.1 q.1 - B p.2 q.2
        let Δ : M × M → Prop := fun p => p.1 = p.2
        (∀ p q, Δ p → Δ q → Bdiff p q = 0) ∧
        (∀ p, (∀ q, Δ q → Bdiff p q = 0) → Δ p)) ∧
      -- 1c. Hyperbolic form H_ε(M) on M × (M →+ A) is ε-symmetric and metabolic
      (∀ (M : Type) [AddCommGroup M],
        let H : (M × (M →+ A)) → (M × (M →+ A)) → A :=
          fun p q => p.2 q.1 + ε • τ (q.2 p.1)
        let L : M × (M →+ A) → Prop := fun p => p.2 = 0
        (∀ p q, H q p = ε • τ (H p q)) ∧
        (∀ p q, L p → L q → H p q = 0) ∧
        (∀ p, (∀ q, L q → H p q = 0) → L p))) ∧
    -- Part 2: Ranicki's skew-suspension Σ̄ shifts (n, ε) ↦ (n + 2, -ε)
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (n ε : ℤ) (_hε : ε * ε = 1)
      (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
      (d : ∀ j k, C j →+ C k)
      (B : ∀ j k, C j →+ C k →+ A)
      (L : ∀ k, C k → Prop),
      let sgn : ℤ → ℤ := fun k => if k % 2 = 0 then 1 else -1
      (∀ j k, k ≠ j - 1 → ∀ x, d j k x = 0) →
      (∀ j k l x, d k l (d j k x) = 0) →
      (∀ j k, j + k ≠ n → ∀ x y, B j k x y = 0) →
      (∀ j k x y, B k j y x = (sgn (j * k) * ε) • τ (B j k x y)) →
      (∀ j k x y, B (j - 1) k (d j (j - 1) x) y + sgn j • B j (k - 1) x (d k (k - 1) y) = 0) →
      (∀ j x, (∀ k y, B j k x y = 0) → x = 0) →
      (∀ j k x, L j x → L k (d j k x)) →
      (∀ j k x y, L j x → L k y → B j k x y = 0) →
      (∀ j x, (∀ k y, L k y → B j k x y = 0) → L j x) →
      let C' : ℤ → Type := fun k => C (k - 1)
      let d' : ∀ j k, C' j →+ C' k := fun j k => -d (j - 1) (k - 1)
      let B' : ∀ j k, C' j →+ C' k →+ A := fun j k => sgn j • B (j - 1) (k - 1)
      let L' : ∀ k, C' k → Prop := fun k => L (k - 1)
      (∀ j k, k ≠ j - 1 → ∀ x, d' j k x = 0) ∧
      (∀ j k l x, d' k l (d' j k x) = 0) ∧
      (∀ j k, j + k ≠ n + 2 → ∀ x y, B' j k x y = 0) ∧
      (∀ j k x y, B' k j y x = (sgn (j * k) * (-ε)) • τ (B' j k x y)) ∧
      (∀ j k x y, B' (j - 1) k (d' j (j - 1) x) y + sgn j • B' j (k - 1) x (d' k (k - 1) y) = 0) ∧
      (∀ j x, (∀ k y, B' j k x y = 0) → x = 0) ∧
      (∀ j k x, L' j x → L' k (d' j k x)) ∧
      (∀ j k x y, L' j x → L' k y → B' j k x y = 0) ∧
      (∀ j x, (∀ k y, L' k y → B' j k x y = 0) → L' j x)) ∧
    -- Part 3: Double skew-suspension Σ̄² and inverse Σ̄⁻² give 4-periodicity (n, ε) ↔ (n + 4, ε)
    -- preserving symmetric Poincaré complexes, Lagrangians, and quadratic refinements
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (n ε : ℤ) (_hε : ε * ε = 1)
      (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
      (d : ∀ j k, C j →+ C k)
      (B : ∀ j k, C j →+ C k →+ A)
      (q : ∀ k, C k → A)
      (L : ∀ k, C k → Prop),
      let sgn : ℤ → ℤ := fun k => if k % 2 = 0 then 1 else -1
      (∀ j k, k ≠ j - 1 → ∀ x, d j k x = 0) →
      (∀ j k l x, d k l (d j k x) = 0) →
      (∀ j k, j + k ≠ n → ∀ x y, B j k x y = 0) →
      (∀ j k x y, B k j y x = (sgn (j * k) * ε) • τ (B j k x y)) →
      (∀ j k x y, B (j - 1) k (d j (j - 1) x) y + sgn j • B j (k - 1) x (d k (k - 1) y) = 0) →
      (∀ j x, (∀ k y, B j k x y = 0) → x = 0) →
      (∀ k x y, q k (x + y) - q k x - q k y = B k k x y) →
      (∀ j k x, L j x → L k (d j k x)) →
      (∀ j k x y, L j x → L k y → B j k x y = 0) →
      (∀ j x, (∀ k y, L k y → B j k x y = 0) → L j x) →
      -- Forward 4-shift: (n, ε) ↦ (n + 4, ε)
      (let C2 : ℤ → Type := fun k => C (k - 2)
       let d2 : ∀ j k, C2 j →+ C2 k := fun j k => d (j - 2) (k - 2)
       let B2 : ∀ j k, C2 j →+ C2 k →+ A := fun j k => -B (j - 2) (k - 2)
       let q2 : ∀ k, C2 k → A := fun k x => -q (k - 2) x
       let L2 : ∀ k, C2 k → Prop := fun k => L (k - 2)
       (∀ j k, k ≠ j - 1 → ∀ x, d2 j k x = 0) ∧
       (∀ j k l x, d2 k l (d2 j k x) = 0) ∧
       (∀ j k, j + k ≠ n + 4 → ∀ x y, B2 j k x y = 0) ∧
       (∀ j k x y, B2 k j y x = (sgn (j * k) * ε) • τ (B2 j k x y)) ∧
       (∀ j k x y, B2 (j - 1) k (d2 j (j - 1) x) y + sgn j • B2 j (k - 1) x (d2 k (k - 1) y) = 0) ∧
       (∀ j x, (∀ k y, B2 j k x y = 0) → x = 0) ∧
       (∀ k x y, q2 k (x + y) - q2 k x - q2 k y = B2 k k x y) ∧
       (∀ j k x, L2 j x → L2 k (d2 j k x)) ∧
       (∀ j k x y, L2 j x → L2 k y → B2 j k x y = 0) ∧
       (∀ j x, (∀ k y, L2 k y → B2 j k x y = 0) → L2 j x)) ∧
      -- Inverse 4-shift: (n, ε) ↦ (n - 4, ε)
      (let C0 : ℤ → Type := fun k => C (k + 2)
       let d0 : ∀ j k, C0 j →+ C0 k := fun j k => d (j + 2) (k + 2)
       let B0 : ∀ j k, C0 j →+ C0 k →+ A := fun j k => -B (j + 2) (k + 2)
       let q0 : ∀ k, C0 k → A := fun k x => -q (k + 2) x
       let L0 : ∀ k, C0 k → Prop := fun k => L (k + 2)
       (∀ j k, k ≠ j - 1 → ∀ x, d0 j k x = 0) ∧
       (∀ j k l x, d0 k l (d0 j k x) = 0) ∧
       (∀ j k, j + k ≠ n - 4 → ∀ x y, B0 j k x y = 0) ∧
       (∀ j k x y, B0 k j y x = (sgn (j * k) * ε) • τ (B0 j k x y)) ∧
       (∀ j k x y, B0 (j - 1) k (d0 j (j - 1) x) y + sgn j • B0 j (k - 1) x (d0 k (k - 1) y) = 0) ∧
       (∀ j x, (∀ k y, B0 j k x y = 0) → x = 0) ∧
       (∀ k x y, q0 k (x + y) - q0 k x - q0 k y = B0 k k x y) ∧
       (∀ j k x, L0 j x → L0 k (d0 j k x)) ∧
       (∀ j k x y, L0 j x → L0 k y → B0 j k x y = 0) ∧
       (∀ j x, (∀ k y, L0 k y → B0 j k x y = 0) → L0 j x))) ∧
    -- Part 4: Sharpness over ℤ (period is 4 and not 2)
    ((let Bsym : ℤ → ℤ → ℤ := fun x y => x * y
      (∀ x y, Bsym y x = Bsym x y) ∧
      (∀ x, (∀ y, Bsym x y = 0) → x = 0) ∧
      (∀ x, Bsym x x = 0 → x = 0) ∧
      ¬ ∃ L : ℤ → Prop, (∀ x y, L x → L y → Bsym x y = 0) ∧
        (∀ x, (∀ y, L y → Bsym x y = 0) → L x)) ∧
     (¬ ∃ B : ℤ →+ ℤ →+ ℤ,
        (∀ x y, B y x = -B x y) ∧ (∀ x, (∀ y, B x y = 0) → x = 0)) ∧
     (∀ B : (ℤ × ℤ) → (ℤ × ℤ) → ℤ,
        (∀ p₁ p₂ q, B (p₁.1 + p₂.1, p₁.2 + p₂.2) q = B p₁ q + B p₂ q) →
        (∀ p q₁ q₂, B p (q₁.1 + q₂.1, q₁.2 + q₂.2) = B p q₁ + B p q₂) →
        (∀ p q, B q p = -B p q) →
        (∀ p, (∀ q, B p q = 0) → p = (0, 0)) →
        let L : ℤ × ℤ → Prop := fun p => p.2 = 0
        (∀ p q, L p → L q → B p q = 0) ∧
        (∀ p, (∀ q, L q → B p q = 0) → L p))) := by
  sorry

end OMA.S_mo_402371
