import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# MathOverflow 55293: Is the homotopy of a primitively generated Hopf algebra still primitively generated?

Let `A` be a Hopf algebra over a commutative ring `R`, with primitive elements
`P(A) = {x : A | comul x = x ⊗ₜ 1 + 1 ⊗ₜ x}`. We formalize the structural theory
governing preservation and failure of primitive generation under quotients (such as `π₀`),
sub-Hopf algebras, and characteristic-`2` / integral obstructions:

1. **Primitive Lie structure and automatic cocommutativity**:
   For any `HopfAlgebra R A`, primitive elements have trivial counit (`ε(x) = 0`),
   negation antipode (`S(x) = -x`), and are closed under `0`, `+`, scalar multiplication,
   and commutator `[x, y] = x * y - y * x`. Moreover, every primitively generated Hopf
   algebra (`Algebra.adjoin R P(A) = ⊤`) is automatically cocommutative.
2. **Stability under surjective Hopf quotients (`π₀` case)**:
   Any bialgebra homomorphism `f : A →ₐ[R] B` maps `P(A)` into `P(B)`. If `f` is
   surjective and `A` is primitively generated, then `B` is still primitively generated.
3. **Characteristic-2 Frobenius / Verschiebung obstruction**:
   Over any field `K` of characteristic `2`, in any primitively generated `K`-Hopf algebra `A`:
   (a) squaring preserves primitives (`x ∈ P(A) → x ^ 2 ∈ P(A)`);
   (b) every augmentation functional `φ : A →ₗ[K] K` with `φ 1 = 0` has vanishing
       convolution square `μ (φ ⊗ φ) (Δ a) = 0` for all `a : A`.
   Conversely, over every field `K` of characteristic `2`, there exists a commutative,
   cocommutative `K`-Hopf algebra (the truncated divided power Hopf algebra `Γ₄(K)`)
   that is not primitively generated.
4. **Integral counterexample on Hopf subalgebras over `ℤ`**:
   There exist commutative, cocommutative `ℤ`-Hopf algebras `A` and `B` and an injective
   bialgebra homomorphism `ι : B →ₐ[ℤ] A` such that `A` is primitively generated
   (`ℤ[X]`), while `B` (`⊕ₙ ℤ · 2^⌈n/2⌉ Xⁿ`) is not primitively generated.
-/

open scoped TensorProduct

namespace OMA.S_mo_55293

theorem main :
    -- Part 1: Primitive Lie subalgebra, counit/antipode, and automatic cocommutativity
    (∀ (R A : Type) [CommRing R] [Ring A] [HopfAlgebra R A],
      let P : Set A := {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x}
      (0 : A) ∈ P ∧
      (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧
      (∀ (r : R), ∀ x ∈ P, r • x ∈ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, x * y - y * x ∈ P) ∧
      (∀ x ∈ P, Coalgebra.counit (R := R) x = 0 ∧ HopfAlgebra.antipode R x = -x) ∧
      (Algebra.adjoin R P = ⊤ →
        ∀ a : A, TensorProduct.comm R A A (Coalgebra.comul (R := R) a) =
          Coalgebra.comul (R := R) a)) ∧
    -- Part 2: Preservation of primitive generation under surjective Hopf quotients (π₀)
    (∀ (R A B : Type) [CommRing R] [Ring A] [Ring B] [HopfAlgebra R A] [HopfAlgebra R B]
      (f : A →ₐ[R] B),
      (∀ a : A, TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) =
        Coalgebra.comul (R := R) (f a)) →
      let PA : Set A := {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x}
      let PB : Set B := {y : B | Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y}
      (∀ x ∈ PA, f x ∈ PB) ∧
      (Function.Surjective f → Algebra.adjoin R PA = ⊤ → Algebra.adjoin R PB = ⊤)) ∧
    -- Part 3: Characteristic-2 restricted Lie & dual Frobenius obstruction, plus Γ₄(K) counterexample
    (∀ (K : Type) [Field K], (2 : K) = 0 →
      (∀ (A : Type) [Ring A] [HopfAlgebra K A],
        let P : Set A := {x : A | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x}
        (∀ x ∈ P, x ^ 2 ∈ P) ∧
        (Algebra.adjoin K P = ⊤ →
          ∀ φ : A →ₗ[K] K, φ 1 = 0 →
            ∀ a : A, LinearMap.mul' K K (TensorProduct.map φ φ (Coalgebra.comul (R := K) a)) = 0)) ∧
      (∃ (Γ : Type) (_ : CommRing Γ) (_ : HopfAlgebra K Γ),
        (∀ a : Γ, TensorProduct.comm K Γ Γ (Coalgebra.comul (R := K) a) =
          Coalgebra.comul (R := K) a) ∧
        Algebra.adjoin K {x : Γ | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x} ≠ ⊤)) ∧
    -- Part 4: Integral counterexample — Hopf subalgebra of a primitively generated ℤ-Hopf algebra
    (∃ (A B : Type) (_ : CommSemiring A) (_ : CommSemiring B)
      (_ : HopfAlgebra ℤ A) (_ : HopfAlgebra ℤ B)
      (ι : B →ₐ[ℤ] A),
      Function.Injective ι ∧
      (∀ b : B, TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul (R := ℤ) b) =
        Coalgebra.comul (R := ℤ) (ι b)) ∧
      (∀ b : B, Coalgebra.counit (R := ℤ) (ι b) = Coalgebra.counit (R := ℤ) b) ∧
      Algebra.adjoin ℤ {x : A | Coalgebra.comul (R := ℤ) x = x ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x} = ⊤ ∧
      Algebra.adjoin ℤ {y : B | Coalgebra.comul (R := ℤ) y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y} ≠ ⊤) := by
  sorry

end OMA.S_mo_55293
