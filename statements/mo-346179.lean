import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_346179

open scoped TensorProduct

/-!
# Deligne's Internal Characterisation of Tannakian Categories — Gluing of Algebras

Given a family of commutative `R`-algebras `{A_i}_{i ∈ I}` that individually trivialize
objects `X_i` (`A_i ⊗_R X_i ≃_{A_i} A_i^{d_i}`), Deligne constructs a single commutative
`R`-algebra `B` simultaneously trivializing every `X_i` not by taking the direct sum
`⨁_i A_i`, but by taking the categorical coproduct of commutative `R`-algebras
`B = ⨂_{i ∈ I} A_i` (the filtered colimit of finite tensor products, realized here as
the quotient of `MvPolynomial (Σ i : I, A i) R` by the algebra-homomorphism relations).

We formalize:
1. Universal property of the infinite tensor product `algCoproduct R A` as the coproduct
   in commutative `R`-algebras for an arbitrary index type `I`.
2. Simultaneous trivialization: if `A_i ⊗_R X_i ≃_{A_i} A_i^{d_i}` for every `i : I`,
   then `(algCoproduct R A) ⊗_R X_i ≃ (algCoproduct R A)^{d_i}` for every `i : I`.
3. Non-triviality over a field `k`: whenever every `A_i` is nontrivial, `algCoproduct k A`
   is nontrivial and `k → algCoproduct k A` is injective.
4. Obstructions to using the direct sum: for an infinite family of nontrivial rings, the
   finitely supported direct sum with componentwise multiplication has no multiplicative
   identity; and even for a finite product `A₁ × A₂`, splitting `X` over `A₁ × A₂`
   forces both `A₁` and `A₂` to split `X`.
-/

/-- The defining algebra-homomorphism relations for the coproduct `⨂_{i ∈ I} A_i`
inside `MvPolynomial (Σ i : I, A i) R`. -/
def algCoproductRelSet (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    Set (MvPolynomial (Σ i : I, A i) R) :=
  { p | (∃ (i : I) (a b : A i),
          p = MvPolynomial.X ⟨i, a + b⟩ - MvPolynomial.X ⟨i, a⟩ - MvPolynomial.X ⟨i, b⟩) ∨
        (∃ (i : I) (a b : A i),
          p = MvPolynomial.X ⟨i, a * b⟩ - MvPolynomial.X ⟨i, a⟩ * MvPolynomial.X ⟨i, b⟩) ∨
        (∃ (i : I) (r : R),
          p = MvPolynomial.X ⟨i, algebraMap R (A i) r⟩ - MvPolynomial.C r) }

/-- The categorical coproduct (infinite tensor product) `⨂_{i ∈ I} A_i` of an arbitrary
family of commutative `R`-algebras. -/
abbrev algCoproduct (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :=
  MvPolynomial (Σ i : I, A i) R ⧸ Ideal.span (algCoproductRelSet R A)

/-- An `R`-algebra `A` splits (trivializes) an `R`-module `X` of rank `d` when
`A ⊗_R X ≃_A A^d` as `A`-modules. -/
def splitsModule (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (X : Type*) [AddCommGroup X] [Module R X] (d : ℕ) : Prop :=
  Nonempty ((A ⊗[R] X) ≃ₗ[A] (Fin d → A))

theorem main :
    -- 1. Universal property of the infinite tensor product as coproduct in CAlg_R
    (∀ (R : Type*) [CommRing R] (I : Type*) (A : I → Type*)
        [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)],
      ∃ ι : ∀ i : I, A i →ₐ[R] algCoproduct R A,
        (∀ (i : I) (a : A i),
          ι i a = Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))
            (MvPolynomial.X ⟨i, a⟩)) ∧
        (∀ (C : Type*) [CommRing C] [Algebra R C] (f : ∀ i : I, A i →ₐ[R] C),
          ∃! Φ : algCoproduct R A →ₐ[R] C, ∀ i : I, Φ.comp (ι i) = f i)) ∧
    -- 2. Simultaneous trivialization by base change along the glued algebra
    (∀ (R : Type*) [CommRing R] (I : Type*) (A : I → Type*)
        [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
        (X : I → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
        (d : I → ℕ),
      (∀ i : I, splitsModule R (A i) (X i) (d i)) →
      (∀ i : I, splitsModule R (algCoproduct R A) (X i) (d i))) ∧
    -- 3. Non-triviality over a field k when every A_i is nontrivial
    (∀ (k : Type*) [Field k] (I : Type*) (A : I → Type*)
        [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)],
      Nontrivial (algCoproduct k A) ∧
      Function.Injective (algebraMap k (algCoproduct k A))) ∧
    -- 4. Why the direct sum fails: no unit for infinite families, and product fails to glue
    ((∀ (I : Type*) [Infinite I] (A : I → Type*) [∀ i, Ring (A i)] [∀ i, Nontrivial (A i)],
        ¬ ∃ e : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
            ∀ x : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
              ∀ i : I, e.1 i * x.1 i = x.1 i) ∧
     (∀ (R : Type*) [CommRing R] (A₁ A₂ : Type*)
        [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
        (X : Type*) [AddCommGroup X] [Module R X] (d : ℕ),
      splitsModule R (A₁ × A₂) X d →
      splitsModule R A₁ X d ∧ splitsModule R A₂ X d)) := by
  sorry

end OMA.S_mo_346179
