import Mathlib

/-!
# Classification of special symmetric Frobenius algebras over real vector spaces

Source: https://mathoverflow.net/questions/378122
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post asks for a classification, up to isomorphism, of the special symmetric Frobenius
algebras over the real numbers. It lists matrix algebras, the complex numbers, the quaternions,
the trivial algebra, and their products and direct sums as examples, and asks whether there are
any others. As a bonus it asks the same over the complex numbers, guessing that the only examples
there are direct sums of matrix algebras.

Conventions. Over a field `k` (here `ℝ` or `ℂ`), a special symmetric Frobenius algebra is a
finite-dimensional associative unital `k`-algebra `A` with a linear form `ε : A → k` such that

* the pairing `(a, b) ↦ ε (a * b)` is nondegenerate,
* `ε (a * b) = ε (b * a)` for all `a, b`,
* the comultiplication `Δ : A → A ⊗ A` dual to the multiplication through this pairing satisfies
  `m ∘ Δ = β • id` for some nonzero `β : k`, where `m : A ⊗ A → A` is the multiplication.

The comultiplication is written with a pair of dual bases `e, f` of `A`, that is
`ε (e i * f j) = 1` if `i = j` and `0` otherwise: `Δ a = ∑ i, (a * e i) ⊗ (f i)` (this does not
depend on the choice of the dual bases). The usual normalisation `β = 1` is reached by rescaling
`ε`, so allowing any nonzero `β` does not change the class of algebras.

`main` states the full answer as a conjunction.
Over `ℝ`: a finite-dimensional real algebra is special symmetric Frobenius if and only if it is
isomorphic to a finite product of matrix algebras over `ℝ`, `ℂ` and the quaternions. Since a finite
product can be reordered, it is written as one block of real matrix algebras, one block of complex
ones and one block of quaternionic ones; empty blocks and `0 × 0` matrices (the trivial algebra)
are allowed.
Over `ℂ`: a finite-dimensional complex algebra is special symmetric Frobenius if and only if it is
isomorphic to a finite product of complex matrix algebras.
-/

namespace OMA.S_mo_378122

/-- The comultiplication built from a pair of bases `e, f` (dual to each other for the pairing). -/
noncomputable def comul {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (e f : Module.Basis (Fin n) k A) (a : A) : TensorProduct k A A :=
  ∑ i, (a * e i) ⊗ₜ[k] f i

/-- `A` is a special symmetric Frobenius algebra over `k`. -/
def IsSpecialSymmetricFrobenius (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ ε : A →ₗ[k] k,
    (∀ a : A, (∀ b : A, ε (a * b) = 0) → a = 0) ∧
    (∀ a b : A, ε (a * b) = ε (b * a)) ∧
    ∃ (n : ℕ) (e f : Module.Basis (Fin n) k A),
      (∀ i j, ε (e i * f j) = if i = j then 1 else 0) ∧
      ∃ β : k, β ≠ 0 ∧ ∀ a : A, LinearMap.mul' k A (comul e f a) = β • a

theorem main :
    (∀ (A : Type) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A],
      IsSpecialSymmetricFrobenius ℝ A ↔
        ∃ (a b c : ℕ) (p : Fin a → ℕ) (q : Fin b → ℕ) (r : Fin c → ℕ),
          Nonempty (A ≃ₐ[ℝ] (Π i, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
            (Π i, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
            (Π i, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ)))) ∧
    (∀ (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A],
      IsSpecialSymmetricFrobenius ℂ A ↔
        ∃ (n : ℕ) (d : Fin n → ℕ),
          Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  sorry

end OMA.S_mo_378122
