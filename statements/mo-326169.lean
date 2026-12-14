import Mathlib

/-!
# Free skew fields over sets of different cardinality

Source: https://mathoverflow.net/questions/326169

Let `K` be a field and `X` a set, and let `𝒟_K(X)` be the free skew `K`-field on `X`, i.e. the
universal field of fractions of the free associative algebra `K⟨X⟩` (Amitsur, Cohn). The source
asks:

**Question.** If `|X| ≠ |Y|`, are `𝒟_K(X)` and `𝒟_K(Y)` non-isomorphic?

`main` states yes: free skew `K`-fields on sets of different cardinalities are never isomorphic
as `K`-algebras. A disproof is a field `K` and sets `X`, `Y` of different cardinalities whose free
skew `K`-fields are isomorphic.

Formalization. The free skew field is characterized by Cohn's theorem on semifirs: since
`K⟨X⟩` (`FreeAlgebra K X`) is a semifir, a division ring `D` together with a `K`-algebra map
`φ : K⟨X⟩ → D` is the universal field of fractions of `K⟨X⟩` if and only if `D` is generated as a
division ring by the image of `φ` and every full square matrix over `K⟨X⟩` becomes invertible
over `D`. A square matrix `A` of size `n` is full if it is not a product `P * Q` with `P` of size
`n × r` and `Q` of size `r × n` for some `r < n`. Such a `D` exists for every `X` and is unique up
to `K`-isomorphism, so `IsFreeSkewField K X D` says exactly that `D` is `𝒟_K(X)`. The source
constructs `𝒟_K(X)` as the division closure of `K[F_X]` in a Malcev-Neumann series ring; this
gives the same field. Isomorphism is taken as `K`-algebras, the morphisms of skew `K`-fields.
All types live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_326169

def IsFullMatrix {R : Type} [Ring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r : ℕ, r < n → ∀ (P : Matrix (Fin n) (Fin r) R) (Q : Matrix (Fin r) (Fin n) R), P * Q ≠ A

def IsFreeSkewField (K X D : Type) [Field K] [DivisionRing D] [Algebra K D] : Prop :=
  ∃ φ : FreeAlgebra K X →ₐ[K] D,
    Subfield.closure (Set.range φ) = ⊤ ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (FreeAlgebra K X)),
        IsFullMatrix A → IsUnit (A.map φ)

theorem main : ∀ (K X Y D E : Type) [Field K] [DivisionRing D] [Algebra K D]
    [DivisionRing E] [Algebra K E],
    IsFreeSkewField K X D → IsFreeSkewField K Y E → Cardinal.mk X ≠ Cardinal.mk Y →
      IsEmpty (D ≃ₐ[K] E) := by
  sorry

end OMA.S_mo_326169
