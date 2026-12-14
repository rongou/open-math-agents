import Mathlib

/-!
# Symmetric Euler forms of algebras of finite global dimension

Source: https://mathoverflow.net/questions/488719

Let `A` be a finite-dimensional algebra of finite global dimension over an algebraically closed
field `k`. Its Grothendieck group `K(A)` of finitely generated modules is free of rank `r`, the
number of simple modules, and carries the Euler form `⟨[M], [N]⟩ = ∑ᵢ (-1)ⁱ dim Extⁱ_A(M, N)`,
a perfect pairing whose Gram matrix in the basis of indecomposable projective modules is the
Cartan matrix. Assume the Euler form is symmetric.

**Question.** Is there such an algebra for which `K(A)`, with the Euler form, is not isometric to
the standard lattice `ℤʳ` with the form `∑ xᵢ²`?

`main` states yes. A disproof shows that for every such algebra with symmetric Euler form the
lattice `(K(A), ⟨-, -⟩)` is isometric to the standard one.

Formalization. Every finite-dimensional algebra is Morita equivalent to a basic one, and Morita
equivalence preserves the global dimension and the Grothendieck group with its Euler form, so it
suffices to look at basic algebras. `A` is given with a complete family `e : Fin r → A` of
orthogonal idempotents, each nonzero and primitive (the only idempotents `f` with
`f e = e f = f` are `0` and `e`), and pairwise inequivalent (no `x ∈ eᵢ A eⱼ`, `y ∈ eⱼ A eᵢ` with
`x y = eᵢ` and `y x = eⱼ`), so the `A eᵢ` are representatives of the indecomposable projective
modules. Finite global dimension means that some `n` bounds the projective dimension of every
`A`-module (Mathlib's `HasProjectiveDimensionLE` in `ModuleCat A`). For finite global dimension
the classes `[A eᵢ]` form a `ℤ`-basis of `K(A)`, and `⟨[A eᵢ], [A eⱼ]⟩ = dim_k Hom_A(A eᵢ, A eⱼ)
= dim_k eᵢ A eⱼ`, so the lattice is `ℤʳ` with Gram matrix the Cartan matrix
`C i j = dim_k (eᵢ A eⱼ)`. The Euler form is symmetric exactly when `C` is, and the lattice is
isometric to the standard one exactly when `Pᵀ C P = 1` for some integer matrix `P` (such a `P` is
automatically invertible over `ℤ`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_488719

open CategoryTheory

def HasFiniteGlobalDimension (A : Type) [Ring A] : Prop :=
  ∃ n : ℕ, ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLE M n

noncomputable def cartanMatrix (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] {r : ℕ}
    (e : Fin r → A) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j =>
    (Module.finrank k (LinearMap.range ((LinearMap.mulLeft k (e i)).comp
      (LinearMap.mulRight k (e j)))) : ℤ)

def IsBasicPrimitiveFamily {A : Type} [Ring A] {r : ℕ} (e : Fin r → A) : Prop :=
  CompleteOrthogonalIdempotents e ∧
    (∀ i, e i ≠ 0 ∧ ∀ f : A, IsIdempotentElem f → f * e i = f → e i * f = f → f = 0 ∨ f = e i) ∧
    ∀ i j, i ≠ j → ¬ ∃ x y : A, e i * x * e j = x ∧ e j * y * e i = y ∧ x * y = e i ∧ y * x = e j

theorem main : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (A : Type) (_ : Ring A)
    (_ : Algebra k A) (_ : FiniteDimensional k A) (r : ℕ) (e : Fin r → A),
      HasFiniteGlobalDimension A ∧ IsBasicPrimitiveFamily e ∧ (cartanMatrix k e).IsSymm ∧
        ¬ ∃ P : Matrix (Fin r) (Fin r) ℤ, P.transpose * cartanMatrix k e * P = 1 := by
  sorry

end OMA.S_mo_488719
