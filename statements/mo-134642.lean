import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Bi-infinite chains of adjoint endofunctors and induced mate transformations

Source: https://mathoverflow.net/questions/134642 (question body of unanswered question).

The question begins from two bi-infinite chains of adjoint endofunctors
$\cdots \dashv F_{n-1} \dashv F_n \dashv F_{n+1} \dashv \cdots$ and
$\cdots \dashv G_{n-1} \dashv G_n \dashv G_{n+1} \dashv \cdots$ of a category $\mathbf{A}$,
and states that any natural transformation $\eta_0 \colon F_0 \to G_0$ induces by adjointness
a family of natural transformations $\eta_n \colon F_n \to G_n$ for even $n \in \mathbb{Z}$ and
$\eta_n \colon G_n \to F_n$ for odd $n \in \mathbb{Z}$.

Here $\mathbf{A}$ is a category `A` (`[CategoryTheory.Category A]`), the chains are
`F G : ℤ → (A ⥤ A)` with adjunctions `adjF : ∀ n : ℤ, F n ⊣ F (n + 1)` and
`adjG : ∀ n : ℤ, G n ⊣ G (n + 1)`, and the induced transformations are indexed by `k : ℤ` as
`ηEven k : F (2 * k) ⟶ G (2 * k)` and `ηOdd k : G (2 * k + 1) ⟶ F (2 * k + 1)`. Passing from
step `n` to `n + 1` is formalized by Mathlib's `CategoryTheory.conjugateEquiv`. We state that
for every `η₀ : F 0 ⟶ G 0`, there exists a unique mate-compatible family `(ηEven, ηOdd)` with
`ηEven 0 = η₀`.

Credit: @yhay81

Not stated here: the transfinite horizontal composition $\eta_{n,m}$ and the open question
about taking a limit as $n \to -\infty, m \to +\infty$.
-/

namespace OMA.S_mo_134642

open CategoryTheory

/-- Given two bi-infinite adjoint chains `F, G : ℤ → (A ⥤ A)` and a natural transformation
`η₀ : F 0 ⟶ G 0`, there is a unique family of natural transformations
`ηEven k : F (2 * k) ⟶ G (2 * k)` and `ηOdd k : G (2 * k + 1) ⟶ F (2 * k + 1)` starting at
`ηEven 0 = η₀` such that each consecutive pair is related by taking mates (`conjugateEquiv`)
along the adjunctions. -/
theorem main :
    ∀ {A : Type*} [Category A] (F G : ℤ → (A ⥤ A)),
      (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) →
      (adjG : ∀ n : ℤ, G n ⊣ G (n + 1)) →
      ∀ (η₀ : F 0 ⟶ G 0),
        ∃! p : (∀ k : ℤ, F (2 * k) ⟶ G (2 * k)) × (∀ k : ℤ, G (2 * k + 1) ⟶ F (2 * k + 1)),
          p.1 0 = η₀ ∧
          (∀ k : ℤ, p.2 k = conjugateEquiv (adjG (2 * k)) (adjF (2 * k)) (p.1 k)) ∧
          (∀ k : ℤ,
            p.1 (k + 1) =
              eqToHom (congrArg F (show 2 * (k + 1) = 2 * k + 1 + 1 by omega)) ≫
                conjugateEquiv (adjF (2 * k + 1)) (adjG (2 * k + 1)) (p.2 k) ≫
                eqToHom (congrArg G (show 2 * k + 1 + 1 = 2 * (k + 1) by omega))) := by
  sorry

end OMA.S_mo_134642
