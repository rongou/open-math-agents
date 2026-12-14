import Mathlib

/-!
# The uniform degree bound in Faltings' Corollary 3

Source: https://mathoverflow.net/questions/282134

The post asks for a uniform integer `N` such that for every `B` and prime `l`
there is an isogeny `A ⟶ B` whose degree has the same `l`-adic valuation as
`N`. The prime-to-`l` isogeny supplied by the Tate module hypothesis gives
`N = 1` for the original family.

Faltings' reduction also uses a principally polarized quotient `B'` of each
`B`. Composing with the given isogeny `q : B ⟶ B'` of degree `m = √d`
gives the uniform choice `m` for the quotient family.

We work in a category of isogenies with multiplicative degree. At a prime
`l`, `n.factorization l` is the valuation of a positive natural number `n`.
The conclusions record the equality of valuations for exact divisibility
and the corresponding divisibility of the prime power.
-/

open CategoryTheory

universe u v w

namespace OMA.S_mo_282134

theorem main :
    ∀ {C : Type u} [Category.{v} C] {ι : Type w}
      (A : C) (B : ι → C)
      (degree : ∀ {X Y : C}, (X ⟶ Y) → ℕ),
      (∀ i l, l.Prime → ∃ f : A ⟶ B i, ¬ l ∣ degree f) →
      (∃ N : ℕ, N = 1 ∧ ∀ i l, l.Prime →
        ∃ f : A ⟶ B i,
          (degree f).factorization l = N.factorization l ∧
          l ^ (degree f).factorization l ∣ N) ∧
      (∀ (B' : ι → C),
        (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
          degree (f ≫ g) = degree f * degree g) →
        ∀ (m : ℕ), 0 < m → ∀ (q : ∀ i, B i ⟶ B' i),
        (∀ i, degree (q i) = m) →
        ∃ N : ℕ, N = m ∧ ∀ i l, l.Prime →
          ∃ h : A ⟶ B' i,
            (degree h).factorization l = N.factorization l ∧
            l ^ (degree h).factorization l ∣ N) := by
  sorry

end OMA.S_mo_282134
