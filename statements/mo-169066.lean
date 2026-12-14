import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Mathias forcing poset is a partial order and M_U is centered on equal stems

Source: https://mathoverflow.net/questions/169066 (question body on the unanswered question).
Credit: @yhay81

The question introduces Mathias forcing $\mathbb{M}$ as the poset of pairs $(s, A)$ where $s$
is a finite subset of $\omega$, $A \subseteq \omega$ is infinite, and $\max(s) < \min(A)$,
ordered by $(s, A) \le (t, B) \iff t \subseteq s \land A \subseteq B \land s \setminus t \subseteq B$,
together with Mathias forcing $\mathbb{M}_U$ relative to an ultrafilter $U$ (requiring $A \in U$).
This statement formalizes two foundational properties:
1. `mathiasLe` is reflexive, transitive, and antisymmetric on `MathiasCond` (making
   $\mathbb{M}$ a partial order);
2. for any nonprincipal ultrafilter `U : Ultrafilter ℕ` (i.e. `∀ n, {n} ∉ U`), any two
   conditions in $\mathbb{M}_U$ with the same stem $s$ have a common extension in $\mathbb{M}_U$.

Not stated here: Mathias's characterization of Mathias reals via maximal almost disjoint
families (Jech, Theorem 26.35).
-/

namespace OMA.S_mo_169066

/-- A condition in Mathias forcing `𝕄`: a pair `(s, A)` with `s : Finset ℕ`, `A : Set ℕ`
infinite, and every element of `s` strictly below every element of `A`. -/
def MathiasCond : Type :=
  {p : Finset ℕ × Set ℕ // p.2.Infinite ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, x < y}

/-- The Mathias forcing extension order `(s, A) ≤ (t, B)`. -/
def mathiasLe (p q : MathiasCond) : Prop :=
  q.1.1 ⊆ p.1.1 ∧ p.1.2 ⊆ q.1.2 ∧ ∀ x ∈ p.1.1, x ∉ q.1.1 → x ∈ q.1.2

/-- `mathiasLe` is a partial order on `MathiasCond`, and for any nonprincipal ultrafilter `U` on
`ℕ`, any two conditions in `𝕄_U` with the same stem are compatible in `𝕄_U`. -/
theorem main :
    (∀ p : MathiasCond, mathiasLe p p) ∧
    (∀ p q r : MathiasCond, mathiasLe p q → mathiasLe q r → mathiasLe p r) ∧
    (∀ p q : MathiasCond, mathiasLe p q → mathiasLe q p → p = q) ∧
    (∀ U : Ultrafilter ℕ, (∀ n : ℕ, ({n} : Set ℕ) ∉ U) →
      ∀ p q : MathiasCond, p.1.1 = q.1.1 → p.1.2 ∈ U → q.1.2 ∈ U →
        ∃ r : MathiasCond, r.1.2 ∈ U ∧ mathiasLe r p ∧ mathiasLe r q) := by
  sorry

end OMA.S_mo_169066
