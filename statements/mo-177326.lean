import Mathlib.SetTheory.Cardinal.Basic

/-!
# Can $\operatorname{Ded}(\kappa)$ be a supremum?

Source: https://mathoverflow.net/questions/177326 (question body).

The question defines $D(\kappa, \lambda)$ to hold when there is a dense linear order without
endpoints of cardinality $\lambda$ containing a dense subset of cardinality $\kappa$, and
sets $\operatorname{Ded}(\kappa) = \sup\{\lambda : D(\kappa, \lambda)\}$, noting the
fundamental upper bound $\operatorname{Ded}(\kappa) \le 2^\kappa$.

We formalize this universal upper bound: for any linear order $L$ and any subset
$D \subseteq L$ that is order-dense in $L$ ($\forall x < y,\; \exists d \in D,\; x < d \land d < y$),
we have $|L| \le 2^{|D|}$ (and in fact $L$ injects into $\operatorname{Set} D$).

Conventions: cardinality is `Cardinal.mk`, and order-density of $D \subseteq L$ is
`∀ x y : L, x < y → ∃ d ∈ D, x < d ∧ d < y`.

Credit: @yhay81

Not stated here: whether $\operatorname{Ded}(\kappa)$ can consistently be a strict supremum
rather than a maximum (the open question in the thread).
-/

namespace OMA.S_mo_177326

theorem main :
    ∀ (L : Type) [LinearOrder L] (D : Set L),
      (∀ x y : L, x < y → ∃ d ∈ D, x < d ∧ d < y) →
      Cardinal.mk L ≤ (2 : Cardinal.{0}) ^ Cardinal.mk D := by
  sorry

end OMA.S_mo_177326
