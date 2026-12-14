import Mathlib.Data.Finset.Card
import Mathlib.Order.Antichain

/-!
# Chain-antichain intersection and weak Dilworth bound

Source: https://mathoverflow.net/questions/485648 (question body).
In the context of posets of partial functions (forests) and their chains (branches) and
antichains, we formalize the basic poset duality between chains and antichains:
(1) the intersection of any chain and any antichain in a partial order has at most one element;
(2) if a partial order is covered by `k` chains, then every finite antichain has cardinality at
most `k`.

Conventions:
* `P : Type` is equipped with `[PartialOrder P]`.
* Chains are `IsChain (· ≤ ·) C` and antichains are `IsAntichain (· ≤ ·) A`.
* Part (1) states `(C ∩ A).Subsingleton`; part (2) states `A.card ≤ k` for any finite
  antichain `A : Finset P` whenever `P` is covered by `k` chains `C : Fin k → Set P`.

Credit: @yhay81

Not stated here: `(κ, λ)`-forests, Suslin forests, Gödel's constructible universe `L`, or
the question's main query on whether Suslin forests exist in `L`.
-/

namespace OMA.S_mo_485648

theorem main :
    (∀ (P : Type) [PartialOrder P] (C A : Set P),
      IsChain (· ≤ ·) C → IsAntichain (· ≤ ·) A → (C ∩ A).Subsingleton) ∧
    (∀ (P : Type) [PartialOrder P] (k : ℕ) (C : Fin k → Set P),
      (∀ i : Fin k, IsChain (· ≤ ·) (C i)) →
      (∀ x : P, ∃ i : Fin k, x ∈ C i) →
      ∀ (A : Finset P), IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ k) := by
  sorry

end OMA.S_mo_485648
