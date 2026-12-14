import Mathlib

/-!
# Classification of finite ordered semigroups

Source: https://mathoverflow.net/questions/499150
Credit: @marcusbuffett

For a fixed finite poset, enumerate multiplication tables and test
associativity and monotonicity in both arguments. Retain tables with
a two-sided identity to enumerate monoids. The natural order on an
inverse semigroup is a chain exactly when the table is the minimum
operation on that chain. The latter classification holds for infinite
chains as well.
-/

namespace OMA.S_mo_499150

universe u

def orderedTable {P : Type u} [LE P] (m : P → P → P) : Prop :=
  (∀ a b c, m (m a b) c = m a (m b c)) ∧
  (∀ a b c, a ≤ b → m a c ≤ m b c) ∧ (∀ a b c, a ≤ b → m c a ≤ m c b)

def hasIdentity {P : Type u} (m : P → P → P) : Prop :=
  ∃ e, (∀ a, m e a = a) ∧ (∀ a, m a e = a)

def inverseTable {P : Type u} (m : P → P → P) : Prop :=
  (∀ a b c, m (m a b) c = m a (m b c)) ∧
  (∀ a, ∃ b, m (m a b) a = a ∧ m (m b a) b = b) ∧
  (∀ a b, m a a = a → m b b = b → m a b = m b a)

def naturalOrder {P : Type u} (m : P → P → P) (a b : P) : Prop :=
  ∃ e, m e e = e ∧ m e b = a

theorem main :
    (∀ (P : Type u) [Fintype P] [DecidableEq P] [PartialOrder P] [DecidableLE P],
      ∃ S M : Finset (P → P → P),
        (∀ m, m ∈ S ↔ orderedTable m) ∧
        (∀ m, m ∈ M ↔ orderedTable m ∧ hasIdentity m)) ∧
    (∀ (P : Type u) [LinearOrder P] (m : P → P → P),
      (inverseTable m ∧ ∀ a b, naturalOrder m a b ↔ a ≤ b) ↔
      ∀ a b, m a b = min a b) := by
  sorry

end OMA.S_mo_499150
