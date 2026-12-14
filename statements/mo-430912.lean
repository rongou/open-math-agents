import Mathlib
/-! # Can we have a model of ZFC for any increasing cardinality function over its ranks?
https://mathoverflow.net/questions/430912

Negative answer, in the stronger form excluding even membership structures satisfying
only the empty-set, pairing and indicated cumulative-hierarchy laws of ZFC. `V a`
is a domain element and the cardinal counts its members externally. Only standard
finite stages and their inclusion in the internal omega stage are needed; no
well-foundedness or transitivity of the model's membership is assumed.
-/
namespace OMA.S_mo_430912
universe u

theorem main : ∃ f : Ordinal.{u} → Cardinal.{u}, Monotone f ∧
  ¬ ∃ (D : Type u) (E : D → D → Prop) (V : Ordinal.{u} → D),
    (∀ x, ¬ E x (V 0)) ∧
    (∀ a b : D, ∃ p, ∀ x, E x p ↔ x = a ∨ x = b) ∧
    (∀ (n : ℕ) (x : D), E x (V (↑(n+1 : ℕ))) ↔ ∀ y, E y x → E y (V (↑n))) ∧
    (∀ (n : ℕ) (x : D), E x (V (↑n)) → E x (V Ordinal.omega0)) ∧
    (∀ a ≥ Ordinal.omega0, Cardinal.mk {x : D // E x (V a)} = f a) := by sorry
end OMA.S_mo_430912
