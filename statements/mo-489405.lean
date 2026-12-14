import Mathlib.Data.Set.Countable
import Mathlib.Order.Directed

/-! # Equivalence of ω₁-closure and ω₁-directed-closure for forcing posets
Source: https://mathoverflow.net/questions/489405
Credit: @yhay81

MO 489405 asks whether an `ω₂`-closed poset can fail to be forcing-equivalent
to any `ω₂`-directed-closed poset. At the countable level (`ω₁`), the two
notions coincide unconditionally in ZFC:
For any preorder `P`, every antitone `ω`-sequence in `P` has a lower bound
(`ω₁`-closed) if and only if every nonempty countable downward-directed subset
of `P` has a lower bound (`ω₁`-directed-closed).
-/
namespace OMA.S_mo_489405

/-- A preorder is `ω₁`-closed (countably closed) if every antitone sequence has a lower bound. -/
def IsCountablyClosed (P : Type) [Preorder P] : Prop :=
  ∀ (f : ℕ → P), Antitone f → ∃ q : P, ∀ n : ℕ, q ≤ f n

/-- A preorder is `ω₁`-directed-closed if every nonempty countable downward-directed subset
has a lower bound. -/
def IsCountablyDirectedClosed (P : Type) [Preorder P] : Prop :=
  ∀ (D : Set P), D.Nonempty → D.Countable → DirectedOn (· ≥ ·) D →
    ∃ q : P, ∀ d ∈ D, q ≤ d

theorem main :
    ∀ (P : Type) [Preorder P],
      IsCountablyClosed P ↔ IsCountablyDirectedClosed P := by
  sorry

end OMA.S_mo_489405
