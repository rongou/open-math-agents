import Mathlib

/-! # Coding third-order objects via second-order ones
https://mathoverflow.net/questions/396983

One other reverse-mathematical notion is a nonempty separably closed set,
presented as the closure of a sequence of points. In Baire space its positive
information code is a single set of naturals tabulating the dense sequence.
Membership in the closure is tested by agreement on finite initial segments.
-/
namespace OMA.S_mo_396983
abbrev Point := ℕ → ℕ
def graph (s : ℕ → Point) : Set ℕ :=
  {p | s p.unpair.1 p.unpair.2.unpair.1 = p.unpair.2.unpair.2}
def denotes (C : Set ℕ) (x : Point) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ i < k, Nat.pair n (Nat.pair i (x i)) ∈ C

theorem main : ∀ s : ℕ → Point, ∀ x : Point,
    x ∈ closure (Set.range s) ↔ denotes (graph s) x := by sorry
end OMA.S_mo_396983
