import Mathlib
/-! # Rough structure of the double coset space/Graph bijections up to automorphisms
https://mathoverflow.net/questions/139522
Label both vertex sets by the same finite type. -/
namespace OMA.S_mo_139522
abbrev AutPair {V : Type} (A B : SimpleGraph V) := (B ≃g B) × (A ≃g A)
def move {V : Type} {A B : SimpleGraph V} (g : AutPair A B) (p : Equiv.Perm V) : Equiv.Perm V := g.2.toEquiv.symm.trans (p.trans g.1.toEquiv)
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : SimpleGraph V), ∃ (I : Type) (_ : Fintype I) (rep : I → Equiv.Perm V) (n : I → ℕ),
 (∀ p, ∃! i, ∃ g : AutPair A B, move g (rep i) = p) ∧
 (∀ i, n i = Nat.card {p // ∃ g : AutPair A B, move g (rep i) = p}) ∧
 (∀ i, n i = (Nat.card (B ≃g B) * Nat.card (A ≃g A)) / Nat.card {g : AutPair A B // move g (rep i) = rep i}) ∧
 (∑ i, n i) = (Fintype.card V).factorial ∧
 ∀ (M : Type) [AddCommMonoid M] (f : Equiv.Perm V → M), (∀ g : AutPair A B, ∀ p, f (move g p) = f p) → (∑ p, f p) = ∑ i, n i • f (rep i) := by sorry
end OMA.S_mo_139522
