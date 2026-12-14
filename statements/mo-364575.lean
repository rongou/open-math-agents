import Mathlib
/-! # Left Kan extensions of strong monoidal functors
https://mathoverflow.net/questions/364575

We use discrete additive ℤ as source and intermediate category, and the inclusion
poset of subsets of ℤ with Minkowski sum as target. In these categories laxity
is exactly the two inclusions below, strength is equality, and transformations
are pointwise inclusions (all coherence diagrams are automatic). -/
namespace OMA.S_mo_364575
open scoped Pointwise
abbrev Fam := ℤ → Set ℤ
def Lax (F : Fam) : Prop := (0 : ℤ) ∈ F 0 ∧ ∀ a b, F a + F b ⊆ F (a+b)
def Strong (F : Fam) : Prop := F 0 = {0} ∧ ∀ a b, F a + F b = F (a+b)
def Lan (P : Fam → Prop) (f : ℤ → ℤ) (G H : Fam) : Prop := P H ∧ (∀ n, G n ⊆ H (f n)) ∧ ∀ K, P K → (∀ n, G n ⊆ K (f n)) → ∀ m, H m ⊆ K m
theorem main : ∃ (f : ℤ →+ ℤ) (G H : Fam), Strong G ∧ Lan Lax f G H ∧ ¬ Strong H ∧ ¬ ∃ K, Lan Strong f G K := by sorry
end OMA.S_mo_364575
