import Mathlib
/-! # Algebraic behaviour of bounded functions to topological abelian groups
https://mathoverflow.net/questions/504281

A sufficient condition: the target is a nonzero vector space over a prime field (with any additive group topology), and the bounding sets are symmetric.
-/
namespace OMA.S_mo_504281
open scoped Pointwise
noncomputable def bounded {X A I : Type} [TopologicalSpace X] [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [Nonempty I] (F : I → Set A)
    (hz : ∀ i, 0 ∈ F i) (hn : ∀ i, ∀ a ∈ F i, -a ∈ F i)
    (hs : ∀ i j, ∃ k, F i + F j ⊆ F k) : AddSubgroup C(X,A) where
  carrier := {f | ∃ i, ∀ x, f x ∈ F i}
  zero_mem' := ⟨Classical.arbitrary I, fun _ => hz _⟩
  neg_mem' := by rintro f ⟨i, hi⟩; exact ⟨i, fun x => hn i _ (hi x)⟩
  add_mem' := by
    rintro f g ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k,hk⟩ := hs i j
    exact ⟨k, fun x => hk ⟨_, hi x, _, hj x, rfl⟩⟩

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A]
    [Module (ZMod p) A] [Nontrivial A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (I : Type) [Nonempty I] (F : I → Set A) (hz : ∀ i, 0 ∈ F i)
    (hn : ∀ i, ∀ a ∈ F i, -a ∈ F i) (hs : ∀ i j, ∃ k, F i + F j ⊆ F k)
    (X : Type) [TopologicalSpace X], ∃ (K : Type) (s : bounded F hz hn hs (X := X) →+ (K →₀ A))
    (r : (K →₀ A) →+ bounded F hz hn hs (X := X)), r.comp s = AddMonoidHom.id _ := by sorry
end OMA.S_mo_504281
