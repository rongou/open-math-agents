import Mathlib

/-!
# What is the meaning of restricting a Boolean value to a subalgebra?
Source: https://mathoverflow.net/questions/153929
The proposed complete homomorphism extending coordinate restriction does not
exist: restriction fails to preserve meets. We express conditions as finite
functional graphs. The only properties of completion embeddings needed are
nonzero images and disjoint images for incompatible conditions.
-/
namespace OMA.S_mo_153929
abbrev Graph := Finset ((ℕ × ℕ) × Bool)
def Functional (g : Graph) : Prop := ∀ i a b, (i,a) ∈ g → (i,b) ∈ g → a = b
abbrev P := {g : Graph // Functional g}
def Pe (e : Finset ℕ) := {p : P // ∀ t ∈ p.val, t.1.1 ∈ e}
def restrict (e : Finset ℕ) (p : P) : Pe e :=
  ⟨⟨p.val.filter (fun t => t.1.1 ∈ e), fun i a b ha hb => p.property i a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1⟩, fun _ ht => (Finset.mem_filter.mp ht).2⟩
theorem main : ∀ (e : Finset ℕ) {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (j : P → B) (k : Pe e → C),
    (∀ p q : P, (¬ ∃ r : P, p.val ⊆ r.val ∧ q.val ⊆ r.val) → Disjoint (j p) (j q)) →
    (∀ p, k p ≠ ⊥) →
    ¬ ∃ f : B → C, f ⊥ = ⊥ ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ p, f (j p) = k (restrict e p) := by
  sorry
end OMA.S_mo_153929
