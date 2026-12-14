import Mathlib
/-! # What subgroups of M-groups are guaranteed to be M-groups themselves?
https://mathoverflow.net/questions/55103

A sufficient condition is that the subgroup be a retract. We use the transitive
monomial basis description of induction from a linear character: the lines of
the basis are permuted transitively, and a line stabilizer acts on it by scalars.
-/
namespace OMA.S_mo_55103

def IsM (G : Type) [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V),
    (∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V),
      (∀ g i, ∃ j, ∃ c : ℂˣ, ρ g (b i) = (c : ℂ) • b j) ∧
      (∀ i j, ∃ g, ∃ c : ℂˣ, ρ g (b i) = (c : ℂ) • b j)

theorem main : ∀ (G : Type) [Group G] [Finite G], IsM G → ∀ H : Subgroup G,
    (∃ r : G →* H, ∀ h : H, r h = h) → IsM H := by sorry
end OMA.S_mo_55103
