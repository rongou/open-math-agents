import Mathlib.Topology.Instances.Discrete

/-!
# Wadge reducibility induces a partial order on Wadge degrees

Source: https://mathoverflow.net/questions/495984 (question body:
"For $A, B \subseteq \mathbb{R}$, put $A \leq_W B$ iff $A = f^{-1}[B]$ for some continuous
$f : \mathbb{R} \to \mathbb{R}$, and $A \equiv_W B$ iff $A \leq_W B \leq_W A$. Clearly,
$\leq_W$ induces a partial order on $\equiv_W$-classes, which are called Wadge degrees, which is
also denoted $\leq_W$.")

Baire space $\mathbb{R} = \mathbb{N}^{\mathbb{N}}$ is formalized as `ℕ → ℕ` with the product
topology of discrete `ℕ` (`Pi.topologicalSpace` over `DiscreteTopology ℕ`). `wadgeLE A B` is
Wadge reducibility $A \leq_W B$, `wadgeEquiv A B` is Wadge equivalence $A \equiv_W B$, and
`Quot wadgeEquiv` is the type of Wadge degrees. The theorem states that `wadgeLE` is invariant
under complements and induces a reflexive, transitive, antisymmetric relation (partial order) on
`Quot wadgeEquiv`.

Credit: @yhay81

Not stated here: Wadge's lemma under AD, well-foundedness, semi-linearity, the Borel hierarchy
length, or the Martin–Steel theorem on $\boldsymbol{\Delta}_n^*$ sets.
-/

namespace OMA.S_mo_495984

/-- Wadge reducibility on Baire space `ℕ → ℕ`: `A ≤_W B` iff `A = f ⁻¹' B` for some continuous
`f : (ℕ → ℕ) → (ℕ → ℕ)`. -/
def wadgeLE (A B : Set (ℕ → ℕ)) : Prop :=
  ∃ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f ∧ A = f ⁻¹' B

/-- Wadge equivalence on Baire space: `A ≡_W B` iff `A ≤_W B` and `B ≤_W A`. -/
def wadgeEquiv (A B : Set (ℕ → ℕ)) : Prop :=
  wadgeLE A B ∧ wadgeLE B A

/-- Wadge reducibility is complement-invariant and induces a partial order on Wadge degrees
`Quot wadgeEquiv`. -/
theorem main :
    (∀ A B : Set (ℕ → ℕ), wadgeLE A B ↔ wadgeLE Aᶜ Bᶜ) ∧
    ∃ le : Quot wadgeEquiv → Quot wadgeEquiv → Prop,
      (∀ A B, le (Quot.mk wadgeEquiv A) (Quot.mk wadgeEquiv B) ↔ wadgeLE A B) ∧
      (∀ x, le x x) ∧
      (∀ x y z, le x y → le y z → le x z) ∧
      (∀ x y, le x y → le y x → x = y) := by
  sorry

end OMA.S_mo_495984
