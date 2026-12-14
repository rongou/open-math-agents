import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Characters of a group are trivial on the commutator subgroup

Source: https://mathoverflow.net/questions/475232 (comment by Joseph on the unanswered
question).

Explaining why characters of the unipotent radical $N$ of a Borel subgroup vanish on the
derived subgroup, the comment remarks: "Let $N_1 = [N, N]$ be the commutator subgroup. Then
every character of $N$ is trivial on $N_1$."

Here we state this for any group `N : Type u` (`[Group N]`):
1. every homomorphism `χ : N →* A` into a commutative group `A` satisfies `commutator N ≤ χ.ker`
   (i.e. `χ x = 1` for every `x ∈ commutator N`);
2. conversely, an element `x : N` belongs to `commutator N` if and only if `χ x = 1` for every
   commutative group `A : Type u` and every homomorphism `χ : N →* A`.

Credit: @yhay81

Not stated here: cuspidal automorphic representations of $\mathrm{Sp}_{2n}(\mathbb{A})$,
Siegel modular forms, or Whittaker Fourier coefficients.
-/

namespace OMA.S_mo_475232

universe u

/-- Every homomorphism from a group `N` to a commutative group `A` is trivial on `commutator N`,
and `commutator N` is precisely the intersection of the kernels of all homomorphisms from `N`
into commutative groups. -/
theorem main :
    ∀ (N : Type u) [Group N],
      (∀ (A : Type*) [CommGroup A] (χ : N →* A), commutator N ≤ χ.ker) ∧
      (∀ x : N, x ∈ commutator N ↔ ∀ (A : Type u) [CommGroup A] (χ : N →* A), χ x = 1) := by
  sorry

end OMA.S_mo_475232
