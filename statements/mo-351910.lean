import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Units.Defs

/-!
# Conjugate self-dual characters are quadratic on fixed points and can be nontrivial

Source: https://mathoverflow.net/questions/351910 (comment by Kimball on the question).

In the discussion of conjugate self-dual representations with central character `ω` satisfying
`ω ∘ c = ω⁻¹` for an involution `c`, the comment notes that conjugate self-duality implies
`ω^c = ω⁻¹`, so a quadratic character on the fixed-point subgroup is possible (and need not be
trivial). We state that for any group `G`, involution `c : G →* G`, commutative group `A`, and
character `ω : G →* A` with `ω (c g) = (ω g)⁻¹`:
(1) on the fixed-point subgroup `{g | c g = g}`, `ω` is quadratic (`(ω g)^2 = 1`);
(2) `ω` vanishes on norms (`ω (g * c g) = 1`); and
(3) there exists a group `G`, involution `c`, and conjugate self-dual character `ω : G →* ℤˣ`
whose restriction to the fixed-point subgroup is nontrivial (`∃ g, c g = g ∧ ω g ≠ 1`).

Credit: @yhay81

Not stated here: whether a simple pole of the Asai L-function `L(s, σ, As^{(-1)^{n-1}})` at
`s = 1` forces the central character of an automorphic representation of `GL_n(𝔸_E)` to be
trivial.
-/

namespace OMA.S_mo_351910

theorem main :
    (∀ (G A : Type) [Group G] [CommGroup A]
      (c : G →* G) (ω : G →* A),
      (∀ g : G, c (c g) = g) →
      (∀ g : G, ω (c g) = (ω g)⁻¹) →
      (∀ g : G, c g = g → ω g ^ 2 = 1) ∧
      (∀ g : G, ω (g * c g) = 1)) ∧
    (∃ (G : Type) (_ : Group G) (c : G →* G) (ω : G →* ℤˣ),
      (∀ g : G, c (c g) = g) ∧
      (∀ g : G, ω (c g) = (ω g)⁻¹) ∧
      ∃ g : G, c g = g ∧ ω g ≠ 1) := by
  sorry

end OMA.S_mo_351910
