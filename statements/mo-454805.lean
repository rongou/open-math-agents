import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Weyl's unitarization trick for finite group representations

Source: https://mathoverflow.net/questions/454805, comments on the question ("can't you just
average any hyperbolic metric over $G$? (This is the standard trick for unitarising a complex,
linear representation of a finite group—but I'm no geometer, and maybe it breaks something
about the geometry.)").

We formalize the standard unitarization averaging trick cited in the comment: given a finite
group `G` (`[Group G] [Fintype G]`), a complex inner product space `V`
(`[NormedAddCommGroup V] [InnerProductSpace ℂ V]`), and a representation
`ρ : G →* (V →ₗ[ℂ] V)`, the averaged sesquilinear form
`B u v := ∑ g : G, inner ℂ (ρ g u) (ρ g v)` is:
1. `G`-invariant: `∀ h u v, B (ρ h u) (ρ h v) = B u v`,
2. Hermitian: `∀ u v, star (B u v) = B v u`, and
3. Positive definite: `∀ u, 0 ≤ (B u u).re ∧ (B u u).im = 0 ∧ ((B u u).re = 0 ↔ u = 0)`.

Credit: @yhay81

Not stated here: the question's main topological problem on realizing a finite subgroup of
`Homeo^+(S_g)` as a subgroup of `Diffeo^+(S_g)` or `Isom^+(S_g)`.
-/

namespace OMA.S_mo_454805

def averagedForm {G V : Type} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (u v : V) : ℂ :=
  ∑ g : G, inner ℂ (ρ g u) (ρ g v)

theorem main :
    ∀ (G V : Type) [Group G] [Fintype G]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (ρ : G →* (V →ₗ[ℂ] V)),
      (∀ h : G, ∀ u v : V, averagedForm ρ (ρ h u) (ρ h v) = averagedForm ρ u v) ∧
      (∀ u v : V, star (averagedForm ρ u v) = averagedForm ρ v u) ∧
      (∀ u : V, 0 ≤ (averagedForm ρ u u).re ∧
        (averagedForm ρ u u).im = 0 ∧
        ((averagedForm ρ u u).re = 0 ↔ u = 0)) := by
  sorry

end OMA.S_mo_454805
