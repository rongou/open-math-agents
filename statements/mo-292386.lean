import Mathlib

/-!
# An obstruction to almost additive closure of a linear group

Source: https://mathoverflow.net/questions/292386
Credit: @marcusbuffett
-/

namespace OMA.S_mo_292386

/-- In an almost additively closed group of invertible linear maps, every
nonidentity involution acts by minus the identity. This excludes all finite
or Lie groups with at least two distinct nonidentity involutions, including
the Klein four-group, over either the reals or the complexes. -/
theorem main :
    ∀ {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
      (ρ : G →* (Module.End K V)ˣ), Function.Injective ρ →
      (∀ g h, ∃ (c : K) (k : G), (↑(ρ g) : Module.End K V) + ↑(ρ h) = c • ↑(ρ k)) →
      ∀ g h : G, g ≠ 1 → h ≠ 1 → g * g = 1 → h * h = 1 → g = h := by
  sorry

end OMA.S_mo_292386
