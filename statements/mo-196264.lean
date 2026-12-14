import Mathlib.Algebra.Group.Action.Hom

/-!
# Constant group scheme and torsors

Source: https://mathoverflow.net/questions/196264
Credit: @marcusbuffett
-/

namespace OMA.S_mo_196264


universe u v w

/-- The element carrying the first point to the second in a torsor fiber. -/
noncomputable def coordinate {G : Type u} [CommGroup G] {T : Type v} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) : G :=
  Classical.choose (hT y z)

/-- On the geometric fiber of a constant abelian torsor, monodromy commutes
with the torsor action. The two diagonal coordinates in the proposed
formula give the trivial homomorphism. Using the coordinate from the
chosen point to its translate gives the monodromy homomorphism, which
is independent of the chosen point. -/
theorem main : ∀ {G : Type u} [CommGroup G] {T : Type v} [MulAction G T]
    {Γ : Type w} [Group Γ] [MulAction Γ T] [SMulCommClass Γ G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z),
    (∀ y : T, ∀ σ : Γ,
      (coordinate hT y y)⁻¹ * coordinate hT (σ • y) (σ • y) = 1) ∧
    (∀ y z : T, ∀ σ : Γ, coordinate hT y (σ • y) = coordinate hT z (σ • z)) ∧
    (∀ y : T, ∃ ρ : Γ →* G, ∀ σ : Γ, ρ σ = coordinate hT y (σ • y)) := by
  sorry

end OMA.S_mo_196264
