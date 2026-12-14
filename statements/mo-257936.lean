import Mathlib
/-! # Translates of a fixed point set (of stable points) by a reductive group
https://mathoverflow.net/questions/257936

Negative answer already for finite constant groups on the affine plane. Velocities of curve germs through a smooth point must be closed under addition, by adding their local coordinate germs in a centered smooth chart. The theorem asks for this necessary consequence of the proposed smoothness, in the subclass of finite groups (which are reductive in characteristic zero, have closed orbits and finite stabilizers). Generic freeness is expressed on a nonempty principal Zariski open subset.
-/
namespace OMA.S_mo_257936
abbrev V := ℂ × ℂ
def sat {G : Type} [Group G] (ρ : G →* V ≃ₗ[ℂ] V) (R : Subgroup G) : Set V := {p | ∃ g : G, ∃ x : V, (∀ r ∈ R, ρ r x = x) ∧ ρ g x = p}
def velocity (S : Set V) (p v : V) := ∃ c : ℝ → V, c 0 = p ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in nhds 0, c t ∈ S
theorem main : ∀ (G : Type) [Group G] [Finite G] (ρ : G →* V ≃ₗ[ℂ] V), (∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧ ∀ x : V, MvPolynomial.eval (![x.1,x.2]) f ≠ 0 → ∀ g : G, ρ g x = x → g = 1) → ∀ (R : Subgroup G) (p : V), p ∈ sat ρ R → ∀ u v, velocity (sat ρ R) p u → velocity (sat ρ R) p v → velocity (sat ρ R) p (u+v) := by sorry
end OMA.S_mo_257936
