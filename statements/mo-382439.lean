import Mathlib.Algebra.Group.Defs

/-!
# Clarification of Different Notions of Spin Structures

Formalization of the equivalence of the three standard formulations of spin structures
for a central group extension `π : G → H` (modeling `Spin(n) → SO(n)`):
1. Bijection between `π`-equivariant bundle maps `f : P → P_ξ` and
   `H`-equivariant associated-bundle maps `γ : P ×_G H → P_ξ`, preserving
   bundle equivalences.
2. Fiber structure on torsors: `f` is surjective and every fiber `f⁻¹(y)` is
   a `(ker π)`-torsor (in particular, a 2-element fiber when `ker π ≅ ℤ/2ℤ`).
3. Čech 1-cocycle lifting obstruction `c(α,β,γ) = g̃_{αβ} g̃_{βγ} g̃_{αγ}⁻¹`:
   takes values in `ker π`, satisfies the 2-cocycle identity when `ker π ⊆ Z(G)`,
   changes by a 2-coboundary under re-lifting, and vanishes iff `g̃` is a cocycle.
-/

namespace OMA.S_mo_382439

/-- Associated-bundle map `γ_f(p, h) = f(p) · h` induced by a `π`-equivariant map `f`. -/
def inducedAssocMap {P P_ξ H : Type} (actH : P_ξ → H → P_ξ) (f : P → P_ξ)
    (p : P) (h : H) : P_ξ :=
  actH (f p) h

/-- Equivariant map `f_γ(p) = γ(p, 1)` restricted from an associated-bundle map `γ`. -/
def restrictBaseMap {P P_ξ H : Type} [One H] (γ : P → H → P_ξ) (p : P) : P_ξ :=
  γ p 1

/-- Čech 2-cochain obstruction `c(α,β,γ) = g̃_{αβ} · g̃_{βγ} · g̃_{αγ}⁻¹` to lifting a 1-cocycle. -/
def cechObstruction {I G : Type} [Group G] (gTilde : I → I → G) (α β γ : I) : G :=
  gTilde α β * gTilde β γ * (gTilde α γ)⁻¹

theorem main :
    (∀ {G H P P_ξ : Type} [Group G] [Group H]
      (π : G → H) (actG : P → G → P) (actH : P_ξ → H → P_ξ),
      (∀ a b, π (a * b) = π a * π b) →
      (∀ p, actH p 1 = p) →
      (∀ p h₁ h₂, actH (actH p h₁) h₂ = actH p (h₁ * h₂)) →
      (∀ (f : P → P_ξ), (∀ p g, f (actG p g) = actH (f p) (π g)) →
        (∀ p g h, inducedAssocMap actH f (actG p g) h = inducedAssocMap actH f p (π g * h)) ∧
        (∀ p h₁ h₂, inducedAssocMap actH f p (h₁ * h₂) =
          actH (inducedAssocMap actH f p h₁) h₂) ∧
        (∀ p, restrictBaseMap (inducedAssocMap actH f) p = f p)) ∧
      (∀ (γ : P → H → P_ξ),
        (∀ p g h, γ (actG p g) h = γ p (π g * h)) →
        (∀ p h₁ h₂, γ p (h₁ * h₂) = actH (γ p h₁) h₂) →
        (∀ p g, restrictBaseMap γ (actG p g) = actH (restrictBaseMap γ p) (π g)) ∧
        (∀ p h, inducedAssocMap actH (restrictBaseMap γ) p h = γ p h))) ∧
    (∀ {H P₁ P₂ P_ξ : Type} [Group H]
      (actH : P_ξ → H → P_ξ)
      (f₁ : P₁ → P_ξ) (f₂ : P₂ → P_ξ) (φ : P₁ → P₂),
      (∀ y, actH y 1 = y) →
      ((∀ p, f₂ (φ p) = f₁ p) ↔
       (∀ p h, inducedAssocMap actH f₂ (φ p) h = inducedAssocMap actH f₁ p h))) ∧
    (∀ {G H P P_ξ : Type} [Group G] [Group H]
      (π : G → H) (actG : P → G → P) (actH : P_ξ → H → P_ξ) (f : P → P_ξ),
      (∀ p g, f (actG p g) = actH (f p) (π g)) →
      (∀ p, actG p 1 = p) →
      (∀ p g₁ g₂, actG (actG p g₁) g₂ = actG p (g₁ * g₂)) →
      (∀ p₁ p₂ : P, ∃ g : G, actG p₁ g = p₂) →
      (∀ p g₁ g₂, actG p g₁ = actG p g₂ → g₁ = g₂) →
      (∀ y : P_ξ, actH y 1 = y) →
      (∀ y₁ y₂ : P_ξ, ∀ h₁ h₂ : H, actH y₁ h₁ = actH y₂ h₂ → y₁ = y₂ → h₁ = h₂) →
      (∀ y₁ y₂ : P_ξ, ∃ h : H, actH y₁ h = y₂) →
      Function.Surjective π →
      Nonempty P →
      Function.Surjective f ∧
      (∀ p₁ p₂ : P, f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂) ∧
      (∀ ε : G, ε ≠ 1 → (∀ k : G, π k = 1 ↔ k = 1 ∨ k = ε) →
        ∀ y : P_ξ, ∃ p₀ : P, f p₀ = y ∧ actG p₀ ε ≠ p₀ ∧
          (∀ p : P, f p = y ↔ p = p₀ ∨ p = actG p₀ ε))) ∧
    (∀ {I G H : Type} [Group G] [Group H]
      (π : G → H) (g : I → I → H) (gTilde : I → I → G),
      (∀ a b, π (a * b) = π a * π b) →
      (∀ a, π a⁻¹ = (π a)⁻¹) →
      (∀ α β γ, g α β * g β γ = g α γ) →
      (∀ α β, π (gTilde α β) = g α β) →
      (∀ α β γ, π (cechObstruction gTilde α β γ) = 1) ∧
      ((∀ k z : G, π k = 1 → k * z = z * k) →
        ∀ α β γ δ,
          cechObstruction gTilde β γ δ * cechObstruction gTilde α β δ =
            cechObstruction gTilde α β γ * cechObstruction gTilde α γ δ) ∧
      ((∀ k z : G, π k = 1 → k * z = z * k) →
        ∀ (lam : I → I → G), (∀ α β, π (lam α β) = 1) →
          ∀ α β γ,
            cechObstruction (fun u v => lam u v * gTilde u v) α β γ =
              lam α β * lam β γ * (lam α γ)⁻¹ * cechObstruction gTilde α β γ) ∧
      ((∀ α β γ, cechObstruction gTilde α β γ = 1) ↔
        (∀ α β γ, gTilde α β * gTilde β γ = gTilde α γ))) := by
  sorry

end OMA.S_mo_382439
