import Mathlib.Algebra.Group.Defs

/-!
# Central Extension Group Structure from a Normalized 2-Cocycle

Source: https://mathoverflow.net/questions/370003 (question body).
The question defines a normalized 2-cocycle on a group `G` with values in `S¹` as a map
`σ : G × G → S¹` satisfying `σ(g, h) σ(gh, k) = σ(h, k) σ(g, hk)` and `σ(g, 1) = σ(1, g) = 1`,
and uses it to define the twisted regular representation `λ_σ(g)(δ_h) = σ(g, h) δ_{gh}`
generating the twisted group algebra `L_σ(G)`.

Conventions: we work for any group `G` and commutative group `A` (in particular `S¹`). A
normalized 2-cocycle is a structure `NormCocycle G A`. We state that:
1. `NormCocycle G A` carries a `CommGroup` structure under pointwise multiplication.
2. Any `σ : NormCocycle G A` defines a `Group` structure on `A × G` with identity `(1, 1)`
   and twisted multiplication `(a, g) * (b, h) = (a * b * σ (g, h), g * h)`.

Credit: @yhay81

Not stated here: weak Hopf / weak Kac algebra structures on the twisted group von Neumann
algebra `L_σ(G)`.
-/

namespace OMA.S_mo_370003

/-- A normalized 2-cocycle `σ : G × G → A` on a group `G` with values in a commutative
group `A`. -/
structure NormCocycle (G A : Type*) [Group G] [CommGroup A] where
  toFun : G × G → A
  cocycle : ∀ g h k : G, toFun (g, h) * toFun (g * h, k) = toFun (h, k) * toFun (g, h * k)
  one_left : ∀ g : G, toFun (1, g) = 1
  one_right : ∀ g : G, toFun (g, 1) = 1

/-- Normalized 2-cocycles form a commutative group under pointwise multiplication, and every
normalized 2-cocycle defines a group structure on `A × G` with twisted multiplication
`(a, g) * (b, h) = (a * b * σ(g, h), g * h)` and identity `(1, 1)`. -/
theorem main :
    ∀ (G A : Type*) [Group G] [CommGroup A],
      (∃ inst : CommGroup (NormCocycle G A),
        (∀ g h : G, (@One.one _ inst.toOne).toFun (g, h) = 1) ∧
        (∀ σ τ : NormCocycle G A, ∀ g h : G,
          (@Mul.mul _ inst.toMul σ τ).toFun (g, h) = σ.toFun (g, h) * τ.toFun (g, h))) ∧
      (∀ σ : NormCocycle G A,
        ∃ inst : Group (A × G),
          (@One.one _ inst.toOne) = (1, 1) ∧
          ∀ a b : A, ∀ g h : G,
            (@Mul.mul _ inst.toMul (a, g) (b, h)) = (a * b * σ.toFun (g, h), g * h)) := by
  sorry

end OMA.S_mo_370003
