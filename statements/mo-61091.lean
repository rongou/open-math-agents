import Mathlib

/-!
# Infinite Sets with Bounded `T₁(G)` Norm in Discrete Groups

Problem: `mo-61091`
Reference: https://mathoverflow.net/questions/61091

For a discrete group `G`, the `T₁(G)` norm of a function `f : G → ℂ` is defined by
`‖f‖_{T₁(G)} = inf { sup_s ∑_t |f₁(s, t)| + sup_t ∑_s |f₂(s, t)| }`
where the infimum is taken over all decompositions `f(s⁻¹ t) = f₁(s, t) + f₂(s, t)`.

Question 1: If `G` is a discrete group with `T₁(G) ⊈ ℓ²(G)`, does there exist an infinite
subset `S ⊆ G` whose indicator function `1_S` has finite `T₁(G)` norm?
-/

namespace OMA.S_mo_61091

/-- The `T₁(G)` norm of `f : G → ℂ` taking values in `ℝ≥0∞`. -/
noncomputable def t1Norm (G : Type) [Group G] (f : G → ℂ) : ENNReal :=
  sInf {r : ENNReal | ∃ f₁ f₂ : G → G → ℂ,
    (∀ s t : G, f (s⁻¹ * t) = f₁ s t + f₂ s t) ∧
    r = (⨆ s : G, ∑' t : G, (‖f₁ s t‖₊ : ENNReal)) +
        (⨆ t : G, ∑' s : G, (‖f₂ s t‖₊ : ENNReal))}

theorem main :
    ∀ (G : Type) [Group G],
      (∃ f : G → ℂ, t1Norm G f < ⊤ ∧ ∑' g : G, (‖f g‖₊ : ENNReal) ^ 2 = ⊤) →
      ∃ S : Set G, S.Infinite ∧ t1Norm G (S.indicator (fun _ => (1 : ℂ))) < ⊤ := by
  sorry

end OMA.S_mo_61091
