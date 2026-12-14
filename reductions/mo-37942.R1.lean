import OMAStatements.S_mo_37942

namespace OMA.R_mo_37942_R1

open scoped Manifold ContDiff unitInterval
open OMA.S_mo_37942 (Sphere Interval SmoothKnot SmoothlyIsotopic AmbientlyIsotopic)

-- Credit: @bigdegenenergy

/-- A motion that rotates the initial knot in the coordinate plane (0, 2)
extends, at every time, by the same rotation of the whole sphere. -/
def H1 : Prop :=
  ∀ (k : Sphere 1 → Sphere 3) (F : Sphere 1 × Interval → Sphere 3)
    (θ : Interval → ℝ),
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ θ → θ 0 = 0 →
    (∀ x t, let v := (k x).1
      (F (x, t)).1 = WithLp.toLp 2 ![Real.cos (θ t) * v 0 - Real.sin (θ t) * v 2,
        v 1, Real.sin (θ t) * v 0 + Real.cos (θ t) * v 2, v 3]) →
    ∃ G : Sphere 3 × Interval → Sphere 3,
      ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) ∞ G ∧
      (∀ t : Interval, ∃ e : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3,
        ∀ y, e y = G (y, t)) ∧
      (∀ y, G (y, 0) = y) ∧ (∀ x t, G (k x, t) = F (x, t))

/-- The forward remainder concerns pairs with no fixed-plane rotation
isotopy witness. The reverse implication is kept as a separate clause. -/
def H2 : Prop :=
  (∀ k₀ k₁ : Sphere 1 → Sphere 3, SmoothKnot k₀ → SmoothKnot k₁ →
    SmoothlyIsotopic k₀ k₁ →
    (¬ ∃ (F : Sphere 1 × Interval → Sphere 3) (θ : Interval → ℝ),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ F ∧
      (∀ t : Interval, SmoothKnot (fun x => F (x, t))) ∧
      (∀ x, F (x, 0) = k₀ x) ∧ (∀ x, F (x, 1) = k₁ x) ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ θ ∧ θ 0 = 0 ∧
      (∀ x t, let v := (k₀ x).1
        (F (x, t)).1 = WithLp.toLp 2 ![Real.cos (θ t) * v 0 - Real.sin (θ t) * v 2,
          v 1, Real.sin (θ t) * v 0 + Real.cos (θ t) * v 2, v 3])) →
    AmbientlyIsotopic k₀ k₁) ∧
  (∀ k₀ k₁ : Sphere 1 → Sphere 3, SmoothKnot k₀ → SmoothKnot k₁ →
    AmbientlyIsotopic k₀ k₁ → SmoothlyIsotopic k₀ k₁)

theorem main : H1 → H2 → type_of% @OMA.S_mo_37942.main := by
  intro extend remainder k₀ k₁ hk₀ hk₁
  refine ⟨?_, remainder.2 k₀ k₁ hk₀ hk₁⟩
  intro hiso
  by_cases hrot : ∃ (F : Sphere 1 × Interval → Sphere 3) (θ : Interval → ℝ),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ F ∧
      (∀ t : Interval, SmoothKnot (fun x => F (x, t))) ∧
      (∀ x, F (x, 0) = k₀ x) ∧ (∀ x, F (x, 1) = k₁ x) ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ θ ∧ θ 0 = 0 ∧
      (∀ x t, let v := (k₀ x).1
        (F (x, t)).1 = WithLp.toLp 2 ![Real.cos (θ t) * v 0 - Real.sin (θ t) * v 2,
          v 1, Real.sin (θ t) * v 0 + Real.cos (θ t) * v 2, v 3])
  · obtain ⟨F, θ, _, _, _, hend, hθ, hzero, hcoords⟩ := hrot
    obtain ⟨G, hG, hslices, hstart, hrestrict⟩ := extend k₀ F θ hθ hzero hcoords
    exact ⟨G, hG, hslices, hstart, fun x => (hrestrict x 1).trans (hend x)⟩
  · exact remainder.1 k₀ k₁ hk₀ hk₁ hiso hrot

end OMA.R_mo_37942_R1
