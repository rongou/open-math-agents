import OMAStatements.S_arxiv_2307_10325

-- Credit: @skycreeper233
namespace OMA.R_arxiv_2307_10325_R1

open Filter MeasureTheory OMA.S_arxiv_2307_10325
open scoped Topology

/-- The normalized costs for independent Brownian paths started with the
equilibrium law on the sphere have one positive limit for each admissible
dimension and power. This is the unit-ball case of Mariani--Trevisan, Theorem 1.1. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (ballInitial d) →
        Tendsto (fun n : ℕ =>
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
          atTop (𝓝 c)

/-- Upper comparison. Every eventual upper bound on the normalized ball
costs gives any strictly larger level as an eventual upper bound on the torus. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
      BrownianSample P W₁ Y₁ (ballInitial d) →
      BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
      ∀ a b : ℝ, a < b →
        (∀ᶠ n : ℕ in atTop,
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W₁ Y₁ n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal) < a) →
        ∀ᶠ T : ℝ in atTop,
          (∫ ω, uniformCost p flatDistance (fundamentalCube d)
            (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p) < b

/-- Lower comparison. Every eventual lower bound on the normalized ball
costs gives any strictly smaller level as an eventual lower bound on the torus. -/
def H3 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
      BrownianSample P W₁ Y₁ (ballInitial d) →
      BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
      ∀ a b : ℝ, a < b →
        (∀ᶠ n : ℕ in atTop,
          b < (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W₁ Y₁ n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal)) →
        ∀ᶠ T : ℝ in atTop,
          a < (∫ ω, uniformCost p flatDistance (fundamentalCube d)
            (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2307_10325.main := by
  intro ball_limit upper lower d p hp hd
  obtain ⟨c, hc, hball⟩ := ball_limit d p hp hd
  refine ⟨c, hc, ?_⟩
  intro Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂
  have hb := hball Ω P W₁ Y₁ h₁
  refine ⟨hb, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a hac
    obtain ⟨b, hab, hbc⟩ := exists_between hac
    exact lower d p hp hd Ω P W₁ W₂ Y₁ Y₂ h₁ h₂ a b hab ((tendsto_order.1 hb).1 b hbc)
  · intro b hcb
    obtain ⟨a, hca, hab⟩ := exists_between hcb
    exact upper d p hp hd Ω P W₁ W₂ Y₁ Y₂ h₁ h₂ a b hab ((tendsto_order.1 hb).2 a hca)

end OMA.R_arxiv_2307_10325_R1
