import OMAStatements.S_mo_498060

-- Credit: @bigdegenenergy

namespace OMA.R_mo_498060_R1

open MeasureTheory Set
open OMA.S_mo_498060 (Space IsIntegralVarifold Stationary)

/-- For a weight absolutely continuous with respect to `n`-dimensional Hausdorff
measure, a countable covering by `n`-planes through the origin suffices. No
stationarity is needed in this case: on each plane the intersection is an
intrinsic sphere and has zero Haar measure. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (μ : Measure (Space d)),
    μ ≪ Measure.euclideanHausdorffMeasure n →
    (∃ P : ℕ → Submodule ℝ (Space d),
      (∀ i, Module.finrank ℝ (P i) = n) ∧
        μ (⋃ i, (P i : Set (Space d)))ᶜ = 0) →
    ∀ ρ : ℝ, μ (Metric.sphere 0 ρ) = 0

/-- The nonplanar remainder, in radial distribution form: for stationary integral
weights not carried by a countable union of such planes, it suffices to establish
absolute continuity of the distance-to-origin distribution with respect to
Lebesgue measure. This asks for more than the absence of atoms. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n →
    ∀ (μ : Measure (Space (n + k))) (T : Space (n + k) → Submodule ℝ (Space (n + k))),
      IsIntegralVarifold n μ T → Stationary μ T →
      (¬ ∃ P : ℕ → Submodule ℝ (Space (n + k)),
        (∀ i, Module.finrank ℝ (P i) = n) ∧
          μ (⋃ i, (P i : Set (Space (n + k))))ᶜ = 0) →
      Measure.map (fun x : Space (n + k) => ‖x‖) μ ≪ (volume : Measure ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_498060.main := by
  classical
  intro h₁ h₂ n k hn μ T hint hstat ρ
  by_cases hplanes : ∃ P : ℕ → Submodule ℝ (Space (n + k)),
      (∀ i, Module.finrank ℝ (P i) = n) ∧
        μ (⋃ i, (P i : Set (Space (n + k))))ᶜ = 0
  · have hac : μ ≪ Measure.euclideanHausdorffMeasure n := by
      obtain ⟨_, _, θ, _, hμ, _⟩ := hint
      rw [hμ]
      exact withDensity_absolutelyContinuous _ _
    exact h₁ n (n + k) hn μ hac hplanes ρ
  · have hz : Measure.map (fun x : Space (n + k) => ‖x‖) μ {ρ} = 0 :=
      h₂ n k hn μ T hint hstat hplanes (measure_singleton ρ)
    rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton ρ)] at hz
    simpa only [Set.preimage, Set.mem_singleton_iff, Metric.sphere, dist_zero_right] using hz

end OMA.R_mo_498060_R1
