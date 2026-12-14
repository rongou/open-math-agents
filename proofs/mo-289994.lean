import OMAStatements.S_mo_289994
import Mathlib

open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hfix hL hC
  have : Nonempty Y := ⟨y₀⟩
  have hc : ∀ x, ContractingWith K (T x) := fun x => ⟨hK, hL x⟩
  let g : P → Y := fun x => ContractingWith.fixedPoint (T x) (hc x)
  have hgfix : ∀ x, T x (g x) = g x := fun x => (hc x).fixedPoint_isFixedPt
  have hguniq : ∀ x y, T x y = y → y = g x := fun x y h => (hc x).fixedPoint_unique h
  have hg0 : g x₀ = y₀ := (hguniq x₀ y₀ hfix).symm
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x'
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hK1 : (0:ℝ) < 1 - K := by
      have : (K:ℝ) < 1 := by exact_mod_cast hK
      linarith
    have hbound : ∀ x, dist (g x) (g x') ≤ dist (T x (g x')) (T x' (g x')) / (1 - K) := by
      intro x
      have := (hc x).dist_le_of_fixedPoint (g x') (hgfix x)
      calc dist (g x) (g x') = dist (g x') (g x) := dist_comm _ _
        _ ≤ dist (g x') (T x (g x')) / (1 - K) := this
        _ = dist (T x (g x')) (T x' (g x')) / (1 - K) := by rw [hgfix x', dist_comm]
    have ht : Filter.Tendsto (fun x => dist (T x (g x')) (T x' (g x')) / (1 - K))
        (nhds x') (nhds 0) := by
      have h1 : Filter.Tendsto (fun x => dist (T x (g x')) (T x' (g x'))) (nhds x') (nhds 0) := by
        have := (hC (g x')).continuousAt (x := x')
        rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at this
        exact this
      simpa using h1.div_const (1 - (K:ℝ))
    exact squeeze_zero (fun _ => dist_nonneg) hbound ht
  refine ⟨g ⁻¹' Metric.ball y₀ r, (Metric.isOpen_ball).preimage hgc, ?_, ?_⟩
  · simp [hg0, hr]
  refine ⟨fun x => g x, hgc.comp continuous_subtype_val, ?_⟩
  intro x y
  constructor
  · rintro ⟨-, h⟩
    exact hguniq _ _ h
  · rintro rfl
    refine ⟨?_, hgfix _⟩
    exact Metric.ball_subset_closedBall x.2
