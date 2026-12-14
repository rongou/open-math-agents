import OMAStatements.S_mo_130998
import Mathlib

namespace OMA.P_mo_130998

open Metric Set Filter Topology

/-- For a holomorphic self-map `g` of the unit disk and `z₀` in the disk, `dslope g z₀` is
Lipschitz near `z₀` with a constant that does not depend on `g`. -/
theorem dslope_lip {g : ℂ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0:ℂ) 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgm : MapsTo g (ball 0 1) (ball 0 1))
    {u v : ℂ} (hu : u ∈ ball z₀ ((1 - ‖z₀‖) / 4)) (hv : v ∈ ball z₀ ((1 - ‖z₀‖) / 4)) :
    ‖dslope g z₀ u - dslope g z₀ v‖ ≤ 8 / (1 - ‖z₀‖) ^ 2 * ‖u - v‖ := by
  set ρ := 1 - ‖z₀‖ with hρdef
  have hρ : 0 < ρ := by
    rw [mem_ball_zero_iff] at hz₀
    linarith
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hsub : ball z₀ ρ ⊆ ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < ρ + ‖z₀‖ := by linarith
      _ = 1 := by rw [hρdef]; ring
  have hk : DifferentiableOn ℂ (dslope g z₀) (ball z₀ ρ) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds z₀ hρ)).mpr (hg.mono hsub)
  have hbd : ∀ w ∈ ball z₀ ρ, ‖dslope g z₀ w‖ ≤ 2 / ρ := by
    intro w hw
    refine Complex.norm_dslope_le_div_of_mapsTo_ball (hg.mono hsub) ?_ hw
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have h1 := mem_ball_zero_iff.mp (hgm (hsub hx))
    have h2 := mem_ball_zero_iff.mp (hgm (hsub (mem_ball_self hρ)))
    calc ‖g x - g z₀‖ ≤ ‖g x‖ + ‖g z₀‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hvb : v ∈ ball z₀ (ρ / 2) := by
    rw [mem_ball] at hv ⊢
    linarith
  have hsub2 : ball v (ρ / 2) ⊆ ball z₀ ρ := by
    intro w hw
    rw [mem_ball] at hw hvb ⊢
    calc dist w z₀ ≤ dist w v + dist v z₀ := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := by ring
  have huv : u ∈ ball v (ρ / 2) := by
    rw [mem_ball] at hu hv ⊢
    calc dist u v ≤ dist u z₀ + dist v z₀ := dist_triangle_right _ _ _
      _ < ρ / 4 + ρ / 4 := by linarith
      _ ≤ ρ / 2 := by linarith
  have hmaps : MapsTo (dslope g z₀) (ball v (ρ / 2))
      (closedBall (dslope g z₀ v) (4 / ρ)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hbd x (hsub2 hx)
    have h2 := hbd v (hsub2 (mem_ball_self (by linarith)))
    calc ‖dslope g z₀ x - dslope g z₀ v‖ ≤ ‖dslope g z₀ x‖ + ‖dslope g z₀ v‖ :=
          norm_sub_le _ _
      _ ≤ 2 / ρ + 2 / ρ := by linarith
      _ = 4 / ρ := by ring
  have hmain := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hk.mono hsub2) hmaps huv
  rw [dist_eq_norm, dist_eq_norm] at hmain
  calc ‖dslope g z₀ u - dslope g z₀ v‖ ≤ 4 / ρ / (ρ / 2) * ‖u - v‖ := hmain
    _ = 8 / ρ ^ 2 * ‖u - v‖ := by field_simp; ring

/-- A function with the three-point interpolation property is complex differentiable at every
point of the disk. -/
theorem diffAt (F : ℂ → ℂ)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
          MapsTo g (ball 0 1) (ball 0 1) ∧ g z = F z ∧ g u = F u ∧ g v = F v)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ F z₀ := by
  set ρ := 1 - ‖z₀‖ with hρdef
  have hρ : 0 < ρ := by
    rw [mem_ball_zero_iff] at hz₀
    linarith
  set L := 8 / ρ ^ 2 with hL
  have hLpos : 0 < L := by rw [hL]; positivity
  have hsub : ball z₀ (ρ / 4) ⊆ ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < ρ / 4 + ‖z₀‖ := by linarith
      _ ≤ 1 := by rw [hρdef]; linarith
  have key : ∀ u ∈ ball z₀ (ρ / 4), ∀ v ∈ ball z₀ (ρ / 4), u ≠ z₀ → v ≠ z₀ →
      ‖slope F z₀ u - slope F z₀ v‖ ≤ L * ‖u - v‖ := by
    intro u hu v hv hu0 hv0
    obtain ⟨g, hgd, hgm, hg0, hgu, hgv⟩ := hF z₀ hz₀ u (hsub hu) v (hsub hv)
    have e1 : slope F z₀ u = dslope g z₀ u := by
      rw [dslope_of_ne _ hu0, slope_def_module, slope_def_module, hg0, hgu]
    have e2 : slope F z₀ v = dslope g z₀ v := by
      rw [dslope_of_ne _ hv0, slope_def_module, slope_def_module, hg0, hgv]
    rw [e1, e2]
    exact dslope_lip hz₀ hgd hgm hu hv
  have hne : NeBot (𝓝[≠] z₀) := inferInstance
  have hcau : Cauchy (map (slope F z₀) (𝓝[≠] z₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map _, fun ε hε => ?_⟩
    set δ := min (ρ / 4) (ε / (4 * L)) with hδ
    have hδpos : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by positivity)
    have hδ1 : δ ≤ ρ / 4 := min_le_left _ _
    have hδ2 : δ ≤ ε / (4 * L) := min_le_right _ _
    refine ⟨slope F z₀ '' (ball z₀ δ \ {z₀}), ?_, ?_⟩
    · apply image_mem_map
      exact sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ hδpos) _
    · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩ _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      have hu' : u ∈ ball z₀ (ρ / 4) := ball_subset_ball hδ1 hu
      have hv' : v ∈ ball z₀ (ρ / 4) := ball_subset_ball hδ1 hv
      have hk := key u hu' v hv' hu0 hv0
      rw [mem_ball] at hu hv
      have huv : ‖u - v‖ < 2 * δ := by
        rw [← dist_eq_norm]
        calc dist u v ≤ dist u z₀ + dist v z₀ := dist_triangle_right _ _ _
          _ < δ + δ := by linarith
          _ = 2 * δ := by ring
      rw [dist_eq_norm]
      calc ‖slope F z₀ u - slope F z₀ v‖ ≤ L * ‖u - v‖ := hk
        _ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left huv.le hLpos.le
        _ ≤ L * (2 * (ε / (4 * L))) := mul_le_mul_of_nonneg_left (by linarith) hLpos.le
        _ = ε / 2 := by field_simp; ring
        _ < ε := by linarith
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.mp hcau
  exact (hasDerivAt_iff_tendsto_slope.mpr ha).differentiableAt

end OMA.P_mo_130998

theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F _ hF
  exact fun z hz => (OMA.P_mo_130998.diffAt F hF hz).differentiableWithinAt
