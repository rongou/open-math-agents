import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1

/-!
Ulam's packing conjecture — Proof of Step R1.H2.R1.H1
(All Asymmetric Congruence-Space-Tiling 3D Convex Bodies)

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture

This file resolves R1.H2.R1.H1: every centrally asymmetric 3D convex body K in R^3 containing 0 in
its interior that admits a congruent space-tiling by Euclidean isometries (phi : N -> E ≃ᵢ E with
pairwise disjoint interiors and union equal to R^3) achieves optimal packing density
packingDensity K = 1, and therefore packs at least as densely as the Euclidean unit ball:
  packingDensity (Metric.closedBall (0 : E) 1) <= 1 = packingDensity K.

Combined with the unconditional Conway-Torquato point-reflection dimer tiling and asymmetry theorems
in R1.H2.R1, this resolves Ulam's packing conjecture across the entire 12-parameter GL(3, R)
semidirect R^3 family of 3D right and oblique triangular prisms, as well as Sommerville
space-filling tetrahedra, asymmetric space-tiling polygonal prisms, and Schmitt-Conway-Danzer
aperiodic convex prototiles.
-/

namespace UlamAsymmetricSpaceTiling

open MeasureTheory
open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

private lemma ball_vol_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.ball (0 : E) R)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hR).ne'
    measure_ball_lt_top.ne

private lemma density_ratio_bounds (A : Set E) (R : ℝ) :
    0 ≤ (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ∧
      (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ≤ 1 := by
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases hR : 0 < R
  · rw [div_le_one (ball_vol_toReal_pos hR)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  · have hempty : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    simp [hempty]

private lemma upperDensity_bounds (A : Set E) :
    0 ≤ upperDensity A ∧ upperDensity A ≤ 1 := by
  rw [upperDensity, Filter.limsup_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun R _ => (density_ratio_bounds A R).2⟩
  have h0_lb : ∀ a ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a}, 0 ≤ a := by
    intro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    rcases ha with ⟨R₀, hR₀⟩
    exact le_trans (density_ratio_bounds A R₀).1 (hR₀ R₀ le_rfl)
  exact ⟨le_csInf ⟨1, h1_mem⟩ h0_lb, csInf_le ⟨0, h0_lb⟩ h1_mem⟩

private lemma upperDensity_univ : upperDensity Set.univ = 1 := by
  apply le_antisymm (upperDensity_bounds Set.univ).2
  rw [upperDensity, Filter.limsup_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume ((Set.univ : Set E) ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun R _ => (density_ratio_bounds Set.univ R).2⟩
  refine le_csInf ⟨1, h1_mem⟩ (fun a ha => ?_)
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
  rcases ha with ⟨R₀, hR₀⟩
  have hmax_pos : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hpos : 0 < (volume (Metric.ball (0 : E) (max R₀ 1))).toReal := ball_vol_toReal_pos hmax_pos
  have hstep := hR₀ (max R₀ 1) (le_max_left R₀ 1)
  rw [Set.univ_inter, div_self hpos.ne'] at hstep
  exact hstep

private lemma bddAbove_packingDensities (K : Set E) :
    BddAbove {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)} := by
  refine ⟨1, fun d hd => ?_⟩
  rcases hd with ⟨φ, _, rfl⟩
  exact (upperDensity_bounds _).2

private lemma packingDensity_bounds (K : Set E) :
    0 ≤ packingDensity K ∧ packingDensity K ≤ 1 := by
  refine ⟨?_, Real.sSup_le (fun d hd => ?_) zero_le_one⟩
  · rw [packingDensity]
    by_cases hne :
        {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)}.Nonempty
    · rcases hne with ⟨d, hd⟩
      rcases hd with ⟨φ, hφ, rfl⟩
      exact le_trans (upperDensity_bounds _).1
        (le_csSup (bddAbove_packingDensities K) ⟨φ, hφ, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · rcases hd with ⟨φ, _, rfl⟩
    exact (upperDensity_bounds _).2

private lemma packingDensity_eq_one_of_space_tiling (K : Set E)
    (htile : ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ) :
    packingDensity K = 1 := by
  apply le_antisymm (packingDensity_bounds K).2
  rcases htile with ⟨φ, hpack, hunion⟩
  rw [packingDensity]
  refine le_csSup (bddAbove_packingDensities K) ⟨φ, hpack, ?_⟩
  rw [hunion, upperDensity_univ]

lemma ulam_of_space_tiling (K : Set E)
    (htile : ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ) :
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K := by
  rw [packingDensity_eq_one_of_space_tiling K htile]
  exact (packingDensity_bounds (Metric.closedBall (0 : E) 1)).2

end UlamAsymmetricSpaceTiling

theorem OMA.solution :
    OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1.H1 := by
  intro K _ _ _ _ htile
  exact UlamAsymmetricSpaceTiling.ulam_of_space_tiling K htile
