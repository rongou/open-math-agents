import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1
import Mathlib

/-!
Ulam's packing conjecture — Proof of Step R1.H1.R1.H1
(All 3D Lattice-Tiling Fedorov Parallelohedra)

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture

This file resolves `R1.H1.R1.H1`: every origin-symmetric 3D convex body `K ⊆ ℝ³` containing `0`
in its interior that tiles `ℝ³` by a lattice basis `b : Module.Basis (Fin 3) ℝ E` achieves optimal
packing density `packingDensity K = 1`, and hence packs strictly better than (and in particular at
least as densely as) the Euclidean unit ball `Metric.closedBall (0 : E) 1`:
  `packingDensity (Metric.closedBall (0 : E) 1) ≤ 1 = packingDensity K`.

By Fedorov's classification of 3D convex parallelohedra (together with
`parallelepiped_tiles_by_lattice` in `R1.H1.R1`), this covers all five combinatorial classes of
3D space-filling convex solids: parallelepipeds, hexagonal prisms, rhombic dodecahedra, elongated
dodecahedra, and truncated octahedra.
-/

namespace UlamParallelohedron

open MeasureTheory
open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid
open OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1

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

lemma packingDensity_le_one (K : Set E) : packingDensity K ≤ 1 := by
  rw [packingDensity]
  refine Real.sSup_le (fun d hd => ?_) zero_le_one
  rcases hd with ⟨φ, _, rfl⟩
  exact (upperDensity_bounds _).2

/-- Any subset `K ⊆ E` whose lattice translates along `b : Module.Basis (Fin 3) ℝ E` cover `E` with
pairwise disjoint interiors achieves optimal packing density `packingDensity K = 1`. -/
lemma packingDensity_eq_one_of_lattice_tiling (K : Set E) (b : Module.Basis (Fin 3) ℝ E)
    (hcov : (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) = Set.univ)
    (hdisj : ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
      Disjoint (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) '' K))
        (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) '' K))) :
    packingDensity K = 1 := by
  apply le_antisymm (packingDensity_le_one K)
  let e_fin : (Fin 3 → ℤ) ≃ (ℤ × ℤ × ℤ) :=
    { toFun := fun m => (m 0, m 1, m 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun m => by ext k; fin_cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b_val, c⟩; rfl }
  let e : ℕ ≃ (Fin 3 → ℤ) := (Denumerable.eqv (ℤ × ℤ × ℤ)).symm.trans e_fin.symm
  let φ : ℕ → E ≃ᵢ E :=
    fun i => IsometryEquiv.vaddConst (∑ k : Fin 3, (e i k : ℝ) • b k)
  have hφ_img : ∀ i : ℕ,
      φ i '' K = (fun x => (∑ k : Fin 3, (e i k : ℝ) • b k) + x) '' K := by
    intro i
    ext y
    simp only [φ, Set.mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, add_comm _ _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, add_comm _ _⟩
  have hpack : IsPacking K φ := by
    intro i j hij
    rw [hφ_img i, hφ_img j]
    exact hdisj (e i) (e j) (e.injective.ne hij)
  have hunion : (⋃ i : ℕ, φ i '' K) = Set.univ := by
    have heq : (⋃ i : ℕ, φ i '' K) =
        (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) := by
      ext x
      simp only [Set.mem_iUnion, hφ_img]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e i, hi⟩
      · rintro ⟨m, hm⟩
        refine ⟨e.symm m, ?_⟩
        rw [e.apply_symm_apply]
        exact hm
    rw [heq, hcov]
  rw [packingDensity]
  refine le_csSup (bddAbove_packingDensities K) ⟨φ, hpack, ?_⟩
  rw [hunion, upperDensity_univ]

/-- Unconditional corollary: every 3D parallelepiped `T '' [-1, 1]³` (`T : E ≃L[ℝ] E`) satisfies
Ulam's packing conjecture with optimal density `1`. -/
lemma ulam_parallelepiped (T : E ≃L[ℝ] E) :
    packingDensity (Metric.closedBall (0 : E) 1) ≤
      packingDensity (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) := by
  rcases parallelepiped_tiles_by_lattice T with ⟨b, hcov, hdisj⟩
  rw [packingDensity_eq_one_of_lattice_tiling _ b hcov hdisj]
  exact packingDensity_le_one (Metric.closedBall (0 : E) 1)

end UlamParallelohedron

theorem OMA.solution :
    OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1.H1 := by
  intro K _ _ _ _ ⟨b, hcov, hdisj⟩
  rw [UlamParallelohedron.packingDensity_eq_one_of_lattice_tiling K b hcov hdisj]
  exact UlamParallelohedron.packingDensity_le_one
    (Metric.closedBall
      (0 : OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid.E)
      1)
