import OMAReductions.R_wp_fujita_conjecture_R1

/-!
Smooth cutoff and correction approach to borderline Fujita freeness.
The correction must have the same antiholomorphic derivative on each
complex line and vanish at the chosen point. Subtraction then gives
a section holomorphic along lines by the Cauchy–Riemann criterion.
-/

namespace OMA.R_wp_fujita_conjecture_R1_H1_R1

open OMA.S_wp_fujita_conjecture Filter
open scoped Manifold ContDiff Topology

def H1 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M) (x : M), ∃ s : M → Coordinates n → ℂ,
      (∀ i, ContDiffOn ℝ ∞ (s i) (L.chart i).target) ∧
      (∀ i j y, y ∈ (L.chart i).source → y ∈ (L.chart j).source →
        s j (L.chart j y) = adjointTransition L (n + 1) i j y * s i (L.chart i y)) ∧
      (∀ᶠ z in 𝓝 (L.chart x x), s x z = 1)

def H2 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L → ∀ (x : M) (s : M → Coordinates n → ℂ),
      ((∀ i, ContDiffOn ℝ ∞ (s i) (L.chart i).target) ∧
      (∀ i j y, y ∈ (L.chart i).source → y ∈ (L.chart j).source →
        s j (L.chart j y) = adjointTransition L (n + 1) i j y * s i (L.chart i y)) ∧
      (∀ᶠ z in 𝓝 (L.chart x x), s x z = 1)) →
      ∃ u : M → Coordinates n → ℂ,
      (∀ i, ContDiffOn ℝ ∞ (u i) (L.chart i).target) ∧
      (∀ i j y, y ∈ (L.chart i).source → y ∈ (L.chart j).source →
        u j (L.chart j y) = adjointTransition L (n + 1) i j y * u i (L.chart i y)) ∧
      u x (L.chart x x) = 0 ∧
      ∀ i z, z ∈ (L.chart i).target → ∀ v : Coordinates n,
        let A := fderiv ℝ (fun t : ℂ => s i (z + t • v)) 0
        let B := fderiv ℝ (fun t : ℂ => u i (z + t • v)) 0
        A Complex.I - Complex.I * A 1 = B Complex.I - Complex.I * B 1

def H3 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)), IsOpen U → ∀ f : Coordinates n → ℂ,
    ContinuousOn f U →
    (∀ z ∈ U, ∀ v : Coordinates n,
      DifferentiableAt ℂ (fun t : ℂ => f (z + t • v)) 0) →
    AnalyticOnNhd ℂ f U

private theorem line_diff {n : ℕ} {U : Set (Coordinates n)} (ho : IsOpen U)
    {f : Coordinates n → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z} (hz : z ∈ U)
    (v : Coordinates n) :
    DifferentiableAt ℝ (fun t : ℂ => f (z + t • v)) 0 := by
  have h := hf.differentiableOn (by simp) |>.differentiableAt
    (ho.mem_nhds (show z + (0 : ℂ) • v ∈ U by simpa using hz))
  exact h.comp (0 : ℂ) (show DifferentiableAt ℝ (fun t : ℂ => z + t • v) 0 by fun_prop)

theorem main : H1 → H2 → H3 → OMA.R_wp_fujita_conjecture_R1.H1 := by
  intro cutoff correct joint n hn M _ _ _ _ _ L hL x
  obtain ⟨s, hs⟩ := cutoff n hn M L x
  obtain ⟨u, hu, hglue, hzero, hcr⟩ := correct n hn M L hL x s hs
  obtain ⟨hs, hsg, hone⟩ := hs
  refine ⟨⟨fun i z => s i z - u i z, ?_, ?_⟩, ?_⟩
  · intro i
    have ho := (L.chart i).open_target
    apply joint n _ ho _ ((hs i).continuousOn.sub (hu i).continuousOn)
    intro z hz v
    have a := line_diff ho (hs i) hz v
    have b := line_diff ho (hu i) hz v
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨a.sub b, ?_⟩
    simp only [Pi.sub_apply]
    rw [fderiv_fun_sub a b]
    simp only [ContinuousLinearMap.sub_apply, smul_eq_mul]
    have h := hcr i z hz v
    dsimp only at h
    linear_combination h
  · intro i j y hi hj
    dsimp only
    rw [hsg i j y hi hj, hglue i j y hi hj, mul_sub]
  · change s x (L.chart x x) - u x (L.chart x x) ≠ 0
    rw [hone.self_of_nhds, hzero, sub_zero]
    exact one_ne_zero

end OMA.R_wp_fujita_conjecture_R1_H1_R1
