import OMAReductions.R_wp_cartan_hadamard_conjecture_R1

/-!
Sub-reduction of the low-dimensional Cartan-Hadamard sharp Riemannian isoperimetric inequality
(2 <= n <= 4) into three atomic geometric regimes:
1. H1: Open and closed geodesic balls (G-ellipsoids) of spatially constant positive-definite
   Cartan-Hadamard metrics on R^n (2 <= n <= 4).
2. H2: General non-ball bounded measurable domains in spatially constant flat Cartan-Hadamard
   spaces on R^n (2 <= n <= 4), i.e., the anisotropic Euclidean De Giorgi isoperimetric regime.
3. H3: Variable-metric non-positively curved Cartan-Hadamard manifolds on R^n (2 <= n <= 4),
   corresponding to the classical curved regime of Weil (1926), Kleiner (1992), and Croke (1984).

Unconditional results proved before splitting:
- General spatially constant positive-definite Cartan-Hadamard model
  (constant_posDef_cartanHadamard): every constant positive-definite matrix G defines a smooth,
  flat (christoffel = 0, curvature = 0, sectionalNumerator = 0), geodesically complete
  Cartan-Hadamard metric with constant volumeDensity = sqrt(det G) and scaled Lebesgue volume
  metricVolume g A = ENNReal.ofReal (sqrt (det G)) * volume A.
- Measure-equivalence invariance (metricVolume_congr_ae, perimeter_congr_ae): both Riemannian
  volume and variational perimeter are invariant under volume-a.e. set equivalence.
- Geodesic-ball (G-ellipsoid) regularity and coercivity (metricPair_coercive,
  gBall_open_measurable, gBall_closed_measurable, gBall_bounded): every positive-definite metric
  quadratic form at x_0 is coercive with respect to the Euclidean norm, ensuring that open and
  closed metric balls are open/closed, Borel measurable, and bounded.
-/

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

namespace OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1

private lemma coordinateDerivative_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Vector n) :
    coordinateDerivative i (fun _ => c) x = 0 := by
  unfold coordinateDerivative
  simp

private lemma constant_posDef_cartanHadamard (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) :
    let g : MetricTensor n := ⟨fun _ => G, fun _ _ => contDiff_const, fun _ => hG⟩
    (∀ x a i j, christoffel g x a i j = 0) ∧
    (∀ x a i j k, curvature g x a i j k = 0) ∧
    (∀ x u v, sectionalNumerator g x u v = 0) ∧
    GeodesicallyComplete g ∧
    (∀ x, volumeDensity g x = Real.sqrt G.det) ∧
    (∀ A : Set (Vector n),
      metricVolume g A = ENNReal.ofReal (Real.sqrt G.det) * volume A) := by
  dsimp only
  set g : MetricTensor n := ⟨fun _ => G, fun _ _ => contDiff_const, fun _ => hG⟩
  have hchr : ∀ x a i j, christoffel g x a i j = 0 := by
    intro x a i j
    unfold christoffel
    simp [g, coordinateDerivative_const]
  have hcurv : ∀ x a i j k, curvature g x a i j k = 0 := by
    intro x a i j k
    unfold curvature
    simp [hchr, coordinateDerivative_const]
  have hsec : ∀ x u v, sectionalNumerator g x u v = 0 := by
    intro x u v
    unfold sectionalNumerator
    simp [hcurv]
  have hgeo : GeodesicallyComplete g := by
    intro x v
    have hd : deriv (fun s : ℝ => x + s • v) = fun _ => v :=
      funext fun s => by
        simpa [one_smul] using (((hasDerivAt_id' s).smul_const v).const_add x).deriv
    refine ⟨fun t => x + t • v,
      contDiff_const.add (contDiff_id.smul contDiff_const),
      by simp, ?_, ?_⟩
    · rw [hd]
    · intro t i
      rw [hd, deriv_const]
      simp [hchr]
  have hvd : ∀ x, volumeDensity g x = Real.sqrt G.det := by
    intro x
    rfl
  have hmvol : ∀ A : Set (Vector n),
      metricVolume g A = ENNReal.ofReal (Real.sqrt G.det) * volume A := by
    intro A
    unfold metricVolume
    simp only [hvd, setLIntegral_const]
  exact ⟨hchr, hcurv, hsec, hgeo, hvd, hmvol⟩

private lemma metricVolume_congr_ae {n : ℕ} (g : MetricTensor n)
    {A B : Set (Vector n)} (hAB : A =ᵐ[volume] B) :
    metricVolume g A = metricVolume g B := by
  unfold metricVolume
  rw [Measure.restrict_congr_set hAB]

private lemma perimeter_congr_ae {n : ℕ} (g : MetricTensor n)
    {A B : Set (Vector n)} (hAB : A =ᵐ[volume] B) :
    perimeter g A = perimeter g B := by
  unfold perimeter
  congr 1
  ext r
  refine exists_congr fun X => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Measure.restrict_congr_set hAB]

private lemma metricPair_self_continuous {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) :
    Continuous (fun u : Vector n => metricPair g x₀ u u) := by
  unfold metricPair
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).mul continuous_const).mul
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)

private lemma metricPair_sub_continuous {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) :
    Continuous (fun x : Vector n => metricPair g x₀ (x - x₀) (x - x₀)) :=
  (metricPair_self_continuous g x₀).comp (continuous_id.sub continuous_const)

private lemma gBall_open_isOpen {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) (R : ℝ) :
    IsOpen {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} :=
  isOpen_lt (metricPair_sub_continuous g x₀) continuous_const

private lemma gBall_open_measurable {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) (R : ℝ) :
    MeasurableSet {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} :=
  (gBall_open_isOpen g x₀ R).measurableSet

private lemma gBall_closed_isClosed {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) (R : ℝ) :
    IsClosed {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2} :=
  isClosed_le (metricPair_sub_continuous g x₀) continuous_const

private lemma gBall_closed_measurable {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) (R : ℝ) :
    MeasurableSet {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2} :=
  (gBall_closed_isClosed g x₀ R).measurableSet

private lemma metricPair_smul_self {n : ℕ} (g : MetricTensor n) (x₀ u : Vector n) (t : ℝ) :
    metricPair g x₀ (t • u) (t • u) = t ^ 2 * metricPair g x₀ u u := by
  unfold metricPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma metricPair_pos_of_ne_zero {n : ℕ} (g : MetricTensor n) (x₀ u : Vector n)
    (hu : u ≠ 0) :
    0 < metricPair g x₀ u u := by
  let w : Fin n → ℝ := fun i => u i
  have hw : w ≠ 0 := by
    intro h0
    apply hu
    ext i
    exact congr_fun h0 i
  have hpos : 0 < star w ⬝ᵥ (g.tensor x₀).mulVec w :=
    (g.posDef x₀).dotProduct_mulVec_pos hw
  have heq : star w ⬝ᵥ (g.tensor x₀).mulVec w = metricPair g x₀ u u := by
    simp only [metricPair, Matrix.mulVec, dotProduct, w, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [heq] at hpos

private lemma metricPair_coercive {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Vector n, c * ‖u‖ ^ 2 ≤ metricPair g x₀ u u := by
  by_cases hs : (Metric.sphere (0 : Vector n) 1).Nonempty
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : Vector n) 1).exists_isMinOn hs
        (metricPair_self_continuous g x₀).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    refine ⟨metricPair g x₀ u₀ u₀, metricPair_pos_of_ne_zero g x₀ u₀ hu₀_ne, fun u => ?_⟩
    by_cases hu : u = 0
    · subst hu
      unfold metricPair
      simp
    · have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hv_mem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Vector n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hnorm_ne]
      have hle : metricPair g x₀ u₀ u₀ ≤ metricPair g x₀ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) :=
        hu₀_min hv_mem
      rw [metricPair_smul_self] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
      have hcancel : (‖u‖⁻¹) ^ 2 * metricPair g x₀ u u * ‖u‖ ^ 2 = metricPair g x₀ u u := by
        calc
          (‖u‖⁻¹) ^ 2 * metricPair g x₀ u u * ‖u‖ ^ 2
              = (‖u‖⁻¹ * ‖u‖) ^ 2 * metricPair g x₀ u u := by ring
          _ = metricPair g x₀ u u := by rw [inv_mul_cancel₀ hnorm_ne]; ring
      rwa [hcancel] at hmul
  · refine ⟨1, zero_lt_one, fun u => ?_⟩
    have hu0 : u = 0 := by
      by_contra hu
      have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      refine hs ⟨‖u‖⁻¹ • u, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hnorm_ne]
    subst hu0
    unfold metricPair
    simp

private lemma gBall_bounded {n : ℕ} (g : MetricTensor n) (x₀ : Vector n) (R : ℝ) :
    Bornology.IsBounded {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2} ∧
    Bornology.IsBounded {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} := by
  obtain ⟨c, hc, hcoerc⟩ := metricPair_coercive g x₀
  have hclosed : Bornology.IsBounded
      {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2} := by
    refine (Metric.isBounded_closedBall (x := x₀) (r := Real.sqrt (R ^ 2 / c))).subset ?_
    intro x hx
    have h1 : c * ‖x - x₀‖ ^ 2 ≤ R ^ 2 := (hcoerc (x - x₀)).trans hx
    have h2 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 / c := (le_div_iff₀ hc).mpr (by linarith)
    rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - x₀))]
    exact Real.sqrt_le_sqrt h2
  refine ⟨hclosed, hclosed.subset ?_⟩
  intro x hx
  show metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2
  exact le_of_lt hx

def H1 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    (∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G) →
    ∀ A : Set (Vector n),
      (∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
        (A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
          A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

def H2 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    (∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      ¬ (∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
        (A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
          A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

def H3 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    ¬ (∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G) →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

theorem main : H1 → H2 → H3 → OMA.R_wp_cartan_hadamard_conjecture_R1.H1 := by
  intro h1 h2 h3 n g hn2 hn4 hgeo hsec hvd hsymm hchr hsec0 A hmeas hbdd hvol hmvol hperim
  by_cases hconst : ∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G
  · by_cases hball : ∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
        (A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
          A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2})
    · exact h1 n g hn2 hn4 hconst A hball
    · exact h2 n g hn2 hn4 hconst A hmeas hbdd hvol hmvol hperim hball
  · exact h3 n g hn2 hn4 hconst hgeo hsec hvd hsymm hchr hsec0 A hmeas hbdd hvol hmvol hperim

end OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1
