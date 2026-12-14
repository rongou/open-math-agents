import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3
import Mathlib

/-!
Hypothesis H2 of the reduction Kakeya.kakeya_set_conjecture.R3.

The mathematical development below is the Lean formalization by OpenAI
(github.com/openai/math, directory lean/OAI/MeasureTheory/Kakeya and the files it imports
from lean/OAI/Analysis/Fourier), released under the Apache License 2.0. It is ported here
to this Mathlib with small edits and concatenated into one file. The final theorem is glue
code connecting the OpenAI endpoint kakeyaMaximal_implies_kakeya to the hypothesis H2.
-/

def q83 {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave
abbrev q1 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev q18 (n : ℕ) := Lp (α := q1 n) ℂ 2
def q12 {n : ℕ} (t : ℝ) (ξ : q1 n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : q1 n) :
    ‖q12 t ξ‖ = 1 := by
  simp [q12, Complex.norm_exp]
def q71 {n : ℕ} (t : ℝ) :
    Continuous (q12 (n := n) t) := by
  unfold q12
  fun_prop
private def q72 {n : ℕ} (t : ℝ) (f : q18 n) :
    MemLp (fun ξ ↦ q12 t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((q71 t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def q5 {n : ℕ} (t : ℝ) (f : q18 n) : q18 n :=
  (q72 t f).toLp _
def q6 {n : ℕ} (t : ℝ) (f : q18 n) :
    (q5 t f : q1 n → ℂ) =ᵐ[volume] fun ξ ↦ q12 t ξ * f ξ :=
  MemLp.coeFn_toLp _
@[simp] theorem q76 {n : ℕ} (t : ℝ) (f : q18 n) :
    ‖q5 t f‖ = ‖f‖ := by
  rw [q5, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def q13 {n : ℕ} (t : ℝ) (f : q18 n) : q18 n :=
  (Lp.fourierTransformₗᵢ (q1 n) ℂ).symm
    (q5 t ((Lp.fourierTransformₗᵢ (q1 n) ℂ) f))
@[simp] theorem q79 {n : ℕ} (t : ℝ) (f : q18 n) :
    ‖q13 t f‖ = ‖f‖ := by
  simp [q13]
def halfWaveL2_time_energy {n : ℕ} (f : q18 n) :
    (∫ t : ℝ in (1 : ℝ)..2, ‖q13 t f‖ ^ 2) = ‖f‖ ^ 2 := by
  simp only [q79, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : q1 n) : q12 0 ξ = 1 := by
  simp [q12]
def q81 {n : ℕ} (s t : ℝ) (ξ : q1 n) :
    q12 (s + t) ξ = q12 s ξ * q12 t ξ := by
  simp only [q12, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : q18 n) :
    q5 0 f = f := by
  apply Lp.ext
  filter_upwards [q6 0 f] with ξ hξ
  simpa using hξ
def q25 {n : ℕ} (s t : ℝ) (f : q18 n) :
    q5 (s + t) f = q5 s (q5 t f) := by
  apply Lp.ext
  filter_upwards [q6 (s + t) f,
    q6 s (q5 t f), q6 t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, q81, mul_assoc]
def q65 {n : ℕ} (t : ℝ) (f g : q18 n) :
    q5 t (f + g) = q5 t f + q5 t g := by
  apply Lp.ext
  filter_upwards [q6 t (f + g), q6 t f,
    q6 t g, Lp.coeFn_add f g,
    Lp.coeFn_add (q5 t f) (q5 t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
def q58 {n : ℕ} (t : ℝ) (c : ℂ) (f : q18 n) :
    q5 t (c • f) = c • q5 t f := by
  apply Lp.ext
  filter_upwards [q6 t (c • f), q6 t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (q5 t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring
def q77 {n : ℕ} (t : ℝ) : q18 n ≃ₗᵢ[ℂ] q18 n where
  toFun := q5 t
  invFun := q5 (-t)
  left_inv f := by rw [← q25]; simp
  right_inv f := by rw [← q25]; simp
  map_add' := q65 t
  map_smul' := q58 t
  norm_map' := q76 t
def q82 {n : ℕ} (t : ℝ) : q18 n ≃ₗᵢ[ℂ] q18 n :=
  (Lp.fourierTransformₗᵢ (q1 n) ℂ).trans
    ((q77 t).trans (Lp.fourierTransformₗᵢ (q1 n) ℂ).symm)
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : q18 n) :
    q82 t f = q13 t f := rfl
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : q18 n) : q13 0 f = f := by
  simp [q13]
def halfWaveL2_add {n : ℕ} (s t : ℝ) (f : q18 n) :
    q13 (s + t) f = q13 s (q13 t f) := by
  simp [q13, q25]
end OAI.Analysis.Fourier.Wave
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
def sphereMeasure (n : ℕ) : Measure (q1 n) :=
  (volume : Measure (q1 n)).toSphere.map Subtype.val
end OAI.Analysis.Fourier.Restriction
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def unitSegment {n : ℕ} (ω x : q1 n) : Set (q1 n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}
def tube {n : ℕ} (δ : ℝ) (ω x : q1 n) : Set (q1 n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ
def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : q1 n → ℂ) (ω : q1 n) : ℝ≥0∞ :=
  ⨆ x : q1 n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)
def KakeyaMaximalConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : q1 n → ℂ, MemLp f n →
    MemLp (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ∧
    eLpNorm (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume
def IsKakeyaSet {n : ℕ} (F : Set (q1 n)) : Prop :=
  ∀ ω : q1 n, ‖ω‖ = 1 → ∃ x, unitSegment ω x ⊆ F
def KakeyaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : Set (q1 n), IsKakeyaSet F →
    dimH F = n
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace OAI.MeasureTheory.Kakeya
def q84 {n : ℕ} (δ : ℝ) (ω x : q1 n) : IsOpen (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
def q20 {n : ℕ} (δ : ℝ) (ω x : q1 n) :
    MeasurableSet (OAI.MeasureTheory.Kakeya.tube δ ω x) := (q84 δ ω x).measurableSet
def q32 {n : ℕ} {δ : ℝ} {ω x y : q1 n} :
    y ∈ OAI.MeasureTheory.Kakeya.tube δ ω x ↔
      ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [OAI.MeasureTheory.Kakeya.tube, Metric.mem_ball]
def q55 {n : ℕ} (δ : ℝ) (ω x : q1 n) :
    Metric.ball x δ ⊆ OAI.MeasureTheory.Kakeya.tube δ ω x := by
  intro y hy
  apply q32.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩
def q78 {n : ℕ} (δ : ℝ) (ω x : q1 n) :
    OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ Metric.ball x (δ + ‖ω‖ / 2) := by
  intro y hy
  rcases q32.mp hy with ⟨t, ht, hyt⟩
  have hp : dist (x + t • ω) x ≤ ‖ω‖ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    nlinarith [mul_le_mul_of_nonneg_right hta (norm_nonneg ω)]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le hyt hp)
def q47 {n : ℕ} (δ : ℝ) (ω x : q1 n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ ω x) < ∞ :=
  (measure_mono (q78 δ ω x)).trans_lt measure_ball_lt_top
def q80 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : q1 n) :
    0 < volume (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (q55 δ ω x))
end OAI.MeasureTheory.Kakeya
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  infer_instance
end OAI.Analysis.Fourier.Restriction
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def packetCap {n : ℕ} (δ : ℝ) (v : q1 n) : Set (q1 n) :=
  {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ δ / 32}
def measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : q1 n) :
    MeasurableSet (packetCap δ v) := by
  have hc : Continuous (fun ω : q1 n ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
def q56 {n : ℕ} (δ : ℝ) (v : q1 n) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have himage : (Subtype.val : sphere (0 : q1 n) 1 → q1 n) ''
      ((Subtype.val : sphere (0 : q1 n) 1 → q1 n) ⁻¹' OAI.MeasureTheory.Kakeya.packetCap δ v) =
      OAI.MeasureTheory.Kakeya.packetCap δ v := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe (OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v),
    Measure.toSphere_apply' _ ((OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v).preimage measurable_subtype_coe),
    himage]
  simp [q1]
def q38 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith
def q42 {n : ℕ} {δ r : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := q38 hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]
def q9 {n : ℕ} (δ : ℝ) (v : q1 n) (j : ℕ) : q1 n :=
  (1 / 2 + (j : ℝ) * δ / 4) • v
def q59 {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith
def q60 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (q9 δ v j) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply q42 hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith
def q48 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (q9 δ v i) (δ / 512))
      (ball (q9 δ v j) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (q9 δ v i) (q9 δ v j) := by
    rw [q9, q9, dist_eq_norm, ← sub_smul, norm_smul, hv,
      mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith
def q66 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (q9 δ v j) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ q48 hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact q60 hδ hδone hv (Finset.mem_range.mp hj) hx
def q34 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : q1 n) 1) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [q56]
  have h := q66 hδ hδone hv
  simp_rw [(volume : Measure (q1 n)).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [q1, nsmul_eq_mul, mul_assoc] using hm
def q43 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : q1 n) 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have h := ENNReal.toReal_mono (measure_ne_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) _)
    (q34 hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h
def packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : q1 n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have hfloor := q59 hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : q1 n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : q1 n) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : q1 n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : q1 n) 1) =
      ((n : ℝ) * volume.real (ball (0 : q1 n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (q43 hδ hδone hv)
def packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : q1 n) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : q1 n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity
def capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith
end OAI.Analysis.Fourier.Restriction
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q52 {n : ℕ} (δ : ℝ) (v x : q1 n) :
    (fun y ↦ x + y) ⁻¹' OAI.MeasureTheory.Kakeya.tube δ v x = OAI.MeasureTheory.Kakeya.tube δ v 0 := by
  ext y
  simp only [mem_preimage, q32, zero_add, dist_add_left]
def q67 {n : ℕ} (δ : ℝ) (v x : q1 n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) = volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
  have h := measure_preimage_add (volume : Measure (q1 n)) x (OAI.MeasureTheory.Kakeya.tube δ v x)
  rw [q52] at h
  exact h.symm
def q61 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : q1 n) :
    OAI.MeasureTheory.Kakeya.tube δ v x ⊆ ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      ball (x + ((j : ℝ) * δ - 1 / 2) • v) (2 * δ) := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := q32.mp hy
  let r : ℝ := t + 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [ht.1]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [ht.2]
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr1 hδ.le))
  have hjlo : (j : ℝ) * δ ≤ r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr0 hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  have hdist : dist (x + t • v) (x + ((j : ℝ) * δ - 1 / 2) • v) < δ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hlo : 0 ≤ t - ((j : ℝ) * δ - 1 / 2) := by dsimp [r] at hjlo; linarith
    rw [abs_of_nonneg hlo]
    dsimp [r] at hjhi
    linarith
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
    (dist_triangle y (x + t • v) _).trans_lt (by linarith)⟩
def q57 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : q1 n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : q1 n) 1) := by
  have h := (measure_mono (q61 hδ hv x)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (q1 n))) _ _)
  simp_rw [(volume : Measure (q1 n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  simpa [q1, nsmul_eq_mul, mul_assoc] using h
def q37 {n : ℕ} {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : q1 n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : q1 n) 1) := by
  have hfin : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
      volume (ball (0 : q1 n) 1) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono hfin (q57 hδ hv x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using h
def q62 {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : q1 n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : q1 n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤
      (2 ^ (n + 1) * volume.real (ball (0 : q1 n) 1)) * δ ^ (n - 1) := by
  have hfloor := OAI.Analysis.Fourier.Restriction.capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : q1 n) 1) := ENNReal.toReal_nonneg
  have hmono : (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) * volume.real (ball (0 : q1 n) 1) ≤
      (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : q1 n) 1) := by gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : q1 n) 1) =
      (2 ^ (n + 1) * volume.real (ball (0 : q1 n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (q37 hδ hv x).trans (hmono.trans_eq heq)
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q16
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm
def q49 {n : ℕ} (δ : ℝ) (y : q1 n) :
    IsOpen {z : q1 n × q1 n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} := by
  have heq : {z : q1 n × q1 n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : q1 n × q1 n | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, OAI.MeasureTheory.Kakeya.tube, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const
def q70 {n : ℕ} (δ : ℝ) (f : q1 n → ℂ) (v x : q1 n) : ℝ≥0∞ :=
  ∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ v x, ‖f y‖ₑ
def q14 {n : ℕ} (δ : ℝ) (f : q1 n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (q1 n))) :
    LowerSemicontinuous (fun z : q1 n × q1 n ↦ q70 δ f z.1 z.2) := by
  let F : (q1 n × q1 n) → q1 n → ℝ≥0∞ :=
    fun z y ↦ (OAI.MeasureTheory.Kakeya.tube δ z.1 z.2).indicator (fun y ↦ ‖f y‖ₑ) y
  have hm (z : q1 n × q1 n) : AEMeasurable (F z) (volume : Measure (q1 n)) :=
    hf.enorm.indicator (q20 _ _ _)
  have hl (y : q1 n) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : q1 n × q1 n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2}.indicator (fun _ ↦ ‖f y‖ₑ))
    exact (q49 δ y).lowerSemicontinuous_indicator bot_le
  have h := q16 F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (q20 _ _ _) _).symm
def q26 {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P × X → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun p ↦ ⨆ x : X, F (p, x)) := by
  have hs (x : X) : LowerSemicontinuous (fun p : P ↦ F (p, x)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  exact lowerSemicontinuous_iSup hs
def q22 {n : ℕ} (δ : ℝ) (f : q1 n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (q1 n))) :
    LowerSemicontinuous (fun v ↦ ⨆ x : q1 n, q70 δ f v x) := by
  exact q26 (fun z : q1 n × q1 n ↦ q70 δ f z.1 z.2)
    (q14 δ f hf)
def q27 {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : q1 n ↦ volume (OAI.MeasureTheory.Kakeya.tube δ v 0)) := by
  have h := (q14 δ (fun _ : q1 n ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : q1 n ↦ (v, (0 : q1 n))) by fun_prop)
  simpa [Function.comp_def, q70] using h
def q53 {n : ℕ} (δ : ℝ) (f : q1 n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (q1 n))) :
    Measurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) := by
  have heq : OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f = fun v ↦
      (⨆ x : q1 n, q70 δ f v x) / volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
    funext v
    change (⨆ x : q1 n, q70 δ f v x / volume (OAI.MeasureTheory.Kakeya.tube δ v x)) = _
    simp_rw [q67]
    exact (ENNReal.iSup_div _ _).symm
  rw [heq]
  exact (q22 δ f hf).measurable.div
    (q27 δ).measurable
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q28 {n : ℕ} {δ : ℝ} {ω x y : q1 n}
    (hω : ‖ω‖ = 1) :
    {t : ℝ | y ∈ Metric.ball (x + t • ω) δ} ⊆
      Set.Ioo (inner ℝ (y - x) ω - δ) (inner ℝ (y - x) ω + δ) := by
  intro t ht
  change y ∈ Metric.ball (x + t • ω) δ at ht
  have he : inner ℝ (y - (x + t • ω)) ω = inner ℝ (y - x) ω - t := by
    rw [show y - (x + t • ω) = (y - x) - t • ω by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    ring
  have h := abs_real_inner_le_norm (y - (x + t • ω)) ω
  rw [he, hω, mul_one] at h
  have ha : |inner ℝ (y - x) ω - t| < δ := h.trans_lt (by
    simpa only [Metric.mem_ball, dist_eq_norm] using ht)
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha
  exact ⟨by linarith, by linarith⟩
def q73 {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {ω x : q1 n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (q1 n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    volume E * volume (Metric.ball (0 : q1 n) δ) ≤
      ENNReal.ofReal (2 * δ) * volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
  let S : Set (ℝ × q1 n) :=
    {z | z.1 ∈ E ∧ z.2 ∈ Metric.ball (x + z.1 • ω) δ}
  have hS : MeasurableSet S := by
    apply (hE.preimage measurable_fst).inter
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let F : ℝ → q1 n → ℝ≥0∞ := fun t y ↦ S.indicator (fun _ ↦ 1) (t, y)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hfirst (t : ℝ) : (∫⁻ y, F t y) =
      E.indicator (fun _ ↦ volume (Metric.ball (0 : q1 n) δ)) t := by
    by_cases ht : t ∈ E
    · have heq : F t = (Metric.ball (x + t • ω) δ).indicator (fun _ ↦ 1) := by
        funext y
        simp [F, S, Set.indicator, ht]
      rw [heq, lintegral_indicator measurableSet_ball]
      simp [ht, Measure.addHaar_ball_center]
    · have heq : F t = 0 := by funext y; simp [F, S, Set.indicator, ht]
      simp [heq, ht]
  have hsecond (y : q1 n) : (∫⁻ t, F t y) ≤
      (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
    by_cases hy : y ∈ A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x
    · rw [Set.indicator_of_mem hy]
      calc
        (∫⁻ t, F t y) ≤ ∫⁻ t, (Set.Ioo (inner ℝ (y - x) ω - δ)
            (inner ℝ (y - x) ω + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : (t, y) ∈ S
          · have hi := q28 hω ht.2
            simp [F, ht, hi]
          · simp [F, ht]
        _ = ENNReal.ofReal (2 * δ) := by
          rw [lintegral_indicator measurableSet_Ioo]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          congr 1
          ring
    · have heq : (fun t ↦ F t y) = 0 := by
        funext t
        have ht : (t, y) ∉ S := by
          intro ht
          exact hy ⟨hthick t ht.1 ht.2, q32.mpr ⟨t, hEI ht.1, ht.2⟩⟩
        simp [F, ht]
      rw [heq, Set.indicator_of_notMem hy]
      change (∫⁻ t : ℝ, (0 : ℝ≥0∞)) ≤ 0
      simp
  calc
    volume E * volume (Metric.ball (0 : q1 n) δ) = ∫⁻ t, ∫⁻ y, F t y := by
      simp_rw [hfirst]
      rw [lintegral_indicator hE]
      simp [mul_comm]
    _ = ∫⁻ y, ∫⁻ t, F t y := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ y, (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
      lintegral_mono hsecond
    _ = _ := by rw [lintegral_indicator (hA.inter (q20 _ _ _))]; simp
def q3 (n : ℕ) : ℝ := 1 / 2 ^ (n + 2)
def q17 (n : ℕ) : 0 < q3 n := by
  unfold q3
  positivity
def q39 {e b t a d c : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hocc : e * b ≤ d * a) (hscale : d * c * t ≤ b) : c * e ≤ a / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  calc
    d * (c * e * t) = e * (d * c * t) := by ring
    _ ≤ e * b := mul_le_mul' le_rfl hscale
    _ ≤ d * a := hocc
def q19 {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {ω : q1 n} (hω : ‖ω‖ = 1)
    (x : q1 n) :
    ENNReal.ofReal (2 * δ) * ENNReal.ofReal (q3 n) * volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤
      volume (Metric.ball (0 : q1 n) δ) := by
  have hvol : volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤ ENNReal.ofReal
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : q1 n) 1)) * δ ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal (volume.real (OAI.MeasureTheory.Kakeya.tube δ ω x)) :=
        (ENNReal.ofReal_toReal (q47 _ _ _).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (q62 hn hδ hδone hω x)
  have hpow : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 * δ) * q3 n *
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : q1 n) 1)) * δ ^ (n - 1)) =
      δ ^ n * volume.real (Metric.ball (0 : q1 n) 1) := by
    unfold q3
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal (q3 n) * ENNReal.ofReal
        ((2 ^ (n + 1) * volume.real (Metric.ball (0 : q1 n) 1)) * δ ^ (n - 1)) := by gcongr
    _ = ENNReal.ofReal (δ ^ n * volume.real (Metric.ball (0 : q1 n) 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (q17 n).le), heq]
    _ = volume (Metric.ball (0 : q1 n) δ) := by
      rw [Measure.addHaar_ball_of_pos volume _ hδ]
      simp only [q1, finrank_euclideanSpace_fin]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_toReal measure_ball_lt_top.ne
def q23 {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    {ω x : q1 n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (q1 n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    ENNReal.ofReal (q3 n) * volume E ≤
      OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have h := q39
    (q80 hδ ω x).ne' (q47 δ ω x).ne
    (by positivity : ENNReal.ofReal (2 * δ) ≠ 0) ENNReal.ofReal_ne_top
    (q73 hδ hω hE hEI hA hthick)
    (q19 hn hδ hδone hω x)
  have hmass : (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
    have heq : (fun y ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, lintegral_indicator hA]
    simp [Measure.restrict_apply hA]
  calc
    _ ≤ volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := h
    _ = (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := by rw [hmass]
    _ ≤ _ := le_iSup (fun x : q1 n ↦
      (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x)) x
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q68 (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q2 (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
def q10 (k : ℕ) : 0 < q2 k := by unfold q2; positivity
def q40 (k : ℕ) : q2 k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
def q21 (r : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {j | q2 (k + 1) < r j ∧ r j ≤ q2 k}
def q31 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ) (k : ℕ) : Set (q1 n) :=
  ⋃ j ∈ q21 r k, Metric.ball (x j) (r j)
def q4 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ) (k : ℕ) : Set (q1 n) :=
  ⋃ j ∈ q21 r k, Metric.ball (x j) (3 * q2 k)
def q69 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (q31 x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
def q11 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (q4 x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
def q35 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ)
    (k : ℕ) {y : q1 n} (hy : y ∈ q31 x r k) :
    Metric.ball y (q2 k) ⊆ q4 x r k := by
  obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.mp hy
  intro z hz
  apply Set.mem_iUnion₂.mpr
  refine ⟨j, hj, ?_⟩
  have hzy : dist z y < q2 k := hz
  have hyj : dist y (x j) < r j := hy
  have htriangle := dist_triangle z y (x j)
  have hrad := hj.2
  have hpos := q10 k
  change dist z (x j) < 3 * q2 k
  linarith
def q24 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) : (⋃ j, Metric.ball (x j) (r j)) ⊆ ⋃ k, q31 x r k := by
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  have hjpos : 0 < r j := lt_of_le_of_lt dist_nonneg (show dist y (x j) < r j from hj)
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one hjpos (hr j)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, ⟨hklo, hkhi⟩, hj⟩⟩
def q7 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ) (ω a : q1 n) (k : ℕ) : Set ℝ :=
  Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t : ℝ ↦ a + t • ω) ⁻¹' q31 x r k
def q36 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ)
    (ω a : q1 n) (k : ℕ) : MeasurableSet (q7 x r ω a k) := by
  exact measurableSet_Icc.inter ((q69 x r k).preimage
    (continuous_const.add (continuous_id.smul continuous_const))).measurableSet
def q74 {n : ℕ} {ω a : q1 n} (hω : ‖ω‖ = 1) :
    Function.Injective (fun t : ℝ ↦ a + t • ω) := by
  intro t u h
  have heq : t • ω = u • ω := add_left_cancel h
  have hz : ‖(t - u) • ω‖ = 0 := by rw [sub_smul, heq, sub_self, norm_zero]
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_eq_zero] at hz
  exact sub_eq_zero.mp hz
def q44 {n : ℕ} (x : ℕ → q1 n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (q1 n)} (hZ : Z.Countable) {ω a : q1 n}
    (hω : ‖ω‖ = 1) (hcover : OAI.MeasureTheory.Kakeya.unitSegment ω a ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    (1 : ℝ≥0∞) ≤ ∑' k, volume (q7 x r ω a k) := by
  let P : Set ℝ := (fun t : ℝ ↦ a + t • ω) ⁻¹' Z
  have hP : volume P = 0 := (hZ.preimage (q74 hω)).measure_zero volume
  have hinc : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ P ∪ ⋃ k, q7 x r ω a k := by
    intro t ht
    have hseg : a + t • ω ∈ OAI.MeasureTheory.Kakeya.unitSegment ω a := ⟨t, ht, rfl⟩
    rcases hcover hseg with hz | hb
    · exact Or.inl hz
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (q24 x r hr hb)
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, ht, hk⟩)
  calc
    (1 : ℝ≥0∞) = volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by rw [Real.volume_Icc]; norm_num
    _ ≤ volume (P ∪ ⋃ k, q7 x r ω a k) := measure_mono hinc
    _ ≤ volume P + volume (⋃ k, q7 x r ω a k) := measure_union_le _ _
    _ ≤ volume P + ∑' k, volume (q7 x r ω a k) := add_le_add le_rfl (measure_iUnion_le _)
    _ = ∑' k, volume (q7 x r ω a k) := by rw [hP, zero_add]
def q45 {n : ℕ} (hn : 1 ≤ n) (x : ℕ → q1 n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (q1 n)} (hZ : Z.Countable) {F : Set (q1 n)}
    (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F) (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j))
    {ω : q1 n} (hω : ‖ω‖ = 1) :
    ENNReal.ofReal (q3 n) ≤ ∑' k,
      OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k) ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
  obtain ⟨a, ha⟩ := hF ω hω
  have hsum := q44 x r hr hZ hω (ha.trans hcover)
  calc
    ENNReal.ofReal (q3 n) = ENNReal.ofReal (q3 n) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (q3 n) * ∑' k, volume (q7 x r ω a k) := mul_le_mul' le_rfl hsum
    _ = ∑' k, ENNReal.ofReal (q3 n) * volume (q7 x r ω a k) := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' k, OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k) ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply q23 hn (q10 k) (q40 k) hω
        (q36 x r ω a k) (fun _ h ↦ h.1)
        (q11 x r k).measurableSet
      intro t ht
      exact q35 x r k ht.2
def q29 {n : ℕ} (hn : 1 ≤ n) (x : ℕ → q1 n)
    (r : ℕ → ℝ) (hr : ∀ j, r j ≤ 1) {Z : Set (q1 n)} (hZ : Z.Countable)
    {F : Set (q1 n)} (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F)
    (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    ENNReal.ofReal (q3 n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
      ∑' k, ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k)
        ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hm (k : ℕ) : Measurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k)
      ((q4 x r k).indicator (fun _ ↦ (1 : ℂ)))) :=
    q53 _ _ ((measurable_const.indicator
      (q11 x r k).measurableSet).aestronglyMeasurable)
  calc
    _ = ∫⁻ _ : q1 n, ENNReal.ofReal (q3 n) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      (lintegral_const _).symm
    _ ≤ ∫⁻ ω, ∑' k, OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k)
        ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono_ae
      filter_upwards [q68 n] with ω hω
      exact q45 hn x r hr hZ hF hcover hω
    _ = _ := lintegral_tsum (fun k ↦ (hm k).aemeasurable)
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q8 (s : ℝ) (r : ℕ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (r j) ^ s
def q54 {n : ℕ} {s δ r : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hr : δ / 2 < r) :
    (3 * δ) ^ n ≤ (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
  have hrpos : 0 < r := lt_trans (by positivity) hr
  have hsplit : δ ^ n = δ ^ ((n : ℝ) - s) * δ ^ s := by
    rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_natCast]
  have hpow : δ ^ s ≤ (2 * r) ^ s :=
    Real.rpow_le_rpow hδ.le (by linarith) hs.le
  calc
    (3 * δ) ^ n = 3 ^ n * (δ ^ ((n : ℝ) - s) * δ ^ s) := by rw [mul_pow, hsplit]
    _ ≤ 3 ^ n * (δ ^ ((n : ℝ) - s) * (2 * r) ^ s) := by gcongr
    _ = (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
      rw [Real.mul_rpow (by norm_num) hrpos.le]
      ring
def q41 {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : ℕ → q1 n) (r : ℕ → ℝ) (k : ℕ) :
    volume (q4 x r k) ≤
      (ENNReal.ofReal (3 ^ n * 2 ^ s * q2 k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : q1 n) 1)) * q8 s r := by
  have hd := q10 k
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s * q2 k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : q1 n) 1)
  have hterm (j : ℕ) : volume (⋃ _ : j ∈ q21 r k,
      Metric.ball (x j) (3 * q2 k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
    by_cases hj : j ∈ q21 r k
    · have hjlo : q2 k / 2 < r j := by
        simpa only [q2, pow_succ, mul_one_div] using hj.1
      have hjpos : 0 < r j := lt_trans (by exact div_pos (q10 k) (by norm_num)) hjlo
      have hb : volume (Metric.ball (x j) (3 * q2 k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
        rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 3 * q2 k)]
        simp only [q1, finrank_euclideanSpace_fin]
        rw [ENNReal.ofReal_rpow_of_nonneg hjpos.le hs.le]
        calc
          _ ≤ ENNReal.ofReal ((3 ^ n * 2 ^ s * q2 k ^ ((n : ℝ) - s)) * r j ^ s) *
              volume (Metric.ball (0 : q1 n) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (q54 hs (q10 k) hjlo)) le_rfl
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            dsimp only [B]
            ring
      simpa [hj] using hb
    · simp [hj]
  calc
    volume (q4 x r k) ≤ ∑' j, volume (⋃ _ : j ∈ q21 r k,
        Metric.ball (x j) (3 * q2 k)) := measure_iUnion_le _
    _ ≤ ∑' j, B * ENNReal.ofReal (r j) ^ s := ENNReal.tsum_le_tsum hterm
    _ = B * q8 s r := ENNReal.tsum_mul_left
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q46 (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ} (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (q1 n),
      MeasurableSet A → volume A ≠ ∞ →
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hK n hn η hη
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone A hA hAfin
  have hf : MemLp (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (q1 n)) :=
    memLp_indicator_const _ hA _ (Or.inr hAfin)
  obtain ⟨hKm, hKn⟩ := hbound δ hδ hδone _ hf
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) hKm.aestronglyMeasurable
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hninf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hfNorm : eLpNorm (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (q1 n)) =
      volume A ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_indicator_const₀ hA.nullMeasurableSet hn0 hninf]
    simp
  rw [hfNorm] at hKn
  have hnorm : eLpNorm (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ)))) 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [enorm_eq_self]
  rw [hnorm] at hcmp
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast, div_one] at hcmp
  exact hcmp.trans (mul_le_mul' hKn le_rfl)
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q63 {η : ℝ} (hη : 0 < η) :
    (∑' k, ENNReal.ofReal (q2 k ^ η)) < ∞ := by
  have heq (k : ℕ) : ENNReal.ofReal (q2 k ^ η) =
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ η)) ^ k := by
    rw [q2, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num), ENNReal.ofReal_pow (by positivity)]
  simp_rw [heq]
  apply tsum_geometric_lt_top.mpr
  apply ENNReal.ofReal_lt_one.mpr
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hη
def q50 {n : ℕ} (hn : 0 < n) {s δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (δ ^ (-( (n : ℝ) - s) / (2 * n))) *
        (ENNReal.ofReal (δ ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ)) =
      ENNReal.ofReal (δ ^ (((n : ℝ) - s) / (2 * n))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
  congr 2
  field_simp
  ring
def q30 (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ (x : ℕ → q1 n) (r : ℕ → ℝ), q8 s r < ∞ →
      (∑' k, ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k)
        ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D * q8 s r ^ (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 ≤ 1 / (n : ℝ) := by positivity
  have hH : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_nonneg.mpr ((div_le_one hnpos).mpr this)
  let η : ℝ := ((n : ℝ) - s) / (2 * n)
  have hη : 0 < η := div_pos (sub_pos.mpr hsn) (by positivity)
  obtain ⟨C, hC, hbound⟩ := q46 hK hn hη
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s) * volume (Metric.ball (0 : q1 n) 1)
  let H : ℝ≥0∞ := OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ))
  let D₀ : ℝ≥0∞ := ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H
  let G : ℝ≥0∞ := ∑' k, ENNReal.ofReal (q2 k ^ η)
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hHfin : H < ∞ := ENNReal.rpow_lt_top_of_nonneg hH (measure_ne_top _ _)
  have hD₀ : D₀ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq hB.ne)) hHfin
  have hG : G < ∞ := q63 hη
  refine ⟨D₀ * G, ENNReal.mul_lt_top hD₀ hG, ?_⟩
  intro x r hcost
  have hvol (k : ℕ) : volume (q4 x r k) ≤
      (B * q8 s r) * ENNReal.ofReal (q2 k ^ ((n : ℝ) - s)) := by
    have h := q41 hs x r k
    rw [ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1 ; dsimp only [B] ; ring
  have hterm (k : ℕ) :
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (q2 k)
        ((q4 x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D₀ * ENNReal.ofReal (q2 k ^ η) * q8 s r ^ (1 / (n : ℝ)) := by
    have hδ := q10 k
    have hAfin : volume (q4 x r k) ≠ ∞ :=
      (lt_of_le_of_lt (hvol k) (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hcost) ENNReal.ofReal_lt_top)).ne
    have hbase := hbound (q2 k) hδ (q40 k)
      (q4 x r k) (q11 x r k).measurableSet hAfin
    have hpow := ENNReal.rpow_le_rpow (hvol k) hq
    calc
      _ ≤ ENNReal.ofReal (C * q2 k ^ (-η)) *
          (((B * q8 s r) * ENNReal.ofReal (q2 k ^ ((n : ℝ) - s))) ^
            (1 / (n : ℝ))) * H :=
        hbase.trans (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl)
      _ = (ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H) *
          (ENNReal.ofReal (q2 k ^ (-η)) *
            (ENNReal.ofReal (q2 k ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ))) *
          q8 s r ^ (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ENNReal.mul_rpow_of_nonneg _ _ hq]
        ring
      _ = _ := by
        have hid := q50 (show 0 < n by omega) (s := s) hδ
        have heta : -η = -((n : ℝ) - s) / (2 * n) := by dsimp [η]; ring
        rw [heta, hid]
  calc
    _ ≤ ∑' k, D₀ * ENNReal.ofReal (q2 k ^ η) * q8 s r ^ (1 / (n : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (D₀ * G) * q8 s r ^ (1 / (n : ℝ)) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q75 {E : Type*} [EMetricSpace E] {s : ℝ} (hs : 0 < s) (T : Set E) :
    (⨆ _ : T.Nonempty, ediam T ^ s) = ediam T ^ s := by
  by_cases hT : T.Nonempty
  · simp [hT]
  · simp [Set.not_nonempty_iff_eq_empty.mp hT, hs]
def q33 {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) {F : Set E}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℕ → Set E, F ⊆ ⋃ j, T j ∧ (∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)) ∧
      (∑' j, ediam (T j) ^ s) < ε := by
  have hbound : (⨅ (T : ℕ → Set E) (_ : F ⊆ ⋃ j, T j)
      (_ : ∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)), ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ s) ≤
      Measure.hausdorffMeasure s F := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1 / 2 : ℝ≥0∞)
      (le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_rfl)
  have hlt := hbound.trans_lt (hF ▸ hε)
  obtain ⟨T, hcover, hdiam, hcost⟩ := (by simpa only [iInf_lt_iff] using hlt)
  refine ⟨T, hcover, hdiam, ?_⟩
  simpa only [q75 hs] using hcost
def q51 {n : ℕ} {s : ℝ} (hs : 0 < s) {F : Set (q1 n)}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (x : ℕ → q1 n) (r : ℕ → ℝ) (Z : Set (q1 n)),
      Z.Countable ∧ F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (r j) ^ s) ≤ (2 : ℝ≥0∞) ^ s * ε := by
  classical
  obtain ⟨T, hcover, hdiam, hcost⟩ := q33 hs hF hε
  have hfin (j : ℕ) : ediam (T j) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hdiam j)
  let x : ℕ → q1 n := fun j ↦ if h : (T j).Nonempty then h.choose else 0
  let r : ℕ → ℝ := fun j ↦ 2 * (ediam (T j)).toReal
  let Z : Set (q1 n) := ⋃ j, if ediam (T j) = 0 then T j else ∅
  have hZ : Z.Countable := by
    apply Set.countable_iUnion
    intro j
    by_cases hj : ediam (T j) = 0
    · simpa only [q83 hj] using (ediam_eq_zero_iff.mp hj).countable
    · simp [hj]
  refine ⟨x, r, Z, hZ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hzero : ediam (T j) = 0
    · left
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hzero] using hj⟩
    · right
      have hT : (T j).Nonempty := ⟨y, hj⟩
      have hx : x j ∈ T j := by simpa only [x, dif_pos hT] using hT.choose_spec
      have hdpos : 0 < (ediam (T j)).toReal := ENNReal.toReal_pos hzero (hfin j)
      have hd := ENNReal.toReal_mono (hfin j) (edist_le_ediam_of_mem hj hx)
      have hdist : dist y (x j) ≤ (ediam (T j)).toReal := by
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd
      exact Set.mem_iUnion.mpr ⟨j, by change dist y (x j) < 2 * (ediam (T j)).toReal; linarith⟩
  · intro j
    have h := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) (hdiam j)
    norm_num at h
    exact ⟨by positivity, by dsimp [r]; linarith⟩
  · have heq (j : ℕ) : ENNReal.ofReal (r j) ^ s = (2 : ℝ≥0∞) ^ s * ediam (T j) ^ s := by
      dsimp only [r]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (hfin j), ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hcost.le
end OAI.MeasureTheory.Kakeya
end
end
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.MeasureTheory.Kakeya
def q64 {n : ℕ} (hn : 1 ≤ n) :
    0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ := by
  let v : q1 n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap 1 v) :=
    (OAI.Analysis.Fourier.Restriction.packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap 1 v) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))
def q15 (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n)
    {F : Set (q1 n)} (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F) :
    Measure.hausdorffMeasure s F ≠ 0 := by
  intro hnull
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨D, hD, hbound⟩ := q30 hK hn hs hsn
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s
  have hA : A < ∞ := ENNReal.rpow_lt_top_of_nonneg hs.le (by norm_num)
  have hsmall (m : ℕ) :
      ENNReal.ofReal (q3 n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
        D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)) := by
    have hε : 0 < (1 / 2 : ℝ≥0∞) ^ m := pos_iff_ne_zero.mpr (pow_ne_zero m (by norm_num))
    obtain ⟨x, r, Z, hZ, hcover, hr, hcost⟩ := q51 hs hnull hε
    have hcostfin : q8 s r < ∞ :=
      lt_of_le_of_lt hcost (ENNReal.mul_lt_top hA (by finiteness))
    have hlo := q29 (show 1 ≤ n by omega) x r
      (fun j ↦ (hr j).2) hZ hF hcover
    exact hlo.trans ((hbound x r hcostfin).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hcost hq.le)))
  have hgeo : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have harg : Tendsto (fun m : ℕ ↦ A * (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hgeo (Or.inr hA.ne)
  have hlim : Tendsto (fun m : ℕ ↦ D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hD.ne hq).comp harg
  have hzero : ENNReal.ofReal (q3 n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hsmall)
  have hpositive : 0 < ENNReal.ofReal (q3 n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (q17 n)).ne'
      (q64 (show 1 ≤ n by omega)).ne'
  exact hpositive.not_ge hzero
def kakeyaMaximal_implies_kakeya (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) : OAI.MeasureTheory.Kakeya.KakeyaConjecture := by
  intro n hn F hF
  apply le_antisymm
  · calc
      dimH F ≤ dimH (Set.univ : Set (q1 n)) := dimH_mono (Set.subset_univ F)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp only [q1, finrank_euclideanSpace_fin]
  · apply ENNReal.le_of_forall_nnreal_lt
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hdn : (d : ℝ) < n := by exact_mod_cast hd
      exact le_dimH_of_hausdorffMeasure_ne_zero
        (q15 hK hn hdpos hdn hF)
end OAI.MeasureTheory.Kakeya
end
end

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R3.H2 := by
  intro hK
  exact OAI.MeasureTheory.Kakeya.kakeyaMaximal_implies_kakeya hK
