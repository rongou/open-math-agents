import OMAStatements.S_mo_267347
import Mathlib

-- Credit: @bigdegenenergy.

namespace OMA.R_mo_267347_R1

open OMA.S_mo_267347 (Space Sphere cap hemisLaw covered)
open Set MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace

noncomputable section

/-- A spherical lune occupies the same fraction of a hemisphere as its planar
opening occupies of a half-circle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x y : Sphere n) (α : ℝ), 0 < α → α < Real.pi →
    inner ℝ (x : Space n) (y : Space n) = Real.cos α →
    (volume : Measure (Space n)).toSphere
        (cap x (Real.pi / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0}) =
      ENNReal.ofReal (α / Real.pi) *
        (volume : Measure (Space n)).toSphere (cap x (Real.pi / 2))

/-- Equators are null for spherical area. -/
def H2 : Prop :=
  ∀ (n : ℕ) (y : Sphere n),
    (volume : Measure (Space n)).toSphere
      {z : Sphere n | inner ℝ (z : Space n) (y : Space n) = 0} = 0

/-- The small closed spherical caps about a point refine its open neighborhoods. -/
def H3 : Prop :=
  ∀ (n : ℕ) (y : Sphere n) (U : Set (Sphere n)), IsOpen U → y ∈ U →
    ∃ β ∈ Ioo (0 : ℝ) (Real.pi / 4), cap y β ⊆ U

section

private lemma norm_sphere {n : ℕ} (y : Sphere n) : ‖(y : Space n)‖ = 1 := by
  simpa [mem_sphere, dist_zero_right] using y.property

private lemma inner_sphere_self {n : ℕ} (y : Sphere n) :
    inner ℝ (y : Space n) (y : Space n) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphere, one_pow]

private lemma continuous_dot {n : ℕ} (y : Sphere n) :
    Continuous (fun z : Sphere n => inner ℝ (z : Space n) (y : Space n)) :=
  continuous_subtype_val.inner continuous_const

private lemma hemi_measurable {n : ℕ} (x : Sphere n) :
    MeasurableSet (cap x (Real.pi / 2)) :=
  measurableSet_le measurable_const (continuous_dot x).measurable

private lemma hemi_positive {n : ℕ} (x : Sphere n) :
    (volume : Measure (Space n)).toSphere (cap x (Real.pi / 2)) ≠ 0 := by
  let U : Set (Space n) := {z | ‖z‖ < 1 ∧ 0 < inner ℝ z (x : Space n)}
  have hdot : Continuous (fun z : Space n => inner ℝ z (x : Space n)) :=
    continuous_id.inner continuous_const
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const hdot)
  have hxU : (1 / 2 : ℝ) • (x : Space n) ∈ U := by
    change ‖(1 / 2 : ℝ) • (x : Space n)‖ < 1 ∧ 0 < inner ℝ ((1 / 2 : ℝ) • (x : Space n)) (x : Space n)
    rw [norm_smul, norm_sphere, real_inner_smul_left, inner_sphere_self]
    norm_num
  have hsub : U ⊆ Ioo (0 : ℝ) 1 • (Subtype.val '' cap x (Real.pi / 2)) := by
    intro z hz
    change ‖z‖ < 1 ∧ 0 < inner ℝ z (x : Space n) at hz
    have hz0 : z ≠ 0 := by
      intro he
      simpa [he] using hz.2
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hp : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    let w : Sphere n := ⟨‖z‖⁻¹ • z, by simpa [mem_sphere, dist_zero_right] using hp⟩
    have hw : w ∈ cap x (Real.pi / 2) := by
      change Real.cos (Real.pi / 2) ≤ inner ℝ (‖z‖⁻¹ • z) (x : Space n)
      rw [Real.cos_pi_div_two, real_inner_smul_left]
      exact (mul_pos (inv_pos.mpr hn) hz.2).le
    refine ⟨‖z‖, ⟨hn, hz.1⟩, (w : Space n), ⟨w, hw, rfl⟩, ?_⟩
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hn : Module.finrank ℝ (Space n) ≠ 0 := by
    have hx : (x : Space n) ≠ 0 := by
      intro hx
      simpa [hx] using norm_sphere x
    letI : Nontrivial (Space n) := ⟨⟨(x : Space n), 0, hx⟩⟩
    exact Module.finrank_pos.ne'
  rw [Measure.toSphere_apply' _ (hemi_measurable x)]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn)
    ((hU.measure_pos (μ := (volume : Measure (Space n))) ⟨_, hxU⟩).trans_le
      (measure_mono hsub)).ne'

private lemma sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L E R : Set Ω) (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hLE : L ⊆ E) (hER : E ⊆ R) (h : μ L = μ R) : μ.real E = 1 - μ.real Lᶜ := by
  have he : μ E = μ L := le_antisymm (h ▸ measure_mono hER) (measure_mono hLE)
  rw [measureReal_def, he, ← measureReal_def, probReal_compl_eq_one_sub hL, sub_sub_cancel]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_267347.main := by
  classical
  intro h1 h2 h3 n m x y α hlo hhi hxy
  let ν : Measure (Sphere n) := (volume : Measure (Space n)).toSphere
  let μ : Measure (Sphere n) := hemisLaw x
  let f : Sphere n → ℝ := fun z => inner ℝ (z : Space n) (y : Space n)
  let N : Set (Sphere n) := {z | f z < 0}
  let B : Set (Sphere n) := {z | f z ≤ 0}
  let Z : Set (Sphere n) := {z | f z = 0}
  have hN : MeasurableSet N := measurableSet_lt (continuous_dot y).measurable measurable_const
  have hB : MeasurableSet B := measurableSet_le (continuous_dot y).measurable measurable_const
  have hZ : MeasurableSet Z := measurableSet_eq_fun (continuous_dot y).measurable measurable_const
  letI : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (hemi_positive x) (measure_ne_top ν _)
  have hμN : μ N = ENNReal.ofReal (α / Real.pi) := by
    change ProbabilityTheory.cond ν (cap x (Real.pi / 2)) N = _
    rw [ProbabilityTheory.cond_apply (hemi_measurable x), h1 n x y α (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hxy]
    rw [mul_left_comm, ENNReal.inv_mul_cancel (hemi_positive x) (measure_ne_top ν _), mul_one]
  have hμZ : μ Z = 0 := by
    change ProbabilityTheory.cond ν (cap x (Real.pi / 2)) Z = 0
    rw [ProbabilityTheory.cond_apply (hemi_measurable x),
      measure_mono_null inter_subset_right (h2 n y), mul_zero]
  have hBN : μ B = μ N := by
    have hBZ : B = N ∪ Z := by
      ext z
      change (f z ≤ 0) ↔ (f z < 0 ∨ f z = 0)
      exact le_iff_lt_or_eq
    rw [hBZ, measure_union _ hZ, hμZ, add_zero]
    exact Set.disjoint_left.mpr (fun z (hn : f z < 0) (hz : f z = 0) => hn.ne hz)
  let P : Measure (Fin m → Sphere n) := Measure.pi (fun _ : Fin m => μ)
  let L : Set (Fin m → Sphere n) := (univ.pi (fun _ : Fin m => B))ᶜ
  let R : Set (Fin m → Sphere n) := (univ.pi (fun _ : Fin m => N))ᶜ
  have hLm : MeasurableSet L := (MeasurableSet.pi countable_univ (fun _ _ => hB)).compl
  have hRm : MeasurableSet R := (MeasurableSet.pi countable_univ (fun _ _ => hN)).compl
  have hLE : L ⊆ covered (m := m) y := by
    intro a ha
    change ¬ (∀ i ∈ (univ : Set (Fin m)), a i ∈ B) at ha
    push_neg at ha
    obtain ⟨i, _, hi⟩ := ha
    have hp : 0 < inner ℝ (y : Space n) (a i : Space n) := by
      rw [real_inner_comm]
      exact lt_of_not_ge hi
    let U : Set (Sphere n) := {z | 0 < inner ℝ (z : Space n) (a i : Space n)}
    obtain ⟨β, hβ, hsub⟩ := h3 n y U (isOpen_lt continuous_const (continuous_dot (a i))) hp
    refine ⟨β, hβ, fun z hz => mem_iUnion.mpr ⟨i, ?_⟩⟩
    have hpos : 0 < inner ℝ (z : Space n) (a i : Space n) := hsub hz
    simpa only [cap, mem_setOf_eq, Real.cos_pi_div_two] using hpos.le
  have hER : covered (m := m) y ⊆ R := by
    rintro a ⟨β, -, ha⟩ hbad
    have hy : y ∈ cap y β := by
      change Real.cos β ≤ inner ℝ (y : Space n) (y : Space n)
      rw [inner_sphere_self]
      exact Real.cos_le_one β
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hy)
    have hii : 0 ≤ f (a i) := by
      change Real.cos (Real.pi / 2) ≤ inner ℝ (y : Space n) (a i : Space n) at hi
      rwa [Real.cos_pi_div_two, real_inner_comm] at hi
    exact (not_lt_of_ge hii) (hbad i (mem_univ i))
  have hprod (S : Set (Sphere n)) : P (univ.pi (fun _ : Fin m => S)) = (μ S)^m := by
    change Measure.pi (fun _ : Fin m => μ) (univ.pi (fun _ : Fin m => S)) = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hLR : P L = P R := by
    change P (univ.pi (fun _ : Fin m => B))ᶜ = P (univ.pi (fun _ : Fin m => N))ᶜ
    rw [measure_compl (MeasurableSet.pi countable_univ (fun _ _ => hB)) (measure_ne_top P _),
      measure_compl (MeasurableSet.pi countable_univ (fun _ _ => hN)) (measure_ne_top P _),
      hprod, hprod, hBN]
  change P.real (covered (m := m) y) = _
  rw [sandwich P L _ R hLm hRm hLE hER hLR]
  have hα : 0 ≤ α / Real.pi := div_nonneg (by linarith [Real.pi_pos]) Real.pi_pos.le
  simp only [L, compl_compl, measureReal_def, hprod, hBN, hμN, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hα]

end
end
end OMA.R_mo_267347_R1
