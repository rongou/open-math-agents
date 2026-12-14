import OMAStatements.S_mo_378045
import Mathlib

namespace OMA.MO378045

open OMA.S_mo_378045

open OMA.S_mo_378045

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def F0 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 + Real.cos (2 * p.2)) * Real.cos p.1, (2 + Real.cos (2 * p.2)) * Real.sin p.1)

noncomputable def J0 (y : ℝ) : ℝ := 2 * (2 + Real.cos (2 * y)) * Real.sin (2 * y)

noncomputable def s0 (p : ℝ × ℝ) : ℝ := if 0 < Real.cos p.2 then 1 else -1

noncomputable def g0 (y : ℝ) : ℝ := (if 0 < Real.cos y then (1 : ℝ) else -1) * |J0 y|

theorem part1 : ¬ ∃ a : (ℝ × ℝ) → ℝ, Continuous a ∧ (∀ p, a p ≠ 0) ∧
    (∀ p, a (twist p) = -a p) ∧ (∀ p, a (translate p) = a p) := by
  rintro ⟨a, hc, hne, htw, -⟩
  have h := htw (0, 0)
  have hz : (0 : ℝ) ∈ Set.range a := by
    rcases le_total (a (0, 0)) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨(0, 0), h0⟩
        ⟨twist (0, 0), by rw [h]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨twist (0, 0), by rw [h]; linarith⟩
        ⟨(0, 0), h0⟩
  obtain ⟨p, hp⟩ := hz
  exact hne p hp

theorem jac_F0 (p : ℝ × ℝ) : jac F0 p = J0 p.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hc := ((h2.const_mul 2).cos).const_add 2
  have hF := (hc.mul h1.cos).prodMk (hc.mul h1.sin)
  have e : fderiv ℝ F0 p = _ := hF.fderiv
  unfold jac
  rw [e]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  unfold J0
  linear_combination (2 * Real.sin (2 * p.2) * (2 + Real.cos (2 * p.2))) *
    Real.sin_sq_add_cos_sq p.1

theorem jac_F0_fun : jac F0 = fun p => J0 p.2 := funext jac_F0

theorem regular (p : ℝ × ℝ) (h : jac F0 p = 0) : fderiv ℝ (jac F0) p ≠ 0 := by
  rw [jac_F0_fun]
  rw [jac_F0] at h
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hc := ((h2.const_mul 2).cos).const_add 2
  have hs := (h2.const_mul 2).sin
  have hd := (hc.const_mul 2).mul hs
  have e : fderiv ℝ (fun q : ℝ × ℝ => J0 q.2) p = _ := hd.fderiv
  rw [e]
  intro h0
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h0
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    zero_apply] at h1
  unfold J0 at h
  have hsq := Real.sin_sq_add_cos_sq (2 * p.2)
  have hge := Real.neg_one_le_cos (2 * p.2)
  have hne : (2 + Real.cos (2 * p.2)) ≠ 0 := by linarith
  have hs0 : Real.sin (2 * p.2) = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · norm_num at h''
      · exact absurd h'' hne
    · exact h'
  rw [hs0] at h1 hsq
  have hc0 : Real.cos (2 * p.2) = 0 := by
    have : (2 + Real.cos (2 * p.2)) * Real.cos (2 * p.2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  rw [hc0] at hsq
  norm_num at hsq

theorem F0_twist (p : ℝ × ℝ) : F0 (twist p) = F0 p := by
  simp [F0, twist]

theorem F0_translate (p : ℝ × ℝ) : F0 (translate p) = F0 p := by
  have h : Real.cos (2 * (p.2 + 2 * Real.pi)) = Real.cos (2 * p.2) := by
    have e : 2 * (p.2 + 2 * Real.pi) = 2 * p.2 + 2 * Real.pi + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, Real.cos_add_two_pi]
  simp [F0, OMA.S_mo_378045.translate, h]

theorem s0_twist (p : ℝ × ℝ) : s0 (twist p) = s0 p := by
  simp [s0, twist]

theorem s0_translate (p : ℝ × ℝ) : s0 (translate p) = s0 p := by
  simp [s0, OMA.S_mo_378045.translate]

theorem s0_local (p : ℝ × ℝ) (h : jac F0 p ≠ 0) :
    (s0 p = 1 ∨ s0 p = -1) ∧ ∀ᶠ q in 𝓝 p, s0 q = s0 p := by
  constructor
  · unfold s0
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [jac_F0] at h
    have hcos : Real.cos p.2 ≠ 0 := by
      intro h0
      apply h
      unfold J0
      rw [Real.sin_two_mul, h0]
      ring
    have hcont : Continuous (fun q : ℝ × ℝ => Real.cos q.2) :=
      Real.continuous_cos.comp continuous_snd
    rcases lt_or_gt_of_ne hcos with hneg | hpos
    · have hev : ∀ᶠ q in 𝓝 p, Real.cos q.2 < 0 :=
        hcont.continuousAt.eventually (gt_mem_nhds hneg)
      filter_upwards [hev] with q hq
      simp [s0, not_lt.mpr hq.le, not_lt.mpr hneg.le]
    · have hev : ∀ᶠ q in 𝓝 p, 0 < Real.cos q.2 :=
        hcont.continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hev] with q hq
      simp [s0, hq, hpos]

theorem g0_int (a b : ℝ) : IntervalIntegrable g0 volume a b := by
  have hJ : Continuous (fun y : ℝ => |J0 y|) := by
    unfold J0
    fun_prop
  have hm : Measurable g0 := by
    unfold g0
    exact (Measurable.ite (measurableSet_lt measurable_const Real.measurable_cos)
      measurable_const measurable_const).mul hJ.measurable
  refine (hJ.intervalIntegrable a b).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  show ‖(if 0 < Real.cos y then (1 : ℝ) else -1) * |J0 y|‖ ≤ |J0 y|
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  split_ifs <;> simp

theorem g0_add_pi (y : ℝ) : g0 (y + Real.pi) = -g0 y := by
  have hJ : J0 (y + Real.pi) = J0 y := by
    unfold J0
    have e : 2 * (y + Real.pi) = 2 * y + 2 * Real.pi := by ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold g0
  rw [hJ, Real.cos_add_pi]
  rcases lt_trichotomy (Real.cos y) 0 with h | h | h
  · have h1 : (0 : ℝ) < -Real.cos y := by linarith
    have h2 : ¬ (0 : ℝ) < Real.cos y := by linarith
    rw [if_pos h1, if_neg h2]
    ring
  · have hJ0 : J0 y = 0 := by
      unfold J0
      rw [Real.sin_two_mul, h]
      ring
    rw [hJ0]
    simp
  · have h1 : ¬ (0 : ℝ) < -Real.cos y := by linarith
    rw [if_neg h1, if_pos h]
    ring

theorem g0_integral : ∫ y in (0 : ℝ)..2 * Real.pi, g0 y = 0 := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (g0_int 0 Real.pi)
    (g0_int Real.pi (2 * Real.pi))
  have h2 : ∫ y in Real.pi..2 * Real.pi, g0 y = -∫ y in (0 : ℝ)..Real.pi, g0 y := by
    have h3 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) g0 Real.pi
    rw [zero_add, ← two_mul] at h3
    rw [← h3, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun y _ => g0_add_pi y)
  rw [← h1, h2]
  ring

theorem integrand_eq (x : ℝ) : (fun y => s0 (x, y) * |jac F0 (x, y)|) = g0 := by
  funext y
  rw [jac_F0]
  rfl

theorem main' :
    (¬ ∃ a : (ℝ × ℝ) → ℝ, Continuous a ∧ (∀ p, a p ≠ 0) ∧
      (∀ p, a (twist p) = -a p) ∧ (∀ p, a (translate p) = a p)) ∧
    ∃ (F : (ℝ × ℝ) → (ℝ × ℝ)) (sign : (ℝ × ℝ) → ℝ),
      ContDiff ℝ ⊤ F ∧ (∀ p, F (twist p) = F p) ∧ (∀ p, F (translate p) = F p) ∧
      (∃ p, jac F p ≠ 0) ∧
      (∀ p, jac F p = 0 → fderiv ℝ (jac F) p ≠ 0) ∧
      (∀ p, sign (twist p) = sign p) ∧ (∀ p, sign (translate p) = sign p) ∧
      (∀ p, jac F p ≠ 0 → (sign p = 1 ∨ sign p = -1) ∧
        ∀ᶠ q in 𝓝 p, sign q = sign p) ∧
      (∀ x, IntervalIntegrable (fun y => sign (x, y) * |jac F (x, y)|)
        volume 0 (2 * Real.pi)) ∧
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..2 * Real.pi,
        sign (x, y) * |jac F (x, y)|) volume 0 (2 * Real.pi) ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        sign (x, y) * |jac F (x, y)|) = 0 := by
  have e : (fun x : ℝ => ∫ y in (0 : ℝ)..2 * Real.pi, s0 (x, y) * |jac F0 (x, y)|) =
      fun _ => (0 : ℝ) := by
    funext x
    rw [integrand_eq x]
    exact g0_integral
  refine ⟨part1, F0, s0, ?_, F0_twist, F0_translate, ?_, regular, s0_twist, s0_translate,
    s0_local, ?_, ?_, ?_⟩
  · unfold F0
    fun_prop
  · refine ⟨(0, Real.pi / 4), ?_⟩
    rw [jac_F0]
    unfold J0
    have e2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp [e2]
  · intro x
    rw [integrand_eq x]
    exact g0_int _ _
  · rw [e]
    exact intervalIntegrable_const
  · rw [e]
    simp

end OMA.MO378045

theorem OMA.solution : type_of% @OMA.S_mo_378045.main := by
  exact OMA.MO378045.main'
