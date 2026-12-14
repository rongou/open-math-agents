import OMAStatements.S_mo_389326
import Mathlib

namespace OMA.MO389326

open OMA.S_mo_389326

open OMA.S_mo_389326

open Complex

theorem sqrt_avg {x1 x2 a b : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * Real.sqrt x1 + b * Real.sqrt x2 ≤ Real.sqrt (a * x1 + b * x2) := by
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2)
    ha hb hab
  simpa [smul_eq_mul] using h

theorem domain_closed (t : ℝ) : IsClosed (domain t) := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | (t - 1) * Real.sqrt z.re ≤ z.im} :=
    isClosed_le (continuous_const.mul (Real.continuous_sqrt.comp Complex.continuous_re))
      Complex.continuous_im
  have h3 : IsClosed {z : ℂ | z.im ≤ (t + 1) * Real.sqrt z.re} :=
    isClosed_le Complex.continuous_im
      (continuous_const.mul (Real.continuous_sqrt.comp Complex.continuous_re))
  exact h1.inter (h2.inter h3)

theorem domain_convex (t : ℝ) (h1 : t - 1 ≤ 0) (h2 : 0 ≤ t + 1) : Convex ℝ (domain t) := by
  intro z hz w hw a b ha hb hab
  obtain ⟨hz0, hz1, hz2⟩ := hz
  obtain ⟨hw0, hw1, hw2⟩ := hw
  have hs := sqrt_avg hz0 hw0 ha hb hab
  have hre : (a • z + b • w).re = a * z.re + b * w.re := by simp
  have him : (a • z + b • w).im = a * z.im + b * w.im := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    exact add_nonneg (mul_nonneg ha hz0) (mul_nonneg hb hw0)
  · rw [hre, him]
    have h3 := mul_le_mul_of_nonpos_left hs h1
    nlinarith [mul_le_mul_of_nonneg_left hz1 ha, mul_le_mul_of_nonneg_left hw1 hb]
  · rw [hre, him]
    have h3 := mul_le_mul_of_nonneg_left hs h2
    nlinarith [mul_le_mul_of_nonneg_left hz2 ha, mul_le_mul_of_nonneg_left hw2 hb]

noncomputable def shear (c : ℝ) (z : ℂ) : ℂ := z + ((c * Real.sqrt z.re : ℝ) : ℂ) * Complex.I

theorem shear_re (c : ℝ) (z : ℂ) : (shear c z).re = z.re := by simp [shear]

theorem shear_im (c : ℝ) (z : ℂ) : (shear c z).im = z.im + c * Real.sqrt z.re := by
  simp [shear]

theorem shear_mem (c : ℝ) {z : ℂ} (hz : z ∈ domain 0) : shear c z ∈ domain c := by
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [shear_re]; exact h0
  · rw [shear_re, shear_im]; linarith
  · rw [shear_re, shear_im]; linarith

theorem shear_mem' (c : ℝ) {z : ℂ} (hz : z ∈ domain c) : shear (-c) z ∈ domain 0 := by
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [shear_re]; exact h0
  · rw [shear_re, shear_im]; linarith
  · rw [shear_re, shear_im]; linarith

theorem shear_inv (c : ℝ) (z : ℂ) : shear (-c) (shear c z) = z := by
  apply Complex.ext
  · rw [shear_re, shear_re]
  · rw [shear_im, shear_re, shear_im]; ring

theorem shear_cont (c : ℝ) : Continuous (shear c) := by
  unfold shear
  fun_prop

noncomputable def shearHomeo (c : ℝ) : ↥(domain 0) ≃ₜ ↥(domain c) where
  toFun z := ⟨shear c z.1, shear_mem c z.2⟩
  invFun w := ⟨shear (-c) w.1, shear_mem' c w.2⟩
  left_inv z := Subtype.ext (shear_inv c z.1)
  right_inv w := Subtype.ext (by
    have h := shear_inv (-c) w.1
    rwa [neg_neg] at h)
  continuous_toFun := Continuous.subtype_mk ((shear_cont c).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk ((shear_cont (-c)).comp continuous_subtype_val) _

theorem dist_shear (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) {z w : ℂ}
    (hz : z ∈ domain 0) (hw : w ∈ domain 0) :
    |dist (shear c z) (shear c w) - dist z w| ≤ 4 * c := by
  obtain ⟨hz0, hz1, hz2⟩ := hz
  obtain ⟨hw0, hw1, hw2⟩ := hw
  have hs1 : 0 ≤ Real.sqrt z.re := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt w.re := Real.sqrt_nonneg _
  have hq1 : Real.sqrt z.re ^ 2 = z.re := Real.sq_sqrt hz0
  have hq2 : Real.sqrt w.re ^ 2 = w.re := Real.sq_sqrt hw0
  have hA : dist (shear c z) (shear c w) ^ 2 =
      (z.re - w.re) ^ 2 + (z.im - w.im + c * (Real.sqrt z.re - Real.sqrt w.re)) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, shear_re, shear_im]
    ring
  have hB : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hA0 : 0 ≤ dist (shear c z) (shear c w) := dist_nonneg
  have hB0 : 0 ≤ dist z w := dist_nonneg
  generalize dist (shear c z) (shear c w) = A at *
  generalize dist z w = B at *
  generalize Real.sqrt z.re = s1 at *
  generalize Real.sqrt w.re = s2 at *
  generalize z.im = y1 at *
  generalize w.im = y2 at *
  rw [← hq1, ← hq2] at hA hB
  have hdy : |y1 - y2| ≤ s1 + s2 := by
    rw [abs_le]; constructor <;> linarith
  have hds : |s1 - s2| ≤ s1 + s2 := by
    rw [abs_le]; constructor <;> linarith
  have hdx : |s1 ^ 2 - s2 ^ 2| = |s1 - s2| * (s1 + s2) := by
    rw [show s1 ^ 2 - s2 ^ 2 = (s1 - s2) * (s1 + s2) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ s1 + s2)]
  have hDA : |s1 ^ 2 - s2 ^ 2| ≤ A :=
    abs_le_of_sq_le_sq (by rw [hA]; exact le_add_of_nonneg_right (sq_nonneg _)) hA0
  have hDB : |s1 ^ 2 - s2 ^ 2| ≤ B :=
    abs_le_of_sq_le_sq (by rw [hB]; exact le_add_of_nonneg_right (sq_nonneg _)) hB0
  have h1 : |c * (s1 - s2) * (y1 - y2)| ≤ c * |s1 ^ 2 - s2 ^ 2| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, hdx, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdy (abs_nonneg (s1 - s2))) hc0
  have h2 : (c * (s1 - s2)) ^ 2 ≤ c ^ 2 * |s1 ^ 2 - s2 ^ 2| := by
    rw [hdx, mul_pow]
    have h3 : (s1 - s2) ^ 2 ≤ |s1 - s2| * (s1 + s2) := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (s1 - s2)) (sub_nonneg.mpr hds)]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  rw [abs_le]
  constructor
  · have hBA : B ^ 2 ≤ (A + 4 * c) ^ 2 := by
      have e1 : B ^ 2 = A ^ 2 - 2 * (c * (s1 - s2) * (y1 - y2)) - (c * (s1 - s2)) ^ 2 := by
        rw [hA, hB]; ring
      have e2 := neg_abs_le (c * (s1 - s2) * (y1 - y2))
      nlinarith [sq_nonneg (c * (s1 - s2)), mul_nonneg hc0 hA0,
        mul_nonneg hc0 (sub_nonneg.mpr hDA), sq_nonneg c]
    have h3 := abs_le_of_sq_le_sq hBA (by linarith)
    have h4 := le_abs_self B
    linarith
  · have hAB : A ^ 2 ≤ (B + 4 * c) ^ 2 := by
      have e1 : A ^ 2 = B ^ 2 + 2 * (c * (s1 - s2) * (y1 - y2)) + (c * (s1 - s2)) ^ 2 := by
        rw [hA, hB]; ring
      have e2 := le_abs_self (c * (s1 - s2) * (y1 - y2))
      nlinarith [mul_nonneg hc0 hB0, mul_nonneg hc0 (sub_nonneg.mpr hDB), sq_nonneg c,
        mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hDB), mul_nonneg (sq_nonneg c) hB0,
        mul_nonneg (mul_nonneg hc0 hB0) (sub_nonneg.mpr hc1)]
    have h3 := abs_le_of_sq_le_sq hAB (by linarith)
    have h4 := le_abs_self A
    linarith

theorem coords {p q : ℂ} {r : ℝ} (h : dist p q < r) :
    |p.re - q.re| < r ∧ |p.im - q.im| < r := by
  rw [Complex.dist_eq] at h
  constructor
  · have h1 := Complex.abs_re_le_norm (p - q)
    rw [Complex.sub_re] at h1
    linarith
  · have h1 := Complex.abs_im_le_norm (p - q)
    rw [Complex.sub_im] at h1
    linarith

theorem far (c : ℝ) (hc : 0 < c) (S C : Set ℂ)
    (P1 : ∀ T : ℝ, 0 ≤ T → ∃ p ∈ S, p.re = T ∧ p.im = c * Real.sqrt T)
    (P2 : ∀ s ∈ S, 0 ≤ s.re ∧ s.im = c * Real.sqrt s.re)
    (hC : Convex ℝ C) : Metric.hausdorffEDist S C = ⊤ := by
  by_contra h
  obtain ⟨r, hr0, H⟩ : ∃ r : ℝ, 0 < r ∧ Metric.hausdorffEDist S C < ENNReal.ofReal r := by
    refine ⟨(Metric.hausdorffEDist S C).toReal + 1, by positivity, ?_⟩
    conv_lhs => rw [← ENNReal.ofReal_toReal h]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have near : ∀ p ∈ S, ∃ q ∈ C, dist p q < r := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp H
    exact ⟨q, hq, edist_lt_ofReal.mp hpq⟩
  have near' : ∀ q ∈ C, ∃ s ∈ S, dist q s < r := by
    intro q hq
    rw [Metric.hausdorffEDist_comm] at H
    obtain ⟨s, hs, hqs⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hq H
    exact ⟨s, hs, edist_lt_ofReal.mp hqs⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * r / c + r + 3 := ⟨_, rfl⟩
  have hcM : c * M = 4 * r + c * r + 3 * c := by
    rw [hM]; field_simp
  have hM3 : r + 3 ≤ M := by
    have h1 : 0 ≤ 4 * r / c := by positivity
    linarith
  obtain ⟨p0, hp0, hp0re, hp0im⟩ := P1 0 le_rfl
  obtain ⟨pT, hpT, hpTre, hpTim⟩ := P1 ((2 * M) ^ 2) (by positivity)
  rw [Real.sqrt_zero, mul_zero] at hp0im
  rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * M)] at hpTim
  obtain ⟨q0, hq0, hd0⟩ := near p0 hp0
  obtain ⟨qT, hqT, hdT⟩ := near pT hpT
  have hm : (3 / 4 : ℝ) • q0 + (1 / 4 : ℝ) • qT ∈ C :=
    hC hq0 hqT (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s, hs, hds⟩ := near' _ hm
  obtain ⟨hu0, hsim⟩ := P2 s hs
  obtain ⟨a1, a2⟩ := coords hd0
  obtain ⟨b1, b2⟩ := coords hdT
  obtain ⟨e1, e2⟩ := coords hds
  have hmre : ((3 / 4 : ℝ) • q0 + (1 / 4 : ℝ) • qT).re = 3 / 4 * q0.re + 1 / 4 * qT.re := by
    simp
  have hmim : ((3 / 4 : ℝ) • q0 + (1 / 4 : ℝ) • qT).im = 3 / 4 * q0.im + 1 / 4 * qT.im := by
    simp
  rw [hmre] at e1
  rw [hmim] at e2
  rw [hp0re] at a1
  rw [hp0im] at a2
  rw [hpTre] at b1
  rw [hpTim] at b2
  rw [abs_lt] at a1 a2 b1 b2 e1 e2
  have hu : (M - 1) ^ 2 ≤ s.re := by nlinarith
  have hsq : M - 1 ≤ Real.sqrt s.re := (Real.le_sqrt' (by linarith)).mpr hu
  have hfin := mul_le_mul_of_nonneg_left hsq hc.le
  rw [← hsim] at hfin
  nlinarith [mul_pos hc hr0]

theorem main' :
    IsClosed (domain 0) ∧ Convex ℝ (domain 0) ∧ Convex ℝ axis ∧ axis ⊆ domain 0 ∧
      ∀ a : ℝ, 0 < a →
        ∃ Y : Set ℂ, IsClosed Y ∧ Convex ℝ Y ∧
          ∃ i : (domain 0 : Type) ≃ₜ (Y : Type),
            (∀ x y : (domain 0 : Type), |dist (i x) (i y) - dist x y| ≤ a) ∧
            ∀ C : Set ℂ, C ⊆ Y → Convex ℝ C →
              Metric.hausdorffEDist
                ((fun x : (domain 0 : Type) => (i x).val) '' (Subtype.val ⁻¹' axis)) C = ⊤ := by
  refine ⟨domain_closed 0, domain_convex 0 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro z hz w hw a b ha hb hab
    obtain ⟨hz0, hz1⟩ := hz
    obtain ⟨hw0, hw1⟩ := hw
    have hre : (a • z + b • w).re = a * z.re + b * w.re := by simp
    have him : (a • z + b • w).im = a * z.im + b * w.im := by simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact add_nonneg (mul_nonneg ha hz0) (mul_nonneg hb hw0)
    · rw [him, hz1, hw1]; ring
  · rintro z ⟨hz0, hz1⟩
    have hs := Real.sqrt_nonneg z.re
    refine ⟨hz0, ?_, ?_⟩
    · rw [hz1]; linarith
    · rw [hz1]; linarith
  · intro a ha
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (a / 4) (1 / 2) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]; exact lt_min (by positivity) (by norm_num)
    have hc1 : c ≤ 1 / 2 := by
      rw [hc]; exact min_le_right _ _
    have hca : 4 * c ≤ a := by
      have h1 : c ≤ a / 4 := by
        rw [hc]; exact min_le_left _ _
      linarith
    refine ⟨domain c, domain_closed c, domain_convex c (by linarith) (by linarith),
      shearHomeo c, ?_, ?_⟩
    · intro x y
      have h1 := dist_shear c hc0.le hc1 x.2 y.2
      exact le_trans h1 hca
    · intro C _ hC
      apply far c hc0 _ C ?_ ?_ hC
      · intro T hT
        have hs := Real.sqrt_nonneg T
        have hmem : (T : ℂ) ∈ domain 0 := by
          refine ⟨?_, ?_, ?_⟩
          · simpa using hT
          · simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith
          · simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith
        refine ⟨shear c (T : ℂ), ⟨⟨(T : ℂ), hmem⟩, ?_, rfl⟩, ?_, ?_⟩
        · show (T : ℂ) ∈ axis
          exact ⟨by simpa using hT, by simp⟩
        · rw [shear_re, Complex.ofReal_re]
        · rw [shear_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
      · rintro s ⟨x, hx, rfl⟩
        obtain ⟨hx0, hx1⟩ : x.1 ∈ axis := hx
        show 0 ≤ (shear c x.1).re ∧ (shear c x.1).im = c * Real.sqrt (shear c x.1).re
        rw [shear_re, shear_im, hx1, zero_add]
        exact ⟨hx0, rfl⟩

end OMA.MO389326

theorem OMA.solution : type_of% @OMA.S_mo_389326.main := by
  exact OMA.MO389326.main'
