/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 389beb8730ea88691ea3fbef04fe500f27c269c6).
Proof from @CoyStan (PR #183951, commit 3d272fbacca38a8ce5935441436f8f88b736a943).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3d272fbacca38a8ce5935441436f8f88b736a943/proofs/mo-510391.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_510391

-- Problem: Optimal subway network (toy model): small-length regime
-- Upstream: formal-conjectures statements/mo-510391.lean:0 (declaration OMA.S_mo_510391.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Disproof of the target: for every L₀ a slightly bent "chevron" (two segments
-- (-m,0)-(0,h)-(m,0), h = m^3/4000) of total length L < L₀ has strictly smaller cost than
-- the centered segment of the same length. No sorry, no axiom, no native_decide.

open MeasureTheory Set Metric
open OMA.S_mo_510391

namespace OMA.P510391

/-- point of the plane with given coordinates -/
noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

lemma dist_pt (x y a b : ℝ) :
    dist (pt x y) (pt a b) = Real.sqrt ((x - a) ^ 2 + (y - b) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, pt]

lemma norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, pt]

lemma single_eq_pt (a : ℝ) : (EuclideanSpace.single (0 : Fin 2) a : Plane) = pt a 0 := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_mem_segment (a₁ a₂ b₁ b₂ t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pt ((1 - t) * a₁ + t * b₁) ((1 - t) * a₂ + t * b₂) ∈ segment ℝ (pt a₁ a₂) (pt b₁ b₂) := by
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  ext i; fin_cases i <;> simp [pt]

/-- the chevron: two segments from `(-m,0)` to `(0,h)` to `(m,0)` -/
noncomputable def chev (m h : ℝ) : Set Plane :=
  segment ℝ (pt (-m) 0) (pt 0 h) ∪ segment ℝ (pt 0 h) (pt m 0)

lemma chev_connected (m h : ℝ) : IsConnected (chev m h) := by
  refine IsConnected.union ⟨pt 0 h, right_mem_segment _ _ _, left_mem_segment _ _ _⟩ ?_ ?_
  · exact (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩
  · exact (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩

lemma chev_hausdorff (m h : ℝ) :
    Measure.hausdorffMeasure 1 (chev m h) ≤ ENNReal.ofReal (2 * Real.sqrt (m ^ 2 + h ^ 2)) := by
  refine (measure_union_le _ _).trans ?_
  rw [hausdorffMeasure_segment, hausdorffMeasure_segment, edist_dist, edist_dist, dist_pt, dist_pt,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have e1 : (-m - 0) ^ 2 + (0 - h) ^ 2 = m ^ 2 + h ^ 2 := by ring
  have e2 : (0 - m) ^ 2 + (h - 0) ^ 2 = m ^ 2 + h ^ 2 := by ring
  rw [e1, e2]; linarith

lemma dN_le (m h x y t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    infDist (pt x y) (chev m h) ≤ Real.sqrt ((|x| - m * (1 - t)) ^ 2 + (y - t * h) ^ 2) := by
  rcases le_total 0 x with hx | hx
  · have hmem : pt (m * (1 - t)) (t * h) ∈ chev m h := by
      right
      have e : pt (m * (1 - t)) (t * h)
          = pt ((1 - (1 - t)) * 0 + (1 - t) * m) ((1 - (1 - t)) * h + (1 - t) * 0) := by
        congr 1 <;> ring
      rw [e]
      exact pt_mem_segment 0 h m 0 (1 - t) (by linarith) (by linarith)
    refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_pt, abs_of_nonneg hx]
  · have hmem : pt (-(m * (1 - t))) (t * h) ∈ chev m h := by
      left
      have e : pt (-(m * (1 - t))) (t * h)
          = pt ((1 - t) * (-m) + t * 0) ((1 - t) * 0 + t * h) := by
        congr 1 <;> ring
      rw [e]
      exact pt_mem_segment (-m) 0 0 h t h0 h1
    refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_pt, abs_of_nonpos hx]
    congr 2; ring

lemma cseg_nonempty (L : ℝ) : (centeredSegment L).Nonempty := ⟨_, left_mem_segment _ _ _⟩

lemma mem_cseg (ℓ : ℝ) (hℓ : 0 ≤ ℓ) {q : Plane} (hq : q ∈ centeredSegment (2 * ℓ)) :
    ∃ t, |t| ≤ ℓ ∧ q = pt t 0 := by
  unfold centeredSegment at hq
  rw [single_eq_pt, single_eq_pt] at hq
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨(b - a) * ℓ, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hℓ]
    have : |b - a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · ext i; fin_cases i <;> (simp [pt]; try ring)

lemma abs_le_dS (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (x y : ℝ) :
    |y| ≤ infDist (pt x y) (centeredSegment (2 * ℓ)) := by
  rw [le_infDist (cseg_nonempty _)]
  intro q hq
  obtain ⟨t, -, rfl⟩ := mem_cseg ℓ hℓ hq
  rw [dist_pt]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (x - t)]

lemma dS_ge (ℓ m : ℝ) (hm : 0 ≤ m) (hml : m ≤ ℓ) (x y : ℝ) (hx : m ≤ |x|) :
    Real.sqrt ((|x| - m) ^ 2 + y ^ 2) - (ℓ - m) * (|x| - m) / Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
      ≤ infDist (pt x y) (centeredSegment (2 * ℓ)) := by
  rw [le_infDist (cseg_nonempty _)]
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_cseg ℓ (hm.trans hml) hq
  rw [dist_pt]
  have hr0 : 0 ≤ Real.sqrt ((|x| - m) ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  have hd0 : 0 ≤ Real.sqrt ((x - t) ^ 2 + (y - 0) ^ 2) := Real.sqrt_nonneg _
  have hrr : Real.sqrt ((|x| - m) ^ 2 + y ^ 2) * Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
      = (|x| - m) ^ 2 + y ^ 2 := Real.mul_self_sqrt (by positivity)
  have hu : |x| - ℓ ≤ |x - t| := by
    have := abs_sub_abs_le_abs_sub x t
    linarith
  have hC : |x - t| * (|x| - m) + y ^ 2
      ≤ Real.sqrt ((x - t) ^ 2 + (y - 0) ^ 2) * Real.sqrt ((|x| - m) ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have e : ((x - t) ^ 2 + (y - 0) ^ 2) * ((|x| - m) ^ 2 + y ^ 2)
        - (|x - t| * (|x| - m) + y ^ 2) ^ 2 = y ^ 2 * (|x - t| - (|x| - m)) ^ 2 := by
      rw [← sq_abs (x - t)]; ring
    have : 0 ≤ y ^ 2 * (|x - t| - (|x| - m)) ^ 2 := by positivity
    linarith
  have hxm : 0 ≤ |x| - m := by linarith
  have key : Real.sqrt ((|x| - m) ^ 2 + y ^ 2) * Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
      - (ℓ - m) * (|x| - m)
      ≤ Real.sqrt ((x - t) ^ 2 + (y - 0) ^ 2) * Real.sqrt ((|x| - m) ^ 2 + y ^ 2) := by
    rw [hrr]
    nlinarith [mul_le_mul_of_nonneg_right hu hxm]
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · rw [← h0]; simp
  · have e : Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
        - (ℓ - m) * (|x| - m) / Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
        = (Real.sqrt ((|x| - m) ^ 2 + y ^ 2) * Real.sqrt ((|x| - m) ^ 2 + y ^ 2)
          - (ℓ - m) * (|x| - m)) / Real.sqrt ((|x| - m) ^ 2 + y ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hpos]
    exact key

lemma chev_compact (m h : ℝ) : IsCompact (chev m h) := by
  refine IsCompact.union ?_ ?_
  · rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  · rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)


/-- strip comparison, foot of the perpendicular beyond the outer endpoint -/
lemma sb_caseC (c s K m h a y DN DS I0 Ib Ic : ℝ) (hc0 : 0 < c) (hs0 : 0 < s) (hh : 0 < h)
    (hcs : c ^ 2 + s ^ 2 = 1) (hK0 : 0 ≤ K) (hKc : s ^ 2 ≤ K * c) (ham : a < m)
    (hcy : c * (m - a) < s * (-y))
    (hN0 : DN ≤ Real.sqrt ((a - m) ^ 2 + y ^ 2)) (hS : |y| ≤ DS)
    (hI0 : 0 ≤ I0) (hIb : 0 ≤ Ib) (hIc' : m - a < s / c * |y| → 1 ≤ Ic) :
    DN - DS ≤ -(1 - c) * |y| - s * (m - a) * (y / |y|)
      + 2 * h * I0 + K * |y| * Ib + K * |y| * Ic := by
  have t0 : 0 ≤ 2 * h * I0 := by positivity
  have hsma : 0 < s * (m - a) := mul_pos hs0 (by linarith)
  have hyneg : y < 0 := by
    by_contra hcon; rw [not_lt] at hcon
    nlinarith [mul_nonneg hs0.le hcon, mul_pos hc0 (sub_pos.2 ham)]
  have hny : 0 < -y := by linarith
  have habs : |y| = -y := abs_of_neg hyneg
  have hsg : y / |y| = -1 := by rw [habs, div_neg, div_self hyneg.ne]
  have hDN : DN ≤ (-y) / c := by
    refine hN0.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hny.le hc0.le, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 : (c * (m - a)) ^ 2 ≤ (s * (-y)) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hc0 (sub_pos.2 ham)).le hcy.le 2
    have e : y ^ 2 = c ^ 2 * y ^ 2 + s ^ 2 * y ^ 2 := by rw [← add_mul, hcs, one_mul]
    have e0 : ((a - m) ^ 2 + y ^ 2) * c ^ 2 = (c * (m - a)) ^ 2 + c ^ 2 * y ^ 2 := by ring
    have e1 : (s * (-y)) ^ 2 = s ^ 2 * y ^ 2 := by ring
    rw [e0]; linarith [h1, e, e1, (by ring : (-y) ^ 2 = y ^ 2)]
  rw [hsg, habs]
  rw [habs] at hS hIc'
  have hIc1 : 1 ≤ Ic := hIc' (by rw [div_mul_eq_mul_div, lt_div_iff₀ hc0]; linarith)
  have key : (-y) / c ≤ c * (-y) + K * (-y) := by
    rw [div_le_iff₀ hc0]
    have h1 : s ^ 2 * (-y) ≤ K * c * (-y) := mul_le_mul_of_nonneg_right hKc hny.le
    have h4 : c ^ 2 * (-y) + s ^ 2 * (-y) = -y := by rw [← add_mul, hcs, one_mul]
    have e : (c * -y + K * -y) * c = c ^ 2 * (-y) + K * c * (-y) := by ring
    rw [e]; linarith [h1, h4]
  have tb : 0 ≤ K * -y * Ib := mul_nonneg (mul_nonneg hK0 hny.le) hIb
  have tc : K * -y ≤ K * -y * Ic := le_mul_of_one_le_right (mul_nonneg hK0 hny.le) hIc1
  linarith [key, hDN, hS, t0, tb, tc, hsma]

/-- strip comparison, foot of the perpendicular beyond the apex -/
lemma sb_caseB (c s K m h a y DN DS I0 Ib Ic : ℝ) (hc0 : 0 < c) (hs0 : 0 < s) (hh : 0 < h)
    (hcs : c ^ 2 + s ^ 2 = 1) (hK0 : 0 ≤ K) (hKc : s ^ 2 ≤ K * c) (ha0 : 0 ≤ a)
    (hsm : s * m = c * h)
    (hca : c * a < s * (y - h))
    (hN1 : DN ≤ Real.sqrt (a ^ 2 + (y - h) ^ 2)) (hS : |y| ≤ DS)
    (hI0 : 0 ≤ I0) (hIc : 0 ≤ Ic) (hIb' : a < s / c * |y| → 1 ≤ Ib) :
    DN - DS ≤ -(1 - c) * |y| - s * (m - a) * (y / |y|)
      + 2 * h * I0 + K * |y| * Ib + K * |y| * Ic := by
  have t0 : 0 ≤ 2 * h * I0 := by positivity
  have hsa : 0 ≤ s * a := by positivity
  have hyh : h < y := by
    by_contra hcon; rw [not_lt] at hcon
    nlinarith [mul_nonneg hc0.le ha0, mul_nonneg hs0.le (sub_nonneg.2 hcon)]
  have hypos : 0 < y := by linarith
  have habs : |y| = y := abs_of_pos hypos
  have hsg : y / |y| = 1 := by rw [habs, div_self hypos.ne']
  have hDN : DN ≤ (y - h) / c := by
    refine hN1.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by linarith) hc0.le, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h4 : (c * a) ^ 2 ≤ (s * (y - h)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le ha0) hca.le 2
    have e : (y - h) ^ 2 = c ^ 2 * (y - h) ^ 2 + s ^ 2 * (y - h) ^ 2 := by
      rw [← add_mul, hcs, one_mul]
    have e0 : (a ^ 2 + (y - h) ^ 2) * c ^ 2 = (c * a) ^ 2 + c ^ 2 * (y - h) ^ 2 := by ring
    have e1 : (s * (y - h)) ^ 2 = s ^ 2 * (y - h) ^ 2 := by ring
    rw [e0]; linarith [h4, e, e1]
  rw [hsg, habs]
  rw [habs] at hS hIb'
  have hIb1 : 1 ≤ Ib :=
    hIb' (by rw [div_mul_eq_mul_div, lt_div_iff₀ hc0]; linarith [mul_pos hs0 hh])
  have key : (y - h) / c ≤ c * y + K * y - s * m := by
    rw [div_le_iff₀ hc0]
    have g1 : s ^ 2 * y ≤ K * c * y := mul_le_mul_of_nonneg_right hKc hypos.le
    have g3 : s * m * c = c ^ 2 * h := by rw [hsm]; ring
    have g4 : c ^ 2 * y + s ^ 2 * y = y := by rw [← add_mul, hcs, one_mul]
    have g5 : c ^ 2 * h + s ^ 2 * h = h := by rw [← add_mul, hcs, one_mul]
    have g6 : 0 ≤ s ^ 2 * h := by positivity
    have e : (c * y + K * y - s * m) * c = c ^ 2 * y + K * c * y - s * m * c := by ring
    rw [e]; linarith [g1, g3, g4, g5, g6]
  have tb : K * y ≤ K * y * Ib := le_mul_of_one_le_right (mul_nonneg hK0 hypos.le) hIb1
  have tc : 0 ≤ K * y * Ic := mul_nonneg (mul_nonneg hK0 hypos.le) hIc
  linarith [key, hDN, hS, t0, tb, tc, hsa]

/-- strip comparison, foot of the perpendicular inside the arm -/
lemma sb_caseA (c s K m h a y DN DS I0 Ib Ic : ℝ) (hc0 : 0 < c) (hs0 : 0 < s) (hh : 0 < h)
    (hK0 : 0 ≤ K) (ha0 : 0 ≤ a) (ham : a < m)
    (hsm : s * m = c * h) (hch : c * h ≤ h)
    (hW : DN ≤ |c * y - s * (m - a)|) (hS : |y| ≤ DS)
    (hI0 : 0 ≤ I0) (hI0' : 0 ≤ y → y < h → 1 ≤ I0) (hIb : 0 ≤ Ib) (hIc : 0 ≤ Ic) :
    DN - DS ≤ -(1 - c) * |y| - s * (m - a) * (y / |y|)
      + 2 * h * I0 + K * |y| * Ib + K * |y| * Ic := by
  have t0 : 0 ≤ 2 * h * I0 := by positivity
  have hsa : 0 ≤ s * a := by positivity
  have hsma : 0 < s * (m - a) := mul_pos hs0 (by linarith)
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hny : 0 < -y := by linarith
    have habs : |y| = -y := abs_of_neg hy
    have hsg : y / |y| = -1 := by rw [habs, div_neg, div_self hy.ne]
    have hWneg : c * y - s * (m - a) < 0 := by
      linarith [mul_pos hc0 hny]
    rw [abs_of_neg hWneg] at hW
    rw [habs] at hS
    rw [hsg, habs]
    have tb : 0 ≤ K * -y * Ib := mul_nonneg (mul_nonneg hK0 hny.le) hIb
    have tc : 0 ≤ K * -y * Ic := mul_nonneg (mul_nonneg hK0 hny.le) hIc
    linarith [hW, hS, t0, tb, tc]
  · subst hy
    have hI01 : 1 ≤ I0 := hI0' le_rfl hh
    have e : c * 0 - s * (m - a) = -(s * (m - a)) := by ring
    rw [e, abs_neg, abs_of_pos hsma] at hW
    rw [abs_zero] at hS
    have t1 : 2 * h ≤ 2 * h * I0 := le_mul_of_one_le_right (by positivity) hI01
    simp only [abs_zero, mul_zero, zero_div, sub_zero, add_zero, zero_mul, zero_add]
    linarith [hW, hS, t1, hsm, hch, hsa]
  · have habs : |y| = y := abs_of_pos hy
    have hsg : y / |y| = 1 := by rw [habs, div_self hy.ne']
    have hcy : 0 < c * y := mul_pos hc0 hy
    rw [habs] at hS
    rw [hsg, habs]
    have tb : 0 ≤ K * y * Ib := mul_nonneg (mul_nonneg hK0 hy.le) hIb
    have tc : 0 ≤ K * y * Ic := mul_nonneg (mul_nonneg hK0 hy.le) hIc
    by_cases hWs : 0 ≤ c * y - s * (m - a)
    · rw [abs_of_nonneg hWs] at hW
      linarith [hW, hS, t0, tb, tc]
    · rw [not_le] at hWs
      rw [abs_of_neg hWs] at hW
      have hyh : y < h := by
        by_contra hcon; rw [not_lt] at hcon
        linarith [mul_le_mul_of_nonneg_left hcon hc0.le]
      have hI01 : 1 ≤ I0 := hI0' hy.le hyh
      have t1 : 2 * h ≤ 2 * h * I0 := le_mul_of_one_le_right (by positivity) hI01
      linarith [hW, hS, t1, tb, tc, hsm, hch, hsa, hcy]

/-- real-algebra core of the comparison inside the strip `|x| < m` -/
lemma strip_bound (m h ℓ a y DN DS I0 Ib Ic : ℝ) (hm : 0 < m) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 = m ^ 2 + h ^ 2) (ha0 : 0 ≤ a) (ham : a < m)
    (hN : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      DN ≤ Real.sqrt ((a - m * (1 - t)) ^ 2 + (y - t * h) ^ 2))
    (hS : |y| ≤ DS)
    (hI0 : 0 ≤ I0) (hI0' : 0 ≤ y → y < h → 1 ≤ I0)
    (hIb : 0 ≤ Ib) (hIb' : a < h / m * |y| → 1 ≤ Ib)
    (hIc : 0 ≤ Ic) (hIc' : m - a < h / m * |y| → 1 ≤ Ic) :
    DN - DS ≤ -(1 - m / ℓ) * |y| - h / ℓ * (m - a) * (y / |y|)
      + 2 * h * I0 + h ^ 2 / m ^ 2 * |y| * Ib + h ^ 2 / m ^ 2 * |y| * Ic := by
  obtain ⟨c, hc⟩ : ∃ c, c = m / ℓ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = h / ℓ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hcℓ : c * ℓ = m := by rw [hc]; exact div_mul_cancel₀ m hℓ.ne'
  have hsℓ : s * ℓ = h := by rw [hs]; exact div_mul_cancel₀ h hℓ.ne'
  have hsm : s * m = c * h := by rw [hc, hs]; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have e : c ^ 2 + s ^ 2 = (m ^ 2 + h ^ 2) / ℓ ^ 2 := by rw [hc, hs]; ring
    rw [e, ← hℓ2, div_self (by positivity)]
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hK : h ^ 2 / m ^ 2 = s ^ 2 / c ^ 2 := by rw [hc, hs]; field_simp
  have hκ : h / m = s / c := by rw [hc, hs]; field_simp
  rw [hκ] at hIb' hIc'
  rw [← hc, ← hs, hK]
  have hK0 : 0 ≤ s ^ 2 / c ^ 2 := by positivity
  have hKc : s ^ 2 ≤ s ^ 2 / c ^ 2 * c := by
    have e : s ^ 2 / c ^ 2 * c = s ^ 2 / c := by field_simp
    rw [e, le_div_iff₀ hc0]; nlinarith [sq_nonneg s]
  have hch : c * h ≤ h := by nlinarith
  rcases lt_or_ge (c * (m - a) + s * y) 0 with hu0 | hu0
  · have hN0 : DN ≤ Real.sqrt ((a - m) ^ 2 + y ^ 2) := by
      have := hN 0 le_rfl zero_le_one
      have e : (a - m * (1 - 0)) ^ 2 + (y - 0 * h) ^ 2 = (a - m) ^ 2 + y ^ 2 := by ring
      rwa [e] at this
    exact sb_caseC c s _ m h a y DN DS I0 Ib Ic hc0 hs0 hh hcs hK0 hKc ham (by linarith) hN0 hS
      hI0 hIb hIc'
  rcases lt_or_ge ℓ (c * (m - a) + s * y) with huℓ | huℓ
  · have hN1 : DN ≤ Real.sqrt (a ^ 2 + (y - h) ^ 2) := by
      have := hN 1 zero_le_one le_rfl
      have e : (a - m * (1 - 1)) ^ 2 + (y - 1 * h) ^ 2 = a ^ 2 + (y - h) ^ 2 := by ring
      rwa [e] at this
    have h3 : c ^ 2 * ℓ + s ^ 2 * ℓ = ℓ := by rw [← add_mul, hcs, one_mul]
    have h1 : c * m = c ^ 2 * ℓ := by rw [← hcℓ]; ring
    have h2 : s * h = s ^ 2 * ℓ := by rw [← hsℓ]; ring
    have hca : c * a < s * (y - h) := by linarith
    exact sb_caseB c s _ m h a y DN DS I0 Ib Ic hc0 hs0 hh hcs hK0 hKc ha0 hsm hca hN1 hS
      hI0 hIc hIb'
  · have ht0 : 0 ≤ (c * (m - a) + s * y) / ℓ := div_nonneg hu0 hℓ.le
    have ht1 : (c * (m - a) + s * y) / ℓ ≤ 1 := (div_le_one hℓ).mpr huℓ
    have hW : DN ≤ |c * y - s * (m - a)| := by
      refine (hN _ ht0 ht1).trans (le_of_eq ?_)
      have e1 : a - m * (1 - (c * (m - a) + s * y) / ℓ) = s * (c * y - s * (m - a)) := by
        have e : m * (1 - (c * (m - a) + s * y) / ℓ) = m - c * (c * (m - a) + s * y) := by
          rw [hc]; ring
        rw [e]; linear_combination (m - a) * hcs
      have e2 : y - (c * (m - a) + s * y) / ℓ * h = c * (c * y - s * (m - a)) := by
        have e : (c * (m - a) + s * y) / ℓ * h = s * (c * (m - a) + s * y) := by
          rw [hs]; ring
        rw [e]; linear_combination (-y) * hcs
      rw [e1, e2, ← Real.sqrt_sq_eq_abs]
      congr 1
      linear_combination (c * y - s * (m - a)) ^ 2 * hcs
    exact sb_caseA c s _ m h a y DN DS I0 Ib Ic hc0 hs0 hh hK0 ha0 ham hsm hch hW hS
      hI0 hI0' hIb hIc


/-! ### the pointwise comparison -/

/-- 1D Gaussian weight -/
noncomputable def ga (x : ℝ) : ℝ := Real.exp (-(1 / 2) * x ^ 2)

noncomputable def q1 (m ℓ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if m ≤ z.1 then (ℓ - m) * ((z.1 - m) / Real.sqrt ((z.1 - m) ^ 2 + z.2 ^ 2)) else 0

noncomputable def q2 (m ℓ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(1 - m / ℓ) * ((if |z.1| < m then 1 else 0) * |z.2|)

noncomputable def q3 (m h ℓ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(h / ℓ) * ((if |z.1| < m then m - |z.1| else 0) * (z.2 / |z.2|))

noncomputable def q4a (m h : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * h * ((if |z.1| < m then 1 else 0) * (if 0 ≤ z.2 ∧ z.2 < h then 1 else 0))

noncomputable def q4b (m h a : ℝ) (z : ℝ × ℝ) : ℝ :=
  h ^ 2 / m ^ 2 * (|z.2| * (if |z.1 - a| < h / m * |z.2| then 1 else 0))

lemma q4b_nonneg (m h a : ℝ) (z : ℝ × ℝ) : 0 ≤ q4b m h a z := by
  unfold q4b; split_ifs <;> positivity

lemma pointwise (m h ℓ : ℝ) (hm : 0 < m) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 = m ^ 2 + h ^ 2) (x y : ℝ) :
    infDist (pt x y) (chev m h) - infDist (pt x y) (centeredSegment (2 * ℓ))
      ≤ q1 m ℓ (x, y) + q1 m ℓ (-x, -y) + q2 m ℓ (x, y) + q3 m h ℓ (x, y) + q4a m h (x, y)
        + q4b m h 0 (x, y) + q4b m h m (x, y) + q4b m h (-m) (x, y) := by
  have hmℓ : m ≤ ℓ := by
    by_contra hcon; rw [not_le] at hcon
    nlinarith [sq_nonneg h]
  have hb0 := q4b_nonneg m h 0 (x, y)
  have hbm := q4b_nonneg m h m (x, y)
  have hbm' := q4b_nonneg m h (-m) (x, y)
  by_cases hx : m ≤ |x|
  · have hNe := dN_le m h x y 0 le_rfl zero_le_one
    have e : (|x| - m * (1 - 0)) ^ 2 + (y - 0 * h) ^ 2 = (|x| - m) ^ 2 + y ^ 2 := by ring
    rw [e] at hNe
    have hSe := dS_ge ℓ m hm.le hmℓ x y hx
    have h2 : q2 m ℓ (x, y) = 0 := by simp only [q2]; rw [if_neg (not_lt.2 hx)]; ring
    have h3 : q3 m h ℓ (x, y) = 0 := by simp only [q3]; rw [if_neg (not_lt.2 hx)]; ring
    have h4 : q4a m h (x, y) = 0 := by simp only [q4a]; rw [if_neg (not_lt.2 hx)]; ring
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx hNe hSe
      have h1 : q1 m ℓ (x, y) = (ℓ - m) * (x - m) / Real.sqrt ((x - m) ^ 2 + y ^ 2) := by
        simp only [q1]; rw [if_pos hx, mul_div_assoc]
      have h1' : q1 m ℓ (-x, -y) = 0 := by
        simp only [q1]; rw [if_neg (not_le.2 (by linarith))]
      linarith
    · rw [abs_of_nonpos hx0] at hx hNe hSe
      have h1 : q1 m ℓ (x, y) = 0 := by
        simp only [q1]; rw [if_neg (not_le.2 (by linarith))]
      have h1' : q1 m ℓ (-x, -y)
          = (ℓ - m) * (-x - m) / Real.sqrt ((-x - m) ^ 2 + y ^ 2) := by
        simp only [q1]; rw [if_pos hx, mul_div_assoc, neg_sq]
      linarith
  · rw [not_le] at hx
    have hx1 : ¬ m ≤ x := not_le.2 (lt_of_le_of_lt (le_abs_self x) hx)
    have hx2 : ¬ m ≤ -x := not_le.2 (lt_of_le_of_lt (neg_le_abs x) hx)
    have h1 : q1 m ℓ (x, y) = 0 := by simp only [q1]; rw [if_neg hx1]
    have h1' : q1 m ℓ (-x, -y) = 0 := by simp only [q1]; rw [if_neg hx2]
    have hi2 : (0:ℝ) ≤ (if |x - -m| < h / m * |y| then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (0:ℝ) ≤ (if |x - m| < h / m * |y| then 1 else 0) := by split_ifs <;> norm_num
    have hsb := strip_bound m h ℓ |x| y _ _ (if 0 ≤ y ∧ y < h then 1 else 0)
      (if |x - 0| < h / m * |y| then 1 else 0)
      ((if |x - m| < h / m * |y| then 1 else 0) + (if |x - -m| < h / m * |y| then 1 else 0))
      hm hh hℓ hℓ2 (abs_nonneg x) hx (fun t ht0 ht1 => dN_le m h x y t ht0 ht1)
      (abs_le_dS ℓ hℓ.le x y)
      (by split_ifs <;> norm_num) (fun g1 g2 => by rw [if_pos ⟨g1, g2⟩])
      (by split_ifs <;> norm_num) (fun g1 => by rw [sub_zero, if_pos g1])
      (by linarith)
      (fun g1 => by
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at g1 hx
          have c1 : |x - m| < h / m * |y| := by rw [abs_of_neg (by linarith)]; linarith
          rw [if_pos c1]; linarith
        · rw [abs_of_nonpos hx0] at g1 hx
          have c1 : |x - -m| < h / m * |y| := by
            rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
          rw [if_pos c1]; linarith)
    have h2 : q2 m ℓ (x, y) = -(1 - m / ℓ) * |y| := by
      simp only [q2]; rw [if_pos hx, one_mul]
    have h3 : q3 m h ℓ (x, y) = -(h / ℓ) * ((m - |x|) * (y / |y|)) := by
      simp only [q3]; rw [if_pos hx]
    have h4 : q4a m h (x, y) = 2 * h * (if 0 ≤ y ∧ y < h then 1 else 0) := by
      simp only [q4a]; rw [if_pos hx, one_mul]
    rw [h1, h1', h2, h3, h4]
    simp only [q4b]
    linarith [hsb]

/-! ### one-dimensional integrals -/

lemma ga_pos (x : ℝ) : 0 < ga x := Real.exp_pos _

lemma ga_le_one (x : ℝ) : ga x ≤ 1 := by
  unfold ga; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]

lemma ga_abs (x : ℝ) : ga |x| = ga x := by unfold ga; rw [sq_abs]

lemma ga_neg (x : ℝ) : ga (-x) = ga x := by unfold ga; rw [neg_sq]

lemma ga_zero : ga 0 = 1 := by simp [ga]

lemma ga_add (x m : ℝ) : ga (x + m) = ga x * Real.exp (-(m * x)) * ga m := by
  unfold ga; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma ga_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ga y ≤ ga x := by
  unfold ga; apply Real.exp_le_exp.mpr; nlinarith

lemma continuous_ga : Continuous ga := by unfold ga; fun_prop

lemma integrable_ga : Integrable ga :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 2)

lemma integrable_mul_ga : Integrable (fun x => x * ga x) :=
  integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 2)

lemma integrable_abs_mul_ga : Integrable (fun x => |x| * ga x) := by
  refine integrable_mul_ga.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [abs_of_pos (ga_pos x)]

lemma integral_Ioi_mul_ga (a : ℝ) : ∫ r in Ioi a, r * ga r = ga a := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun r => -ga r) (x * ga x) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => -(1 / 2) * r ^ 2) (-(1 / 2) * (2 * x)) x := by
      have := ((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))
      simpa using this
    have h2 : HasDerivAt (fun r : ℝ => -Real.exp (-(1 / 2) * r ^ 2))
        (-(Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x)))) x := (h1.exp).neg
    have e : x * ga x = -(Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x))) := by
      unfold ga; ring
    rw [e]; exact h2
  have htend : Filter.Tendsto (fun r => -ga r) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ => (1 / 2) * r ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (Filter.tendsto_pow_atTop (by norm_num))
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
    simp only [neg_zero] at h3
    refine h3.congr (fun r => ?_)
    simp [ga, Function.comp]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_mul_ga.integrableOn htend
  rw [this]; ring

lemma integral_abs_mul_ga : ∫ y : ℝ, |y| * ga y = 2 := by
  have h := integral_comp_abs (f := fun y => y * ga y)
  simp only [ga_abs] at h
  rw [h, integral_Ioi_mul_ga 0, ga_zero]; ring

lemma integral_sgn_mul_ga : ∫ y : ℝ, y / |y| * ga y = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y / |y| * ga y) volume
  simp only [abs_neg, ga_neg, neg_div, neg_mul] at h
  rw [integral_neg] at h
  linarith

lemma sq_mul_ga_le (y : ℝ) : y ^ 2 * ga y ≤ 4 * Real.exp (-(1 / 4) * y ^ 2) := by
  have h1 : ga y = Real.exp (-(1 / 4) * y ^ 2) * Real.exp (-(1 / 4) * y ^ 2) := by
    unfold ga; rw [← Real.exp_add]; congr 1; ring
  have h2 : y ^ 2 / 4 * Real.exp (-(1 / 4) * y ^ 2) ≤ 1 := by
    have h3 := Real.add_one_le_exp (y ^ 2 / 4)
    have h4 : Real.exp (-(1 / 4) * y ^ 2) = (Real.exp (y ^ 2 / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have h5 : 0 < Real.exp (-(1 / 4) * y ^ 2) := Real.exp_pos _
  rw [h1]
  linarith [mul_le_mul_of_nonneg_right h2 h5.le]

lemma integrable_sq_mul_ga : Integrable (fun y : ℝ => y ^ 2 * ga y) := by
  have hg : Integrable (fun y : ℝ => 4 * Real.exp (-(1 / 4) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 4)).const_mul 4
  refine hg.mono' ((continuous_id.pow 2).mul continuous_ga).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (ga_pos y).le)]
  exact sq_mul_ga_le y

lemma integral_sq_mul_ga_le : ∫ y : ℝ, y ^ 2 * ga y ≤ 16 := by
  have hg : Integrable (fun y : ℝ => 4 * Real.exp (-(1 / 4) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 4)).const_mul 4
  have h1 : ∫ y : ℝ, y ^ 2 * ga y ≤ ∫ y : ℝ, 4 * Real.exp (-(1 / 4) * y ^ 2) :=
    integral_mono integrable_sq_mul_ga hg sq_mul_ga_le
  have h2 : ∫ y : ℝ, 4 * Real.exp (-(1 / 4) * y ^ 2) = 4 * Real.sqrt (Real.pi / (1 / 4)) := by
    rw [integral_const_mul, integral_gaussian]
  have h3 : Real.sqrt (Real.pi / (1 / 4)) ≤ 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]
    linarith [Real.pi_le_four]
  linarith

lemma integral_Ioo_cp (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in Ioo (-Real.pi) Real.pi, max (Real.cos θ) 0 * g θ
      = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ * g θ := by
  have hπ := Real.pi_pos
  have hc : Continuous (fun θ => max (Real.cos θ) 0 * g θ) :=
    (Real.continuous_cos.max continuous_const).mul hg
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) (-(Real.pi / 2)))
      (hc.intervalIntegrable (-(Real.pi / 2)) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
      (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
  have h1 : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), max (Real.cos θ) 0 * g θ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have : Real.cos θ ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2]) (by linarith [hθ.1])
      simp [max_eq_right this]
  have h3 : ∫ θ in (Real.pi / 2)..Real.pi, max (Real.cos θ) 0 * g θ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      simp [max_eq_right this]
  have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), max (Real.cos θ) 0 * g θ
      = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ * g θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hθ.1 hθ.2
    simp [max_eq_left this]
  rw [h1, h2, h3]; ring

lemma integral_cp : ∫ θ in Ioo (-Real.pi) Real.pi, max (Real.cos θ) 0 = 2 := by
  have h := integral_Ioo_cp (fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h, integral_cos, Real.sin_neg, Real.sin_pi_div_two]; ring

lemma integral_cp_cos :
    ∫ θ in Ioo (-Real.pi) Real.pi, max (Real.cos θ) 0 * Real.cos θ = Real.pi / 2 := by
  have h := integral_Ioo_cp Real.cos Real.continuous_cos
  rw [h]
  simp only [← pow_two]
  rw [integral_cos_sq, Real.cos_neg, Real.cos_pi_div_two]; ring


/-! ### transfer to `ℝ × ℝ` and integrability -/

noncomputable def eqv : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma eqv_apply (z : ℝ × ℝ) : eqv z = pt z.1 z.2 := by
  ext i; fin_cases i <;> rfl

lemma eqv_mp : MeasurePreserving eqv (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)

lemma gauss_pt (x y : ℝ) : gaussDensity (pt x y) = (2 * Real.pi)⁻¹ * (ga x * ga y) := by
  unfold gaussDensity ga
  rw [norm_pt_sq, ← Real.exp_add, div_eq_inv_mul]
  congr 2; ring

lemma cost_eq (N : Set Plane) :
    cost N = (2 * Real.pi)⁻¹ * ∫ z : ℝ × ℝ, infDist (pt z.1 z.2) N * (ga z.1 * ga z.2) := by
  unfold cost
  rw [← eqv_mp.integral_comp' (fun X => infDist X N * gaussDensity X), ← integral_const_mul]
  congr 1; funext z
  rw [eqv_apply, gauss_pt]; ring

lemma measurable_pt : Measurable (fun z : ℝ × ℝ => pt z.1 z.2) := by
  have h : (fun z : ℝ × ℝ => pt z.1 z.2) = eqv := by funext z; rw [eqv_apply]
  rw [h]; exact eqv.measurable

lemma measurable_gaga : Measurable (fun z : ℝ × ℝ => ga z.1 * ga z.2) :=
  (continuous_ga.measurable.comp measurable_fst).mul (continuous_ga.measurable.comp measurable_snd)

lemma gaga_nonneg (z : ℝ × ℝ) : 0 ≤ ga z.1 * ga z.2 := (mul_pos (ga_pos _) (ga_pos _)).le

lemma integrable_gaga : Integrable (fun z : ℝ × ℝ => ga z.1 * ga z.2) :=
  integrable_ga.mul_prod integrable_ga

lemma integrable_dom :
    Integrable (fun z : ℝ × ℝ => (1 + |z.1| + |z.2|) * (ga z.1 * ga z.2)) := by
  have h1 := integrable_gaga
  have h2 : Integrable (fun z : ℝ × ℝ => (|z.1| * ga z.1) * ga z.2) :=
    integrable_abs_mul_ga.mul_prod integrable_ga
  have h3 : Integrable (fun z : ℝ × ℝ => ga z.1 * (|z.2| * ga z.2)) :=
    integrable_ga.mul_prod integrable_abs_mul_ga
  refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]; ring

lemma integrable_of_bound {f : ℝ × ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hb : ∀ z, |f z| ≤ C * ((1 + |z.1| + |z.2|) * (ga z.1 * ga z.2))) : Integrable f :=
  (integrable_dom.const_mul C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

lemma infDist_bound (N : Set Plane) (a b : ℝ) (hp : pt a b ∈ N) (x y : ℝ) :
    infDist (pt x y) N ≤ |x| + |y| + (|a| + |b|) := by
  refine (infDist_le_dist_of_mem hp).trans ?_
  rw [dist_pt, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : |x - a| ≤ |x| + |a| := abs_sub x a
  have h2 : |y - b| ≤ |y| + |b| := abs_sub y b
  have h3 : (x - a) ^ 2 = |x - a| ^ 2 := (sq_abs _).symm
  have h4 : (y - b) ^ 2 = |y - b| ^ 2 := (sq_abs _).symm
  have h5 := pow_le_pow_left₀ (abs_nonneg (x - a)) h1 2
  have h6 := pow_le_pow_left₀ (abs_nonneg (y - b)) h2 2
  have h7 : 0 ≤ (|x| + |a|) * (|y| + |b|) := by positivity
  have e : (|x| + |y| + (|a| + |b|)) ^ 2
      = (|x| + |a|) ^ 2 + (|y| + |b|) ^ 2 + 2 * ((|x| + |a|) * (|y| + |b|)) := by ring
  rw [h3, h4, e]; linarith

lemma integrable_infDist (N : Set Plane) (a b : ℝ) (hp : pt a b ∈ N) :
    Integrable (fun z : ℝ × ℝ => infDist (pt z.1 z.2) N * (ga z.1 * ga z.2)) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => infDist (pt z.1 z.2) N * (ga z.1 * ga z.2)) :=
    ((continuous_infDist_pt N).measurable.comp measurable_pt).mul measurable_gaga
  refine integrable_of_bound hmeas (1 + (|a| + |b|)) (fun z => ?_)
  have h0 : 0 ≤ infDist (pt z.1 z.2) N := infDist_nonneg
  have h1 := infDist_bound N a b hp z.1 z.2
  have hg := gaga_nonneg z
  have e : (1 + (|a| + |b|)) * ((1 + |z.1| + |z.2|) * (ga z.1 * ga z.2))
      = ((1 + (|a| + |b|)) * (1 + |z.1| + |z.2|)) * (ga z.1 * ga z.2) := by ring
  rw [abs_of_nonneg (mul_nonneg h0 hg), e]
  apply mul_le_mul_of_nonneg_right _ hg
  have h2 : 0 ≤ (|a| + |b|) * (|z.1| + |z.2|) := by positivity
  nlinarith [abs_nonneg z.1, abs_nonneg z.2, abs_nonneg a, abs_nonneg b]

/-! ### product-type pieces -/

/-- cut-off Gaussian on `|x| < m` -/
noncomputable def f1 (m : ℝ) (x : ℝ) : ℝ := if |x| < m then ga x else 0

lemma f1_eq (m : ℝ) : f1 m = (Ioo (-m) m).indicator ga := by
  funext x
  unfold f1
  rw [Set.indicator_apply]
  by_cases h : |x| < m
  · rw [if_pos h, if_pos (show x ∈ Ioo (-m) m from abs_lt.mp h)]
  · rw [if_neg h, if_neg (show ¬ x ∈ Ioo (-m) m from fun hx => h (abs_lt.mpr hx))]

lemma integrable_f1 (m : ℝ) : Integrable (f1 m) := by
  rw [f1_eq]; exact integrable_ga.indicator measurableSet_Ioo

lemma integral_f1_ge (m : ℝ) (hm : 0 ≤ m) : 2 * m * ga m ≤ ∫ x, f1 m x := by
  rw [f1_eq, integral_indicator measurableSet_Ioo]
  have h1 : ∫ _x in Ioo (-m) m, ga m = 2 * m * ga m := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  refine h1.symm.le.trans ?_
  refine setIntegral_mono_on
    ((continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    integrable_ga.integrableOn measurableSet_Ioo ?_
  intro x hx
  rw [← ga_abs x]
  exact ga_anti (abs_nonneg x) (abs_lt.mpr hx).le

lemma integral_f1_le (m : ℝ) (hm : 0 ≤ m) : ∫ x, f1 m x ≤ 2 * m := by
  rw [f1_eq, integral_indicator measurableSet_Ioo]
  have h1 : ∫ _x in Ioo (-m) m, (1:ℝ) = 2 * m := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  refine le_trans ?_ h1.le
  refine setIntegral_mono_on integrable_ga.integrableOn
    ((continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo ?_
  intro x _
  exact ga_le_one x

/-- cut-off Gaussian on `0 ≤ y < h` -/
noncomputable def f3 (h : ℝ) (y : ℝ) : ℝ := if 0 ≤ y ∧ y < h then ga y else 0

lemma f3_eq (h : ℝ) : f3 h = (Ico 0 h).indicator ga := by
  funext y
  unfold f3
  rw [Set.indicator_apply]
  by_cases hy : 0 ≤ y ∧ y < h
  · rw [if_pos hy, if_pos (show y ∈ Ico 0 h from hy)]
  · rw [if_neg hy, if_neg (show ¬ y ∈ Ico 0 h from hy)]

lemma integrable_f3 (h : ℝ) : Integrable (f3 h) := by
  rw [f3_eq]; exact integrable_ga.indicator measurableSet_Ico

lemma integral_f3_le (h : ℝ) (hh : 0 ≤ h) : ∫ y, f3 h y ≤ h := by
  rw [f3_eq, integral_indicator measurableSet_Ico]
  have h1 : ∫ _y in Ico 0 h, (1:ℝ) = h := by
    rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  refine le_trans ?_ h1.le
  refine setIntegral_mono_on integrable_ga.integrableOn
    ((continuous_const.integrableOn_Icc).mono_set Ico_subset_Icc_self) measurableSet_Ico ?_
  intro x _
  exact ga_le_one x

lemma T3_eq (m ℓ : ℝ) : (fun z : ℝ × ℝ => q2 m ℓ z * (ga z.1 * ga z.2))
    = fun z => -(1 - m / ℓ) * (f1 m z.1 * (|z.2| * ga z.2)) := by
  funext z; simp only [q2, f1]; split_ifs <;> ring

lemma integrable_T3 (m ℓ : ℝ) :
    Integrable (fun z : ℝ × ℝ => q2 m ℓ z * (ga z.1 * ga z.2)) := by
  rw [T3_eq]; exact ((integrable_f1 m).mul_prod integrable_abs_mul_ga).const_mul _

lemma integral_T3 (m ℓ : ℝ) :
    ∫ z : ℝ × ℝ, q2 m ℓ z * (ga z.1 * ga z.2) = -(1 - m / ℓ) * ((∫ x, f1 m x) * 2) := by
  rw [T3_eq, integral_const_mul]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f1 m) (fun y => |y| * ga y)
  rw [integral_abs_mul_ga] at this
  rw [← this]; rfl

/-- signed Gaussian -/
noncomputable def g2 (y : ℝ) : ℝ := y / |y| * ga y

lemma integrable_g2 : Integrable g2 := by
  have hmeas : Measurable g2 := by
    have hid : Measurable (fun y : ℝ => y) := measurable_id
    exact (hid.div hid.abs).mul continuous_ga.measurable
  refine integrable_ga.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  unfold g2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ga_pos y), abs_div, abs_abs]
  have : |y| / |y| ≤ 1 := div_self_le_one _
  nlinarith [ga_pos y]

/-- tent function times Gaussian -/
noncomputable def g1 (m : ℝ) (x : ℝ) : ℝ := (if |x| < m then m - |x| else 0) * ga x

lemma integrable_g1 (m : ℝ) (hm : 0 ≤ m) : Integrable (g1 m) := by
  have hmeas : Measurable (g1 m) := by
    have hid : Measurable (fun y : ℝ => y) := measurable_id
    exact (Measurable.ite (measurableSet_lt hid.abs measurable_const)
      (measurable_const.sub hid.abs) measurable_const).mul continuous_ga.measurable
  refine (integrable_ga.const_mul m).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  unfold g1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ga_pos x)]
  apply mul_le_mul_of_nonneg_right _ (ga_pos x).le
  split_ifs with hx
  · rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg x]
  · simpa using hm

lemma T4_eq (m h ℓ : ℝ) : (fun z : ℝ × ℝ => q3 m h ℓ z * (ga z.1 * ga z.2))
    = fun z => -(h / ℓ) * (g1 m z.1 * g2 z.2) := by
  funext z; simp only [q3, g1, g2]; ring

lemma integrable_T4 (m h ℓ : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ × ℝ => q3 m h ℓ z * (ga z.1 * ga z.2)) := by
  rw [T4_eq]; exact ((integrable_g1 m hm).mul_prod integrable_g2).const_mul _

lemma integral_T4 (m h ℓ : ℝ) :
    ∫ z : ℝ × ℝ, q3 m h ℓ z * (ga z.1 * ga z.2) = 0 := by
  rw [T4_eq, integral_const_mul]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (g1 m) g2
  have h0 : ∫ y, g2 y = 0 := integral_sgn_mul_ga
  rw [h0, mul_zero] at this
  have e : ∫ z : ℝ × ℝ, g1 m z.1 * g2 z.2 = 0 := this
  rw [e, mul_zero]

lemma T5_eq (m h : ℝ) : (fun z : ℝ × ℝ => q4a m h z * (ga z.1 * ga z.2))
    = fun z => 2 * h * (f1 m z.1 * f3 h z.2) := by
  funext z; simp only [q4a, f1, f3]; split_ifs <;> ring

lemma integrable_T5 (m h : ℝ) :
    Integrable (fun z : ℝ × ℝ => q4a m h z * (ga z.1 * ga z.2)) := by
  rw [T5_eq]; exact ((integrable_f1 m).mul_prod (integrable_f3 h)).const_mul _

lemma integral_T5_le (m h : ℝ) (hm : 0 ≤ m) (hh : 0 ≤ h) :
    ∫ z : ℝ × ℝ, q4a m h z * (ga z.1 * ga z.2) ≤ 2 * h * ((2 * m) * h) := by
  rw [T5_eq, integral_const_mul]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (f1 m) (f3 h)
  have e : ∫ z : ℝ × ℝ, f1 m z.1 * f3 h z.2 = (∫ x, f1 m x) * ∫ y, f3 h y := this
  rw [e]
  have h1 := integral_f1_le m hm
  have h2 := integral_f3_le h hh
  have h3 : 0 ≤ ∫ y, f3 h y := integral_nonneg (fun y => by unfold f3; split_ifs <;>
    [exact (ga_pos y).le; exact le_rfl])
  have h4 : (∫ x, f1 m x) * ∫ y, f3 h y ≤ (2 * m) * h :=
    mul_le_mul h1 h2 h3 (by positivity)
  exact mul_le_mul_of_nonneg_left h4 (by positivity)


/-! ### the wedge error terms -/

noncomputable def Wf (κ a : ℝ) (z : ℝ × ℝ) : ℝ :=
  |z.2| * ga z.2 * (if |z.1 - a| < κ * |z.2| then 1 else 0)

lemma Wf_nonneg (κ a : ℝ) (z : ℝ × ℝ) : 0 ≤ Wf κ a z := by
  unfold Wf
  have := ga_pos z.2
  split_ifs <;> positivity

lemma Wf_slice (κ a y : ℝ) : (fun x : ℝ => Wf κ a (x, y))
    = (ball a (κ * |y|)).indicator (fun _ => |y| * ga y) := by
  classical
  funext x
  simp only [Wf]
  rw [Set.indicator_apply]
  by_cases hx : |x - a| < κ * |y|
  · rw [if_pos hx, if_pos (show x ∈ ball a (κ * |y|) by rwa [mem_ball, Real.dist_eq]), mul_one]
  · rw [if_neg hx, if_neg (show ¬ x ∈ ball a (κ * |y|) by rwa [mem_ball, Real.dist_eq]),
      mul_zero]

lemma Wf_slice_integrable (κ a y : ℝ) : Integrable (fun x : ℝ => Wf κ a (x, y)) := by
  rw [Wf_slice]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
  refine (continuous_const.integrableOn_Icc (a := a - κ * |y|) (b := a + κ * |y|)).mono_set ?_
  rw [Real.ball_eq_Ioo]; exact Ioo_subset_Icc_self

lemma Wf_inner (κ a y : ℝ) (hκ : 0 ≤ κ) :
    ∫ x : ℝ, Wf κ a (x, y) = 2 * κ * (y ^ 2 * ga y) := by
  rw [Wf_slice, integral_indicator_const _ measurableSet_ball,
    Real.volume_real_ball (by positivity), smul_eq_mul]
  have h := abs_mul_abs_self y
  linear_combination (2 * κ * ga y) * h

lemma measurable_Wf (κ a : ℝ) : Measurable (Wf κ a) := by
  have h1 : Measurable (fun z : ℝ × ℝ => |z.2|) := measurable_snd.abs
  have h2 : Measurable (fun z : ℝ × ℝ => ga z.2) := continuous_ga.measurable.comp measurable_snd
  have h3 : Measurable (fun z : ℝ × ℝ => |z.1 - a|) := (measurable_fst.sub measurable_const).abs
  exact (h1.mul h2).mul (Measurable.ite (measurableSet_lt h3 (measurable_const.mul h1))
    measurable_const measurable_const)

lemma integrable_Wf (κ a : ℝ) (hκ : 0 ≤ κ) : Integrable (Wf κ a) := by
  rw [Measure.volume_eq_prod, integrable_prod_iff' (measurable_Wf κ a).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => Wf_slice_integrable κ a y, ?_⟩
  have e : (fun y => ∫ x : ℝ, ‖Wf κ a (x, y)‖) = fun y => 2 * κ * (y ^ 2 * ga y) := by
    funext y
    have e1 : ∀ x : ℝ, ‖Wf κ a (x, y)‖ = Wf κ a (x, y) :=
      fun x => Real.norm_of_nonneg (Wf_nonneg κ a (x, y))
    simp only [e1]
    exact Wf_inner κ a y hκ
  rw [e]
  exact integrable_sq_mul_ga.const_mul _

lemma integral_Wf_le (κ a : ℝ) (hκ : 0 ≤ κ) : ∫ z, Wf κ a z ≤ 32 * κ := by
  have h1 : ∫ z, Wf κ a z = ∫ y : ℝ, ∫ x : ℝ, Wf κ a (x, y) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_Wf κ a hκ)
  rw [h1]
  simp only [Wf_inner κ a _ hκ]
  rw [integral_const_mul]
  have := integral_sq_mul_ga_le
  nlinarith

lemma T6_le (m h a : ℝ) (z : ℝ × ℝ) :
    q4b m h a z * (ga z.1 * ga z.2) ≤ h ^ 2 / m ^ 2 * Wf (h / m) a z := by
  simp only [q4b, Wf]
  have h1 := ga_le_one z.1
  have h2 := ga_pos z.1
  have h3 := ga_pos z.2
  have h4 : 0 ≤ h ^ 2 / m ^ 2 := by positivity
  split_ifs
  · have : |z.2| * 1 * (ga z.1 * ga z.2) ≤ |z.2| * ga z.2 * 1 := by
      nlinarith [mul_nonneg (abs_nonneg z.2) h3.le]
    calc h ^ 2 / m ^ 2 * (|z.2| * 1) * (ga z.1 * ga z.2)
        = h ^ 2 / m ^ 2 * (|z.2| * 1 * (ga z.1 * ga z.2)) := by ring
      _ ≤ h ^ 2 / m ^ 2 * (|z.2| * ga z.2 * 1) := mul_le_mul_of_nonneg_left this h4
  · simp

/-! ### the endpoint term (polar coordinates) -/

noncomputable def P1 (m : ℝ) (z : ℝ × ℝ) : ℝ :=
  (if m ≤ z.1 then (z.1 - m) / Real.sqrt ((z.1 - m) ^ 2 + z.2 ^ 2) else 0) * (ga z.1 * ga z.2)

lemma abs_div_sqrt_le (x y : ℝ) : |x / Real.sqrt (x ^ 2 + y ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg y])) (Real.sqrt_nonneg _)

lemma measurable_P1 (m : ℝ) : Measurable (P1 m) := by
  have h1 : Measurable (fun z : ℝ × ℝ => z.1 - m) := measurable_fst.sub measurable_const
  have h2 : Measurable (fun z : ℝ × ℝ => Real.sqrt ((z.1 - m) ^ 2 + z.2 ^ 2)) :=
    ((h1.pow_const 2).add (measurable_snd.pow_const 2)).sqrt
  exact (Measurable.ite (measurableSet_le measurable_const measurable_fst) (h1.div h2)
    measurable_const).mul measurable_gaga

lemma abs_P1_le (m : ℝ) (z : ℝ × ℝ) : |P1 m z| ≤ ga z.1 * ga z.2 := by
  unfold P1
  rw [abs_mul, abs_of_nonneg (gaga_nonneg z)]
  have : |if m ≤ z.1 then (z.1 - m) / Real.sqrt ((z.1 - m) ^ 2 + z.2 ^ 2) else 0| ≤ 1 := by
    split_ifs
    · exact abs_div_sqrt_le _ _
    · simp
  nlinarith [gaga_nonneg z]

lemma integrable_P1 (m : ℝ) : Integrable (P1 m) := by
  refine integrable_of_bound (measurable_P1 m) 1 (fun z => ?_)
  have h := abs_P1_le m z
  have hg := gaga_nonneg z
  nlinarith [abs_nonneg z.1, abs_nonneg z.2, mul_nonneg (abs_nonneg z.1) hg,
    mul_nonneg (abs_nonneg z.2) hg]

lemma exp_neg_le (m x r : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hx : 0 ≤ x) (hxr : x ≤ r)
    (hr : 1 ≤ r) : Real.exp (-(m * x)) ≤ 1 - m / 2 * (x / r) := by
  have hr0 : 0 < r := by linarith
  have hxr0 : 0 ≤ x / r := div_nonneg hx hr0.le
  have hxr1 : x / r ≤ 1 := (div_le_one hr0).mpr hxr
  have hxrx : x / r ≤ x := div_le_self hx hr
  have hv0 : 0 ≤ m * (x / r) := mul_nonneg hm0 hxr0
  have hv1 : m * (x / r) ≤ 1 := by nlinarith
  have hvx : m * (x / r) ≤ m * x := mul_le_mul_of_nonneg_left hxrx hm0
  have h1 : Real.exp (-(m * x)) ≤ Real.exp (-(m * (x / r))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 := Real.add_one_le_exp (m * (x / r))
  have hE : Real.exp (-(m * (x / r))) * Real.exp (m * (x / r)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-(m * (x / r))) := Real.exp_pos _
  have h2 : Real.exp (-(m * (x / r))) ≤ 1 - m * (x / r) / 2 := by
    by_contra hcon; rw [not_le] at hcon
    have h4 := mul_lt_mul_of_pos_right hcon (by linarith : 0 < m * (x / r) + 1)
    have h5 := mul_le_mul_of_nonneg_left h3 hEpos.le
    nlinarith [mul_nonneg hv0 (sub_nonneg.2 hv1)]
  linarith

/-- the comparison function for the endpoint term -/
noncomputable def Q1 (m : ℝ) (z : ℝ × ℝ) : ℝ :=
  ga m * ((if 0 ≤ z.1 then z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      * (1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
          * (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then 1 else 0)) else 0)
    * (ga z.1 * ga z.2))

lemma P1_shift_le (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (z : ℝ × ℝ) :
    P1 m (z + (m, 0)) ≤ Q1 m z := by
  simp only [P1, Q1, Prod.fst_add, Prod.snd_add, add_zero]
  by_cases hz : 0 ≤ z.1
  · rw [if_pos (by linarith : m ≤ z.1 + m), if_pos hz, add_sub_cancel_right, ga_add]
    have hr0 : 0 ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_nonneg _
    have hxr : z.1 ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2]))
    have hq0 : 0 ≤ z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := div_nonneg hz hr0
    have hexp : Real.exp (-(m * z.1)) ≤ 1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
        * (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then 1 else 0) := by
      split_ifs with h1
      · rw [mul_one]; exact exp_neg_le m z.1 _ hm0 hm1 hz hxr h1.le
      · rw [mul_zero, sub_zero, Real.exp_le_one_iff]
        nlinarith
    have hpos : 0 ≤ z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * (ga z.1 * ga m * ga z.2) :=
      mul_nonneg hq0 (mul_nonneg (mul_nonneg (ga_pos _).le (ga_pos _).le) (ga_pos _).le)
    have := mul_le_mul_of_nonneg_left hexp hpos
    linarith
  · rw [if_neg (by linarith : ¬ m ≤ z.1 + m), if_neg hz]
    simp

lemma measurable_Q1 (m : ℝ) : Measurable (Q1 m) := by
  have h2 : Measurable (fun z : ℝ × ℝ => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt
  have h3 : Measurable (fun z : ℝ × ℝ => z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
    measurable_fst.div h2
  have h4 : Measurable (fun z : ℝ × ℝ =>
      (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then (1:ℝ) else 0)) :=
    Measurable.ite (measurableSet_lt measurable_const h2) measurable_const measurable_const
  have h5 : Measurable (fun z : ℝ × ℝ => z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      * (1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
          * (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then 1 else 0))) :=
    h3.mul (measurable_const.sub ((measurable_const.mul h3).mul h4))
  exact measurable_const.mul ((Measurable.ite (measurableSet_le measurable_const measurable_fst)
    h5 measurable_const).mul measurable_gaga)

lemma abs_Q1_le (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (z : ℝ × ℝ) :
    |Q1 m z| ≤ 2 * (ga z.1 * ga z.2) := by
  unfold Q1
  rw [abs_mul, abs_mul, abs_of_nonneg (gaga_nonneg z), abs_of_pos (ga_pos m)]
  have hq := abs_div_sqrt_le z.1 z.2
  have key : |if 0 ≤ z.1 then z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      * (1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
          * (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then 1 else 0)) else 0| ≤ 2 := by
    split_ifs with h1 h2
    · rw [abs_mul]
      have h3 : |1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) * 1| ≤ 2 := by
        rw [abs_le] at hq ⊢
        constructor <;> nlinarith [hq.1, hq.2]
      calc |z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)|
            * |1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) * 1| ≤ 1 * 2 :=
          mul_le_mul hq h3 (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    · rw [mul_zero, sub_zero, mul_one]; linarith
    · simp
  have hm' := ga_le_one m
  have hg := gaga_nonneg z
  have hgm := ga_pos m
  calc ga m * (|if 0 ≤ z.1 then z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      * (1 - m / 2 * (z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))
          * (if 1 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) then 1 else 0)) else 0| * (ga z.1 * ga z.2))
      ≤ 1 * (2 * (ga z.1 * ga z.2)) :=
        mul_le_mul hm' (mul_le_mul_of_nonneg_right key hg) (by positivity) (by norm_num)
    _ = 2 * (ga z.1 * ga z.2) := by ring

lemma integrable_Q1 (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : Integrable (Q1 m) := by
  refine integrable_of_bound (measurable_Q1 m) 2 (fun z => ?_)
  have h := abs_Q1_le m hm0 hm1 z
  have hg := gaga_nonneg z
  nlinarith [abs_nonneg z.1, abs_nonneg z.2, mul_nonneg (abs_nonneg z.1) hg,
    mul_nonneg (abs_nonneg z.2) hg]


lemma Q1_polar (m : ℝ) (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    p.1 • Q1 m (polarCoord.symm p)
      = ga m * ((p.1 * ga p.1) * max (Real.cos p.2) 0
          - m / 2 * ((if 1 < p.1 then p.1 * ga p.1 else 0)
              * (max (Real.cos p.2) 0 * Real.cos p.2))) := by
  rw [polarCoord_target] at hp
  have hr : 0 < p.1 := hp.1
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    have := Real.cos_sq_add_sin_sq p.2
    linear_combination (p.1 ^ 2) * this
  have hsqrt : Real.sqrt ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) = p.1 := by
    rw [hsq, Real.sqrt_sq hr.le]
  have hgg : ga (p.1 * Real.cos p.2) * ga (p.1 * Real.sin p.2) = ga p.1 := by
    unfold ga; rw [← Real.exp_add]; congr 1
    have := Real.cos_sq_add_sin_sq p.2
    linear_combination (-(1 / 2) * p.1 ^ 2) * this
  have hdiv : p.1 * Real.cos p.2 / p.1 = Real.cos p.2 := mul_div_cancel_left₀ _ hr.ne'
  rw [polarCoord_symm_apply, smul_eq_mul]
  simp only [Q1]
  rw [hsqrt, hgg, hdiv]
  by_cases hc : 0 ≤ Real.cos p.2
  · rw [if_pos (mul_nonneg hr.le hc), max_eq_left hc]
    by_cases h1 : 1 < p.1
    · rw [if_pos h1, if_pos h1]; ring
    · rw [if_neg h1, if_neg h1]; ring
  · rw [not_le] at hc
    rw [if_neg (not_le.2 (mul_neg_of_pos_of_neg hr hc)), max_eq_right hc.le]; ring

lemma integral_Q1 (m : ℝ) :
    ∫ z, Q1 m z = ga m * (2 - m / 2 * (ga 1 * (Real.pi / 2))) := by
  rw [← integral_comp_polarCoord_symm (Q1 m),
    setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp => Q1_polar m p hp),
    polarCoord_target]
  have hA : IntegrableOn (fun r : ℝ => r * ga r) (Ioi 0) := integrable_mul_ga.integrableOn
  have hB : IntegrableOn (fun θ : ℝ => max (Real.cos θ) 0) (Ioo (-Real.pi) Real.pi) :=
    ((Real.continuous_cos.max continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hCeq : (fun r : ℝ => if 1 < r then r * ga r else 0)
      = (Ioi 1).indicator (fun r => r * ga r) := by
    funext r; rw [Set.indicator_apply]
    by_cases h : 1 < r
    · rw [if_pos h, if_pos (show r ∈ Ioi 1 from h)]
    · rw [if_neg h, if_neg (show ¬ r ∈ Ioi 1 from h)]
  have hC : IntegrableOn (fun r : ℝ => if 1 < r then r * ga r else 0) (Ioi 0) := by
    rw [hCeq]; exact (integrable_mul_ga.indicator measurableSet_Ioi).integrableOn
  have hD : IntegrableOn (fun θ : ℝ => max (Real.cos θ) 0 * Real.cos θ)
      (Ioo (-Real.pi) Real.pi) :=
    (((Real.continuous_cos.max continuous_const).mul Real.continuous_cos).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hAB : IntegrableOn (fun p : ℝ × ℝ => (p.1 * ga p.1) * max (Real.cos p.2) 0)
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    have := Integrable.mul_prod hA hB
    rwa [Measure.prod_restrict] at this
  have hCD : IntegrableOn (fun p : ℝ × ℝ => (if 1 < p.1 then p.1 * ga p.1 else 0)
      * (max (Real.cos p.2) 0 * Real.cos p.2)) (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    have := Integrable.mul_prod hC hD
    rwa [Measure.prod_restrict] at this
  have e1 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 * ga p.1) * max (Real.cos p.2) 0 = 1 * 2 := by
    have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun r : ℝ => r * ga r) (fun θ : ℝ => max (Real.cos θ) 0) (Ioi 0) (Ioo (-Real.pi) Real.pi)
    rw [integral_Ioi_mul_ga 0, ga_zero, integral_cp] at this
    exact this
  have e2 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if 1 < p.1 then p.1 * ga p.1 else 0) * (max (Real.cos p.2) 0 * Real.cos p.2)
        = ga 1 * (Real.pi / 2) := by
    have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun r : ℝ => if 1 < r then r * ga r else 0)
      (fun θ : ℝ => max (Real.cos θ) 0 * Real.cos θ) (Ioi 0) (Ioo (-Real.pi) Real.pi)
    have hC1 : ∫ r in Ioi (0:ℝ), (if 1 < r then r * ga r else 0) = ga 1 := by
      rw [hCeq, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
      have e : (0:ℝ) ⊔ 1 = 1 := by norm_num
      rw [e, integral_Ioi_mul_ga 1]
    rw [hC1, integral_cp_cos] at this
    exact this
  rw [integral_const_mul, integral_sub hAB (hCD.const_mul _), integral_const_mul, e1, e2]
  ring

lemma integral_P1_le (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∫ z, P1 m z ≤ ga m * (2 - m / 2 * (ga 1 * (Real.pi / 2))) := by
  rw [← integral_Q1 m, ← integral_add_right_eq_self (P1 m) ((m, 0) : ℝ × ℝ)]
  exact integral_mono ((integrable_P1 m).comp_add_right _) (integrable_Q1 m hm0 hm1)
    (fun z => P1_shift_le m hm0 hm1 z)

/-! ### assembling the pieces -/

noncomputable def T1 (m ℓ : ℝ) (z : ℝ × ℝ) : ℝ := (ℓ - m) * P1 m z
noncomputable def T2 (m ℓ : ℝ) (z : ℝ × ℝ) : ℝ := T1 m ℓ (-z)
noncomputable def T3 (m ℓ : ℝ) (z : ℝ × ℝ) : ℝ := q2 m ℓ z * (ga z.1 * ga z.2)
noncomputable def T4 (m h ℓ : ℝ) (z : ℝ × ℝ) : ℝ := q3 m h ℓ z * (ga z.1 * ga z.2)
noncomputable def T5 (m h : ℝ) (z : ℝ × ℝ) : ℝ := q4a m h z * (ga z.1 * ga z.2)
noncomputable def T6 (m h a : ℝ) (z : ℝ × ℝ) : ℝ := h ^ 2 / m ^ 2 * Wf (h / m) a z

lemma q1_gaga (m ℓ : ℝ) (z : ℝ × ℝ) : q1 m ℓ z * (ga z.1 * ga z.2) = T1 m ℓ z := by
  simp only [q1, T1, P1]; split_ifs <;> ring

lemma q1_gaga_neg (m ℓ x y : ℝ) : q1 m ℓ (-x, -y) * (ga x * ga y) = T2 m ℓ (x, y) := by
  simp only [q1, T2, T1, P1, Prod.neg_mk, ga_neg]; split_ifs <;> ring

lemma integral_add8 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f1 f2 f3 f4 f5 f6 f7 f8 : α → ℝ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) (h6 : Integrable f6 μ)
    (h7 : Integrable f7 μ) (h8 : Integrable f8 μ) :
    Integrable (fun z => f1 z + f2 z + f3 z + f4 z + f5 z + f6 z + f7 z + f8 z) μ ∧
    ∫ z, (f1 z + f2 z + f3 z + f4 z + f5 z + f6 z + f7 z + f8 z) ∂μ
      = ∫ z, f1 z ∂μ + ∫ z, f2 z ∂μ + ∫ z, f3 z ∂μ + ∫ z, f4 z ∂μ + ∫ z, f5 z ∂μ
        + ∫ z, f6 z ∂μ + ∫ z, f7 z ∂μ + ∫ z, f8 z ∂μ := by
  have j2 : Integrable (fun z => f1 z + f2 z) μ := h1.add h2
  have j3 : Integrable (fun z => f1 z + f2 z + f3 z) μ := j2.add h3
  have j4 : Integrable (fun z => f1 z + f2 z + f3 z + f4 z) μ := j3.add h4
  have j5 : Integrable (fun z => f1 z + f2 z + f3 z + f4 z + f5 z) μ := j4.add h5
  have j6 : Integrable (fun z => f1 z + f2 z + f3 z + f4 z + f5 z + f6 z) μ := j5.add h6
  have j7 : Integrable (fun z => f1 z + f2 z + f3 z + f4 z + f5 z + f6 z + f7 z) μ := j6.add h7
  refine ⟨j7.add h8, ?_⟩
  rw [integral_add j7 h8, integral_add j6 h7, integral_add j5 h6, integral_add j4 h5,
    integral_add j3 h4, integral_add j2 h3, integral_add h1 h2]

lemma diff_le (m h ℓ : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 = m ^ 2 + h ^ 2) :
    (∫ z : ℝ × ℝ, infDist (pt z.1 z.2) (chev m h) * (ga z.1 * ga z.2))
      - ∫ z : ℝ × ℝ, infDist (pt z.1 z.2) (centeredSegment (2 * ℓ)) * (ga z.1 * ga z.2)
    ≤ (ℓ - m) * (ga m * (2 - m / 2 * (ga 1 * (Real.pi / 2))))
      + (ℓ - m) * (ga m * (2 - m / 2 * (ga 1 * (Real.pi / 2))))
      + -(1 - m / ℓ) * ((2 * m * ga m) * 2) + 0 + 2 * h * ((2 * m) * h)
      + h ^ 2 / m ^ 2 * (32 * (h / m)) + h ^ 2 / m ^ 2 * (32 * (h / m))
      + h ^ 2 / m ^ 2 * (32 * (h / m)) := by
  have hmℓ : m ≤ ℓ := by
    by_contra hcon; rw [not_le] at hcon
    nlinarith [sq_nonneg h]
  have hκ : 0 ≤ h / m := by positivity
  have hK : 0 ≤ h ^ 2 / m ^ 2 := by positivity
  have iN := integrable_infDist (chev m h) m 0 (Or.inr (right_mem_segment _ _ _))
  have iS := integrable_infDist (centeredSegment (2 * ℓ)) (2 * ℓ / 2) 0
    (by unfold centeredSegment; rw [single_eq_pt, single_eq_pt]; exact right_mem_segment _ _ _)
  have i1 : Integrable (T1 m ℓ) := (integrable_P1 m).const_mul _
  have i2 : Integrable (T2 m ℓ) := i1.comp_neg
  have i3 : Integrable (T3 m ℓ) := integrable_T3 m ℓ
  have i4 : Integrable (T4 m h ℓ) := integrable_T4 m h ℓ hm.le
  have i5 : Integrable (T5 m h) := integrable_T5 m h
  have i6 : Integrable (T6 m h 0) := (integrable_Wf _ _ hκ).const_mul _
  have i7 : Integrable (T6 m h m) := (integrable_Wf _ _ hκ).const_mul _
  have i8 : Integrable (T6 m h (-m)) := (integrable_Wf _ _ hκ).const_mul _
  obtain ⟨isum, hsum⟩ := integral_add8 _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8
  have hpt : ∀ z : ℝ × ℝ, infDist (pt z.1 z.2) (chev m h) * (ga z.1 * ga z.2)
      - infDist (pt z.1 z.2) (centeredSegment (2 * ℓ)) * (ga z.1 * ga z.2)
      ≤ T1 m ℓ z + T2 m ℓ z + T3 m ℓ z + T4 m h ℓ z + T5 m h z + T6 m h 0 z + T6 m h m z
        + T6 m h (-m) z := by
    rintro ⟨x, y⟩
    have hp := pointwise m h ℓ hm hh hℓ hℓ2 x y
    have hg : 0 ≤ ga x * ga y := gaga_nonneg (x, y)
    have e1 := q1_gaga m ℓ (x, y)
    have e2 := q1_gaga_neg m ℓ x y
    have b0 := T6_le m h 0 (x, y)
    have bm := T6_le m h m (x, y)
    have bm' := T6_le m h (-m) (x, y)
    have hmul := mul_le_mul_of_nonneg_right hp hg
    simp only [T3, T4, T5, T6] at *
    linarith
  have iNS : Integrable (fun z : ℝ × ℝ => infDist (pt z.1 z.2) (chev m h) * (ga z.1 * ga z.2)
      - infDist (pt z.1 z.2) (centeredSegment (2 * ℓ)) * (ga z.1 * ga z.2)) := iN.sub iS
  have hmono := integral_mono iNS isum hpt
  rw [integral_sub iN iS] at hmono
  rw [hsum] at hmono
  -- individual bounds
  have b1 : ∫ z, T1 m ℓ z ≤ (ℓ - m) * (ga m * (2 - m / 2 * (ga 1 * (Real.pi / 2)))) := by
    have e : ∫ z, T1 m ℓ z = (ℓ - m) * ∫ z, P1 m z := integral_const_mul _ _
    rw [e]
    exact mul_le_mul_of_nonneg_left (integral_P1_le m hm.le hm1) (by linarith)
  have b2 : ∫ z, T2 m ℓ z = ∫ z, T1 m ℓ z := integral_neg_eq_self (T1 m ℓ) volume
  have b3 : ∫ z, T3 m ℓ z ≤ -(1 - m / ℓ) * ((2 * m * ga m) * 2) := by
    have e : ∫ z, T3 m ℓ z = -(1 - m / ℓ) * ((∫ x, f1 m x) * 2) := integral_T3 m ℓ
    rw [e]
    have hc : 0 ≤ 1 - m / ℓ := by
      rw [sub_nonneg, div_le_one hℓ]; exact hmℓ
    have := mul_le_mul_of_nonneg_left
      (show (2 * m * ga m) * 2 ≤ (∫ x, f1 m x) * 2 by linarith [integral_f1_ge m hm.le]) hc
    linarith
  have b4 : ∫ z, T4 m h ℓ z = 0 := integral_T4 m h ℓ
  have b5 : ∫ z, T5 m h z ≤ 2 * h * ((2 * m) * h) := integral_T5_le m h hm.le hh.le
  have b6 : ∀ a : ℝ, ∫ z, T6 m h a z ≤ h ^ 2 / m ^ 2 * (32 * (h / m)) := by
    intro a
    have e : ∫ z, T6 m h a z = h ^ 2 / m ^ 2 * ∫ z, Wf (h / m) a z := integral_const_mul _ _
    rw [e]
    exact mul_le_mul_of_nonneg_left (integral_Wf_le _ a hκ) hK
  have b60 := b6 0
  have b6m := b6 m
  have b6m' := b6 (-m)
  linarith

lemma final_arith (m h ℓ gm g1 p : ℝ) (hm : 0 < m) (hm1 : m ≤ 1 / 200)
    (hh : h = m ^ 3 / 4000) (hℓ : 0 < ℓ) (hℓ2 : ℓ ^ 2 = m ^ 2 + h ^ 2) (hgm : 1 / 2 ≤ gm)
    (hg1 : 1 / 2 ≤ g1) (hp : 3 ≤ p) :
    (ℓ - m) * (gm * (2 - m / 2 * (g1 * (p / 2))))
      + (ℓ - m) * (gm * (2 - m / 2 * (g1 * (p / 2))))
      + -(1 - m / ℓ) * ((2 * m * gm) * 2) + 0 + 2 * h * ((2 * m) * h)
      + h ^ 2 / m ^ 2 * (32 * (h / m)) + h ^ 2 / m ^ 2 * (32 * (h / m))
      + h ^ 2 / m ^ 2 * (32 * (h / m)) < 0 := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hm3 : m ^ 3 ≤ 1 := pow_le_one₀ hm.le (by linarith)
  have hm3' : 0 < m ^ 3 := pow_pos hm 3
  have hhm : h ≤ m := by
    rw [hh]
    have hm2' : m ^ 2 ≤ 1 := pow_le_one₀ hm.le (by linarith)
    have hmm : m ^ 3 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hm2' hm.le]
    linarith [pow_pos hm 3]
  have x1 : h ^ 2 / m ^ 2 * (32 * (h / m)) = h ^ 2 * (32 / 4000) := by
    rw [hh]; field_simp
  have x2 : 2 * h * ((2 * m) * h) = 4 * m * h ^ 2 := by ring
  obtain ⟨d, hd⟩ : ∃ d, d = ℓ - m := ⟨_, rfl⟩
  have hdd : d * (ℓ + m) = h ^ 2 := by rw [hd]; linear_combination hℓ2
  have hd0 : 0 < d := by
    rw [hd]; by_contra hc; rw [not_lt, sub_nonpos] at hc
    nlinarith [mul_le_mul hc hc hℓ.le hm.le, pow_pos hh0 2]
  have hℓm : m ≤ ℓ := by linarith
  have hℓ2m : ℓ ≤ 2 * m := by
    by_contra hc; rw [not_le] at hc
    nlinarith [mul_lt_mul'' hc hc (by positivity) (by positivity),
      mul_le_mul hhm hhm hh0.le hm.le]
  have hdu : d * (2 * m) ≤ h ^ 2 := by
    nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hℓm)]
  have hdl : h ^ 2 ≤ d * (3 * m) := by
    nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hℓ2m)]
  have hw : 3 / 4 ≤ g1 * (p / 2) := by nlinarith
  have hgm0 : 0 < gm := by linarith
  have hdm : 0 < d * m := mul_pos hd0 hm
  have t1 : d * (gm * (2 - m / 2 * (g1 * (p / 2)))) ≤ 2 * (d * gm) - 3 / 8 * (d * gm * m) := by
    have e : 2 * (d * gm) - 3 / 8 * (d * gm * m) = d * (gm * (2 - m / 2 * (3 / 4))) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hd0.le
    apply mul_le_mul_of_nonneg_left _ hgm0.le
    nlinarith
  have y1 : d / ℓ * m = d - d * (d / ℓ) := by
    rw [hd]; field_simp; ring
  have t3 : -(1 - m / ℓ) * ((2 * m * gm) * 2) = -(4 * (gm * (d / ℓ * m))) := by
    rw [hd]; field_simp; ring
  have s1 : d / ℓ ≤ m / 16 := by
    rw [div_le_iff₀ hℓ]
    have a2 : m ^ 6 / 16000000 ≤ m ^ 3 / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hm3 hm3'.le]
    have a3 : m ^ 3 / 8 ≤ m / 16 * ℓ * (2 * m) := by
      nlinarith [mul_le_mul_of_nonneg_left hℓm (sq_nonneg m)]
    have hh2 : h ^ 2 = m ^ 6 / 16000000 := by rw [hh]; ring
    have a1 : d * (2 * m) ≤ (m / 16 * ℓ) * (2 * m) := by linarith
    exact le_of_mul_le_mul_right a1 (by positivity)
  have z1 : gm * (d * (d / ℓ)) ≤ gm * (d * (m / 16)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 hd0.le) hgm0.le
  have f4 : 1 / 2 * (d * m) ≤ gm * (d * m) := mul_le_mul_of_nonneg_right hgm hdm.le
  have f6 : 4 * m * h ^ 2 ≤ 1 / 50 * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  have y2 : gm * (d / ℓ * m) = gm * d - gm * (d * (d / ℓ)) := by rw [y1]; ring
  rw [← hd, t3, x1, x2, y2]
  nlinarith [t1, z1, f4, f6, hdl, hdm, pow_pos hh0 2]

end OMA.P510391

open OMA.P510391

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510391.main) := by
  rintro ⟨L₀, hL₀, H⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (L₀ / 4) (1 / 200) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact lt_min (by linarith) (by norm_num)
  have hm1 : m ≤ 1 / 200 := by rw [hmdef]; exact min_le_right _ _
  have hm2 : m ≤ L₀ / 4 := by rw [hmdef]; exact min_le_left _ _
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = m ^ 3 / 4000 := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.sqrt (m ^ 2 + h ^ 2) := ⟨_, rfl⟩
  have hℓ2 : ℓ ^ 2 = m ^ 2 + h ^ 2 := by rw [hℓdef]; exact Real.sq_sqrt (by positivity)
  have hℓ : 0 < ℓ := by rw [hℓdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hhm : h ≤ m := by
    rw [hh]
    have hm2' : m ^ 2 ≤ 1 := pow_le_one₀ hm.le (by linarith)
    have hmm : m ^ 3 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hm2' hm.le]
    linarith [pow_pos hm 3]
  have hℓ2m : ℓ < 2 * m := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_le_mul hc hc (by positivity) hℓ.le, mul_le_mul hhm hhm hh0.le hm.le]
  have key := H (2 * ℓ) (by positivity) (by linarith) (chev m h) (chev_compact m h)
    (chev_connected m h) (by rw [hℓdef]; exact chev_hausdorff m h)
  rw [cost_eq, cost_eq] at key
  have hpos : (0:ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have key2 := le_of_mul_le_mul_left key hpos
  have hd := diff_le m h ℓ hm (by linarith) hh0 hℓ hℓ2
  have hg1 : 1 / 2 ≤ ga 1 := by
    have := Real.add_one_le_exp (-(1 / 2) * (1:ℝ) ^ 2)
    unfold ga; linarith
  have hgm : 1 / 2 ≤ ga m := hg1.trans (ga_anti hm.le (by linarith))
  have hfin := final_arith m h ℓ (ga m) (ga 1) Real.pi hm hm1 hh hℓ hℓ2 hgm hg1
    Real.pi_gt_three.le
  linarith
