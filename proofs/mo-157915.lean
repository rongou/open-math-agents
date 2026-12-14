import OMAStatements.S_mo_157915
import Mathlib

-- Problem: Unit ball of smallest volume in a Hilbert geometry (mo-157915)
-- Upstream: statements/mo-157915.lean (declaration OMA.S_mo_157915.main)
-- Credit: @samuelkahessay
-- Disproves the proposed hyperbolic upper bound in dimension 2 using the square (-1, 1)^2 at (0, 0),
-- following the tangent indicatrix area computation (cf. Colbois-Vernicos-Verovic / MO 157915).

namespace OMA.P_mo_157915

open Set MeasureTheory Filter
open scoped Topology Pointwise

private abbrev sq : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

private lemma sq_isOpen : IsOpen sq := isOpen_Ioo.prod isOpen_Ioo

private lemma sq_convex : Convex ℝ sq := (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)

private lemma sq_isBounded : Bornology.IsBounded sq :=
  (Metric.isBounded_Ioo (-1 : ℝ) 1).prod (Metric.isBounded_Ioo (-1 : ℝ) 1)

private lemma zero_mem_sq : (0 : ℝ × ℝ) ∈ sq := by
  simp [sq]

private noncomputable def sqFwd (a b : ℝ) (v : ℝ × ℝ) : ℝ :=
  max (max (v.1 / (1 - a)) (-v.1 / (1 + a))) (max (v.2 / (1 - b)) (-v.2 / (1 + b)))

private lemma sqFwd_nonneg {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (_hb : b ∈ Ioo (-1 : ℝ) 1)
    (v : ℝ × ℝ) : 0 ≤ sqFwd a b v := by
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have ha2 : 0 < 1 + a := by linarith [ha.1]
  unfold sqFwd
  rcases le_total 0 v.1 with hv | hv
  · exact le_trans (div_nonneg hv ha1.le) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (div_nonneg (neg_nonneg.mpr hv) ha2.le)
      (le_trans (le_max_right _ _) (le_max_left _ _))

private lemma forward_sq_eq {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (v : ℝ × ℝ) : OMA.S_mo_157915.forward sq (a, b) v = sqFwd a b v := by
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have ha2 : 0 < 1 + a := by linarith [ha.1]
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have hb2 : 0 < 1 + b := by linarith [hb.1]
  unfold OMA.S_mo_157915.forward gauge
  have hset : {r : ℝ | 0 < r ∧ v ∈ r • {w : ℝ × ℝ | (a, b) + w ∈ sq}} = Ioi (sqFwd a b v) := by
    ext r
    simp only [mem_setOf_eq, mem_Ioi, mem_smul_set]
    constructor
    · rintro ⟨hr, ⟨w, hw, rfl⟩⟩
      simp only [sq, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add] at hw
      simp only [sqFwd, max_lt_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [div_lt_iff₀ ha1]; nlinarith [hw.1.2]
      · rw [div_lt_iff₀ ha2]; nlinarith [hw.1.1]
      · rw [div_lt_iff₀ hb1]; nlinarith [hw.2.2]
      · rw [div_lt_iff₀ hb2]; nlinarith [hw.2.1]
    · intro hlt
      have hr : 0 < r := lt_of_le_of_lt (sqFwd_nonneg ha hb v) hlt
      refine ⟨hr, r⁻¹ • v, ?_, smul_inv_smul₀ hr.ne' v⟩
      simp only [sqFwd, max_lt_iff] at hlt
      have h1 : v.1 < r * (1 - a) := (div_lt_iff₀ ha1).mp hlt.1.1
      have h2 : -v.1 < r * (1 + a) := (div_lt_iff₀ ha2).mp hlt.1.2
      have h3 : v.2 < r * (1 - b) := (div_lt_iff₀ hb1).mp hlt.2.1
      have h4 : -v.2 < r * (1 + b) := (div_lt_iff₀ hb2).mp hlt.2.2
      simp only [sq, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
      have hmul1 : r⁻¹ * v.1 < 1 - a := by nlinarith [inv_mul_cancel₀ hr.ne']
      have hmul2 : -(r⁻¹ * v.1) < 1 + a := by nlinarith [inv_mul_cancel₀ hr.ne']
      have hmul3 : r⁻¹ * v.2 < 1 - b := by nlinarith [inv_mul_cancel₀ hr.ne']
      have hmul4 : -(r⁻¹ * v.2) < 1 + b := by nlinarith [inv_mul_cancel₀ hr.ne']
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hset, csInf_Ioi]

private lemma sqFwd_zero (v : ℝ × ℝ) : sqFwd 0 0 v = max |v.1| |v.2| := by
  simp only [sqFwd, sub_zero, add_zero, div_one]
  rfl

private lemma exp_two_gt : (22 : ℝ) / 3 < Real.exp 2 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma exp_two_lt : Real.exp 2 < 9 := by
  have h1 : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma box_subset_ballOne :
    Icc (-(19 / 25 : ℝ)) (19 / 25) ×ˢ Icc (-(19 / 25 : ℝ)) (19 / 25) ⊆
      OMA.S_mo_157915.ballOne sq (0, 0) := by
  intro y hy
  simp only [mem_prod, mem_Icc] at hy
  have hy1 : |y.1| ≤ 19 / 25 := abs_le.mpr hy.1
  have hy2 : |y.2| ≤ 19 / 25 := abs_le.mpr hy.2
  have hM : max |y.1| |y.2| ≤ 19 / 25 := max_le hy1 hy2
  refine ⟨?_, ?_⟩
  · simp only [sq, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
      ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hsub : y - ((0 : ℝ), (0 : ℝ)) = y := by ext <;> simp
    rw [hsub, forward_sq_eq h0 h0 (-y), forward_sq_eq h0 h0 y, sqFwd_zero, sqFwd_zero]
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
    have hexp := exp_two_gt
    nlinarith

private lemma ballOne_subset_box :
    OMA.S_mo_157915.ballOne sq (0, 0) ⊆
      Ioo (-(4 / 5 : ℝ)) (4 / 5) ×ˢ Ioo (-(4 / 5 : ℝ)) (4 / 5) := by
  intro y hy
  rcases hy with ⟨hyU, hlt⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hsub : y - ((0 : ℝ), (0 : ℝ)) = y := by ext <;> simp
  rw [hsub, forward_sq_eq h0 h0 (-y), forward_sq_eq h0 h0 y, sqFwd_zero, sqFwd_zero] at hlt
  simp only [Prod.fst_neg, Prod.snd_neg, abs_neg] at hlt
  simp only [sq, mem_prod, mem_Ioo] at hyU
  have hMlt : max |y.1| |y.2| < 1 := max_lt (abs_lt.mpr hyU.1) (abs_lt.mpr hyU.2)
  have hexp := exp_two_lt
  have hM : max |y.1| |y.2| < 4 / 5 := by nlinarith
  have h1 : |y.1| < 4 / 5 := lt_of_le_of_lt (le_max_left _ _) hM
  have h2 : |y.2| < 4 / 5 := lt_of_le_of_lt (le_max_right _ _) hM
  exact ⟨abs_lt.mp h1, abs_lt.mp h2⟩

private lemma indicatrix_sq_neg_fst {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    OMA.S_mo_157915.indicatrix sq (-a, b) =
      (fun v : ℝ × ℝ => (-v.1, v.2)) ⁻¹' OMA.S_mo_157915.indicatrix sq (a, b) := by
  have ha' : -a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  ext ⟨x, y⟩
  simp only [OMA.S_mo_157915.indicatrix, mem_setOf_eq, mem_preimage]
  rw [forward_sq_eq ha' hb (x, y), forward_sq_eq ha' hb (-(x, y)),
    forward_sq_eq ha hb (-x, y), forward_sq_eq ha hb (-(-x, y))]
  simp only [sqFwd, Prod.fst_neg, Prod.snd_neg, neg_neg]
  have h1 : (1 : ℝ) - -a = 1 + a := by ring
  have h2 : (1 : ℝ) + -a = 1 - a := by ring
  rw [h1, h2, max_comm (x / (1 + a)) (-x / (1 - a)), max_comm (-x / (1 + a)) (x / (1 - a))]

private lemma indicatrix_sq_neg_snd {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    OMA.S_mo_157915.indicatrix sq (a, -b) =
      (fun v : ℝ × ℝ => (v.1, -v.2)) ⁻¹' OMA.S_mo_157915.indicatrix sq (a, b) := by
  have hb' : -b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  ext ⟨x, y⟩
  simp only [OMA.S_mo_157915.indicatrix, mem_setOf_eq, mem_preimage]
  rw [forward_sq_eq ha hb' (x, y), forward_sq_eq ha hb' (-(x, y)),
    forward_sq_eq ha hb (x, -y), forward_sq_eq ha hb (-(x, -y))]
  simp only [sqFwd, Prod.fst_neg, Prod.snd_neg, neg_neg]
  have h1 : (1 : ℝ) - -b = 1 + b := by ring
  have h2 : (1 : ℝ) + -b = 1 - b := by ring
  rw [h1, h2, max_comm (y / (1 + b)) (-y / (1 - b)), max_comm (-y / (1 + b)) (y / (1 - b))]

private lemma indicatrix_sq_swap {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    OMA.S_mo_157915.indicatrix sq (b, a) =
      Prod.swap ⁻¹' OMA.S_mo_157915.indicatrix sq (a, b) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_157915.indicatrix, mem_setOf_eq, mem_preimage, Prod.swap_prod_mk]
  rw [forward_sq_eq hb ha (x, y), forward_sq_eq hb ha (-(x, y)),
    forward_sq_eq ha hb (y, x), forward_sq_eq ha hb (-(y, x))]
  simp only [sqFwd, Prod.fst_neg, Prod.snd_neg, neg_neg]
  rw [max_comm (max (x / (1 - b)) (-x / (1 + b))), max_comm (max (-x / (1 - b)) (x / (1 + b)))]

private lemma vol_indicatrix_neg_fst {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    volume (OMA.S_mo_157915.indicatrix sq (-a, b)) =
      volume (OMA.S_mo_157915.indicatrix sq (a, b)) := by
  rw [indicatrix_sq_neg_fst ha hb]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  exact hmp.measure_preimage_equiv _

private lemma vol_indicatrix_neg_snd {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    volume (OMA.S_mo_157915.indicatrix sq (a, -b)) =
      volume (OMA.S_mo_157915.indicatrix sq (a, b)) := by
  rw [indicatrix_sq_neg_snd ha hb]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact hmp.measure_preimage_equiv _

private lemma vol_indicatrix_swap {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    volume (OMA.S_mo_157915.indicatrix sq (b, a)) =
      volume (OMA.S_mo_157915.indicatrix sq (a, b)) := by
  rw [indicatrix_sq_swap ha hb]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  exact hmp.measure_preimage_equiv _

private lemma vol_indicatrix_abs_ord {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    volume (OMA.S_mo_157915.indicatrix sq (a, b)) =
      volume (OMA.S_mo_157915.indicatrix sq (max |a| |b|, min |a| |b|)) := by
  have ha' : |a| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg a], abs_lt.mpr ha⟩
  have hb' : |b| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg b], abs_lt.mpr hb⟩
  have h1 : volume (OMA.S_mo_157915.indicatrix sq (a, b)) =
      volume (OMA.S_mo_157915.indicatrix sq (|a|, b)) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, vol_indicatrix_neg_fst ha hb]
  have h2 : volume (OMA.S_mo_157915.indicatrix sq (|a|, b)) =
      volume (OMA.S_mo_157915.indicatrix sq (|a|, |b|)) := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, vol_indicatrix_neg_snd ha' hb]
  rw [h1, h2]
  rcases le_total |b| |a| with h | h
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right h, min_eq_left h, vol_indicatrix_swap hb' ha']

private lemma indicatrix_slice_nonneg {a b x : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) :
    {y : ℝ | (x, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} =
      if x ≤ 1 - a ^ 2 then
        Icc (-min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a))))
          (min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))))
      else ∅ := by
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1a : 0 < 1 - a := by linarith
  have h2a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h2b : 0 < 1 + b := by linarith
  ext y
  simp only [mem_setOf_eq, OMA.S_mo_157915.indicatrix]
  rw [forward_sq_eq ha hb (x, y), forward_sq_eq ha hb (-(x, y))]
  simp only [sqFwd, Prod.fst_neg, Prod.snd_neg, neg_neg]
  have hmx1 : max (x / (1 - a)) (-x / (1 + a)) = x / (1 - a) := by
    apply max_eq_left
    have : -x / (1 + a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le
    have : 0 ≤ x / (1 - a) := div_nonneg hx h1a.le
    linarith
  have hmx2 : max (-x / (1 - a)) (x / (1 + a)) = x / (1 + a) := by
    apply max_eq_right
    have : -x / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le
    have : 0 ≤ x / (1 + a) := div_nonneg hx h2a.le
    linarith
  rw [hmx1, hmx2]
  have hiff : max (x / (1 - a)) (max (y / (1 - b)) (-y / (1 + b))) +
      max (x / (1 + a)) (max (-y / (1 - b)) (y / (1 + b))) ≤ 2 ↔
      x ≤ 1 - a ^ 2 ∧
        -min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a))) ≤ y ∧
        y ≤ min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) := by
    constructor
    · intro h
      have h1 : x / (1 - a) + x / (1 + a) ≤ 2 :=
        le_trans (add_le_add (le_max_left _ _) (le_max_left _ _)) h
      have h2 : x / (1 - a) + (-y) / (1 - b) ≤ 2 :=
        le_trans (add_le_add (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) h
      have h3 : x / (1 - a) + y / (1 + b) ≤ 2 :=
        le_trans (add_le_add (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h
      have h4 : y / (1 - b) + y / (1 + b) ≤ 2 :=
        le_trans (add_le_add (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _))) h
      have h5 : (-y) / (1 + b) + (-y) / (1 - b) ≤ 2 :=
        le_trans (add_le_add (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_trans (le_max_left _ _) (le_max_right _ _))) h
      have ha2_ne : 1 - a ^ 2 ≠ 0 := by nlinarith
      have hb2_ne : 1 - b ^ 2 ≠ 0 := by nlinarith
      have hxle : x ≤ 1 - a ^ 2 := by
        have : x / (1 - a) + x / (1 + a) = 2 * x / (1 - a ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - a ^ 2)] at h1
        linarith
      have hyle1 : y ≤ 1 - b ^ 2 := by
        have : y / (1 - b) + y / (1 + b) = 2 * y / (1 - b ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - b ^ 2)] at h4
        linarith
      have hyle2 : -(1 - b ^ 2) ≤ y := by
        have : (-y) / (1 + b) + (-y) / (1 - b) = -(2 * y) / (1 - b ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - b ^ 2)] at h5
        linarith
      have hyle3 : y ≤ (1 + b) * (2 - x / (1 - a)) := by
        have : y / (1 + b) ≤ 2 - x / (1 - a) := by linarith
        rwa [div_le_iff₀ h2b, mul_comm] at this
      have hyle4 : -((1 - b) * (2 - x / (1 - a))) ≤ y := by
        have : (-y) / (1 - b) ≤ 2 - x / (1 - a) := by linarith
        rw [div_le_iff₀ h1b] at this
        linarith
      refine ⟨hxle, ?_, le_min hyle1 hyle3⟩
      rw [neg_le, le_min_iff]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hxle, hlo, hhi⟩
      have ha2_ne : 1 - a ^ 2 ≠ 0 := by nlinarith
      have hb2_ne : 1 - b ^ 2 ≠ 0 := by nlinarith
      rw [neg_le, le_min_iff] at hlo
      rw [le_min_iff] at hhi
      have h_xa : x / (1 + a) ≤ 1 - a := by
        rw [div_le_iff₀ h2a]; nlinarith
      have h_yb1 : y / (1 - b) ≤ 1 + b := by
        rw [div_le_iff₀ h1b]; nlinarith [hhi.1]
      have h_yb2 : (-y) / (1 + b) ≤ 1 - b := by
        rw [div_le_iff₀ h2b]; nlinarith [hlo.1]
      have h1 : x / (1 - a) + x / (1 + a) ≤ 2 := by
        have : x / (1 - a) + x / (1 + a) = 2 * x / (1 - a ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - a ^ 2)]; linarith
      have h2 : x / (1 - a) + (-y) / (1 - b) ≤ 2 := by
        have : (-y) / (1 - b) ≤ 2 - x / (1 - a) := by
          rw [div_le_iff₀ h1b]; linarith [hlo.2]
        linarith
      have h3 : x / (1 - a) + y / (1 + b) ≤ 2 := by
        have : y / (1 + b) ≤ 2 - x / (1 - a) := by
          rw [div_le_iff₀ h2b]; linarith [hhi.2]
        linarith
      have h4 : y / (1 - b) + x / (1 + a) ≤ 2 := by linarith
      have h5 : y / (1 - b) + (-y) / (1 - b) ≤ 2 := by ring_nf; norm_num
      have h6 : y / (1 - b) + y / (1 + b) ≤ 2 := by
        have : y / (1 - b) + y / (1 + b) = 2 * y / (1 - b ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - b ^ 2)]; linarith [hhi.1]
      have h7 : (-y) / (1 + b) + x / (1 + a) ≤ 2 := by linarith
      have h8 : (-y) / (1 + b) + (-y) / (1 - b) ≤ 2 := by
        have : (-y) / (1 + b) + (-y) / (1 - b) = -(2 * y) / (1 - b ^ 2) := by field_simp; ring
        rw [this, div_le_iff₀ (by nlinarith : 0 < 1 - b ^ 2)]; linarith [hlo.1]
      have h9 : (-y) / (1 + b) + y / (1 + b) ≤ 2 := by ring_nf; norm_num
      have hml : ∀ u v w : ℝ, u + w ≤ 2 → v + w ≤ 2 → max u v + w ≤ 2 := fun u v w hu hv => by
        rcases max_choice u v with h | h <;> rw [h] <;> assumption
      have hmr : ∀ u v w : ℝ, u + v ≤ 2 → u + w ≤ 2 → u + max v w ≤ 2 := fun u v w hv hw => by
        rcases max_choice v w with h | h <;> rw [h] <;> assumption
      exact hml _ _ _ (hmr _ _ _ h1 (hmr _ _ _ h2 h3))
        (hml _ _ _ (hmr _ _ _ h4 (hmr _ _ _ h5 h6)) (hmr _ _ _ h7 (hmr _ _ _ h8 h9)))
  rw [hiff]
  split_ifs with h
  · simp [h, mem_Icc]
  · simp [h]

private lemma indicatrix_measurable {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    MeasurableSet (OMA.S_mo_157915.indicatrix sq (a, b)) := by
  have heq : OMA.S_mo_157915.indicatrix sq (a, b) =
      {v : ℝ × ℝ | sqFwd a b v + sqFwd a b (-v) ≤ 2} := by
    ext v
    simp only [OMA.S_mo_157915.indicatrix, mem_setOf_eq, forward_sq_eq ha hb]
  rw [heq]
  have hcont : Continuous (fun v : ℝ × ℝ => sqFwd a b v + sqFwd a b (-v)) := by
    unfold sqFwd
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma area_slice_integral {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1) :
    ∫ x in (0 : ℝ)..(1 - a ^ 2),
      (min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) +
        min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a)))) =
      (1 - a) * (2 + 2 * a - a ^ 2 - 3 * b ^ 2) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h2b : 0 < 1 + b := by linarith
  have hI1 : ∫ x in (0 : ℝ)..(1 - a ^ 2), min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) =
      (1 - a ^ 2) * (1 - b ^ 2) - (1 / 2) * (1 - a) * (1 + b) * (a - b) ^ 2 := by
    set x1 : ℝ := (1 - a) * (1 + b)
    have hx1_ge : 0 ≤ x1 := mul_nonneg h1a.le h2b.le
    have hx1_le : x1 ≤ 1 - a ^ 2 := by dsimp [x1]; nlinarith
    have hcont : Continuous (fun x : ℝ => min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a)))) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 x1) (hcont.intervalIntegrable x1 (1 - a ^ 2))]
    have hleft : ∫ x in (0 : ℝ)..x1, min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) =
        ∫ x in (0 : ℝ)..x1, (1 - b ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hx1_ge] at hx
      apply min_eq_left
      have hdiv : x / (1 - a) ≤ 1 + b := by
        rw [div_le_iff₀ h1a]; dsimp [x1] at hx; linarith [hx.2]
      nlinarith
    have hright : ∫ x in x1..(1 - a ^ 2), min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) =
        ∫ x in x1..(1 - a ^ 2), (2 * (1 + b) - ((1 + b) / (1 - a)) * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hx1_le] at hx
      dsimp only
      rw [min_eq_right]
      · ring
      · have hdiv : 1 + b ≤ x / (1 - a) := by
          rw [le_div_iff₀ h1a]; dsimp [x1] at hx; linarith [hx.1]
        nlinarith
    rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_sub
      intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => (1 + b) / (1 - a) * x).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, sub_zero]
    dsimp [x1]
    field_simp
    ring
  have hI2 : ∫ x in (0 : ℝ)..(1 - a ^ 2), min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a))) =
      (1 - a ^ 2) * (1 - b ^ 2) - (1 / 2) * (1 - a) * (1 - b) * (a + b) ^ 2 := by
    set x2 : ℝ := (1 - a) * (1 - b)
    have hx2_ge : 0 ≤ x2 := mul_nonneg h1a.le h1b.le
    have hx2_le : x2 ≤ 1 - a ^ 2 := by dsimp [x2]; nlinarith
    have hcont : Continuous (fun x : ℝ => min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a)))) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 x2) (hcont.intervalIntegrable x2 (1 - a ^ 2))]
    have hleft : ∫ x in (0 : ℝ)..x2, min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a))) =
        ∫ x in (0 : ℝ)..x2, (1 - b ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hx2_ge] at hx
      apply min_eq_left
      have hdiv : x / (1 - a) ≤ 1 - b := by
        rw [div_le_iff₀ h1a]; dsimp [x2] at hx; linarith [hx.2]
      nlinarith
    have hright : ∫ x in x2..(1 - a ^ 2), min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a))) =
        ∫ x in x2..(1 - a ^ 2), (2 * (1 - b) - ((1 - b) / (1 - a)) * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hx2_le] at hx
      dsimp only
      rw [min_eq_right]
      · ring
      · have hdiv : 1 - b ≤ x / (1 - a) := by
          rw [le_div_iff₀ h1a]; dsimp [x2] at hx; linarith [hx.1]
        nlinarith
    rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_sub
      intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => (1 - b) / (1 - a) * x).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, sub_zero]
    dsimp [x2]
    field_simp
    ring
  have hc1 : Continuous (fun x : ℝ => min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a)))) := by
    fun_prop
  have hc2 : Continuous (fun x : ℝ => min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a)))) := by
    fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    hI1, hI2]
  ring

private def areaFormula (M m : ℝ) : ℝ :=
  2 * (1 - M) * (2 + 2 * M - M ^ 2 - 3 * m ^ 2)

private lemma vol_real_indicatrix_ordered {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1) :
    (volume : Measure (ℝ × ℝ)).real (OMA.S_mo_157915.indicatrix sq (a, b)) = areaFormula a b := by
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1a : 0 < 1 - a := by linarith
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hmeas := indicatrix_measurable ha hb
  -- Tonelli via Measure.prod_apply
  have hvol : (volume : Measure (ℝ × ℝ)) (OMA.S_mo_157915.indicatrix sq (a, b)) =
      ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hmeas]
    rfl
  let g : ℝ → ℝ := fun x =>
    if |x| ≤ 1 - a ^ 2 then
      min (1 - b ^ 2) ((1 + b) * (2 - |x| / (1 - a))) +
        min (1 - b ^ 2) ((1 - b) * (2 - |x| / (1 - a)))
    else 0
  have hslice_vol : ∀ x : ℝ,
      volume {y : ℝ | (x, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} = ENNReal.ofReal (g x) := by
    intro x
    have hneg_slice : ∀ t : ℝ,
        volume {y : ℝ | (t, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} =
        volume {y : ℝ | (-t, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} := by
      intro t
      have heq : {y : ℝ | (-t, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} =
          Neg.neg ⁻¹' {y : ℝ | (t, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} := by
        ext y
        simp only [mem_setOf_eq, mem_preimage, OMA.S_mo_157915.indicatrix]
        have h1 : -(-t, y) = (t, -y) := by ext <;> simp
        have h2 : -(t, -y) = (-t, y) := by ext <;> simp
        rw [h1, h2, add_comm]
      rw [heq]
      have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      exact (hmp.measure_preimage_equiv _).symm
    have hnonneg_case : ∀ t : ℝ, 0 ≤ t →
        volume {y : ℝ | (t, y) ∈ OMA.S_mo_157915.indicatrix sq (a, b)} =
          ENNReal.ofReal (if t ≤ 1 - a ^ 2 then
            min (1 - b ^ 2) ((1 + b) * (2 - t / (1 - a))) +
              min (1 - b ^ 2) ((1 - b) * (2 - t / (1 - a)))
          else 0) := by
      intro t ht
      rw [indicatrix_slice_nonneg hb0 hba ha1 ht]
      split_ifs with h
      · rw [Real.volume_Icc, sub_neg_eq_add]
      · simp
    rcases le_total 0 x with hx | hx
    · dsimp only [g]
      rw [abs_of_nonneg hx]
      exact hnonneg_case x hx
    · dsimp only [g]
      rw [abs_of_nonpos hx, hneg_slice x]
      exact hnonneg_case (-x) (neg_nonneg.mpr hx)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    dsimp only [g]
    split_ifs with h
    · have hdiv : |x| / (1 - a) ≤ 1 + a := by rw [div_le_iff₀ h1a]; nlinarith
      have h2m : 0 ≤ 2 - |x| / (1 - a) := by linarith
      have h1 : 0 ≤ min (1 - b ^ 2) ((1 + b) * (2 - |x| / (1 - a))) :=
        le_min (by nlinarith) (mul_nonneg (by linarith) h2m)
      have h2 : 0 ≤ min (1 - b ^ 2) ((1 - b) * (2 - |x| / (1 - a))) :=
        le_min (by nlinarith) (mul_nonneg (by linarith) h2m)
      linarith
    · rfl
  have hg_int : Integrable g := by
    have hcont : Continuous (fun x : ℝ =>
        min (1 - b ^ 2) ((1 + b) * (2 - |x| / (1 - a))) +
          min (1 - b ^ 2) ((1 - b) * (2 - |x| / (1 - a)))) := by fun_prop
    have heq : g = (Icc (-(1 - a ^ 2)) (1 - a ^ 2)).indicator
        (fun x : ℝ => min (1 - b ^ 2) ((1 + b) * (2 - |x| / (1 - a))) +
          min (1 - b ^ 2) ((1 - b) * (2 - |x| / (1 - a)))) := by
      ext x
      simp only [g, indicator, mem_Icc, ← abs_le]
    rw [heq]
    exact (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  rw [Measure.real, hvol]
  simp_rw [hslice_vol]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)]
  -- Compute ∫ x, g x = 2 * ∫ x in 0..(1 - a^2), ...
  have h1 : ∫ x : ℝ, g x = ∫ x in Icc (-(1 - a ^ 2)) (1 - a ^ 2), g x := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext x
    simp only [g, indicator, mem_Icc, ← abs_le]
    split_ifs <;> rfl
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit : ∫ x in (-(1 - a ^ 2))..(1 - a ^ 2), g x =
      (∫ x in (-(1 - a ^ 2))..0, g x) + (∫ x in (0 : ℝ)..(1 - a ^ 2), g x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      hg_int.intervalIntegrable hg_int.intervalIntegrable).symm
  rw [hsplit]
  have heven : ∫ x in (-(1 - a ^ 2))..0, g x = ∫ x in (0 : ℝ)..(1 - a ^ 2), g x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 - a ^ 2) (f := g)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, abs_neg]
  rw [heven]
  have hpos_int : ∫ x in (0 : ℝ)..(1 - a ^ 2), g x =
      ∫ x in (0 : ℝ)..(1 - a ^ 2),
        (min (1 - b ^ 2) ((1 + b) * (2 - x / (1 - a))) +
          min (1 - b ^ 2) ((1 - b) * (2 - x / (1 - a)))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h1a2] at hx
    simp only [g, abs_of_nonneg hx.1, if_pos hx.2]
  rw [hpos_int, area_slice_integral hb0 hba ha1]
  unfold areaFormula
  ring

private lemma vol_real_indicatrix_sq {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    (volume : Measure (ℝ × ℝ)).real (OMA.S_mo_157915.indicatrix sq (a, b)) =
      areaFormula (max |a| |b|) (min |a| |b|) := by
  rw [Measure.real, vol_indicatrix_abs_ord ha hb, ← Measure.real]
  exact vol_real_indicatrix_ordered (le_min (abs_nonneg a) (abs_nonneg b))
    (min_le_max) (max_lt (abs_lt.mpr ha) (abs_lt.mpr hb))

private lemma areaFormula_pos {M m : ℝ} (hm0 : 0 ≤ m) (hmM : m ≤ M) (hM1 : M < 1) :
    0 < areaFormula M m := by
  unfold areaFormula
  have h1 : 0 < 1 - M := by linarith
  have h2 : 0 < 2 + 2 * M - M ^ 2 - 3 * m ^ 2 := by nlinarith
  positivity

private lemma geom_lower {A t : ℝ} (hA : 0 < A) (_ht0 : 0 ≤ t) (htA : t < A) :
    1 / A + t / A ^ 2 + t ^ 2 / A ^ 3 + t ^ 3 / A ^ 4 ≤ (A - t)⁻¹ := by
  have hAt : 0 < A - t := by linarith
  have hdiff : (A - t)⁻¹ - (1 / A + t / A ^ 2 + t ^ 2 / A ^ 3 + t ^ 3 / A ^ 4) =
      t ^ 4 / (A ^ 4 * (A - t)) := by
    field_simp
    ring
  have hnn : 0 ≤ t ^ 4 / (A ^ 4 * (A - t)) := by positivity
  linarith

private noncomputable def Lfun (a : ℝ) : ℝ :=
  let A := 2 + 2 * a - a ^ 2
  a / A + a ^ 3 / A ^ 2 + (9 / 5) * a ^ 5 / A ^ 3 + (27 / 7) * a ^ 7 / A ^ 4

private lemma inner_integral_lower {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Lfun a ≤ ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹ := by
  set A : ℝ := 2 + 2 * a - a ^ 2
  have hA : 0 < A := by dsimp [A]; nlinarith
  have hcont_rhs : ContinuousOn (fun b : ℝ => (A - 3 * b ^ 2)⁻¹) (uIcc 0 a) := by
    intro b hb
    rw [uIcc_of_le ha0] at hb
    have hpos : A - 3 * b ^ 2 ≠ 0 := by dsimp [A]; nlinarith [hb.1, hb.2]
    exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).inv₀ hpos
      |>.continuousWithinAt
  have hcont_lhs : Continuous (fun b : ℝ =>
      1 / A + (3 * b ^ 2) / A ^ 2 + (3 * b ^ 2) ^ 2 / A ^ 3 + (3 * b ^ 2) ^ 3 / A ^ 4) := by
    fun_prop
  have hle : ∫ b in (0 : ℝ)..a,
      (1 / A + (3 * b ^ 2) / A ^ 2 + (3 * b ^ 2) ^ 2 / A ^ 3 + (3 * b ^ 2) ^ 3 / A ^ 4) ≤
      ∫ b in (0 : ℝ)..a, (A - 3 * b ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on ha0 (hcont_lhs.intervalIntegrable 0 a)
      (hcont_rhs.intervalIntegrable)
    intro b hb
    exact geom_lower hA (by positivity) (by dsimp [A]; nlinarith [hb.1, hb.2])
  refine le_trans ?_ hle
  have heq : ∫ b in (0 : ℝ)..a,
      (1 / A + (3 * b ^ 2) / A ^ 2 + (3 * b ^ 2) ^ 2 / A ^ 3 + (3 * b ^ 2) ^ 3 / A ^ 4) =
      Lfun a := by
    have hrw : (fun b : ℝ =>
        1 / A + (3 * b ^ 2) / A ^ 2 + (3 * b ^ 2) ^ 2 / A ^ 3 + (3 * b ^ 2) ^ 3 / A ^ 4) =
        fun b => (1 / A) * b ^ 0 + (3 / A ^ 2) * b ^ 2 + (9 / A ^ 3) * b ^ 4 + (27 / A ^ 4) * b ^ 6 := by
      ext b; ring
    rw [hrw]
    have hi0 : IntervalIntegrable (fun b : ℝ => (1 / A) * b ^ 0) volume 0 a :=
      (by fun_prop : Continuous fun b : ℝ => (1 / A) * b ^ 0).intervalIntegrable 0 a
    have hi2 : IntervalIntegrable (fun b : ℝ => (3 / A ^ 2) * b ^ 2) volume 0 a :=
      (by fun_prop : Continuous fun b : ℝ => (3 / A ^ 2) * b ^ 2).intervalIntegrable 0 a
    have hi4 : IntervalIntegrable (fun b : ℝ => (9 / A ^ 3) * b ^ 4) volume 0 a :=
      (by fun_prop : Continuous fun b : ℝ => (9 / A ^ 3) * b ^ 4).intervalIntegrable 0 a
    have hi6 : IntervalIntegrable (fun b : ℝ => (27 / A ^ 4) * b ^ 6) volume 0 a :=
      (by fun_prop : Continuous fun b : ℝ => (27 / A ^ 4) * b ^ 6).intervalIntegrable 0 a
    rw [intervalIntegral.integral_add ((hi0.add hi2).add hi4) hi6,
      intervalIntegral.integral_add (hi0.add hi2) hi4,
      intervalIntegral.integral_add hi0 hi2]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    unfold Lfun
    dsimp [A]
    ring
  rw [heq]

private lemma term_mono {k : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    a ^ (2 * k + 1) / (2 + 2 * a - a ^ 2) ^ (k + 1) ≤
      b ^ (2 * k + 1) / (2 + 2 * b - b ^ 2) ^ (k + 1) := by
  have hAa : 0 < 2 + 2 * a - a ^ 2 := by nlinarith
  have hAb : 0 < 2 + 2 * b - b ^ 2 := by nlinarith
  have hbase : a ^ 2 / (2 + 2 * a - a ^ 2) ≤ b ^ 2 / (2 + 2 * b - b ^ 2) := by
    rw [div_le_div_iff₀ hAa hAb]
    have hfac : b ^ 2 * (2 + 2 * a - a ^ 2) - a ^ 2 * (2 + 2 * b - b ^ 2) =
        (b - a) * (2 * (b + a) + 2 * a * b) := by ring
    have hprod : 0 ≤ (b - a) * (2 * (b + a) + 2 * a * b) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hbase_nn : 0 ≤ a ^ 2 / (2 + 2 * a - a ^ 2) := by positivity
  have h1 : a / (2 + 2 * a - a ^ 2) ≤ b / (2 + 2 * b - b ^ 2) := by
    rw [div_le_div_iff₀ hAa hAb]
    have hfac : b * (2 + 2 * a - a ^ 2) - a * (2 + 2 * b - b ^ 2) = (b - a) * (2 + a * b) := by ring
    have hprod : 0 ≤ (b - a) * (2 + a * b) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have h1_nn : 0 ≤ a / (2 + 2 * a - a ^ 2) := by positivity
  have hpow : (a ^ 2 / (2 + 2 * a - a ^ 2)) ^ k ≤ (b ^ 2 / (2 + 2 * b - b ^ 2)) ^ k :=
    pow_le_pow_left₀ hbase_nn hbase k
  have hmul : (a / (2 + 2 * a - a ^ 2)) * (a ^ 2 / (2 + 2 * a - a ^ 2)) ^ k ≤
      (b / (2 + 2 * b - b ^ 2)) * (b ^ 2 / (2 + 2 * b - b ^ 2)) ^ k :=
    mul_le_mul h1 hpow (pow_nonneg hbase_nn k) (div_nonneg (by linarith) hAb.le)
  have hlhs : a ^ (2 * k + 1) / (2 + 2 * a - a ^ 2) ^ (k + 1) =
      (a / (2 + 2 * a - a ^ 2)) * (a ^ 2 / (2 + 2 * a - a ^ 2)) ^ k := by
    rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_succ', ← pow_succ']
  have hrhs : b ^ (2 * k + 1) / (2 + 2 * b - b ^ 2) ^ (k + 1) =
      (b / (2 + 2 * b - b ^ 2)) * (b ^ 2 / (2 + 2 * b - b ^ 2)) ^ k := by
    rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_succ', ← pow_succ']
  rw [hlhs, hrhs]
  exact hmul

private lemma Lfun_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Lfun a ≤ Lfun b := by
  have h0 := term_mono (k := 0) ha0 hab hb1
  have h1 := term_mono (k := 1) ha0 hab hb1
  have h2 := term_mono (k := 2) ha0 hab hb1
  have h3 := term_mono (k := 3) ha0 hab hb1
  simp only [Nat.mul_zero, Nat.zero_add, pow_one] at h0
  norm_num at h1 h2 h3
  unfold Lfun
  dsimp only
  have h2' : (9 / 5 : ℝ) * a ^ 5 / (2 + 2 * a - a ^ 2) ^ 3 ≤
      (9 / 5 : ℝ) * b ^ 5 / (2 + 2 * b - b ^ 2) ^ 3 := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h3' : (27 / 7 : ℝ) * a ^ 7 / (2 + 2 * a - a ^ 2) ^ 4 ≤
      (27 / 7 : ℝ) * b ^ 7 / (2 + 2 * b - b ^ 2) ^ 4 := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  linarith

private lemma Lfun_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ Lfun a := by
  have hA : 0 < 2 + 2 * a - a ^ 2 := by nlinarith
  unfold Lfun
  dsimp only
  positivity

private lemma inv_one_sub_tangent {a m : ℝ} (ha : a < 1) (hm : m < 1) :
    (1 - m)⁻¹ + (a - m) / (1 - m) ^ 2 ≤ (1 - a)⁻¹ := by
  have h1a : 0 < 1 - a := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hdiff : (1 - a)⁻¹ - ((1 - m)⁻¹ + (a - m) / (1 - m) ^ 2) =
      (a - m) ^ 2 / ((1 - a) * (1 - m) ^ 2) := by
    field_simp
    ring
  have hnn : 0 ≤ (a - m) ^ 2 / ((1 - a) * (1 - m) ^ 2) := by positivity
  linarith

private lemma continuousAt_outer_integrand {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousAt (fun x : ℝ => 4 * (1 - x)⁻¹ * Lfun x) a := by
  have h1a : 1 - a ≠ 0 := by linarith
  have hA : 2 + 2 * a - a ^ 2 ≠ 0 := by nlinarith
  have hAc : ContinuousAt (fun x : ℝ => 2 + 2 * x - x ^ 2) a := by fun_prop
  have hL : ContinuousAt Lfun a := by
    unfold Lfun
    refine (((continuousAt_id.div hAc hA).add
      ((continuousAt_id.pow 3).div (hAc.pow 2) (pow_ne_zero 2 hA))).add
      ((continuousAt_const.mul (continuousAt_id.pow 5)).div (hAc.pow 3) (pow_ne_zero 3 hA))).add
      ((continuousAt_const.mul (continuousAt_id.pow 7)).div (hAc.pow 4) (pow_ne_zero 4 hA))
  exact (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ h1a)).mul hL

private lemma subinterval_lower {a0 a1 : ℝ} (ha0 : 0 ≤ a0) (hle : a0 ≤ a1) (ha1 : a1 < 1) :
    4 * Lfun a0 * (a1 - a0) / (1 - (a0 + a1) / 2) ≤
      ∫ a in a0..a1, 4 * (1 - a)⁻¹ * Lfun a := by
  set m : ℝ := (a0 + a1) / 2
  have hm : m < 1 := by dsimp [m]; linarith
  have hcont_rhs : ContinuousOn (fun a : ℝ => 4 * (1 - a)⁻¹ * Lfun a) (uIcc a0 a1) := by
    intro a ha
    rw [uIcc_of_le hle] at ha
    exact (continuousAt_outer_integrand (le_trans ha0 ha.1) (lt_of_le_of_lt ha.2 ha1)).continuousWithinAt
  have hcont_lhs : Continuous (fun a : ℝ =>
      4 * Lfun a0 * ((1 - m)⁻¹ + (a - m) / (1 - m) ^ 2)) := by fun_prop
  have hmono : ∫ a in a0..a1, 4 * Lfun a0 * ((1 - m)⁻¹ + (a - m) / (1 - m) ^ 2) ≤
      ∫ a in a0..a1, 4 * (1 - a)⁻¹ * Lfun a := by
    apply intervalIntegral.integral_mono_on hle (hcont_lhs.intervalIntegrable a0 a1)
      (hcont_rhs.intervalIntegrable)
    intro a ha
    have hL : Lfun a0 ≤ Lfun a := Lfun_mono ha0 ha.1 (le_trans ha.2 ha1.le)
    have hL0 : 0 ≤ Lfun a0 := Lfun_nonneg ha0 (le_trans hle ha1.le)
    have htan : (1 - m)⁻¹ + (a - m) / (1 - m) ^ 2 ≤ (1 - a)⁻¹ :=
      inv_one_sub_tangent (lt_of_le_of_lt ha.2 ha1) hm
    have hinv_nn : 0 ≤ (1 - a)⁻¹ := inv_nonneg.mpr (by linarith [ha.2])
    calc 4 * Lfun a0 * ((1 - m)⁻¹ + (a - m) / (1 - m) ^ 2)
        ≤ 4 * Lfun a0 * (1 - a)⁻¹ := by nlinarith
      _ ≤ 4 * Lfun a * (1 - a)⁻¹ := by nlinarith
      _ = 4 * (1 - a)⁻¹ * Lfun a := by ring
  refine le_trans ?_ hmono
  have heval : ∫ a in a0..a1, 4 * Lfun a0 * ((1 - m)⁻¹ + (a - m) / (1 - m) ^ 2) =
      4 * Lfun a0 * (a1 - a0) / (1 - m) := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 - m)⁻¹) volume a0 a1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun a : ℝ => (a - m) / (1 - m) ^ 2) volume a0 a1 :=
      (by fun_prop : Continuous fun a : ℝ => (a - m) / (1 - m) ^ 2).intervalIntegrable a0 a1
    have hi_id : IntervalIntegrable (fun a : ℝ => a) volume a0 a1 :=
      continuous_id.intervalIntegrable a0 a1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hi_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hzero : (a1 ^ 2 - a0 ^ 2) / 2 - (a1 - a0) * m = 0 := by dsimp [m]; ring
    rw [hzero, zero_div, add_zero, div_eq_mul_inv]
    ring
  rw [heval]

private def certC (i : Fin 50) : ℕ :=
  match i.val with
  | 0 => 0 | 1 => 4 | 2 => 9 | 3 => 14 | 4 => 18
  | 5 => 23 | 6 => 28 | 7 => 33 | 8 => 38 | 9 => 43
  | 10 => 48 | 11 => 54 | 12 => 59 | 13 => 65 | 14 => 71
  | 15 => 77 | 16 => 83 | 17 => 89 | 18 => 96 | 19 => 103
  | 20 => 110 | 21 => 118 | 22 => 126 | 23 => 134 | 24 => 143
  | 25 => 153 | 26 => 162 | 27 => 173 | 28 => 184 | 29 => 195
  | 30 => 208 | 31 => 221 | 32 => 235 | 33 => 250 | 34 => 266
  | 35 => 284 | 36 => 302 | 37 => 323 | 38 => 344 | 39 => 368
  | 40 => 394 | 41 => 423 | 42 => 454 | 43 => 488 | 44 => 526
  | 45 => 569 | 46 => 616 | 47 => 669 | 48 => 729 | 49 => 797
  | _ => 0

-- Exact integer check for each i < 50:
-- Let h = 19/1250, a0 = 19*i / 1250, A0 = (2*1250^2 + 2*19*1250*i - 361*i^2) / 1250^2 = A_int / 1250^2.
-- 1 - mid = 1 - (19*i + 19/2) / 1250 = (2500 - 38*i - 19) / 2500 = (2481 - 38*i) / 2500.
-- term = 4 * L(a0) * (19/1250) / ((2481 - 38*i)/2500) = 8 * 19 * L(a0) / (2481 - 38*i).
-- With L(a0) = (a_int * 1250 / A_int) + (a_int^3 * 1250 / A_int^2) + (9/5 * a_int^5 * 1250 / A_int^3)
--              + (27/7 * a_int^7 * 1250 / A_int^4)
-- where a_int = 19 * i, A_int = 3125000 + 47500 * i - 361 * i^2.
-- Multiply by 35 * A_int^4 * (2481 - 38*i):
-- num(i) = 152 * 1250 * (35 * a_int * A_int^3 + 35 * a_int^3 * A_int^2 + 63 * a_int^5 * A_int + 135 * a_int^7)
-- den(i) = 35 * A_int^4 * (2481 - 38 * i).
-- Check: certC i * den(i) ≤ 10000 * num(i) in ℕ!

private def aInt (i : ℕ) : ℕ := 19 * i
private def AInt (i : ℕ) : ℕ := 3125000 + 47500 * i - 361 * i ^ 2
private def numInt (i : ℕ) : ℕ :=
  190000 * (35 * aInt i * AInt i ^ 3 + 35 * aInt i ^ 3 * AInt i ^ 2 +
    63 * aInt i ^ 5 * AInt i + 135 * aInt i ^ 7)
private def denInt (i : ℕ) : ℕ := 35 * AInt i ^ 4 * (2481 - 38 * i)

private lemma cert_bound_nat : ∀ i : Fin 50, certC i * denInt i.val ≤ 10000 * numInt i.val := by
  decide

private lemma cert_sum_nat : 10900 < ∑ i : Fin 50, certC i := by
  decide

private lemma cert_bound_real (i : Fin 50) :
    (certC i : ℝ) / 10000 ≤
      4 * Lfun ((i.val : ℝ) * (19 / 1250)) * (19 / 1250) /
        (1 - ((i.val : ℝ) * (19 / 1250) + ((i.val + 1 : ℕ) : ℝ) * (19 / 1250)) / 2) := by
  have hi50 : i.val < 50 := i.isLt
  have hA_sub : 361 * i.val ^ 2 ≤ 3125000 + 47500 * i.val := by nlinarith
  have hD_sub : 38 * i.val ≤ 2481 := by omega
  have hA_cast : (AInt i.val : ℝ) =
      (3125000 : ℝ) + 47500 * (i.val : ℝ) - 361 * (i.val : ℝ) ^ 2 := by
    unfold AInt
    rw [Nat.cast_sub hA_sub]
    push_cast
    ring
  have hD_cast : ((2481 - 38 * i.val : ℕ) : ℝ) = 2481 - 38 * (i.val : ℝ) := by
    rw [Nat.cast_sub hD_sub]
    push_cast
    ring
  have hA_pos : (0 : ℝ) < AInt i.val := by
    rw [hA_cast]
    have : (i.val : ℝ) ≤ 50 := by exact_mod_cast hi50.le
    nlinarith
  have hD_pos : (0 : ℝ) < 2481 - 38 * (i.val : ℝ) := by
    have : (i.val : ℝ) ≤ 50 := by exact_mod_cast hi50.le
    linarith
  have hden_pos : (0 : ℝ) < denInt i.val := by
    unfold denInt
    push_cast
    rw [hD_cast]
    positivity
  have hnat : ((certC i * denInt i.val : ℕ) : ℝ) ≤ ((10000 * numInt i.val : ℕ) : ℝ) := by
    exact_mod_cast cert_bound_nat i
  have hrat : (certC i : ℝ) / 10000 ≤ (numInt i.val : ℝ) / (denInt i.val : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    push_cast at hnat
    linarith
  refine le_trans hrat (le_of_eq ?_)
  set t : ℝ := (i.val : ℝ)
  have ha_eq : (aInt i.val : ℝ) = 19 * t := by unfold aInt; push_cast; rfl
  have hA_eq : 2 + 2 * (t * (19 / 1250)) - (t * (19 / 1250)) ^ 2 =
      (AInt i.val : ℝ) / 1250 ^ 2 := by
    rw [hA_cast]; ring
  have hmid_eq : 1 - (t * (19 / 1250) + ((i.val + 1 : ℕ) : ℝ) * (19 / 1250)) / 2 =
      (2481 - 38 * t) / 2500 := by
    push_cast; ring
  have hnum_eq : (numInt i.val : ℝ) =
      190000 * (35 * (19 * t) * (AInt i.val : ℝ) ^ 3 +
        35 * (19 * t) ^ 3 * (AInt i.val : ℝ) ^ 2 +
        63 * (19 * t) ^ 5 * (AInt i.val : ℝ) +
        135 * (19 * t) ^ 7) := by
    unfold numInt
    push_cast
    rw [ha_eq]
  have hden_eq : (denInt i.val : ℝ) = 35 * (AInt i.val : ℝ) ^ 4 * (2481 - 38 * t) := by
    unfold denInt
    push_cast
    rw [hD_cast]
  rw [hnum_eq, hden_eq, hmid_eq]
  unfold Lfun
  dsimp only
  rw [hA_eq]
  have hA_ne : (AInt i.val : ℝ) ≠ 0 := hA_pos.ne'
  have hD_ne : 2481 - 38 * t ≠ 0 := hD_pos.ne'
  field_simp
  ring

private lemma outer_integral_gt :
    (109 : ℝ) / 100 < ∫ a in (0 : ℝ)..(19 / 25 : ℝ), 4 * (1 - a)⁻¹ * Lfun a := by
  have hcont : ContinuousOn (fun a : ℝ => 4 * (1 - a)⁻¹ * Lfun a) (uIcc 0 (19 / 25)) := by
    intro a ha
    rw [uIcc_of_le (by norm_num)] at ha
    exact (continuousAt_outer_integrand ha.1 (by linarith [ha.2])).continuousWithinAt
  let pts : ℕ → ℝ := fun k => (k : ℝ) * (19 / 1250)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hpts50 : pts 50 = 19 / 25 := by norm_num [pts]
  have hsum_eq : ∑ k ∈ Finset.range 50, ∫ a in pts k..pts (k + 1), 4 * (1 - a)⁻¹ * Lfun a =
      ∫ a in (0 : ℝ)..(19 / 25 : ℝ), 4 * (1 - a)⁻¹ * Lfun a := by
    rw [← hpts0, ← hpts50]
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k hk
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 19 / 25)]
    have hle : pts k ≤ pts (k + 1) := by
      dsimp [pts]; push_cast; linarith
    rw [uIcc_of_le hle]
    intro x hx
    have h1 : (0 : ℝ) ≤ pts k := by dsimp [pts]; positivity
    have h2 : pts (k + 1) ≤ 19 / 25 := by
      dsimp [pts]
      have : ((k + 1 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast hk
      linarith
    exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩
  rw [← hsum_eq, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin 50,
      (certC i : ℝ) / 10000 ≤ ∫ a in pts i.val..pts (i.val + 1), 4 * (1 - a)⁻¹ * Lfun a := by
    intro i
    have hi : i.val < 50 := i.isLt
    have ha0 : 0 ≤ pts i.val := by dsimp [pts]; positivity
    have hle : pts i.val ≤ pts (i.val + 1) := by dsimp [pts]; push_cast; linarith
    have ha1 : pts (i.val + 1) < 1 := by
      dsimp [pts]
      have : ((i.val + 1 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast hi
      linarith
    have hsub := subinterval_lower ha0 hle ha1
    have hdiff : pts (i.val + 1) - pts i.val = 19 / 1250 := by dsimp [pts]; push_cast; ring
    rw [hdiff] at hsub
    exact le_trans (cert_bound_real i) hsub
  have hsum_le : ∑ i : Fin 50, (certC i : ℝ) / 10000 ≤
      ∑ i : Fin 50, ∫ a in pts i.val..pts (i.val + 1), 4 * (1 - a)⁻¹ * Lfun a :=
    Finset.sum_le_sum fun i _ => hterm i
  have hsum_cert : (109 : ℝ) / 100 < ∑ i : Fin 50, (certC i : ℝ) / 10000 := by
    rw [← Finset.sum_div]
    have hnat : (10900 : ℝ) < ((∑ i : Fin 50, certC i : ℕ) : ℝ) := by
      exact_mod_cast cert_sum_nat
    push_cast at hnat
    linarith
  exact lt_of_lt_of_le hsum_cert hsum_le

private lemma hyperbolicReference_two_lt :
    OMA.S_mo_157915.hyperbolicReference 2 < (109 : ℝ) / 100 := by
  unfold OMA.S_mo_157915.hyperbolicReference
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hint : ∫ r in (0 : ℝ)..1, Real.sinh r = Real.cosh 1 - Real.cosh 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_cosh x)
    exact Real.continuous_sinh.intervalIntegrable 0 1
  rw [hint, Real.cosh_zero, Real.cosh_eq]
  have hhi : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlo : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hinv]
  have hinv_lt : (Real.exp 1)⁻¹ < (2.718 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hlo
  linarith

private lemma normalizedVolume_sq_gt :
    (109 : ℝ) / 100 < OMA.S_mo_157915.normalizedVolume (volume : Measure (ℝ × ℝ)) sq (0, 0) := by
  unfold OMA.S_mo_157915.normalizedVolume
  let F : ℝ × ℝ → ℝ := fun y => (areaFormula (max |y.1| |y.2|) (min |y.1| |y.2|))⁻¹
  have hF_cont : ContinuousOn F (Icc (-(4 / 5 : ℝ)) (4 / 5) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5)) := by
    intro y hy
    simp only [mem_prod, mem_Icc] at hy
    have hMlt : max |y.1| |y.2| < 1 :=
      max_lt (by linarith [abs_le.mpr hy.1]) (by linarith [abs_le.mpr hy.2])
    have hpos : areaFormula (max |y.1| |y.2|) (min |y.1| |y.2|) ≠ 0 :=
      (areaFormula_pos (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max hMlt).ne'
    have hc : Continuous (fun p : ℝ × ℝ => areaFormula (max |p.1| |p.2|) (min |p.1| |p.2|)) := by
      unfold areaFormula; fun_prop
    exact (hc.continuousAt.inv₀ hpos).continuousWithinAt
  have hF_int_big : IntegrableOn F (Icc (-(4 / 5 : ℝ)) (4 / 5) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5))
      (volume : Measure (ℝ × ℝ)) :=
    hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hball_sub : OMA.S_mo_157915.ballOne sq (0, 0) ⊆
      Icc (-(4 / 5 : ℝ)) (4 / 5) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5) :=
    ballOne_subset_box.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hF_int_ball : IntegrableOn F (OMA.S_mo_157915.ballOne sq (0, 0))
      (volume : Measure (ℝ × ℝ)) :=
    hF_int_big.mono_set hball_sub
  have heq_ball : ∀ y ∈ OMA.S_mo_157915.ballOne sq (0, 0),
      ((volume : Measure (ℝ × ℝ)).real (OMA.S_mo_157915.indicatrix sq y))⁻¹ = F y := by
    intro ⟨a, b⟩ hy
    have hyU : (a, b) ∈ sq := hy.1
    simp only [F, vol_real_indicatrix_sq hyU.1 hyU.2]
  have hball_meas : MeasurableSet (OMA.S_mo_157915.ballOne sq (0, 0)) := by
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have heq : OMA.S_mo_157915.ballOne sq (0, 0) =
        sq ∩ {y : ℝ × ℝ | 1 + max |y.1| |y.2| < Real.exp 2 * (1 - max |y.1| |y.2|)} := by
      ext y
      simp only [OMA.S_mo_157915.ballOne, mem_setOf_eq, mem_inter_iff]
      have hsub : y - ((0 : ℝ), (0 : ℝ)) = y := by ext <;> simp
      rw [hsub, forward_sq_eq h0 h0 (-y), forward_sq_eq h0 h0 y, sqFwd_zero, sqFwd_zero]
      simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
    rw [heq]
    exact sq_isOpen.measurableSet.inter
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hint_eq : ∫ y in OMA.S_mo_157915.ballOne sq (0, 0),
      ((volume : Measure (ℝ × ℝ)).real (OMA.S_mo_157915.indicatrix sq y))⁻¹ =
      ∫ y in OMA.S_mo_157915.ballOne sq (0, 0), F y :=
    setIntegral_congr_fun hball_meas heq_ball
  rw [hint_eq]
  have hF_nn : ∀ y ∈ OMA.S_mo_157915.ballOne sq (0, 0), 0 ≤ F y := by
    intro y hy
    have hMlt : max |y.1| |y.2| < 1 := max_lt (abs_lt.mpr hy.1.1) (abs_lt.mpr hy.1.2)
    exact inv_nonneg.mpr (areaFormula_pos (le_min (abs_nonneg _) (abs_nonneg _))
      min_le_max hMlt).le
  set r : ℝ := 19 / 25
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hmono_set : ∫ y in Icc (-r) r ×ˢ Icc (-r) r, F y ≤
      ∫ y in OMA.S_mo_157915.ballOne sq (0, 0), F y := by
    apply setIntegral_mono_set hF_int_ball
    · exact (ae_restrict_iff' hball_meas).mpr (Eventually.of_forall hF_nn)
    · exact box_subset_ballOne.eventuallyLE
  have hF_int_box : IntegrableOn F (Icc (-r) r ×ˢ Icc (-r) r) (volume : Measure (ℝ × ℝ)) :=
    hF_int_ball.mono_set box_subset_ballOne
  have hF_nn_box : ∀ y ∈ Icc (-r) r ×ˢ Icc (-r) r, 0 ≤ F y := fun y hy =>
    hF_nn y (box_subset_ballOne hy)
  -- Four disjoint open quadrants inside [-r, r]^2
  let Qpp : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 r
  let Qnp : Set (ℝ × ℝ) := Ioo (-r) 0 ×ˢ Ioo 0 r
  let Qpn : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo (-r) 0
  let Qnn : Set (ℝ × ℝ) := Ioo (-r) 0 ×ˢ Ioo (-r) 0
  have hQpp_sub : Qpp ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
      (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
  have hQnp_sub : Qnp ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
      (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
  have hQpn_sub : Qpn ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
      (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
  have hQnn_sub : Qnn ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
      (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
  have hQ_eq1 : ∫ y in Qnp, F y = ∫ y in Qpp, F y := by
    let e := MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have hpre : e ⁻¹' Qpp = Qnp := by
      ext ⟨x, y⟩
      change (-x ∈ Ioo 0 r ∧ y ∈ Ioo 0 r) ↔ (x ∈ Ioo (-r) 0 ∧ y ∈ Ioo 0 r)
      simp only [mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding F Qpp, hpre]
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro ⟨x, y⟩ _
    change F (x, y) = F (-x, y)
    simp [F]
  have hQ_eq2 : ∫ y in Qpn, F y = ∫ y in Qpp, F y := by
    let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hpre : e ⁻¹' Qpp = Qpn := by
      ext ⟨x, y⟩
      change (x ∈ Ioo 0 r ∧ -y ∈ Ioo 0 r) ↔ (x ∈ Ioo 0 r ∧ y ∈ Ioo (-r) 0)
      simp only [mem_Ioo]
      constructor <;> rintro ⟨h1, ⟨h2, h3⟩⟩ <;> exact ⟨h1, ⟨by linarith, by linarith⟩⟩
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding F Qpp, hpre]
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro ⟨x, y⟩ _
    change F (x, y) = F (x, -y)
    simp [F]
  have hQ_eq3 : ∫ y in Qnn, F y = ∫ y in Qpp, F y := by
    let e := MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.neg ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hpre : e ⁻¹' Qpp = Qnn := by
      ext ⟨x, y⟩
      change (-x ∈ Ioo 0 r ∧ -y ∈ Ioo 0 r) ↔ (x ∈ Ioo (-r) 0 ∧ y ∈ Ioo (-r) 0)
      simp only [mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding F Qpp, hpre]
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro ⟨x, y⟩ _
    change F (x, y) = F (-x, -y)
    simp [F]
  have h4Q : 4 * ∫ y in Qpp, F y ≤ ∫ y in Icc (-r) r ×ˢ Icc (-r) r, F y := by
    have hU : Qpp ∪ Qnp ∪ Qpn ∪ Qnn ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
      union_subset (union_subset (union_subset hQpp_sub hQnp_sub) hQpn_sub) hQnn_sub
    have hleU : ∫ y in Qpp ∪ Qnp ∪ Qpn ∪ Qnn, F y ≤ ∫ y in Icc (-r) r ×ˢ Icc (-r) r, F y :=
      setIntegral_mono_set hF_int_box
        ((ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (Eventually.of_forall hF_nn_box)) hU.eventuallyLE
    have hm1 : MeasurableSet Qpp := measurableSet_Ioo.prod measurableSet_Ioo
    have hm2 : MeasurableSet Qnp := measurableSet_Ioo.prod measurableSet_Ioo
    have hm3 : MeasurableSet Qpn := measurableSet_Ioo.prod measurableSet_Ioo
    have hm4 : MeasurableSet Qnn := measurableSet_Ioo.prod measurableSet_Ioo
    have hd12 : Disjoint Qpp Qnp := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by linarith [h1.1.1, h2.1.2]
    have hd12_3 : Disjoint (Qpp ∪ Qnp) Qpn := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by
      rcases h1 with h1 | h1 <;> linarith [h1.2.1, h2.2.2]
    have hd123_4 : Disjoint (Qpp ∪ Qnp ∪ Qpn) Qnn := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by
      rcases h1 with (h1 | h1) | h1
      · linarith [h1.1.1, h2.1.2]
      · linarith [h1.2.1, h2.2.2]
      · linarith [h1.1.1, h2.1.2]
    rw [setIntegral_union hd123_4 hm4 (hF_int_box.mono_set (union_subset (union_subset hQpp_sub hQnp_sub) hQpn_sub))
        (hF_int_box.mono_set hQnn_sub),
      setIntegral_union hd12_3 hm3 (hF_int_box.mono_set (union_subset hQpp_sub hQnp_sub))
        (hF_int_box.mono_set hQpn_sub),
      setIntegral_union hd12 hm2 (hF_int_box.mono_set hQpp_sub) (hF_int_box.mono_set hQnp_sub),
      hQ_eq1, hQ_eq2, hQ_eq3] at hleU
    linarith
  -- Two disjoint open triangles inside Qpp
  let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < r}
  let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < r}
  have hT1_meas : MeasurableSet T1 := by
    have : T1 = {p : ℝ × ℝ | 0 < p.2} ∩ ({p : ℝ × ℝ | p.2 < p.1} ∩ {p : ℝ × ℝ | p.1 < r}) := by
      ext p; simp [T1]
    rw [this]
    exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      ((isOpen_lt continuous_snd continuous_fst).measurableSet.inter
        (isOpen_lt continuous_fst continuous_const).measurableSet)
  have hT2_meas : MeasurableSet T2 := by
    have : T2 = {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < r}) := by
      ext p; simp [T2]
    rw [this]
    exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet)
  have hT1_sub : T1 ⊆ Qpp := fun ⟨a, b⟩ ⟨hb0, hba, har⟩ => ⟨⟨by linarith, har⟩, ⟨hb0, by linarith⟩⟩
  have hT2_sub : T2 ⊆ Qpp := fun ⟨a, b⟩ ⟨ha0, hab, hbr⟩ => ⟨⟨ha0, by linarith⟩, ⟨by linarith, hbr⟩⟩
  have hT_eq : ∫ y in T2, F y = ∫ y in T1, F y := by
    let e := MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)
    have hmp : MeasurePreserving e volume volume :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : e ⁻¹' T1 = T2 := by
      ext ⟨a, b⟩; rfl
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding F T1, hpre]
    apply setIntegral_congr_fun hT2_meas
    intro ⟨a, b⟩ _
    change F (a, b) = F (b, a)
    simp [F, max_comm, min_comm]
  have h2T : 2 * ∫ y in T1, F y ≤ ∫ y in Qpp, F y := by
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by linarith [h1.2.1, h2.2.1]
    have hle := setIntegral_mono_set (hF_int_box.mono_set hQpp_sub)
      ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (Eventually.of_forall fun y hy => hF_nn_box y (hQpp_sub hy)))
      (union_subset hT1_sub hT2_sub).eventuallyLE
    rw [setIntegral_union hdisj hT2_meas (hF_int_box.mono_set (hT1_sub.trans hQpp_sub))
        (hF_int_box.mono_set (hT2_sub.trans hQpp_sub)), hT_eq] at hle
    linarith
  -- Evaluate ∫ y in T1, F y via Fubini on T1.indicator F
  have hT1_int : Integrable (T1.indicator F) (volume : Measure (ℝ × ℝ)) :=
    (hF_int_box.mono_set (hT1_sub.trans hQpp_sub)).integrable_indicator hT1_meas
  have hT1_fub : ∫ y in T1, F y =
      ∫ a in (0 : ℝ)..r, (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹ := by
    rw [← integral_indicator hT1_meas,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod _ hT1_int]
    have houter : ∀ a : ℝ, ∫ b : ℝ, T1.indicator F (a, b) =
        (Ioo (0 : ℝ) r).indicator
          (fun a => (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹) a := by
      intro a
      by_cases ha : a ∈ Ioo (0 : ℝ) r
      · rw [indicator_of_mem ha]
        have hslice : (fun b : ℝ => T1.indicator F (a, b)) =
            (Ioo (0 : ℝ) a).indicator (fun b => (2 * (1 - a))⁻¹ * (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹) := by
          ext b
          by_cases hb : b ∈ Ioo (0 : ℝ) a
          · have hmem : (a, b) ∈ T1 := ⟨hb.1, hb.2, ha.2⟩
            rw [indicator_of_mem hmem, indicator_of_mem hb]
            simp only [F, abs_of_pos ha.1, abs_of_pos hb.1, max_eq_left hb.2.le,
              min_eq_right hb.2.le, areaFormula, mul_inv]
          · have hnot : (a, b) ∉ T1 := fun h => hb ⟨h.1, h.2.1⟩
            rw [indicator_of_notMem hnot, indicator_of_notMem hb]
        rw [hslice, integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.1.le]
      · rw [indicator_of_notMem ha]
        have hzero : ∀ b : ℝ, T1.indicator F (a, b) = 0 := by
          intro b
          apply indicator_of_notMem
          intro h
          exact ha ⟨lt_trans h.1 h.2.1, h.2.2⟩
        simp [hzero]
    simp_rw [houter]
    rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr0]
  have h8T : 8 * ∫ y in T1, F y ≤ ∫ y in OMA.S_mo_157915.ballOne sq (0, 0), F y := by linarith
  have hT1_lower : ∫ a in (0 : ℝ)..r, 4 * (1 - a)⁻¹ * Lfun a ≤ 8 * ∫ y in T1, F y := by
    rw [hT1_fub, ← intervalIntegral.integral_const_mul]
    have hcont_lhs : ContinuousOn (fun a : ℝ => 4 * (1 - a)⁻¹ * Lfun a) (uIcc 0 r) := by
      intro a ha
      rw [uIcc_of_le hr0] at ha
      exact (continuousAt_outer_integrand ha.1 (lt_of_le_of_lt ha.2 hr1)).continuousWithinAt
    have hint_rhs : IntervalIntegrable
        (fun a => 8 * ((2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹))
        volume 0 r := by
      have hint_base : Integrable (fun a => ∫ b : ℝ, T1.indicator F (a, b)) volume :=
        hT1_int.integral_prod_left
      have heq_ae : ∀ a ∈ Ioo (0 : ℝ) r,
          (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹ =
            ∫ b : ℝ, T1.indicator F (a, b) := by
        intro a ha
        have hslice : (fun b : ℝ => T1.indicator F (a, b)) =
            (Ioo (0 : ℝ) a).indicator (fun b => (2 * (1 - a))⁻¹ * (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹) := by
          ext b
          by_cases hb : b ∈ Ioo (0 : ℝ) a
          · have hmem : (a, b) ∈ T1 := ⟨hb.1, hb.2, ha.2⟩
            rw [indicator_of_mem hmem, indicator_of_mem hb]
            simp only [F, abs_of_pos ha.1, abs_of_pos hb.1, max_eq_left hb.2.le,
              min_eq_right hb.2.le, areaFormula, mul_inv]
          · have hnot : (a, b) ∉ T1 := fun h => hb ⟨h.1, h.2.1⟩
            rw [indicator_of_notMem hnot, indicator_of_notMem hb]
        rw [hslice, integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.1.le]
      have hint_Ioo : IntegrableOn
          (fun a => (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹)
          (Ioo 0 r) volume :=
        hint_base.integrableOn.congr_fun (fun a ha => (heq_ae a ha).symm) measurableSet_Ioo
      have hint_Ioc : IntegrableOn
          (fun a => (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹)
          (Ioc 0 r) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_Ioo
      have h_ii : IntervalIntegrable
          (fun a => (2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹)
          volume 0 r :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le hr0 |>.mpr hint_Ioc
      exact h_ii.const_mul 8
    apply intervalIntegral.integral_mono_on hr0 hcont_lhs.intervalIntegrable hint_rhs
    intro a ha
    have hL := inner_integral_lower ha.1 (lt_of_le_of_lt ha.2 hr1)
    have h1a : 0 < 1 - a := by linarith [ha.2]
    have hrew : 8 * ((2 * (1 - a))⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹) =
        4 * (1 - a)⁻¹ * ∫ b in (0 : ℝ)..a, (2 + 2 * a - a ^ 2 - 3 * b ^ 2)⁻¹ := by
      field_simp; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  exact lt_of_lt_of_le outer_integral_gt (le_trans hT1_lower h8T)

end OMA.P_mo_157915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157915.main) := by
  intro h
  have hfin : 0 < Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  have h2 := (h (ℝ × ℝ) (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) hfin).2
  have hmem : OMA.S_mo_157915.normalizedVolume (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
      OMA.P_mo_157915.sq (0, 0) ∈
      OMA.S_mo_157915.volumeValues (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    ⟨OMA.P_mo_157915.sq, (0, 0), OMA.P_mo_157915.sq_isOpen, OMA.P_mo_157915.sq_convex,
      OMA.P_mo_157915.sq_isBounded, OMA.P_mo_157915.zero_mem_sq, rfl⟩
  have hle : OMA.S_mo_157915.normalizedVolume (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
      OMA.P_mo_157915.sq (0, 0) ≤
      OMA.S_mo_157915.hyperbolicReference (Module.finrank ℝ (ℝ × ℝ)) :=
    h2.1 hmem
  have hrk : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hrk] at hle
  linarith [OMA.P_mo_157915.normalizedVolume_sq_gt, OMA.P_mo_157915.hyperbolicReference_two_lt]
