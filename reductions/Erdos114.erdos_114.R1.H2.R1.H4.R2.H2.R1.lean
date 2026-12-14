import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Bornology
open scoped ENNReal

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1

/-! Quartic split using the short-arc cutoff and coefficient-mass inequality
from Zhang, QuarticSmallDiameter, QuarticImprovedCutoff and QuarticBetaCertificate. -/

def H1 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → (p.coeff (p.natDegree - 1) = 0) →
    (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < diam (({v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v})) → diam (({v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v})) ≤ 32/625 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X^4-1)

def H2 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → (p.coeff (p.natDegree - 1) = 0) →
    (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    Erdos114.lemniscateLength p ≠ ⊤ ∧
    (Erdos114.lemniscateLength p).toReal +
      (9 * Real.pi / 32) * ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2)^2 / 128‖^2 +
      (29/20 : ℝ) * (diam (({v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v})) / 2)^((4 : ℝ)⁻¹) ≤ (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1/4 : ℝ)) / Real.Gamma (3/8 : ℝ)^2)

def H3 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → (p.coeff (p.natDegree - 1) = 0) →
    (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    diam (({v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v})) / 2 ≤ (1/15 : ℝ) →
    (73/200 : ℝ) ≤ ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2)^2 / 128‖

def H4 : Prop :=
    Erdos114.lemniscateLength (X^4-1) ≠ ⊤ ∧
    (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1/4 : ℝ)) / Real.Gamma (3/8 : ℝ)^2) - (Erdos114.lemniscateLength (X^4-1)).toReal < 139/200

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring


theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    Erdos114.lemniscateLength (p.comp (X + C a)) = Erdos114.lemniscateLength p := by
  have hset : Erdos114.lemniscate (p.comp (X + C a)) =
      (fun z : ℂ => z + a) ⁻¹' Erdos114.lemniscate p := by
    ext z
    simp [Erdos114.lemniscate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp [dist_eq_norm]
  have hs : Function.Surjective (fun z : ℂ => z + a) := by
    intro w
    exact ⟨w-a, sub_add_cancel w a⟩
  unfold Erdos114.lemniscateLength
  rw [hset, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2.H2 := by
  intro hsm hmass hcoeff hgap p hp hd hcv htwo
  let a : ℂ := -p.nextCoeff / p.natDegree
  let q := p.comp (X + C a)
  have hq : q.Monic := monic_comp_translate p hp a
  have hdq : q.natDegree = 4 := (natDegree_comp_translate p a).trans hd
  have hcq : (q.coeff (q.natDegree - 1) = 0) := by
    rw [← nextCoeff_of_natDegree_pos (by omega)]
    dsimp only [q]
    rw [nextCoeff_comp_translate p hp]
    dsimp only [a]
    rw [hd]
    norm_num <;> ring
  have hlq := length_comp_translate p a
  change Erdos114.lemniscateLength q = _ at hlq
  have he (z : ℂ) : q.eval z = p.eval (z+a) := by simp [q, eval_comp]
  have hcrit (z : ℂ) : q.derivative.IsRoot z ↔ p.derivative.IsRoot (z+a) := by
    unfold IsRoot
    simp [q, derivative_comp, eval_comp]
  have hcvq (z : ℂ) (hz : q.derivative.IsRoot z) : ‖q.eval z‖ = 1 := by
    rw [he]
    exact hcv _ ((hcrit z).mp hz)
  obtain ⟨x,y,hx,hy,hxy⟩ := htwo
  have hxq := (hcrit (x-a)).mpr (by simpa using hx)
  have hyq := (hcrit (y-a)).mpr (by simpa using hy)
  have hxv : p.eval x ∈ ({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v}) := ⟨x-a,hxq,by rw [he,sub_add_cancel]⟩
  have hyv : p.eval y ∈ ({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v}) := ⟨y-a,hyq,by rw [he,sub_add_cancel]⟩
  have hb : IsBounded (({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v})) := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    rintro v ⟨z,hz,rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, hcvq z hz]
  have hpos : 0 < diam (({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v})) :=
    (dist_pos.mpr hxy).trans_le (dist_le_diam_of_mem hb hxv hyv)
  rw [← hlq]
  by_cases hs : diam (({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v})) ≤ 32/625
  · exact hsm q hq hdq hcq hcvq hpos hs
  obtain ⟨hfin,Hmass⟩ := hmass q hq hdq hcq hcvq
  let δ := diam (({v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v})) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hδ0 _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  change _ + _ + (29/20 : ℝ) * t ≤ (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1/4 : ℝ)) / Real.Gamma (3/8 : ℝ)^2) at Hmass
  have HE0 : 0 ≤ (9 * Real.pi / 32) *
      ‖3 * q.coeff 0 / 8 - 7 * (q.coeff 2)^2 / 128‖^2 := by positivity
  apply (ENNReal.toReal_le_toReal hfin hgap.1).mp
  by_cases hlarge : (1/15 : ℝ) ≤ δ
  · have hmin : (139/275 : ℝ) < t := by
      apply lt_of_pow_lt_pow_left₀ 4 ht
      rw [ht4]
      exact lt_of_lt_of_le (by norm_num) hlarge
    linarith [hgap.2]
  · have Hcoeff := hcoeff q hq hdq hcq hcvq (le_of_not_ge hlarge)
    have hpi : (314 / 100 : ℝ) ≤ Real.pi := by
      convert! Real.pi_gt_d2.le using 1 <;> norm_num
    have HE : (47 / 400 : ℝ) < (9 * Real.pi / 32) *
        ‖3 * q.coeff 0 / 8 - 7 * (q.coeff 2)^2 / 128‖^2 := by
      calc
        (47 / 400 : ℝ) < (9 * (314 / 100) / 32) * (73 / 200)^2 := by norm_num
        _ ≤ _ := by gcongr
    have htmin : (2/5 : ℝ) ≤ t := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) ht
      rw [ht4]
      dsimp [δ]
      linarith
    linarith [hgap.2]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1
