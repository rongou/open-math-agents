import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

private lemma cell (a b r c δ E : ℝ)
    (ha : 0 ≤ a) (hlo : a ≤ δ) (hhi : δ ≤ b)
    (hb : b ≤ 4/5) (hr : 0 ≤ r) (hroot : r^9 ≤ a)
    (hc : 0 ≤ c) (hc2 : c^2+b^2 ≤ 1)
    (hnum : (1459/3050:ℝ) ≤ (164/305:ℝ)*r +
      (157/25:ℝ)*((1-(9:ℝ)⁻¹)/2)^2*(max 0 (((1-(9:ℝ)⁻¹)/2)*c-(391/250:ℝ)*b))^2)
    (he : (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(9:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(9:ℝ)⁻¹)/2)*C-(391/250:ℝ)*δ))^2 ≤ E)) :
    (1459/3050:ℝ) ≤ (164/305:ℝ)*δ^(9:ℝ)⁻¹+E := by
  have hd0 : 0 ≤ δ := ha.trans hlo
  have hb0 : 0 ≤ b := hd0.trans hhi
  have hr' : r ≤ δ^(9:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (Real.rpow_nonneg hd0 _)
    rw [show (δ ^ (9:ℝ)⁻¹) ^ (9:ℕ) = δ from Real.rpow_inv_natCast_pow hd0 (by decide : (9:ℕ) ≠ 0)]
    exact hroot.trans hlo
  have hs : δ^2 ≤ b^2 := pow_le_pow_left₀ hd0 hhi 2
  have hE := he c hc (by linarith only [hc2,hs]) (hhi.trans hb)
  have hmax : max 0 (((1-(9:ℝ)⁻¹)/2)*c-(391/250:ℝ)*b) ≤
      max 0 (((1-(9:ℝ)⁻¹)/2)*c-(391/250:ℝ)*δ) := by
    apply max_le_max le_rfl
    norm_num at *
    linarith
  have hp := pow_le_pow_left₀ (le_max_left _ _) hmax 2
  have hprod := mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (157/25:ℝ)*((1-(9:ℝ)⁻¹)/2)^2)
  have hrm := mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 164/305)
  linarith only [hnum, hE, hprod, hrm]

private theorem cover (δ E : ℝ) (hlo : (1/1700:ℝ) ≤ δ) (hhi : δ ≤ 1/6)
    (he : (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(9:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(9:ℝ)⁻¹)/2)*C-(391/250:ℝ)*δ))^2 ≤ E)) :
    (1459/3050:ℝ) ≤ (164/305:ℝ)*δ^(9:ℝ)⁻¹+E := by
  by_cases h0 : δ ≤ (2383/2611200:ℝ)
  · exact cell (1/1700) (2383/2611200) (43758379/100000000) (49999979/50000000) δ E (by norm_num) hlo h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h1 : δ ≤ (19/15360:ℝ)
  · exact cell (2383/2611200) (19/15360) (45946641/100000000) (99999923/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h2 : δ ≤ (1231/652800:ℝ)
  · exact cell (19/15360) (1231/652800) (47525769/100000000) (49999911/50000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h3 : δ ≤ (1039/326400:ℝ)
  · exact cell (1231/652800) (1039/326400) (6225659/12500000) (99999493/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h2)) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h4 : δ ≤ (943/163200:ℝ)
  · exact cell (1039/326400) (943/163200) (10557731/20000000) (9999833/10000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h3)) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h5 : δ ≤ (179/16320:ℝ)
  · exact cell (943/163200) (179/16320) (28202017/50000000) (781203/781250) δ E (by norm_num) (le_of_lt (lt_of_not_ge h4)) h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h6 : δ ≤ (871/40800:ℝ)
  · exact cell (179/16320) (871/40800) (7570891/12500000) (9997721/10000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h5)) h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h7 : δ ≤ (859/20400:ℝ)
  · exact cell (871/40800) (859/20400) (32609423/50000000) (99911307/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h6)) h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h8 : δ ≤ (853/10200:ℝ)
  · exact cell (859/20400) (853/10200) (70331753/100000000) (24912427/25000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h7)) h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h9 : δ ≤ (851/6800:ℝ)
  · exact cell (853/10200) (851/6800) (75903357/100000000) (4960691/5000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h8)) h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h10 : δ ≤ (5953/40800:ℝ)
  · exact cell (851/6800) (5953/40800) (39690211/50000000) (98929833/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h9)) h10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h11 : δ ≤ (4251/27200:ℝ)
  · exact cell (5953/40800) (4251/27200) (40372861/50000000) (24692793/25000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h10)) h11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h12 : δ ≤ (26353/163200:ℝ)
  · exact cell (4251/27200) (26353/163200) (81364657/100000000) (24671913/25000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h11)) h12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h13 : δ ≤ (17851/108800:ℝ)
  · exact cell (26353/163200) (17851/108800) (81660533/100000000) (98644841/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h12)) h13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  exact cell (17851/108800) (1/6) (40902657/50000000) (98601329/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h13)) hhi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he

/-- Short-arc comparison, up to the left endpoint of Zhang's closed middle interval. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 9 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) →
    
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ 1/1700 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 9 - 1)

/-- Selected circle mass budget at a maximizer on the closed middle interval. -/
def H2 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 9 →
    (∀ q : ℂ[X], q.Monic → q.natDegree = 9 → Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 →
    (1/1700:ℝ) ≤ δ → δ ≤ 1/6 →
    ∃ E : ℝ, (164/305:ℝ)*δ^(9:ℝ)⁻¹+E < 1459/3050 ∧ (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(9:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(9:ℝ)⁻¹)/2)*C-(391/250:ℝ)*δ))^2 ≤ E)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1.H4 := by
  intro hs hm p hp hd hmax hu hpos hhi
  by_cases h : Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ (1/1700:ℝ)
  · exact hs p hp hd hu hpos h
  obtain ⟨E, hbudget, hgeom⟩ := hm p hp hd hmax hu _ rfl (le_of_lt (lt_of_not_ge h)) hhi
  have hcover := cover _ E (le_of_lt (lt_of_not_ge h)) hhi hgeom
  exact False.elim ((not_lt_of_ge hcover) hbudget)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1
