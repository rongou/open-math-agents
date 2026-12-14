import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

private lemma cell (a b r c δ E : ℝ)
    (ha : 0 ≤ a) (hlo : a ≤ δ) (hhi : δ ≤ b)
    (hb : b ≤ 4/5) (hr : 0 ≤ r) (hroot : r^8 ≤ a)
    (hc : 0 ≤ c) (hc2 : c^2+b^2 ≤ 1)
    (hnum : (72713/158900:ℝ) ≤ (55847/113500:ℝ)*r +
      (157/25:ℝ)*((1-(8:ℝ)⁻¹)/2)^2*(max 0 (((1-(8:ℝ)⁻¹)/2)*c-(1459/1000:ℝ)*b))^2)
    (he : (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(8:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(8:ℝ)⁻¹)/2)*C-(1459/1000:ℝ)*δ))^2 ≤ E)) :
    (72713/158900:ℝ) ≤ (55847/113500:ℝ)*δ^(8:ℝ)⁻¹+E := by
  have hd0 : 0 ≤ δ := ha.trans hlo
  have hb0 : 0 ≤ b := hd0.trans hhi
  have hr' : r ≤ δ^(8:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (Real.rpow_nonneg hd0 _)
    rw [show (δ ^ (8:ℝ)⁻¹) ^ (8:ℕ) = δ from Real.rpow_inv_natCast_pow hd0 (by decide : (8:ℕ) ≠ 0)]
    exact hroot.trans hlo
  have hs : δ^2 ≤ b^2 := pow_le_pow_left₀ hd0 hhi 2
  have hE := he c hc (by linarith only [hc2,hs]) (hhi.trans hb)
  have hmax : max 0 (((1-(8:ℝ)⁻¹)/2)*c-(1459/1000:ℝ)*b) ≤
      max 0 (((1-(8:ℝ)⁻¹)/2)*c-(1459/1000:ℝ)*δ) := by
    apply max_le_max le_rfl
    norm_num at *
    linarith
  have hp := pow_le_pow_left₀ (le_max_left _ _) hmax 2
  have hprod := mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (157/25:ℝ)*((1-(8:ℝ)⁻¹)/2)^2)
  have hrm := mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 55847/113500)
  linarith only [hnum, hE, hprod, hrm]

private theorem cover (δ E : ℝ) (hlo : (1/400:ℝ) ≤ δ) (hhi : δ ≤ 3/25)
    (he : (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(8:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(8:ℝ)⁻¹)/2)*C-(1459/1000:ℝ)*δ))^2 ≤ E)) :
    (72713/158900:ℝ) ≤ (55847/113500:ℝ)*δ^(8:ℝ)⁻¹+E := by
  by_cases h0 : δ ≤ (303/102400:ℝ)
  · exact cell (1/400) (303/102400) (1182177/2500000) (49999781/50000000) δ E (by norm_num) hlo h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h1 : δ ≤ (7/2048:ℝ)
  · exact cell (303/102400) (7/2048) (48293961/100000000) (19999883/20000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h2 : δ ≤ (111/25600:ℝ)
  · exact cell (7/2048) (111/25600) (9834471/20000000) (99999059/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h3 : δ ≤ (79/12800:ℝ)
  · exact cell (111/25600) (79/12800) (25328261/50000000) (19999619/20000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h2)) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h4 : δ ≤ (63/6400:ℝ)
  · exact cell (79/12800) (63/6400) (52942219/100000000) (49997577/50000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h3)) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h5 : δ ≤ (11/640:ℝ)
  · exact cell (63/6400) (11/640) (28061771/50000000) (24996307/25000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h4)) h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h6 : δ ≤ (51/1600:ℝ)
  · exact cell (11/640) (51/1600) (60172989/100000000) (49974593/50000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h5)) h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h7 : δ ≤ (49/800:ℝ)
  · exact cell (51/1600) (49/800) (65002681/100000000) (19962449/20000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h6)) h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h8 : δ ≤ (29/320:ℝ)
  · exact cell (49/800) (29/320) (14106467/20000000) (24897127/25000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h7)) h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h9 : δ ≤ (337/3200:ℝ)
  · exact cell (29/320) (337/3200) (74072329/100000000) (99443917/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h8)) h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h10 : δ ≤ (721/6400:ℝ)
  · exact cell (337/3200) (721/6400) (75476193/100000000) (49681701/50000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h9)) h10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h11 : δ ≤ (1489/12800:ℝ)
  · exact cell (721/6400) (1489/12800) (19028713/25000000) (99321083/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h10)) h11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h12 : δ ≤ (121/1024:ℝ)
  · exact cell (1489/12800) (121/1024) (38210313/50000000) (6206213/6250000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h11)) h12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  by_cases h13 : δ ≤ (6097/51200:ℝ)
  · exact cell (121/1024) (6097/51200) (76570357/100000000) (99288441/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h12)) h13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he
  exact cell (6097/51200) (3/25) (76644461/100000000) (99277389/100000000) δ E (by norm_num) (le_of_lt (lt_of_not_ge h13)) hhi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) he

/-- Short-arc comparison, up to the left endpoint of Zhang's closed middle interval. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) →
    
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ 1/400 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 8 - 1)

/-- Selected circle mass budget at a maximizer on the closed middle interval. -/
def H2 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    (∀ q : ℂ[X], q.Monic → q.natDegree = 8 → Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 →
    (1/400:ℝ) ≤ δ → δ ≤ 3/25 →
    ∃ E : ℝ, (55847/113500:ℝ)*δ^(8:ℝ)⁻¹+E < 72713/158900 ∧ (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ) * ((1-(8:ℝ)⁻¹)/2)^2 *
        (max 0 (((1-(8:ℝ)⁻¹)/2)*C-(1459/1000:ℝ)*δ))^2 ≤ E)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1.H3 := by
  intro hs hm p hp hd hmax hu hpos hhi
  by_cases h : Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ (1/400:ℝ)
  · exact hs p hp hd hu hpos h
  obtain ⟨E, hbudget, hgeom⟩ := hm p hp hd hmax hu _ rfl (le_of_lt (lt_of_not_ge h)) hhi
  have hcover := cover _ E (le_of_lt (lt_of_not_ge h)) hhi hgeom
  exact False.elim ((not_lt_of_ge hcover) hbudget)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1
