import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1
import Mathlib

/-!
# Degrees 8 to 15 of the unit-critical-value case of Erdős 114

This step reduces `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H1` to three analytic
statements about a length maximizer, following Teng Zhang, arXiv:2611.12830, Sections 10 to 13,
and proves the whole finite diameter cover of those sections here.

Notation: `δ` is half the diameter of the critical values, `B = (1 - 1/n)/2`, and the chord
weight with slope `κ` is `W_κ(C, δ) = (157/25) B² max(0, B C - κ δ)²`.

* `H1`: in each degree `8 ≤ n ≤ 15` a length maximizer exists, with every critical value on the
  unit circle (Eremenko–Hayman, *On the length of lemniscates*, Lemmas 4 and 5).
* `H2`: lower regime. A maximizer with `δ ≤ D_n` is no longer than `zⁿ - 1`. Here
  `D_8 = 3/25` and `D_9 = 1/6` (Zhang's octic and nonic diameter intervals),
  `D_10 = 1/4401`, `D_11 = 2/15609` and `D_n = 1/(128 n²)` for `12 ≤ n ≤ 15`
  (short-arc cutoffs).
* `H3`: upper regime in degrees 8 and 9. A maximizer with `δ ≥ 7/12` (octic) or `δ ≥ 9/25`
  (nonic, since `(89/100)⁹ < 9/25`) is no longer than `zⁿ - 1`.
* `H4`: exterior-coefficient budget. For a maximizer at least as long as `zⁿ - 1` with `δ` in the
  remaining range there is `E ≥ 0` with `ℓ_n δ^(1/n) + E < g_n` and `W_{κ_n}(C, δ) ≤ E` for every
  admissible chord parameter `C`. This combines Zhang's universal Möbius bound and gap, the
  collinear line bound, and the selected (degrees 8 to 10) or stationary (degrees 11 to 15)
  first exterior coefficient energy, after division by the positive factor `A`.

The constants `ℓ_n, κ_n, g_n` and the diameter cells are exactly Zhang's certificates
`octicLaurentCells` (with `l = 512105/1046016`, `K = 53/100`, `gap = 72713/158900`),
`nonicShiftedCells` (`164/305`, `28/25`, `1459/3050`) and `FiniteCircle.row10` to `row15`.
`main` re-proves every cell with `norm_num`: on each interval `[a, b]` of half-diameters with
`r^n ≤ a` and `c² + b² ≤ 1` one has `g_n ≤ ℓ_n r + W_{κ_n}(c, b)`, and in degrees 10 to 15 a tail
root `t` with `tⁿ ≤ a` and `g_n ≤ ℓ_n t` covers all larger half-diameters. Hence `H4` is
impossible, every maximizer is no longer than the model, and so is every input polynomial.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1

open Polynomial MeasureTheory

private theorem root_le_diameter (n : ℕ) (hn : 0<n) (r δ : ℝ)
    (hδ : 0≤δ) (hp : r^n≤δ) : r≤δ^(n:ℝ)⁻¹ := by
  apply le_of_pow_le_pow_left₀ (n:=n) hn.ne' (Real.rpow_nonneg hδ _)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rwa [←Real.rpow_natCast (δ^(n:ℝ)⁻¹) n,←Real.rpow_mul hδ,inv_mul_cancel₀ hn',Real.rpow_one]

private theorem cell_mass (n : ℕ) (hn : 0<n)
    (G L K B a b r c δ E : ℝ)
    (hL : 0≤L) (hK : 0≤K) (ha0 : 0≤a) (ha : a≤δ) (hb : δ≤b)
    (hmax : b≤4/5) (hr : r^n≤a) (hc : 0≤c)
    (hcircle : c^2+b^2≤1)
    (hbound : G≤L*r+(157/25:ℝ)*B^2*(max 0 (B*c-K*b))^2)
    (henergy : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
      (157/25:ℝ)*B^2*(max 0 (B*C-K*δ))^2≤E) :
    G≤L*δ^(n:ℝ)⁻¹+E := by
  have hδ0 : 0≤δ := ha0.trans ha
  have hsq := pow_le_pow_left₀ hδ0 hb 2
  have hs := henergy c hc (by linarith only [hcircle,hsq]) (hb.trans hmax)
  have hamp : max 0 (B*c-K*b) ≤ max 0 (B*c-K*δ) :=
    max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hK) _)
  have hweight := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left _ _) hamp 2)
    (show 0≤(157/25:ℝ)*B^2 by positivity)
  have hline := mul_le_mul_of_nonneg_left
    (root_le_diameter n hn r δ hδ0 (hr.trans ha)) hL
  linarith only [hs,hbound,hweight,hline]

private theorem tail_mass (n : ℕ) (hn : 0<n)
    (G L r a δ E : ℝ) (hL : 0≤L) (ha0 : 0≤a) (ha : a≤δ)
    (hr : r^n≤a) (hgap : G≤L*r) (hE : 0≤E) :
    G≤L*δ^(n:ℝ)⁻¹+E := by
  have hline := mul_le_mul_of_nonneg_left
    (root_le_diameter n hn r δ (ha0.trans ha) (hr.trans ha)) hL
  linarith only [hline,hgap,hE]

set_option maxHeartbeats 4000000 in
private theorem row8_mass (δ E : ℝ)
    (hl : ((3/25):ℝ)≤δ)
    (hh : δ≤((7/12):ℝ)) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(8:ℝ)⁻¹)/2)^2*(max 0 (((1-(8:ℝ)⁻¹)/2)*C-((53/100):ℝ)*δ))^2≤E) :
    ((72713/158900):ℝ)≤((512105/1046016):ℝ)*δ^(8:ℝ)⁻¹+E := by
  have ha0 : ((3/25):ℝ)≤δ := hl
  by_cases hb0 : δ≤((283/1200):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((3/25):ℝ) ((283/1200):ℝ) ((76718067/100000000):ℝ) ((97179351/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((283/1200):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((211/600):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((283/1200):ℝ) ((211/600):ℝ) ((41739347/50000000):ℝ) ((5850783/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((211/600):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((983/2400):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((211/600):ℝ) ((983/2400):ℝ) ((43876947/50000000):ℝ) ((9122727/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((983/2400):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((187/400):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((983/2400):ℝ) ((187/400):ℝ) ((11180283/12500000):ℝ) ((88399307/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((187/400):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((2383/4800):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((187/400):ℝ) ((2383/4800):ℝ) ((90933247/100000000):ℝ) ((17361211/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((2383/4800):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((1261/2400):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((2383/4800):ℝ) ((1261/2400):ℝ) ((45809479/50000000):ℝ) ((42542253/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((1261/2400):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((887/1600):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((1261/2400):ℝ) ((887/1600):ℝ) ((46135261/50000000):ℝ) ((832267/1000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((887/1600):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((5461/9600):ℝ)
  · exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((887/1600):ℝ) ((5461/9600):ℝ) ((23222847/25000000):ℝ) ((64253/78125):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((5461/9600):ℝ)≤δ := le_of_not_ge hb7
  exact cell_mass 8 (by norm_num) ((72713/158900):ℝ) ((512105/1046016):ℝ) ((53/100):ℝ) ((1-(8:ℝ)⁻¹)/2)
      ((5461/9600):ℝ) ((7/12):ℝ) ((18638249/20000000):ℝ) ((40611643/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 (hh.trans (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he

set_option maxHeartbeats 4000000 in
private theorem row9_mass (δ E : ℝ)
    (hl : ((1/6):ℝ)≤δ)
    (hh : δ≤((9/25):ℝ)) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(9:ℝ)⁻¹)/2)^2*(max 0 (((1-(9:ℝ)⁻¹)/2)*C-((28/25):ℝ)*δ))^2≤E) :
    ((1459/3050):ℝ)≤((164/305):ℝ)*δ^(9:ℝ)⁻¹+E := by
  have ha0 : ((1/6):ℝ)≤δ := hl
  by_cases hb0 : δ≤((43/200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1/6):ℝ) ((43/200):ℝ) ((81948073/100000000):ℝ) ((24415351/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((43/200):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((287/1200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((43/200):ℝ) ((287/1200):ℝ) ((8429979/10000000):ℝ) ((24274463/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((287/1200):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((79/300):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((287/1200):ℝ) ((79/300):ℝ) ((42651739/50000000):ℝ) ((9647049/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((79/300):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((661/2400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((79/300):ℝ) ((661/2400):ℝ) ((43110371/50000000):ℝ) ((19226499/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((661/2400):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((23/80):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((661/2400):ℝ) ((23/80):ℝ) ((4332581/5000000):ℝ) ((95778063/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((23/80):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((1409/4800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((23/80):ℝ) ((1409/4800):ℝ) ((87066011/100000000):ℝ) ((95594627/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((1409/4800):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((719/2400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1409/4800):ℝ) ((719/2400):ℝ) ((87267431/100000000):ℝ) ((95407013/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((719/2400):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((489/1600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((719/2400):ℝ) ((489/1600):ℝ) ((218663/250000):ℝ) ((23803799/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((489/1600):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((2963/9600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((489/1600):ℝ) ((2963/9600):ℝ) ((43829727/50000000):ℝ) ((95117703/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((2963/9600):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((187/600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((2963/9600):ℝ) ((187/600):ℝ) ((10969413/12500000):ℝ) ((1900383/2000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((187/600):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((6013/19200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((187/600):ℝ) ((6013/19200):ℝ) ((3514013/4000000):ℝ) ((47484737/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((6013/19200):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((1007/3200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((6013/19200):ℝ) ((1007/3200):ℝ) ((10987191/12500000):ℝ) ((94919533/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((1007/3200):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((6071/19200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1007/3200):ℝ) ((6071/19200):ℝ) ((8794453/10000000):ℝ) ((23717331/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((6071/19200):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((61/192):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((6071/19200):ℝ) ((61/192):ℝ) ((87991331/100000000):ℝ) ((94818849/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((61/192):ℝ)≤δ := le_of_not_ge hb13
  by_cases hb14 : δ≤((2043/6400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((61/192):ℝ) ((2043/6400):ℝ) ((44018967/50000000):ℝ) ((18953621/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha14 hb14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha15 : ((2043/6400):ℝ)≤δ := le_of_not_ge hb14
  by_cases hb15 : δ≤((3079/9600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((2043/6400):ℝ) ((3079/9600):ℝ) ((88084341/100000000):ℝ) ((47358547/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha15 hb15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha16 : ((3079/9600):ℝ)≤δ := le_of_not_ge hb15
  by_cases hb16 : δ≤((823/2560):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((3079/9600):ℝ) ((823/2560):ℝ) ((11016319/12500000):ℝ) ((2959109/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha16 hb16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha17 : ((823/2560):ℝ)≤δ := le_of_not_ge hb16
  by_cases hb17 : δ≤((6187/19200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((823/2560):ℝ) ((6187/19200):ℝ) ((44076793/50000000):ℝ) ((47332907/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha17 hb17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha18 : ((6187/19200):ℝ)≤δ := le_of_not_ge hb17
  by_cases hb18 : δ≤((12403/38400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((6187/19200):ℝ) ((12403/38400):ℝ) ((88176571/100000000):ℝ) ((47320037/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha18 hb18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha19 : ((12403/38400):ℝ)≤δ := le_of_not_ge hb18
  by_cases hb19 : δ≤((259/800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((12403/38400):ℝ) ((259/800):ℝ) ((88199509/100000000):ℝ) ((47307133/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha19 hb19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha20 : ((259/800):ℝ)≤δ := le_of_not_ge hb19
  by_cases hb20 : δ≤((12461/38400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((259/800):ℝ) ((12461/38400):ℝ) ((88222399/100000000):ℝ) ((9458839/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha20 hb20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha21 : ((12461/38400):ℝ)≤δ := le_of_not_ge hb20
  by_cases hb21 : δ≤((1249/3840):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((12461/38400):ℝ) ((1249/3840):ℝ) ((88245241/100000000):ℝ) ((5910153/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha21 hb21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha22 : ((1249/3840):ℝ)≤δ := le_of_not_ge hb21
  by_cases hb22 : δ≤((4173/12800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1249/3840):ℝ) ((4173/12800):ℝ) ((22067009/25000000):ℝ) ((47268219/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha22 hb22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha23 : ((4173/12800):ℝ)≤δ := le_of_not_ge hb22
  by_cases hb23 : δ≤((3137/9600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((4173/12800):ℝ) ((3137/9600):ℝ) ((17658157/20000000):ℝ) ((2362759/2500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha23 hb23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha24 : ((3137/9600):ℝ)≤δ := le_of_not_ge hb23
  by_cases hb24 : δ≤((12577/38400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((3137/9600):ℝ) ((12577/38400):ℝ) ((44156743/50000000):ℝ) ((18896843/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha24 hb24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha25 : ((12577/38400):ℝ)≤δ := le_of_not_ge hb24
  by_cases hb25 : δ≤((25183/76800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((12577/38400):ℝ) ((25183/76800):ℝ) ((88336141/100000000):ℝ) ((94471117/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha25 hb25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha26 : ((25183/76800):ℝ)≤δ := le_of_not_ge hb25
  by_cases hb26 : δ≤((2101/6400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((25183/76800):ℝ) ((2101/6400):ℝ) ((88347451/100000000):ℝ) ((47229001/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha26 hb26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha27 : ((2101/6400):ℝ)≤δ := le_of_not_ge hb26
  by_cases hb27 : δ≤((25241/76800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((2101/6400):ℝ) ((25241/76800):ℝ) ((70687/80000):ℝ) ((9444487/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha27 hb27
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha28 : ((25241/76800):ℝ)≤δ := le_of_not_ge hb27
  by_cases hb28 : δ≤((2527/7680):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((25241/76800):ℝ) ((2527/7680):ℝ) ((88370037/100000000):ℝ) ((94431721/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha28 hb28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha29 : ((2527/7680):ℝ)≤δ := le_of_not_ge hb28
  by_cases hb29 : δ≤((8433/25600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((2527/7680):ℝ) ((8433/25600):ℝ) ((690479/781250):ℝ) ((23604639/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha29 hb29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha30 : ((8433/25600):ℝ)≤δ := le_of_not_ge hb29
  by_cases hb30 : δ≤((1583/4800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((8433/25600):ℝ) ((1583/4800):ℝ) ((690567/781250):ℝ) ((94405373/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha30 hb30
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha31 : ((1583/4800):ℝ)≤δ := le_of_not_ge hb30
  by_cases hb31 : δ≤((25357/76800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1583/4800):ℝ) ((25357/76800):ℝ) ((22100957/25000000):ℝ) ((47196087/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha31 hb31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha32 : ((25357/76800):ℝ)≤δ := le_of_not_ge hb31
  by_cases hb32 : δ≤((4231/12800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((25357/76800):ℝ) ((4231/12800):ℝ) ((88415069/100000000):ℝ) ((94378957/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha32 hb32
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha33 : ((4231/12800):ℝ)≤δ := le_of_not_ge hb32
  by_cases hb33 : δ≤((6361/19200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((4231/12800):ℝ) ((6361/19200):ℝ) ((88426299/100000000):ℝ) ((94352473/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha33 hb33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha34 : ((6361/19200):ℝ)≤δ := le_of_not_ge hb33
  by_cases hb34 : δ≤((12751/38400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((6361/19200):ℝ) ((12751/38400):ℝ) ((22112181/25000000):ℝ) ((94325921/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha34 hb34
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha35 : ((12751/38400):ℝ)≤δ := le_of_not_ge hb34
  by_cases hb35 : δ≤((213/640):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((12751/38400):ℝ) ((213/640):ℝ) ((1382361/1562500):ℝ) ((47149651/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha35 hb35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha36 : ((213/640):ℝ)≤δ := le_of_not_ge hb35
  by_cases hb36 : δ≤((12809/38400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((213/640):ℝ) ((12809/38400):ℝ) ((44246719/50000000):ℝ) ((47136307/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha36 hb36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha37 : ((12809/38400):ℝ)≤δ := le_of_not_ge hb36
  by_cases hb37 : δ≤((6419/19200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((12809/38400):ℝ) ((6419/19200):ℝ) ((88515727/100000000):ℝ) ((47122929/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha37 hb37
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha38 : ((6419/19200):ℝ)≤δ := le_of_not_ge hb37
  by_cases hb38 : δ≤((4289/12800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((6419/19200):ℝ) ((4289/12800):ℝ) ((22134493/25000000):ℝ) ((47109517/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha38 hb38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha39 : ((4289/12800):ℝ)≤δ := le_of_not_ge hb38
  by_cases hb39 : δ≤((403/1200):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((4289/12800):ℝ) ((403/1200):ℝ) ((22140043/25000000):ℝ) ((47096071/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha39 hb39
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha40 : ((403/1200):ℝ)≤δ := le_of_not_ge hb39
  by_cases hb40 : δ≤((517/1536):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((403/1200):ℝ) ((517/1536):ℝ) ((88582327/100000000):ℝ) ((47082591/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha40 hb40
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha41 : ((517/1536):ℝ)≤δ := le_of_not_ge hb40
  by_cases hb41 : δ≤((2159/6400):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((517/1536):ℝ) ((2159/6400):ℝ) ((88604439/100000000):ℝ) ((94138153/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha41 hb41
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha42 : ((2159/6400):ℝ)≤δ := le_of_not_ge hb41
  by_cases hb42 : δ≤((3253/9600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((2159/6400):ℝ) ((3253/9600):ℝ) ((44313253/50000000):ℝ) ((9408389/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha42 hb42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha43 : ((3253/9600):ℝ)≤δ := le_of_not_ge hb42
  by_cases hb43 : δ≤((1307/3840):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((3253/9600):ℝ) ((1307/3840):ℝ) ((88670509/100000000):ℝ) ((47014677/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha43 hb43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha44 : ((1307/3840):ℝ)≤δ := le_of_not_ge hb43
  by_cases hb44 : δ≤((547/1600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1307/3840):ℝ) ((547/1600):ℝ) ((44357169/50000000):ℝ) ((93974543/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha44 hb44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha45 : ((547/1600):ℝ)≤δ := le_of_not_ge hb44
  by_cases hb45 : δ≤((3311/9600):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((547/1600):ℝ) ((3311/9600):ℝ) ((44378997/50000000):ℝ) ((2933253/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha45 hb45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha46 : ((3311/9600):ℝ)≤δ := le_of_not_ge hb45
  by_cases hb46 : δ≤((167/480):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((3311/9600):ℝ) ((167/480):ℝ) ((17768959/20000000):ℝ) ((46876273/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha46 hb46
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha47 : ((167/480):ℝ)≤δ := le_of_not_ge hb46
  by_cases hb47 : δ≤((1699/4800):ℝ)
  · exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((167/480):ℝ) ((1699/4800):ℝ) ((88930923/100000000):ℝ) ((93526119/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha47 hb47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha48 : ((1699/4800):ℝ)≤δ := le_of_not_ge hb47
  exact cell_mass 9 (by norm_num) ((1459/3050):ℝ) ((164/305):ℝ) ((28/25):ℝ) ((1-(9:ℝ)⁻¹)/2)
      ((1699/4800):ℝ) ((9/25):ℝ) ((89101203/100000000):ℝ) ((9329523/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha48 (hh.trans (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he

set_option maxHeartbeats 4000000 in
private theorem row10_mass (δ E : ℝ)
    (hl : ((1/4401):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(10:ℝ)⁻¹)/2)^2*(max 0 (((1-(10:ℝ)⁻¹)/2)*C-((166102379/100000000):ℝ)*δ))^2≤E) :
    ((2437/4860):ℝ)≤((841/1458):ℝ)*δ^(10:ℝ)⁻¹+E := by
  have ha0 : ((1/4401):ℝ)≤δ := hl
  by_cases hb0 : δ≤((2423693/1126656000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((1/4401):ℝ) ((2423693/1126656000):ℝ) ((43216029/100000000):ℝ) ((12499971/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((2423693/1126656000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((255077/62592000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((2423693/1126656000):ℝ) ((255077/62592000):ℝ) ((5410889/10000000):ℝ) ((99999169/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((255077/62592000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((2231693/281664000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((255077/62592000):ℝ) ((2231693/281664000):ℝ) ((57678671/100000000):ℝ) ((99996861/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((2231693/281664000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((733231/46944000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((2231693/281664000):ℝ) ((733231/46944000):ℝ) ((7705491/12500000):ℝ) ((99987801/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((733231/46944000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((2183693/70416000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((733231/46944000):ℝ) ((2183693/70416000):ℝ) ((2638919/4000000):ℝ) ((99951903/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((2183693/70416000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((725231/11736000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((2183693/70416000):ℝ) ((725231/11736000):ℝ) ((17664121/25000000):ℝ) ((99808883/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((725231/11736000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((2171693/17604000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((725231/11736000):ℝ) ((2171693/17604000):ℝ) ((15139991/20000000):ℝ) ((99236153/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((2171693/17604000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((723631/4694400):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((2171693/17604000):ℝ) ((723631/4694400):ℝ) ((3244731/4000000):ℝ) ((98804781/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((723631/4694400):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((6511079/35208000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((723631/4694400):ℝ) ((6511079/35208000):ℝ) ((82945667/100000000):ℝ) ((19655027/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((6511079/35208000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((9404003/46944000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((6511079/35208000):ℝ) ((9404003/46944000):ℝ) ((4223487/5000000):ℝ) ((97972973/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((9404003/46944000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((58591711/281664000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((9404003/46944000):ℝ) ((58591711/281664000):ℝ) ((85147767/100000000):ℝ) ((97812459/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((58591711/281664000):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((2652247/12518400):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((58591711/281664000):ℝ) ((2652247/12518400):ℝ) ((42734683/50000000):ℝ) ((97729831/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((2652247/12518400):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((15189851/70416000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((2652247/12518400):ℝ) ((15189851/70416000):ℝ) ((85626169/100000000):ℝ) ((6102851/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((15189851/70416000):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((123686501/563328000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((15189851/70416000):ℝ) ((123686501/563328000):ℝ) ((85780429/100000000):ℝ) ((97559811/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((123686501/563328000):ℝ)≤δ := le_of_not_ge hb13
  by_cases hb14 : δ≤((20975699/93888000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((123686501/563328000):ℝ) ((20975699/93888000):ℝ) ((10741529/12500000):ℝ) ((24368103/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha14 hb14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha15 : ((20975699/93888000):ℝ)≤δ := le_of_not_ge hb14
  by_cases hb15 : δ≤((253876081/1126656000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((20975699/93888000):ℝ) ((253876081/1126656000):ℝ) ((4304083/5000000):ℝ) ((6089257/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha15 hb15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha16 : ((253876081/1126656000):ℝ)≤δ := le_of_not_ge hb15
  by_cases hb16 : δ≤((128021887/563328000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((253876081/1126656000):ℝ) ((128021887/563328000):ℝ) ((86155507/100000000):ℝ) ((97383413/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha16 hb16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha17 : ((128021887/563328000):ℝ)≤δ := le_of_not_ge hb16
  by_cases hb17 : δ≤((28690163/125184000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((128021887/563328000):ℝ) ((28690163/125184000):ℝ) ((86228789/100000000):ℝ) ((97338313/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha17 hb17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha18 : ((28690163/125184000):ℝ)≤δ := le_of_not_ge hb17
  by_cases hb18 : δ≤((6509479/28166400):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((28690163/125184000):ℝ) ((6509479/28166400):ℝ) ((43150757/50000000):ℝ) ((97292811/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha18 hb18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha19 : ((6509479/28166400):ℝ)≤δ := le_of_not_ge hb18
  by_cases hb19 : δ≤((262546853/1126656000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((6509479/28166400):ℝ) ((262546853/1126656000):ℝ) ((86373693/100000000):ℝ) ((97246907/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha19 hb19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha20 : ((262546853/1126656000):ℝ)≤δ := le_of_not_ge hb19
  by_cases hb20 : δ≤((44119091/187776000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((262546853/1126656000):ℝ) ((44119091/187776000):ℝ) ((21611333/25000000):ℝ) ((97200601/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha20 hb20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha21 : ((44119091/187776000):ℝ)≤δ := le_of_not_ge hb20
  by_cases hb21 : δ≤((266882239/1126656000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((44119091/187776000):ℝ) ((266882239/1126656000):ℝ) ((86516441/100000000):ℝ) ((24288473/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha21 hb21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha22 : ((266882239/1126656000):ℝ)≤δ := le_of_not_ge hb21
  by_cases hb22 : δ≤((67262483/281664000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((266882239/1126656000):ℝ) ((67262483/281664000):ℝ) ((21646757/25000000):ℝ) ((97106779/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha22 hb22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha23 : ((67262483/281664000):ℝ)≤δ := le_of_not_ge hb22
  by_cases hb23 : δ≤((723247/3004416):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((67262483/281664000):ℝ) ((723247/3004416):ℝ) ((866571/1000000):ℝ) ((48529631/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha23 hb23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha24 : ((723247/3004416):ℝ)≤δ := le_of_not_ge hb23
  by_cases hb24 : δ≤((136692659/563328000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((723247/3004416):ℝ) ((136692659/563328000):ℝ) ((86726667/100000000):ℝ) ((4850567/5000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha24 hb24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha25 : ((136692659/563328000):ℝ)≤δ := le_of_not_ge hb24
  by_cases hb25 : δ≤((493/2000):ℝ)
  · exact cell_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((166102379/100000000):ℝ) ((1-(10:ℝ)⁻¹)/2)
      ((136692659/563328000):ℝ) ((493/2000):ℝ) ((17359147/20000000):ℝ) ((96914279/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha25 hb25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha26 : ((493/2000):ℝ)≤δ := le_of_not_ge hb25
  exact tail_mass 10 (by norm_num) ((2437/4860):ℝ) ((841/1458):ℝ) ((7311/8410):ℝ) ((493/2000):ℝ) δ E
    (by norm_num) (by norm_num) ha26 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 4000000 in
private theorem row11_mass (δ E : ℝ)
    (hl : ((2/15609):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(11:ℝ)⁻¹)/2)^2*(max 0 (((1-(11:ℝ)⁻¹)/2)*C-((21937411/12500000):ℝ)*δ))^2≤E) :
    ((94479/170000):ℝ)≤((33187/51000):ℝ)*δ^(11:ℝ)⁻¹+E := by
  have ha0 : ((2/15609):ℝ)≤δ := hl
  by_cases hb0 : δ≤((72950981/426229760000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((2/15609):ℝ) ((72950981/426229760000):ℝ) ((44274171/100000000):ℝ) ((49999999/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((72950981/426229760000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((136932943/639344640000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((72950981/426229760000):ℝ) ((136932943/639344640000):ℝ) ((2840931/6250000):ℝ) ((99999997/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((136932943/639344640000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((2908271/9687040000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((136932943/639344640000):ℝ) ((2908271/9687040000):ℝ) ((46391017/100000000):ℝ) ((19999999/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((2908271/9687040000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((75492943/159836160000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((2908271/9687040000):ℝ) ((75492943/159836160000):ℝ) ((9567481/20000000):ℝ) ((24999997/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((75492943/159836160000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((21750981/26639360000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((75492943/159836160000):ℝ) ((21750981/26639360000):ℝ) ((12462277/25000000):ℝ) ((49999983/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((21750981/26639360000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((60132943/39959040000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((21750981/26639360000):ℝ) ((60132943/39959040000):ℝ) ((26196221/50000000):ℝ) ((49999943/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((60132943/39959040000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((19190981/6659840000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((60132943/39959040000):ℝ) ((19190981/6659840000):ℝ) ((55387129/100000000):ℝ) ((3124987/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((19190981/6659840000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((56292943/9989760000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((19190981/6659840000):ℝ) ((56292943/9989760000):ℝ) ((14689181/25000000):ℝ) ((24999603/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((56292943/9989760000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((18550981/1664960000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((56292943/9989760000):ℝ) ((18550981/1664960000):ℝ) ((62450549/100000000):ℝ) ((1562403/1562500):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((18550981/1664960000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((55332943/2497440000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((18550981/1664960000):ℝ) ((55332943/2497440000):ℝ) ((66443299/100000000):ℝ) ((24993863/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((55332943/2497440000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((18390981/416240000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((55332943/2497440000):ℝ) ((18390981/416240000):ℝ) ((17681939/25000000):ℝ) ((49951171/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((18390981/416240000):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((55092943/624360000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((18390981/416240000):ℝ) ((55092943/624360000):ℝ) ((75308139/100000000):ℝ) ((24902483/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((55092943/624360000):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((165198829/1248720000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((55092943/624360000):ℝ) ((165198829/1248720000):ℝ) ((80195683/100000000):ℝ) ((19824209/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((165198829/1248720000):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((3527/20000):ℝ)
  · exact cell_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((21937411/12500000):ℝ) ((1-(11:ℝ)⁻¹)/2)
      ((165198829/1248720000):ℝ) ((3527/20000):ℝ) ((83203227/100000000):ℝ) ((6152047/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((3527/20000):ℝ)≤δ := le_of_not_ge hb13
  exact tail_mass 11 (by norm_num) ((94479/170000):ℝ) ((33187/51000):ℝ) ((3681/4310):ℝ) ((3527/20000):ℝ) δ E
    (by norm_num) (by norm_num) ha14 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 4000000 in
private theorem row12_mass (δ E : ℝ)
    (hl : ((1/18432):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(12:ℝ)⁻¹)/2)^2*(max 0 (((1-(12:ℝ)⁻¹)/2)*C-((18439089/10000000):ℝ)*δ))^2≤E) :
    ((25041/44000):ℝ)≤((731/1100):ℝ)*δ^(12:ℝ)⁻¹+E := by
  have ha0 : ((1/18432):ℝ)≤δ := hl
  by_cases hb0 : δ≤((10561163/29491200000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((1/18432):ℝ) ((10561163/29491200000):ℝ) ((22054927/50000000):ℝ) ((99999993/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((10561163/29491200000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((3253721/4915200000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((10561163/29491200000):ℝ) ((3253721/4915200000):ℝ) ((51622013/100000000):ℝ) ((49999989/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((3253721/4915200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((9361163/7372800000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((3253721/4915200000):ℝ) ((9361163/7372800000):ℝ) ((2716689/5000000):ℝ) ((99999919/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((9361163/7372800000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((1017907/409600000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((9361163/7372800000):ℝ) ((1017907/409600000):ℝ) ((28682133/50000000):ℝ) ((99999691/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((1017907/409600000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((9061163/1843200000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((1017907/409600000):ℝ) ((9061163/1843200000):ℝ) ((15166511/25000000):ℝ) ((99998791/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((9061163/1843200000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((3003721/307200000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((9061163/1843200000):ℝ) ((3003721/307200000):ℝ) ((2568587/4000000):ℝ) ((99995219/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((3003721/307200000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((8986163/460800000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((3003721/307200000):ℝ) ((8986163/460800000):ℝ) ((34000857/50000000):ℝ) ((99980983/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((8986163/460800000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((2991221/76800000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((8986163/460800000):ℝ) ((2991221/76800000):ℝ) ((72028629/100000000):ℝ) ((99924123/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((2991221/76800000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((8967413/115200000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((2991221/76800000):ℝ) ((8967413/115200000):ℝ) ((76302823/100000000):ℝ) ((99696569/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((8967413/115200000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((15563/100000):ℝ)
  · exact cell_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((18439089/10000000):ℝ) ((1-(12:ℝ)⁻¹)/2)
      ((8967413/115200000):ℝ) ((15563/100000):ℝ) ((80835331/100000000):ℝ) ((98781541/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((15563/100000):ℝ)≤δ := le_of_not_ge hb9
  exact tail_mass 12 (by norm_num) ((25041/44000):ℝ) ((731/1100):ℝ) ((1473/1720):ℝ) ((15563/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha10 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 4000000 in
private theorem row13_mass (δ E : ℝ)
    (hl : ((1/21632):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(13:ℝ)⁻¹)/2)^2*(max 0 (((1-(13:ℝ)⁻¹)/2)*C-((24109127/12500000):ℝ)*δ))^2≤E) :
    ((685131/1180000):ℝ)≤((76911/118000):ℝ)*δ^(13:ℝ)⁻¹+E := by
  have ha0 : ((1/21632):ℝ)≤δ := hl
  by_cases hb0 : δ≤((15433819/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1/21632):ℝ) ((15433819/8652800000):ℝ) ((46401393/100000000):ℝ) ((624999/625000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((15433819/8652800000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((15233819/4326400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15433819/8652800000):ℝ) ((15233819/4326400000):ℝ) ((3840987/6250000):ℝ) ((4999969/5000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((15233819/4326400000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((15133819/2163200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15233819/4326400000):ℝ) ((15133819/2163200000):ℝ) ((50591/78125):ℝ) ((6249847/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((15133819/2163200000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((15083819/1081600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15133819/2163200000):ℝ) ((15083819/1081600000):ℝ) ((8533543/12500000):ℝ) ((3999611/4000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((15083819/1081600000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((15058819/540800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15083819/1081600000):ℝ) ((15058819/540800000):ℝ) ((35994403/50000000):ℝ) ((12495153/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((15058819/540800000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((15046319/270400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15058819/540800000):ℝ) ((15046319/270400000):ℝ) ((37960831/50000000):ℝ) ((99845063/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((15046319/270400000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((15040069/135200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15046319/270400000):ℝ) ((15040069/135200000):ℝ) ((40037239/50000000):ℝ) ((49689661/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((15040069/135200000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((15038819/108160000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15040069/135200000):ℝ) ((15038819/108160000):ℝ) ((10557143/12500000):ℝ) ((99028643/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((15038819/108160000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((45113957/270400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15038819/108160000):ℝ) ((45113957/270400000):ℝ) ((42959403/50000000):ℝ) ((98598371/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((45113957/270400000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((195489647/1081600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((45113957/270400000):ℝ) ((195489647/1081600000):ℝ) ((10891489/12500000):ℝ) ((98353069/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((195489647/1081600000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((406013113/2163200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((195489647/1081600000):ℝ) ((406013113/2163200000):ℝ) ((43834953/50000000):ℝ) ((24555703/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((406013113/2163200000):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((105261733/540800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((406013113/2163200000):ℝ) ((105261733/540800000):ℝ) ((87924727/100000000):ℝ) ((98087459/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((105261733/540800000):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((857127683/4326400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((105261733/540800000):ℝ) ((857127683/4326400000):ℝ) ((44085491/50000000):ℝ) ((12252233/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((857127683/4326400000):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((436080751/2163200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((857127683/4326400000):ℝ) ((436080751/2163200000):ℝ) ((88291081/100000000):ℝ) ((97946987/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((436080751/2163200000):ℝ)≤δ := le_of_not_ge hb13
  by_cases hb14 : δ≤((1759356823/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((436080751/2163200000):ℝ) ((1759356823/8652800000):ℝ) ((353637/400000):ℝ) ((97911067/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha14 hb14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha15 : ((1759356823/8652800000):ℝ)≤δ := le_of_not_ge hb14
  by_cases hb15 : δ≤((887195321/4326400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1759356823/8652800000):ℝ) ((887195321/4326400000):ℝ) ((5529227/6250000):ℝ) ((3914993/4000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha15 hb15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha16 : ((887195321/4326400000):ℝ)≤δ := le_of_not_ge hb15
  by_cases hb16 : δ≤((1789424461/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((887195321/4326400000):ℝ) ((1789424461/8652800000):ℝ) ((17705111/20000000):ℝ) ((97838261/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha16 hb16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha17 : ((1789424461/8652800000):ℝ)≤δ := le_of_not_ge hb16
  by_cases hb17 : δ≤((3593882741/17305600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1789424461/8652800000):ℝ) ((3593882741/17305600000):ℝ) ((44291513/50000000):ℝ) ((48909929/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha17 hb17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha18 : ((3593882741/17305600000):ℝ)≤δ := le_of_not_ge hb17
  by_cases hb18 : δ≤((45111457/216320000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((3593882741/17305600000):ℝ) ((45111457/216320000):ℝ) ((17722319/20000000):ℝ) ((782411/800000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha18 hb18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha19 : ((45111457/216320000):ℝ)≤δ := le_of_not_ge hb18
  by_cases hb19 : δ≤((3623950379/17305600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((45111457/216320000):ℝ) ((3623950379/17305600000):ℝ) ((44320027/50000000):ℝ) ((97782811/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha19 hb19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha20 : ((3623950379/17305600000):ℝ)≤δ := le_of_not_ge hb19
  by_cases hb20 : δ≤((1819492099/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((3623950379/17305600000):ℝ) ((1819492099/8652800000):ℝ) ((88668403/100000000):ℝ) ((48882083/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha20 hb20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha21 : ((1819492099/8652800000):ℝ)≤δ := le_of_not_ge hb20
  by_cases hb21 : δ≤((281078309/1331200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1819492099/8652800000):ℝ) ((281078309/1331200000):ℝ) ((17739329/20000000):ℝ) ((97745441/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha21 hb21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha22 : ((281078309/1331200000):ℝ)≤δ := le_of_not_ge hb21
  by_cases hb22 : δ≤((917262959/4326400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((281078309/1331200000):ℝ) ((917262959/4326400000):ℝ) ((44362389/50000000):ℝ) ((48863317/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha22 hb22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha23 : ((917262959/4326400000):ℝ)≤δ := le_of_not_ge hb22
  by_cases hb23 : δ≤((736817131/3461120000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((917262959/4326400000):ℝ) ((736817131/3461120000):ℝ) ((17750561/20000000):ℝ) ((97707747/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha23 hb23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha24 : ((736817131/3461120000):ℝ)≤δ := le_of_not_ge hb23
  by_cases hb24 : δ≤((1849559737/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((736817131/3461120000):ℝ) ((1849559737/8652800000):ℝ) ((44390363/50000000):ℝ) ((97688779/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha24 hb24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha25 : ((1849559737/8652800000):ℝ)≤δ := le_of_not_ge hb24
  by_cases hb25 : δ≤((3714153293/17305600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1849559737/8652800000):ℝ) ((3714153293/17305600000):ℝ) ((88808543/100000000):ℝ) ((9766973/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha25 hb25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha26 : ((3714153293/17305600000):ℝ)≤δ := le_of_not_ge hb25
  by_cases hb26 : δ≤((466148389/2163200000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((3714153293/17305600000):ℝ) ((466148389/2163200000):ℝ) ((17767251/20000000):ℝ) ((488253/500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha26 hb26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha27 : ((466148389/2163200000):ℝ)≤δ := le_of_not_ge hb26
  by_cases hb27 : δ≤((3744220931/17305600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((466148389/2163200000):ℝ) ((3744220931/17305600000):ℝ) ((88863863/100000000):ℝ) ((97631389/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha27 hb27
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha28 : ((3744220931/17305600000):ℝ)≤δ := le_of_not_ge hb27
  by_cases hb28 : δ≤((15037019/69222400):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((3744220931/17305600000):ℝ) ((15037019/69222400):ℝ) ((8889137/10000000):ℝ) ((97612097/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha28 hb28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha29 : ((15037019/69222400):ℝ)≤δ := le_of_not_ge hb28
  by_cases hb29 : δ≤((3774288569/17305600000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((15037019/69222400):ℝ) ((3774288569/17305600000):ℝ) ((44459387/50000000):ℝ) ((97592723/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha29 hb29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha30 : ((3774288569/17305600000):ℝ)≤δ := le_of_not_ge hb29
  by_cases hb30 : δ≤((947330597/4326400000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((3774288569/17305600000):ℝ) ((947330597/4326400000):ℝ) ((44473039/50000000):ℝ) ((97573269/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha30 hb30
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha31 : ((947330597/4326400000):ℝ)≤δ := le_of_not_ge hb30
  by_cases hb31 : δ≤((1909695013/8652800000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((947330597/4326400000):ℝ) ((1909695013/8652800000):ℝ) ((88973281/100000000):ℝ) ((24383529/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha31 hb31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha32 : ((1909695013/8652800000):ℝ)≤δ := le_of_not_ge hb31
  by_cases hb32 : δ≤((5561/25000):ℝ)
  · exact cell_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((24109127/12500000):ℝ) ((1-(13:ℝ)⁻¹)/2)
      ((1909695013/8652800000):ℝ) ((5561/25000):ℝ) ((8902739/10000000):ℝ) ((48747319/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha32 hb32
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha33 : ((5561/25000):ℝ)≤δ := le_of_not_ge hb32
  exact tail_mass 13 (by norm_num) ((685131/1180000):ℝ) ((76911/118000):ℝ) ((7367/8270):ℝ) ((5561/25000):ℝ) δ E
    (by norm_num) (by norm_num) ha33 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 4000000 in
private theorem row14_mass (δ E : ℝ)
    (hl : ((1/25088):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(14:ℝ)⁻¹)/2)^2*(max 0 (((1-(14:ℝ)⁻¹)/2)*C-((100623059/50000000):ℝ)*δ))^2≤E) :
    ((59697/101000):ℝ)≤((2673/4040):ℝ)*δ^(14:ℝ)⁻¹+E := by
  have ha0 : ((1/25088):ℝ)≤δ := hl
  by_cases hb0 : δ≤((16259819/2508800000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((1/25088):ℝ) ((16259819/2508800000):ℝ) ((48501193/100000000):ℝ) ((99997899/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((16259819/2508800000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((16209819/1254400000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((16259819/2508800000):ℝ) ((16209819/1254400000):ℝ) ((69773299/100000000):ℝ) ((1999833/2000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((16209819/1254400000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((2312117/89600000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((16209819/1254400000):ℝ) ((2312117/89600000):ℝ) ((73298631/100000000):ℝ) ((99966699/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((2312117/89600000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((16172319/313600000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((2312117/89600000):ℝ) ((16172319/313600000):ℝ) ((19252633/25000000):ℝ) ((49933469/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((16172319/313600000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((16166069/156800000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((16172319/313600000):ℝ) ((16166069/156800000):ℝ) ((80914863/100000000):ℝ) ((994671/1000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((16166069/156800000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((48491957/313600000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((16166069/156800000):ℝ) ((48491957/313600000):ℝ) ((42509741/50000000):ℝ) ((19759449/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((48491957/313600000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((210127647/1254400000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((48491957/313600000):ℝ) ((210127647/1254400000):ℝ) ((21879249/25000000):ℝ) ((19717399/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((210127647/1254400000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((113143733/627200000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((210127647/1254400000):ℝ) ((113143733/627200000):ℝ) ((22004667/25000000):ℝ) ((3934377/4000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((113143733/627200000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((48489457/250880000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((113143733/627200000):ℝ) ((48489457/250880000):ℝ) ((88485717/100000000):ℝ) ((98114413/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((48489457/250880000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((501054389/2508800000):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((48489457/250880000):ℝ) ((501054389/2508800000):ℝ) ((44461381/50000000):ℝ) ((48992663/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((501054389/2508800000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((2577/12500):ℝ)
  · exact cell_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((100623059/50000000):ℝ) ((1-(14:ℝ)⁻¹)/2)
      ((501054389/2508800000):ℝ) ((2577/12500):ℝ) ((89131233/100000000):ℝ) ((97851829/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((2577/12500):ℝ)≤δ := le_of_not_ge hb10
  exact tail_mass 14 (by norm_num) ((59697/101000):ℝ) ((2673/4040):ℝ) ((67/75):ℝ) ((2577/12500):ℝ) δ E
    (by norm_num) (by norm_num) ha11 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 4000000 in
private theorem row15_mass (δ E : ℝ)
    (hl : ((1/28800):ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(15:ℝ)⁻¹)/2)^2*(max 0 (((1-(15:ℝ)⁻¹)/2)*C-((42426407/20000000):ℝ)*δ))^2≤E) :
    ((66339/110000):ℝ)≤((18423/27500):ℝ)*δ^(15:ℝ)⁻¹+E := by
  have ha0 : ((1/28800):ℝ)≤δ := hl
  by_cases hb0 : δ≤((149563/23040000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((1/28800):ℝ) ((149563/23040000):ℝ) ((50432113/100000000):ℝ) ((99997893/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((149563/23040000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((49721/3840000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((149563/23040000):ℝ) ((49721/3840000):ℝ) ((1786883/2500000):ℝ) ((1562369/1562500):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((49721/3840000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((148963/5760000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((49721/3840000):ℝ) ((148963/5760000):ℝ) ((935529/1250000):ℝ) ((99966553/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((148963/5760000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((49621/960000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((148963/5760000):ℝ) ((49621/960000):ℝ) ((78374911/100000000):ℝ) ((3994653/4000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((49621/960000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((148813/1440000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((49621/960000):ℝ) ((148813/1440000):ℝ) ((82077909/100000000):ℝ) ((12433073/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((148813/1440000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((49601/384000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((148813/1440000):ℝ) ((49601/384000):ℝ) ((42978893/50000000):ℝ) ((19832451/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((49601/384000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((446389/2880000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((49601/384000):ℝ) ((446389/2880000):ℝ) ((87245683/100000000):ℝ) ((49395753/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((446389/2880000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((644773/3840000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((446389/2880000):ℝ) ((644773/3840000):ℝ) ((88312341/100000000):ℝ) ((98580239/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((644773/3840000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((4017401/23040000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((644773/3840000):ℝ) ((4017401/23040000):ℝ) ((88784749/100000000):ℝ) ((24617021/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((4017401/23040000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((1041541/5760000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((4017401/23040000):ℝ) ((1041541/5760000):ℝ) ((89008369/100000000):ℝ) ((98351563/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((1041541/5760000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((8481091/46080000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((1041541/5760000):ℝ) ((8481091/46080000):ℝ) ((89224391/100000000):ℝ) ((98291661/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((8481091/46080000):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((1438309/7680000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((8481091/46080000):ℝ) ((1438309/7680000):ℝ) ((17865943/20000000):ℝ) ((4911533/5000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((1438309/7680000):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((8778617/46080000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((1438309/7680000):ℝ) ((8778617/46080000):ℝ) ((89433329/100000000):ℝ) ((1227107/1250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((8778617/46080000):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((1967333/10240000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((8778617/46080000):ℝ) ((1967333/10240000):ℝ) ((89535289/100000000):ℝ) ((98137097/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((1967333/10240000):ℝ)≤δ := le_of_not_ge hb13
  by_cases hb14 : δ≤((446369/2304000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((1967333/10240000):ℝ) ((446369/2304000):ℝ) ((44792833/50000000):ℝ) ((98105359/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha14 hb14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha15 : ((446369/2304000):ℝ)≤δ := le_of_not_ge hb14
  by_cases hb15 : δ≤((11952761/61440000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((446369/2304000):ℝ) ((11952761/61440000):ℝ) ((89635649/100000000):ℝ) ((49044693/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha15 hb15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha16 : ((11952761/61440000):ℝ)≤δ := le_of_not_ge hb15
  by_cases hb16 : δ≤((18003523/92160000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((11952761/61440000):ℝ) ((18003523/92160000):ℝ) ((17932099/20000000):ℝ) ((383099/390625):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha16 hb16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha17 : ((18003523/92160000):ℝ)≤δ := le_of_not_ge hb16
  by_cases hb17 : δ≤((36155809/184320000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((18003523/92160000):ℝ) ((36155809/184320000):ℝ) ((17937049/20000000):ℝ) ((98057233/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha17 hb17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha18 : ((36155809/184320000):ℝ)≤δ := le_of_not_ge hb17
  by_cases hb18 : δ≤((3025381/15360000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((36155809/184320000):ℝ) ((3025381/15360000):ℝ) ((897099/1000000):ℝ) ((98041053/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha18 hb18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha19 : ((3025381/15360000):ℝ)≤δ := le_of_not_ge hb18
  by_cases hb19 : δ≤((7290667/36864000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((3025381/15360000):ℝ) ((7290667/36864000):ℝ) ((4486723/5000000):ℝ) ((24506201/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha19 hb19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha20 : ((7290667/36864000):ℝ)≤δ := le_of_not_ge hb19
  by_cases hb20 : δ≤((18301049/92160000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((7290667/36864000):ℝ) ((18301049/92160000):ℝ) ((89758927/100000000):ℝ) ((49004243/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha20 hb20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha21 : ((18301049/92160000):ℝ)≤δ := le_of_not_ge hb20
  by_cases hb21 : δ≤((4083429/20480000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((18301049/92160000):ℝ) ((4083429/20480000):ℝ) ((897833/1000000):ℝ) ((97992099/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha21 hb21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha22 : ((4083429/20480000):ℝ)≤δ := le_of_not_ge hb21
  by_cases hb22 : δ≤((4612453/23040000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((4083429/20480000):ℝ) ((4612453/23040000):ℝ) ((44903791/50000000):ℝ) ((48987821/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha22 hb22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha23 : ((4612453/23040000):ℝ)≤δ := le_of_not_ge hb22
  by_cases hb23 : δ≤((37048387/184320000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((4612453/23040000):ℝ) ((37048387/184320000):ℝ) ((89831771/100000000):ℝ) ((24489779/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha23 hb23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha24 : ((37048387/184320000):ℝ)≤δ := le_of_not_ge hb23
  by_cases hb24 : δ≤((247981/1228800):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((37048387/184320000):ℝ) ((247981/1228800):ℝ) ((8985587/10000000):ℝ) ((97942521/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha24 hb24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha25 : ((247981/1228800):ℝ)≤δ := le_of_not_ge hb24
  by_cases hb25 : δ≤((37345913/184320000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((247981/1228800):ℝ) ((37345913/184320000):ℝ) ((89879879/100000000):ℝ) ((3060183/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha25 hb25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha26 : ((37345913/184320000):ℝ)≤δ := le_of_not_ge hb25
  by_cases hb26 : δ≤((9373669/46080000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((37345913/184320000):ℝ) ((9373669/46080000):ℝ) ((44951899/50000000):ℝ) ((97909123/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha26 hb26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha27 : ((9373669/46080000):ℝ)≤δ := le_of_not_ge hb26
  by_cases hb27 : δ≤((18896101/92160000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((9373669/46080000):ℝ) ((18896101/92160000):ℝ) ((22481907/25000000):ℝ) ((97875447/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha27 hb27
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha28 : ((18896101/92160000):ℝ)≤δ := le_of_not_ge hb27
  by_cases hb28 : δ≤((4133/20000):ℝ)
  · exact cell_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((42426407/20000000):ℝ) ((1-(15:ℝ)⁻¹)/2)
      ((18896101/92160000):ℝ) ((4133/20000):ℝ) ((44987513/50000000):ℝ) ((97841493/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha28 hb28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha29 : ((4133/20000):ℝ)≤δ := le_of_not_ge hb28
  exact tail_mass 15 (by norm_num) ((66339/110000):ℝ) ((18423/27500):ℝ) ((7371/8188):ℝ) ((4133/20000):ℝ) δ E
    (by norm_num) (by norm_num) ha29 (by norm_num) (by norm_num) hE

private theorem numericRows (n : ℕ) (hn : 8≤n) (hh : n≤15) (δ E : ℝ)
    (hl : (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401 else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2))≤δ)
    (h8 : n = 8 → δ ≤ 7/12) (h9 : n = 9 → δ ≤ 9/25) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
      (157/25:ℝ)*((1-(n:ℝ)⁻¹)/2)^2*(max 0 (((1-(n:ℝ)⁻¹)/2)*C-(if n = 8 then (53/100:ℝ) else if n = 9 then (28/25:ℝ) else if n = 10 then (166102379/100000000:ℝ) else if n = 11 then (21937411/12500000:ℝ) else if n = 12 then (18439089/10000000:ℝ) else if n = 13 then (24109127/12500000:ℝ) else if n = 14 then (100623059/50000000:ℝ) else (42426407/20000000:ℝ))*δ))^2≤E) :
    (if n = 8 then (72713/158900:ℝ) else if n = 9 then (1459/3050:ℝ) else if n = 10 then (2437/4860:ℝ) else if n = 11 then (94479/170000:ℝ) else if n = 12 then (25041/44000:ℝ) else if n = 13 then (685131/1180000:ℝ) else if n = 14 then (59697/101000:ℝ) else (66339/110000:ℝ))≤(if n = 8 then (512105/1046016:ℝ) else if n = 9 then (164/305:ℝ) else if n = 10 then (841/1458:ℝ) else if n = 11 then (33187/51000:ℝ) else if n = 12 then (731/1100:ℝ) else if n = 13 then (76911/118000:ℝ) else if n = 14 then (2673/4040:ℝ) else (18423/27500:ℝ))*δ^(n:ℝ)⁻¹+E := by
  interval_cases n
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row8_mass δ E (le_trans (by norm_num) hl) (h8 rfl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row9_mass δ E (le_trans (by norm_num) hl) (h9 rfl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row10_mass δ E (le_trans (by norm_num) hl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row11_mass δ E (le_trans (by norm_num) hl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row12_mass δ E (le_trans (by norm_num) hl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row13_mass δ E (le_trans (by norm_num) hl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row14_mass δ E (le_trans (by norm_num) hl) hE he
  · simp only [reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat] at hl he ⊢
    exact row15_mass δ E (le_trans (by norm_num) hl) hE he

/-- In each degree `8 ≤ n ≤ 15` some length maximizer has all critical values on the unit
circle (Eremenko–Hayman, Lemmas 4 and 5). -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) ∧
    ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1

/-- Lower regime: a maximizer whose critical half-diameter is at most `D_n` is no longer than
the model (octic and nonic diameter intervals; short-arc cutoffs for `10 ≤ n ≤ 15`). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401 else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2)) →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Upper regime in degrees 8 and 9: a maximizer whose critical half-diameter is at least
`7/12` (octic) or `9/25` (nonic) is no longer than the model. -/
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    (if n = 8 then (7/12:ℝ) else 9/25) ≤ Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Exterior-coefficient budget of a maximizer at least as long as the model, in the remaining
range of half-diameters (Zhang's line `ℓ_n`, gap `g_n` and slope `κ_n`). -/
def H4 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    Erdos114.lemniscateLength (X ^ n - 1) ≤ Erdos114.lemniscateLength p →
    ∀ δ : ℝ, δ = Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 → (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401 else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2)) ≤ δ →
    (n = 8 → δ ≤ 7/12) → (n = 9 → δ ≤ 9/25) →
      ∃ E : ℝ, 0 ≤ E ∧ (if n = 8 then (512105/1046016:ℝ) else if n = 9 then (164/305:ℝ) else if n = 10 then (841/1458:ℝ) else if n = 11 then (33187/51000:ℝ) else if n = 12 then (731/1100:ℝ) else if n = 13 then (76911/118000:ℝ) else if n = 14 then (2673/4040:ℝ) else (18423/27500:ℝ)) * δ ^ (n:ℝ)⁻¹ + E < (if n = 8 then (72713/158900:ℝ) else if n = 9 then (1459/3050:ℝ) else if n = 10 then (2437/4860:ℝ) else if n = 11 then (94479/170000:ℝ) else if n = 12 then (25041/44000:ℝ) else if n = 13 then (685131/1180000:ℝ) else if n = 14 then (59697/101000:ℝ) else (66339/110000:ℝ)) ∧
        ∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
          (157/25:ℝ) * ((1-(n:ℝ)⁻¹)/2) ^ 2 *
            (max 0 (((1-(n:ℝ)⁻¹)/2) * C - (if n = 8 then (53/100:ℝ) else if n = 9 then (28/25:ℝ) else if n = 10 then (166102379/100000000:ℝ) else if n = 11 then (21937411/12500000:ℝ) else if n = 12 then (18439089/10000000:ℝ) else if n = 13 then (24109127/12500000:ℝ) else if n = 14 then (100623059/50000000:ℝ) else (42426407/20000000:ℝ)) * δ)) ^ 2 ≤ E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H1 := by
  intro hmax hlow hhigh hbudget n hn hh p hp hd _ _
  obtain ⟨q, hq, hdq, hqmax, hqu⟩ := hmax n hn hh
  refine (hqmax p hp hd).trans ?_
  set δ := Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 with hδ
  by_cases hs : δ ≤ (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401 else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2))
  · exact hlow n hn hh q hq hdq hqmax hqu hs
  have hcut : (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401 else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2)) ≤ δ := le_of_lt (lt_of_not_ge hs)
  by_cases h89 : n ≤ 9 ∧ (if n = 8 then (7/12:ℝ) else 9/25) ≤ δ
  · exact hhigh n hn h89.1 q hq hdq hqmax hqu h89.2
  have h8 : n = 8 → δ ≤ 7/12 := by
    rintro rfl
    by_contra hc
    exact h89 ⟨by norm_num, by rw [if_pos rfl]; exact (lt_of_not_ge hc).le⟩
  have h9 : n = 9 → δ ≤ 9/25 := by
    rintro rfl
    by_contra hc
    exact h89 ⟨by norm_num, by rw [if_neg (by norm_num)]; exact (lt_of_not_ge hc).le⟩
  by_contra hbad
  obtain ⟨E, hE, hlt, hen⟩ := hbudget n hn hh q hq hdq hqmax hqu
    (le_of_lt (lt_of_not_ge hbad)) δ hδ hcut h8 h9
  have hrow := numericRows n hn hh δ E hcut h8 h9 hE hen
  linarith only [hrow, hlt]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1
