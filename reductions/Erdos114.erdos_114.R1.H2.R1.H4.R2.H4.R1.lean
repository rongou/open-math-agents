import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
import Mathlib

/-! Finite-circle reduction for degrees 16–27. The rational cell bounds
are from Zhang's verification development, Generated/FiniteCircle/Degree016–027.
All cell inequalities are checked using norm_num, without additional definitions.
The remaining geometric estimates are the four explicitly stated hypotheses. -/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

private theorem root_le_diameter (n : ℕ) (hn : 0<n) (r δ : ℝ)
    (hδ : 0≤δ) (hp : r^n≤δ) : r≤δ^(n:ℝ)⁻¹ := by
  apply le_of_pow_le_pow_left₀ (n:=n) hn.ne' (Real.rpow_nonneg hδ _)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rwa [←Real.rpow_natCast (δ^(n:ℝ)⁻¹) n,←Real.rpow_mul hδ,inv_mul_cancel₀ hn',Real.rpow_one]

private theorem cell_mass (n : ℕ) (hn : 0<n)
    (L K B a b r c δ E : ℝ)
    (hL : 0≤L) (hK : 0≤K) (ha0 : 0≤a) (ha : a≤δ) (hb : δ≤b)
    (hmax : b≤4/5) (hr : r^n≤a) (hc : 0≤c)
    (hcircle : c^2+b^2≤1)
    (hbound : (739/1000:ℝ)≤L*r+(157/25:ℝ)*B^2*(max 0 (B*c-K*b))^2)
    (henergy : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
      (157/25:ℝ)*B^2*(max 0 (B*C-K*δ))^2≤E) :
    (739/1000:ℝ)≤L*δ^(n:ℝ)⁻¹+E := by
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
    (L r a δ E : ℝ) (hL : 0≤L) (ha0 : 0≤a) (ha : a≤δ)
    (hr : r^n≤a) (hgap : (739/1000:ℝ)≤L*r) (hE : 0≤E) :
    (739/1000:ℝ)≤L*δ^(n:ℝ)⁻¹+E := by
  have hline := mul_le_mul_of_nonneg_left
    (root_le_diameter n hn r δ (ha0.trans ha) (hr.trans ha)) hL
  linarith only [hline,hgap,hE]

set_option maxHeartbeats 3000000 in
private theorem row16_mass (δ E : ℝ)
    (hl : 1/(128*(16:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(16:ℝ)⁻¹)/2)^2*(max 0 (((1-(16:ℝ)⁻¹)/2)*C-((57735027/25000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((21/25):ℝ)*δ^(16:ℝ)⁻¹+E := by
  have ha0 : ((1/32768):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((13983947/26214400000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((1/32768):ℝ) ((13983947/26214400000):ℝ) ((52213689/100000000):ℝ) ((19999997/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((13983947/26214400000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((13583947/13107200000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13983947/26214400000):ℝ) ((13583947/13107200000):ℝ) ((15609289/25000000):ℝ) ((49999973/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((13583947/13107200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((13383947/6553600000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13583947/13107200000):ℝ) ((13383947/6553600000):ℝ) ((1016927/1562500):ℝ) ((99999791/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((13383947/6553600000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((13283947/3276800000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13383947/6553600000):ℝ) ((13283947/3276800000):ℝ) ((16975459/25000000):ℝ) ((49999589/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((13283947/3276800000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((13233947/1638400000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13283947/3276800000):ℝ) ((13233947/1638400000):ℝ) ((35437439/50000000):ℝ) ((99996737/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((13233947/1638400000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((13208947/819200000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13233947/1638400000):ℝ) ((13208947/819200000):ℝ) ((14799067/20000000):ℝ) ((99986999/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((13208947/819200000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((13196447/409600000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13208947/819200000):ℝ) ((13196447/409600000):ℝ) ((77262257/100000000):ℝ) ((49974043/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((13196447/409600000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((13190197/204800000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13196447/409600000):ℝ) ((13190197/204800000):ℝ) ((3227127/4000000):ℝ) ((49896191/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((13190197/204800000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((6439/50000):ℝ)
  · exact cell_mass 16 (by norm_num) ((21/25):ℝ) ((57735027/25000000):ℝ) ((1-(16:ℝ)⁻¹)/2)
      ((13190197/204800000):ℝ) ((6439/50000):ℝ) ((10530951/12500000):ℝ) ((49583659/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((6439/50000):ℝ)≤δ := le_of_not_ge hb8
  exact tail_mass 16 (by norm_num) ((21/25):ℝ) ((739/840):ℝ) ((6439/50000):ℝ) δ E
    (by norm_num) (by norm_num) ha9 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row17_mass (δ E : ℝ)
    (hl : 1/(128*(17:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(17:ℝ)⁻¹)/2)^2*(max 0 (((1-(17:ℝ)⁻¹)/2)*C-((47609523/20000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(17:ℝ)⁻¹+E := by
  have ha0 : ((1/36992):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((4308023/2959360000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((1/36992):ℝ) ((4308023/2959360000):ℝ) ((53862657/100000000):ℝ) ((49999947/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((4308023/2959360000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((4268023/1479680000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4308023/2959360000):ℝ) ((4268023/1479680000):ℝ) ((68096119/100000000):ℝ) ((3124987/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((4268023/1479680000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((4248023/739840000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4268023/1479680000):ℝ) ((4248023/739840000):ℝ) ((70891097/100000000):ℝ) ((99998351/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((4248023/739840000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((4238023/369920000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4248023/739840000):ℝ) ((4238023/369920000):ℝ) ((73820903/100000000):ℝ) ((99993437/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((4238023/369920000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((4233023/184960000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4238023/369920000):ℝ) ((4233023/184960000):ℝ) ((615059/800000):ℝ) ((99973807/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((4233023/184960000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((4230523/92480000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4233023/184960000):ℝ) ((4230523/92480000):ℝ) ((1251193/1562500):ℝ) ((99895313/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((4230523/92480000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((4229273/46240000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4230523/92480000):ℝ) ((4229273/46240000):ℝ) ((10425739/12500000):ℝ) ((49790421/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((4229273/46240000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((4229023/36992000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4229273/46240000):ℝ) ((4229023/36992000):ℝ) ((86875423/100000000):ℝ) ((99344367/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((4229023/36992000):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((12686569/92480000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((4229023/36992000):ℝ) ((12686569/92480000):ℝ) ((88022969/100000000):ℝ) ((99054589/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((12686569/92480000):ℝ)≤δ := le_of_not_ge hb8
  by_cases hb9 : δ≤((54974299/369920000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((12686569/92480000):ℝ) ((54974299/369920000):ℝ) ((88971871/100000000):ℝ) ((3090299/3125000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha9 hb9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha10 : ((54974299/369920000):ℝ)≤δ := le_of_not_ge hb9
  by_cases hb10 : δ≤((29601161/184960000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((54974299/369920000):ℝ) ((29601161/184960000):ℝ) ((44695847/50000000):ℝ) ((49355519/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha10 hb10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha11 : ((29601161/184960000):ℝ)≤δ := le_of_not_ge hb10
  by_cases hb11 : δ≤((122632667/739840000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((29601161/184960000):ℝ) ((122632667/739840000):ℝ) ((89782161/100000000):ℝ) ((19723337/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha11 hb11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha12 : ((122632667/739840000):ℝ)≤δ := le_of_not_ge hb11
  by_cases hb12 : δ≤((12686069/73984000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((122632667/739840000):ℝ) ((12686069/73984000):ℝ) ((89967649/100000000):ℝ) ((49259463/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha12 hb12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha13 : ((12686069/73984000):ℝ)≤δ := le_of_not_ge hb12
  by_cases hb13 : δ≤((257949403/1479680000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((12686069/73984000):ℝ) ((257949403/1479680000):ℝ) ((45073607/50000000):ℝ) ((98468767/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha13 hb13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha14 : ((257949403/1479680000):ℝ)≤δ := le_of_not_ge hb13
  by_cases hb14 : δ≤((131088713/739840000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((257949403/1479680000):ℝ) ((131088713/739840000):ℝ) ((45117447/50000000):ℝ) ((12302219/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha14 hb14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha15 : ((131088713/739840000):ℝ)≤δ := le_of_not_ge hb14
  by_cases hb15 : δ≤((266405449/1479680000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((131088713/739840000):ℝ) ((266405449/1479680000):ℝ) ((90321231/100000000):ℝ) ((98365881/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha15 hb15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha16 : ((266405449/1479680000):ℝ)≤δ := le_of_not_ge hb15
  by_cases hb16 : δ≤((1829/10000):ℝ)
  · exact cell_mass 17 (by norm_num) ((49/60):ℝ) ((47609523/20000000):ℝ) ((1-(17:ℝ)⁻¹)/2)
      ((266405449/1479680000):ℝ) ((1829/10000):ℝ) ((90406269/100000000):ℝ) ((1536143/1562500):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha16 hb16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha17 : ((1829/10000):ℝ)≤δ := le_of_not_ge hb16
  exact tail_mass 17 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((1829/10000):ℝ) δ E
    (by norm_num) (by norm_num) ha17 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row18_mass (δ E : ℝ)
    (hl : 1/(128*(18:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(18:ℝ)⁻¹)/2)^2*(max 0 (((1-(18:ℝ)⁻¹)/2)*C-((9797959/4000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(18:ℝ)⁻¹+E := by
  have ha0 : ((1/41472):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((861827/165888000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((1/41472):ℝ) ((861827/165888000):ℝ) ((13848351/25000000):ℝ) ((1999973/2000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((861827/165888000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((286609/27648000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((861827/165888000):ℝ) ((286609/27648000):ℝ) ((18665051/25000000):ℝ) ((49997313/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((286609/27648000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((858827/41472000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((286609/27648000):ℝ) ((858827/41472000):ℝ) ((77581291/100000000):ℝ) ((19995711/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((858827/41472000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((286109/6912000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((858827/41472000):ℝ) ((286109/6912000):ℝ) ((4031093/5000000):ℝ) ((99914293/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((286109/6912000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((858077/10368000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((286109/6912000):ℝ) ((858077/10368000):ℝ) ((83784301/100000000):ℝ) ((99656933/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((858077/10368000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((2573981/20736000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((858077/10368000):ℝ) ((2573981/20736000):ℝ) ((87072199/100000000):ℝ) ((99226583/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((2573981/20736000):ℝ)≤δ := le_of_not_ge hb5
  by_cases hb6 : δ≤((6005789/41472000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((2573981/20736000):ℝ) ((6005789/41472000):ℝ) ((1781107/2000000):ℝ) ((98945867/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha6 hb6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha7 : ((6005789/41472000):ℝ)≤δ := le_of_not_ge hb6
  by_cases hb7 : δ≤((2573881/16588800):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((6005789/41472000):ℝ) ((2573881/16588800):ℝ) ((89821151/100000000):ℝ) ((9878897/10000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha7 hb7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha8 : ((2573881/16588800):ℝ)≤δ := le_of_not_ge hb7
  by_cases hb8 : δ≤((331/2000):ℝ)
  · exact cell_mass 18 (by norm_num) ((49/60):ℝ) ((9797959/4000000):ℝ) ((1-(18:ℝ)⁻¹)/2)
      ((2573881/16588800):ℝ) ((331/2000):ℝ) ((45083017/50000000):ℝ) ((98620979/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha8 hb8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha9 : ((331/2000):ℝ)≤δ := le_of_not_ge hb8
  exact tail_mass 18 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((331/2000):ℝ) δ E
    (by norm_num) (by norm_num) ha9 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row19_mass (δ E : ℝ)
    (hl : 1/(128*(19:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(19:ℝ)⁻¹)/2)^2*(max 0 (((1-(19:ℝ)⁻¹)/2)*C-((62915287/25000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(19:ℝ)⁻¹+E := by
  have ha0 : ((1/46208):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((21672219/2310400000):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((1/46208):ℝ) ((21672219/2310400000):ℝ) ((56818343/100000000):ℝ) ((249989/250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((21672219/2310400000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((21647219/1155200000):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((21672219/2310400000):ℝ) ((21647219/1155200000):ℝ) ((39106103/50000000):ℝ) ((99982441/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((21647219/1155200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((21634719/577600000):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((21647219/1155200000):ℝ) ((21634719/577600000):ℝ) ((10139157/12500000):ℝ) ((49964913/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((21634719/577600000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((21628469/288800000):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((21634719/577600000):ℝ) ((21628469/288800000):ℝ) ((16824893/20000000):ℝ) ((99719173/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((21628469/288800000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((64879157/577600000):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((21628469/288800000):ℝ) ((64879157/577600000):ℝ) ((87248787/100000000):ℝ) ((99367147/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((64879157/577600000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((468/3125):ℝ)
  · exact cell_mass 19 (by norm_num) ((49/60):ℝ) ((62915287/25000000):ℝ) ((1-(19:ℝ)⁻¹)/2)
      ((64879157/577600000):ℝ) ((468/3125):ℝ) ((5570641/6250000):ℝ) ((98872237/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((468/3125):ℝ)≤δ := le_of_not_ge hb5
  exact tail_mass 19 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((468/3125):ℝ) δ E
    (by norm_num) (by norm_num) ha6 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row20_mass (δ E : ℝ)
    (hl : 1/(128*(20:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(20:ℝ)⁻¹)/2)^2*(max 0 (((1-(20:ℝ)⁻¹)/2)*C-((25819889/10000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(20:ℝ)⁻¹+E := by
  have ha0 : ((1/51200):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((869203/102400000):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((1/51200):ℝ) ((869203/102400000):ℝ) ((5814823/10000000):ℝ) ((99996397/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((869203/102400000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((868203/51200000):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((869203/102400000):ℝ) ((868203/51200000):ℝ) ((1575691/2000000):ℝ) ((99985621/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((868203/51200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((867703/25600000):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((868203/51200000):ℝ) ((867703/25600000):ℝ) ((81558187/100000000):ℝ) ((99942541/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((867703/25600000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((867453/12800000):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((867703/25600000):ℝ) ((867453/12800000):ℝ) ((42215949/50000000):ℝ) ((49885049/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((867453/12800000):ℝ)≤δ := le_of_not_ge hb3
  by_cases hb4 : δ≤((2602109/25600000):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((867453/12800000):ℝ) ((2602109/25600000):ℝ) ((87408123/100000000):ℝ) ((49741037/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha4 hb4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha5 : ((2602109/25600000):ℝ)≤δ := le_of_not_ge hb4
  by_cases hb5 : δ≤((847/6250):ℝ)
  · exact cell_mass 20 (by norm_num) ((49/60):ℝ) ((25819889/10000000):ℝ) ((1-(20:ℝ)⁻¹)/2)
      ((2602109/25600000):ℝ) ((847/6250):ℝ) ((89197827/100000000):ℝ) ((99077461/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha5 hb5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha6 : ((847/6250):ℝ)≤δ := le_of_not_ge hb5
  exact tail_mass 20 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((847/6250):ℝ) δ E
    (by norm_num) (by norm_num) ha6 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row21_mass (δ E : ℝ)
    (hl : 1/(128*(21:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(21:ℝ)⁻¹)/2)^2*(max 0 (((1-(21:ℝ)⁻¹)/2)*C-((66143783/25000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(21:ℝ)⁻¹+E := by
  have ha0 : ((1/56448):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((3093401/201600000):ℝ)
  · exact cell_mass 21 (by norm_num) ((49/60):ℝ) ((66143783/25000000):ℝ) ((1-(21:ℝ)⁻¹)/2)
      ((1/56448):ℝ) ((3093401/201600000):ℝ) ((59392419/100000000):ℝ) ((99988227/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((3093401/201600000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((7213769/235200000):ℝ)
  · exact cell_mass 21 (by norm_num) ((49/60):ℝ) ((66143783/25000000):ℝ) ((1-(21:ℝ)⁻¹)/2)
      ((3093401/201600000):ℝ) ((7213769/235200000):ℝ) ((40981369/50000000):ℝ) ((49976477/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((7213769/235200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((21635057/352800000):ℝ)
  · exact cell_mass 21 (by norm_num) ((49/60):ℝ) ((66143783/25000000):ℝ) ((1-(21:ℝ)⁻¹)/2)
      ((7213769/235200000):ℝ) ((21635057/352800000):ℝ) ((84710897/100000000):ℝ) ((6238237/6250000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((21635057/352800000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((12263/100000):ℝ)
  · exact cell_mass 21 (by norm_num) ((49/60):ℝ) ((66143783/25000000):ℝ) ((1-(21:ℝ)⁻¹)/2)
      ((21635057/352800000):ℝ) ((12263/100000):ℝ) ((43776201/50000000):ℝ) ((19849049/20000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((12263/100000):ℝ)≤δ := le_of_not_ge hb3
  exact tail_mass 21 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((12263/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha4 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row22_mass (δ E : ℝ)
    (hl : 1/(128*(22:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(22:ℝ)⁻¹)/2)^2*(max 0 (((1-(22:ℝ)⁻¹)/2)*C-((270801281/100000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(22:ℝ)⁻¹+E := by
  have ha0 : ((1/61952):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((21505667/1548800000):ℝ)
  · exact cell_mass 22 (by norm_num) ((49/60):ℝ) ((270801281/100000000):ℝ) ((1-(22:ℝ)⁻¹)/2)
      ((1/61952):ℝ) ((21505667/1548800000):ℝ) ((15139771/25000000):ℝ) ((99990359/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((21505667/1548800000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((21493167/774400000):ℝ)
  · exact cell_mass 22 (by norm_num) ((49/60):ℝ) ((270801281/100000000):ℝ) ((1-(22:ℝ)⁻¹)/2)
      ((21505667/1548800000):ℝ) ((21493167/774400000):ℝ) ((20583101/25000000):ℝ) ((24990369/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((21493167/774400000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((21486917/387200000):ℝ)
  · exact cell_mass 22 (by norm_num) ((49/60):ℝ) ((270801281/100000000):ℝ) ((1-(22:ℝ)⁻¹)/2)
      ((21493167/774400000):ℝ) ((21486917/387200000):ℝ) ((84965477/100000000):ℝ) ((99845907/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((21486917/387200000):ℝ)≤δ := le_of_not_ge hb2
  by_cases hb3 : δ≤((11097/100000):ℝ)
  · exact cell_mass 22 (by norm_num) ((49/60):ℝ) ((270801281/100000000):ℝ) ((1-(22:ℝ)⁻¹)/2)
      ((21486917/387200000):ℝ) ((11097/100000):ℝ) ((87683917/100000000):ℝ) ((795059/800000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha3 hb3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha4 : ((11097/100000):ℝ)≤δ := le_of_not_ge hb3
  exact tail_mass 22 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((11097/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha4 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row23_mass (δ E : ℝ)
    (hl : 1/(128*(23:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(23:ℝ)⁻¹)/2)^2*(max 0 (((1-(23:ℝ)⁻¹)/2)*C-((276887463/100000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(23:ℝ)⁻¹+E := by
  have ha0 : ((1/67712):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((21258247/846400000):ℝ)
  · exact cell_mass 23 (by norm_num) ((49/60):ℝ) ((276887463/100000000):ℝ) ((1-(23:ℝ)⁻¹)/2)
      ((1/67712):ℝ) ((21258247/846400000):ℝ) ((61655391/100000000):ℝ) ((49984227/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((21258247/846400000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((21251997/423200000):ℝ)
  · exact cell_mass 23 (by norm_num) ((49/60):ℝ) ((276887463/100000000):ℝ) ((1-(23:ℝ)⁻¹)/2)
      ((21258247/846400000):ℝ) ((21251997/423200000):ℝ) ((21299661/25000000):ℝ) ((99873831/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((21251997/423200000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((5021/50000):ℝ)
  · exact cell_mass 23 (by norm_num) ((49/60):ℝ) ((276887463/100000000):ℝ) ((1-(23:ℝ)⁻¹)/2)
      ((21251997/423200000):ℝ) ((5021/50000):ℝ) ((87804221/100000000):ℝ) ((99494513/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((5021/50000):ℝ)≤δ := le_of_not_ge hb2
  exact tail_mass 23 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((5021/50000):ℝ) δ E
    (by norm_num) (by norm_num) ha3 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row24_mass (δ E : ℝ)
    (hl : 1/(128*(24:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(24:ℝ)⁻¹)/2)^2*(max 0 (((1-(24:ℝ)⁻¹)/2)*C-((282842713/100000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(24:ℝ)⁻¹+E := by
  have ha0 : ((1/73728):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((6981941/307200000):ℝ)
  · exact cell_mass 24 (by norm_num) ((49/60):ℝ) ((282842713/100000000):ℝ) ((1-(24:ℝ)⁻¹)/2)
      ((1/73728):ℝ) ((6981941/307200000):ℝ) ((1958989/3125000):ℝ) ((99974169/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((6981941/307200000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((20939573/460800000):ℝ)
  · exact cell_mass 24 (by norm_num) ((49/60):ℝ) ((282842713/100000000):ℝ) ((1-(24:ℝ)⁻¹)/2)
      ((6981941/307200000):ℝ) ((20939573/460800000):ℝ) ((2669151/3125000):ℝ) ((49948349/50000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((20939573/460800000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((9087/100000):ℝ)
  · exact cell_mass 24 (by norm_num) ((49/60):ℝ) ((282842713/100000000):ℝ) ((1-(24:ℝ)⁻¹)/2)
      ((20939573/460800000):ℝ) ((9087/100000):ℝ) ((43957263/50000000):ℝ) ((24896569/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((9087/100000):ℝ)≤δ := le_of_not_ge hb2
  exact tail_mass 24 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((9087/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha3 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row25_mass (δ E : ℝ)
    (hl : 1/(128*(25:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(25:ℝ)⁻¹)/2)^2*(max 0 (((1-(25:ℝ)⁻¹)/2)*C-((57735027/20000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(25:ℝ)⁻¹+E := by
  have ha0 : ((1/80000):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((32907/1600000):ℝ)
  · exact cell_mass 25 (by norm_num) ((49/60):ℝ) ((57735027/20000000):ℝ) ((1-(25:ℝ)⁻¹)/2)
      ((1/80000):ℝ) ((32907/1600000):ℝ) ((63661431/100000000):ℝ) ((99978847/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((32907/1600000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((32897/800000):ℝ)
  · exact cell_mass 25 (by norm_num) ((49/60):ℝ) ((57735027/20000000):ℝ) ((1-(25:ℝ)⁻¹)/2)
      ((32907/1600000):ℝ) ((32897/800000):ℝ) ((2140261/2500000):ℝ) ((12489427/12500000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((32897/800000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((8223/100000):ℝ)
  · exact cell_mass 25 (by norm_num) ((49/60):ℝ) ((57735027/20000000):ℝ) ((1-(25:ℝ)⁻¹)/2)
      ((32897/800000):ℝ) ((8223/100000):ℝ) ((88016207/100000000):ℝ) ((99661337/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((8223/100000):ℝ)≤δ := le_of_not_ge hb2
  exact tail_mass 25 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((8223/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha3 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row26_mass (δ E : ℝ)
    (hl : 1/(128*(26:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(26:ℝ)⁻¹)/2)^2*(max 0 (((1-(26:ℝ)⁻¹)/2)*C-((294392029/100000000):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(26:ℝ)⁻¹+E := by
  have ha0 : ((1/86528):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((20129839/1081600000):ℝ)
  · exact cell_mass 26 (by norm_num) ((49/60):ℝ) ((294392029/100000000):ℝ) ((1-(26:ℝ)⁻¹)/2)
      ((1/86528):ℝ) ((20129839/1081600000):ℝ) ((64581683/100000000):ℝ) ((99982679/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((20129839/1081600000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((20123589/540800000):ℝ)
  · exact cell_mass 26 (by norm_num) ((49/60):ℝ) ((294392029/100000000):ℝ) ((1-(26:ℝ)⁻¹)/2)
      ((20129839/1081600000):ℝ) ((20123589/540800000):ℝ) ((85793193/100000000):ℝ) ((99930743/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((20123589/540800000):ℝ)≤δ := le_of_not_ge hb1
  by_cases hb2 : δ≤((7441/100000):ℝ)
  · exact cell_mass 26 (by norm_num) ((49/60):ℝ) ((294392029/100000000):ℝ) ((1-(26:ℝ)⁻¹)/2)
      ((20123589/540800000):ℝ) ((7441/100000):ℝ) ((17622021/20000000):ℝ) ((99722773/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha2 hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha3 : ((7441/100000):ℝ)≤δ := le_of_not_ge hb2
  exact tail_mass 26 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((7441/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha3 (by norm_num) (by norm_num) hE

set_option maxHeartbeats 3000000 in
private theorem row27_mass (δ E : ℝ)
    (hl : 1/(128*(27:ℝ)^2)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
       (157/25:ℝ)*((1-(27:ℝ)⁻¹)/2)^2*(max 0 (((1-(27:ℝ)⁻¹)/2)*C-((3):ℝ)*δ))^2≤E) :
    (739/1000:ℝ)≤((49/60):ℝ)*δ^(27:ℝ)⁻¹+E := by
  have ha0 : ((1/93312):ℝ)≤δ := by
    convert hl using 1 <;> norm_num
  by_cases hb0 : δ≤((19636553/583200000):ℝ)
  · exact cell_mass 27 (by norm_num) ((49/60):ℝ) ((3):ℝ) ((1-(27:ℝ)⁻¹)/2)
      ((1/93312):ℝ) ((19636553/583200000):ℝ) ((65452801/100000000):ℝ) ((99943299/100000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha0 hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha1 : ((19636553/583200000):ℝ)≤δ := le_of_not_ge hb0
  by_cases hb1 : δ≤((6733/100000):ℝ)
  · exact cell_mass 27 (by norm_num) ((49/60):ℝ) ((3):ℝ) ((1-(27:ℝ)⁻¹)/2)
      ((19636553/583200000):ℝ) ((6733/100000):ℝ) ((551231/625000):ℝ) ((24943269/25000000):ℝ) δ E
      (by norm_num) (by norm_num) (by norm_num) ha1 hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he
  have ha2 : ((6733/100000):ℝ)≤δ := le_of_not_ge hb1
  exact tail_mass 27 (by norm_num) ((49/60):ℝ) ((2217/2450):ℝ) ((6733/100000):ℝ) δ E
    (by norm_num) (by norm_num) ha2 (by norm_num) (by norm_num) hE

private theorem numericRows (n : ℕ) (hn : 16≤n) (hh : n≤27) :
    ∃ K : ℝ, 0≤K ∧ (n:ℝ)/3≤K^2 ∧
      ∀ δ E : ℝ, 1/(128*(n:ℝ)^2)≤δ → 0≤E →
      (∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
        (157/25:ℝ)*((1-(n:ℝ)⁻¹)/2)^2*(max 0 (((1-(n:ℝ)⁻¹)/2)*C-K*δ))^2≤E) →
      (739/1000:ℝ)≤(if n = 16 then (21/25:ℝ) else 49/60)*δ^(n:ℝ)⁻¹+E := by
  interval_cases n
  · refine ⟨((57735027/25000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_pos (show 16 = 16 from by decide), Nat.cast_ofNat, ↓reduceIte] using row16_mass
  · refine ⟨((47609523/20000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 17 ≠ 16 from by decide), Nat.cast_ofNat] using row17_mass
  · refine ⟨((9797959/4000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 18 ≠ 16 from by decide), Nat.cast_ofNat] using row18_mass
  · refine ⟨((62915287/25000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 19 ≠ 16 from by decide), Nat.cast_ofNat] using row19_mass
  · refine ⟨((25819889/10000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 20 ≠ 16 from by decide), Nat.cast_ofNat] using row20_mass
  · refine ⟨((66143783/25000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 21 ≠ 16 from by decide), Nat.cast_ofNat] using row21_mass
  · refine ⟨((270801281/100000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 22 ≠ 16 from by decide), Nat.cast_ofNat] using row22_mass
  · refine ⟨((276887463/100000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 23 ≠ 16 from by decide), Nat.cast_ofNat] using row23_mass
  · refine ⟨((282842713/100000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 24 ≠ 16 from by decide), Nat.cast_ofNat] using row24_mass
  · refine ⟨((57735027/20000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 25 ≠ 16 from by decide), Nat.cast_ofNat] using row25_mass
  · refine ⟨((294392029/100000000):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 26 ≠ 16 from by decide), Nat.cast_ofNat] using row26_mass
  · refine ⟨((3):ℝ), by norm_num, by norm_num, ?_⟩
    simpa only [if_neg (show 27 ≠ 16 from by decide), Nat.cast_ofNat] using row27_mass

/-- Degrees 8–15: special geometric estimates. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Small half-diameter: normalized collinear line bound implies comparison. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 16 then (21/25:ℝ) else 49/60) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    Metric.diam (p.eval '' {z | p.derivative.IsRoot z})/2 ≤ 1/(128*(n:ℝ)^2) →
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Möbius mass budget and first exterior coefficient bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 16 then (21/25:ℝ) else 49/60) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    Erdos114.lemniscateLength (X ^ n - 1) ≤ Erdos114.lemniscateLength p →
    ∀ δ K : ℝ, δ = Metric.diam (p.eval '' {z | p.derivative.IsRoot z})/2 →
      0 ≤ K → (n:ℝ)/3 ≤ K^2 →
      ∃ E : ℝ, 0≤E ∧ (if n = 16 then (21/25:ℝ) else 49/60) * δ^(n:ℝ)⁻¹ + E < 739/1000 ∧
        ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
          (157/25:ℝ)*((1-(n:ℝ)⁻¹)/2)^2*(max 0 (((1-(n:ℝ)⁻¹)/2)*C-K*δ))^2≤E

/-- Peeled and derivative descent: normalized collinear line deficit. -/
def H4 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 16 then (21/25:ℝ) else 49/60) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2.H4 := by
  intro h1 h2 h3 h4 n hn hh p hp hd hu ht
  by_cases hsmall : n≤15
  · exact h1 n hn hsmall p hp hd hu ht
  have hn16 : 16≤n := by omega
  have hline := h4 n hn16 hh
  let δ := Metric.diam (p.eval '' {z | p.derivative.IsRoot z})/2
  by_cases hs : δ ≤ 1/(128*(n:ℝ)^2)
  · exact h2 n hn16 hh hline p hp hd hu ht hs
  obtain ⟨K,hK,hKs,hmass⟩ := numericRows n hn16 hh
  by_contra hbad
  obtain ⟨E,hE,hbudget,henergy⟩ := h3 n hn16 hh hline p hp hd hu ht
    (le_of_lt (lt_of_not_ge hbad)) δ K rfl hK hKs
  have hlow := hmass δ E (le_of_not_ge hs) hE henergy
  linarith only [hlow,hbudget]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1
