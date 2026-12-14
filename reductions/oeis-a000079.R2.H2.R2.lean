import OMAReductions.R_oeis_a000079_R2
open Function
namespace OMA.R_oeis_a000079_R2_H2_R2
private def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
private def merges (n : ℕ) : Prop :=
  ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (step^[k]) n = (step^[l]) m

private theorem odd_eq (x : ℕ) (hx : x % 2 = 1) :
    2 * (step x + 1) = 3 * (x+1) := by
  unfold step
  split_ifs <;> omega

private theorem sync (a n m : ℕ)
    (ho : ∀ i < a+2, (step^[i]) n % 2 = 1)
    (hm : 4*(m+1) = 3*(n+1)) :
    3*((step^[a]) m+1) = (step^[a+2]) n+1 := by
  have h0 : n % 2 = 1 := ho 0 (by omega)
  have h1 : step n % 2 = 1 := by simpa using ho 1 (by omega)
  have e0 := odd_eq n h0
  have e1 := odd_eq (step n) h1
  induction a generalizing n m with
  | zero =>
    change 3*(m+1) = step (step n)+1
    omega
  | succ a ih =>
    have h2 : step (step n) % 2 = 1 := ho 2 (by omega)
    have hm_odd : m % 2 = 1 := by omega
    have er := odd_eq m hm_odd
    have hm' : 4*(step m+1) = 3*(step n+1) := by omega
    have ho' : ∀ i < a+2, (step^[i]) (step n) % 2 = 1 := by
      intro i hi
      rw [← iterate_succ_apply]
      exact ho (i+1) (by omega)
    rw [iterate_succ_apply step a, show a+1+2 = (a+2)+1 by omega, iterate_succ_apply]
    exact ih (step n) (step m) ho' hm' h1 h2 e1 (odd_eq _ h2)

private theorem meet_64_46 (q : ℕ) : (step^[6]) (9*(64*q+46)+2) = (step^[6]) (64*q+46) := by
  have t0_0 : step (576*q+416) = 288*q+208 := by unfold step; split_ifs <;> omega
  have t0_1 : step (288*q+208) = 144*q+104 := by unfold step; split_ifs <;> omega
  have t0_2 : step (144*q+104) = 72*q+52 := by unfold step; split_ifs <;> omega
  have t0_3 : step (72*q+52) = 36*q+26 := by unfold step; split_ifs <;> omega
  have t0_4 : step (36*q+26) = 18*q+13 := by unfold step; split_ifs <;> omega
  have t0_5 : step (18*q+13) = 27*q+20 := by unfold step; split_ifs <;> omega
  have t1_0 : step (64*q+46) = 32*q+23 := by unfold step; split_ifs <;> omega
  have t1_1 : step (32*q+23) = 48*q+35 := by unfold step; split_ifs <;> omega
  have t1_2 : step (48*q+35) = 72*q+53 := by unfold step; split_ifs <;> omega
  have t1_3 : step (72*q+53) = 108*q+80 := by unfold step; split_ifs <;> omega
  have t1_4 : step (108*q+80) = 54*q+40 := by unfold step; split_ifs <;> omega
  have t1_5 : step (54*q+40) = 27*q+20 := by unfold step; split_ifs <;> omega
  simp only [show 9*(64*q+46)+2 = 576*q+416 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5]

private theorem meet_128_30 (q : ℕ) : (step^[7]) (9*(128*q+30)+2) = (step^[7]) (128*q+30) := by
  have t0_0 : step (1152*q+272) = 576*q+136 := by unfold step; split_ifs <;> omega
  have t0_1 : step (576*q+136) = 288*q+68 := by unfold step; split_ifs <;> omega
  have t0_2 : step (288*q+68) = 144*q+34 := by unfold step; split_ifs <;> omega
  have t0_3 : step (144*q+34) = 72*q+17 := by unfold step; split_ifs <;> omega
  have t0_4 : step (72*q+17) = 108*q+26 := by unfold step; split_ifs <;> omega
  have t0_5 : step (108*q+26) = 54*q+13 := by unfold step; split_ifs <;> omega
  have t0_6 : step (54*q+13) = 81*q+20 := by unfold step; split_ifs <;> omega
  have t1_0 : step (128*q+30) = 64*q+15 := by unfold step; split_ifs <;> omega
  have t1_1 : step (64*q+15) = 96*q+23 := by unfold step; split_ifs <;> omega
  have t1_2 : step (96*q+23) = 144*q+35 := by unfold step; split_ifs <;> omega
  have t1_3 : step (144*q+35) = 216*q+53 := by unfold step; split_ifs <;> omega
  have t1_4 : step (216*q+53) = 324*q+80 := by unfold step; split_ifs <;> omega
  have t1_5 : step (324*q+80) = 162*q+40 := by unfold step; split_ifs <;> omega
  have t1_6 : step (162*q+40) = 81*q+20 := by unfold step; split_ifs <;> omega
  simp only [show 9*(128*q+30)+2 = 1152*q+272 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6]

private theorem meet_128_59 (q : ℕ) : (step^[7]) (9*(128*q+59)+2) = (step^[7]) (128*q+59) := by
  have t0_0 : step (1152*q+533) = 1728*q+800 := by unfold step; split_ifs <;> omega
  have t0_1 : step (1728*q+800) = 864*q+400 := by unfold step; split_ifs <;> omega
  have t0_2 : step (864*q+400) = 432*q+200 := by unfold step; split_ifs <;> omega
  have t0_3 : step (432*q+200) = 216*q+100 := by unfold step; split_ifs <;> omega
  have t0_4 : step (216*q+100) = 108*q+50 := by unfold step; split_ifs <;> omega
  have t0_5 : step (108*q+50) = 54*q+25 := by unfold step; split_ifs <;> omega
  have t0_6 : step (54*q+25) = 81*q+38 := by unfold step; split_ifs <;> omega
  have t1_0 : step (128*q+59) = 192*q+89 := by unfold step; split_ifs <;> omega
  have t1_1 : step (192*q+89) = 288*q+134 := by unfold step; split_ifs <;> omega
  have t1_2 : step (288*q+134) = 144*q+67 := by unfold step; split_ifs <;> omega
  have t1_3 : step (144*q+67) = 216*q+101 := by unfold step; split_ifs <;> omega
  have t1_4 : step (216*q+101) = 324*q+152 := by unfold step; split_ifs <;> omega
  have t1_5 : step (324*q+152) = 162*q+76 := by unfold step; split_ifs <;> omega
  have t1_6 : step (162*q+76) = 81*q+38 := by unfold step; split_ifs <;> omega
  simp only [show 9*(128*q+59)+2 = 1152*q+533 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6]

private theorem meet_256_118 (q : ℕ) : (step^[8]) (9*(256*q+118)+2) = (step^[8]) (256*q+118) := by
  have t0_0 : step (2304*q+1064) = 1152*q+532 := by unfold step; split_ifs <;> omega
  have t0_1 : step (1152*q+532) = 576*q+266 := by unfold step; split_ifs <;> omega
  have t0_2 : step (576*q+266) = 288*q+133 := by unfold step; split_ifs <;> omega
  have t0_3 : step (288*q+133) = 432*q+200 := by unfold step; split_ifs <;> omega
  have t0_4 : step (432*q+200) = 216*q+100 := by unfold step; split_ifs <;> omega
  have t0_5 : step (216*q+100) = 108*q+50 := by unfold step; split_ifs <;> omega
  have t0_6 : step (108*q+50) = 54*q+25 := by unfold step; split_ifs <;> omega
  have t0_7 : step (54*q+25) = 81*q+38 := by unfold step; split_ifs <;> omega
  have t1_0 : step (256*q+118) = 128*q+59 := by unfold step; split_ifs <;> omega
  have t1_1 : step (128*q+59) = 192*q+89 := by unfold step; split_ifs <;> omega
  have t1_2 : step (192*q+89) = 288*q+134 := by unfold step; split_ifs <;> omega
  have t1_3 : step (288*q+134) = 144*q+67 := by unfold step; split_ifs <;> omega
  have t1_4 : step (144*q+67) = 216*q+101 := by unfold step; split_ifs <;> omega
  have t1_5 : step (216*q+101) = 324*q+152 := by unfold step; split_ifs <;> omega
  have t1_6 : step (324*q+152) = 162*q+76 := by unfold step; split_ifs <;> omega
  have t1_7 : step (162*q+76) = 81*q+38 := by unfold step; split_ifs <;> omega
  simp only [show 9*(256*q+118)+2 = 2304*q+1064 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7]

private theorem meet_256_190 (q : ℕ) : (step^[8]) (9*(256*q+190)+2) = (step^[8]) (256*q+190) := by
  have t0_0 : step (2304*q+1712) = 1152*q+856 := by unfold step; split_ifs <;> omega
  have t0_1 : step (1152*q+856) = 576*q+428 := by unfold step; split_ifs <;> omega
  have t0_2 : step (576*q+428) = 288*q+214 := by unfold step; split_ifs <;> omega
  have t0_3 : step (288*q+214) = 144*q+107 := by unfold step; split_ifs <;> omega
  have t0_4 : step (144*q+107) = 216*q+161 := by unfold step; split_ifs <;> omega
  have t0_5 : step (216*q+161) = 324*q+242 := by unfold step; split_ifs <;> omega
  have t0_6 : step (324*q+242) = 162*q+121 := by unfold step; split_ifs <;> omega
  have t0_7 : step (162*q+121) = 243*q+182 := by unfold step; split_ifs <;> omega
  have t1_0 : step (256*q+190) = 128*q+95 := by unfold step; split_ifs <;> omega
  have t1_1 : step (128*q+95) = 192*q+143 := by unfold step; split_ifs <;> omega
  have t1_2 : step (192*q+143) = 288*q+215 := by unfold step; split_ifs <;> omega
  have t1_3 : step (288*q+215) = 432*q+323 := by unfold step; split_ifs <;> omega
  have t1_4 : step (432*q+323) = 648*q+485 := by unfold step; split_ifs <;> omega
  have t1_5 : step (648*q+485) = 972*q+728 := by unfold step; split_ifs <;> omega
  have t1_6 : step (972*q+728) = 486*q+364 := by unfold step; split_ifs <;> omega
  have t1_7 : step (486*q+364) = 243*q+182 := by unfold step; split_ifs <;> omega
  simp only [show 9*(256*q+190)+2 = 2304*q+1712 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7]

private theorem meet_256_219 (q : ℕ) : (step^[8]) (9*(256*q+219)+2) = (step^[8]) (256*q+219) := by
  have t0_0 : step (2304*q+1973) = 3456*q+2960 := by unfold step; split_ifs <;> omega
  have t0_1 : step (3456*q+2960) = 1728*q+1480 := by unfold step; split_ifs <;> omega
  have t0_2 : step (1728*q+1480) = 864*q+740 := by unfold step; split_ifs <;> omega
  have t0_3 : step (864*q+740) = 432*q+370 := by unfold step; split_ifs <;> omega
  have t0_4 : step (432*q+370) = 216*q+185 := by unfold step; split_ifs <;> omega
  have t0_5 : step (216*q+185) = 324*q+278 := by unfold step; split_ifs <;> omega
  have t0_6 : step (324*q+278) = 162*q+139 := by unfold step; split_ifs <;> omega
  have t0_7 : step (162*q+139) = 243*q+209 := by unfold step; split_ifs <;> omega
  have t1_0 : step (256*q+219) = 384*q+329 := by unfold step; split_ifs <;> omega
  have t1_1 : step (384*q+329) = 576*q+494 := by unfold step; split_ifs <;> omega
  have t1_2 : step (576*q+494) = 288*q+247 := by unfold step; split_ifs <;> omega
  have t1_3 : step (288*q+247) = 432*q+371 := by unfold step; split_ifs <;> omega
  have t1_4 : step (432*q+371) = 648*q+557 := by unfold step; split_ifs <;> omega
  have t1_5 : step (648*q+557) = 972*q+836 := by unfold step; split_ifs <;> omega
  have t1_6 : step (972*q+836) = 486*q+418 := by unfold step; split_ifs <;> omega
  have t1_7 : step (486*q+418) = 243*q+209 := by unfold step; split_ifs <;> omega
  simp only [show 9*(256*q+219)+2 = 2304*q+1973 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7]

private theorem meet_512_66 (q : ℕ) : (step^[9]) (9*(512*q+66)+2) = (step^[9]) (512*q+66) := by
  have t0_0 : step (4608*q+596) = 2304*q+298 := by unfold step; split_ifs <;> omega
  have t0_1 : step (2304*q+298) = 1152*q+149 := by unfold step; split_ifs <;> omega
  have t0_2 : step (1152*q+149) = 1728*q+224 := by unfold step; split_ifs <;> omega
  have t0_3 : step (1728*q+224) = 864*q+112 := by unfold step; split_ifs <;> omega
  have t0_4 : step (864*q+112) = 432*q+56 := by unfold step; split_ifs <;> omega
  have t0_5 : step (432*q+56) = 216*q+28 := by unfold step; split_ifs <;> omega
  have t0_6 : step (216*q+28) = 108*q+14 := by unfold step; split_ifs <;> omega
  have t0_7 : step (108*q+14) = 54*q+7 := by unfold step; split_ifs <;> omega
  have t0_8 : step (54*q+7) = 81*q+11 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+66) = 256*q+33 := by unfold step; split_ifs <;> omega
  have t1_1 : step (256*q+33) = 384*q+50 := by unfold step; split_ifs <;> omega
  have t1_2 : step (384*q+50) = 192*q+25 := by unfold step; split_ifs <;> omega
  have t1_3 : step (192*q+25) = 288*q+38 := by unfold step; split_ifs <;> omega
  have t1_4 : step (288*q+38) = 144*q+19 := by unfold step; split_ifs <;> omega
  have t1_5 : step (144*q+19) = 216*q+29 := by unfold step; split_ifs <;> omega
  have t1_6 : step (216*q+29) = 324*q+44 := by unfold step; split_ifs <;> omega
  have t1_7 : step (324*q+44) = 162*q+22 := by unfold step; split_ifs <;> omega
  have t1_8 : step (162*q+22) = 81*q+11 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+66)+2 = 4608*q+596 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem meet_512_126 (q : ℕ) : (step^[9]) (9*(512*q+126)+2) = (step^[9]) (512*q+126) := by
  have t0_0 : step (4608*q+1136) = 2304*q+568 := by unfold step; split_ifs <;> omega
  have t0_1 : step (2304*q+568) = 1152*q+284 := by unfold step; split_ifs <;> omega
  have t0_2 : step (1152*q+284) = 576*q+142 := by unfold step; split_ifs <;> omega
  have t0_3 : step (576*q+142) = 288*q+71 := by unfold step; split_ifs <;> omega
  have t0_4 : step (288*q+71) = 432*q+107 := by unfold step; split_ifs <;> omega
  have t0_5 : step (432*q+107) = 648*q+161 := by unfold step; split_ifs <;> omega
  have t0_6 : step (648*q+161) = 972*q+242 := by unfold step; split_ifs <;> omega
  have t0_7 : step (972*q+242) = 486*q+121 := by unfold step; split_ifs <;> omega
  have t0_8 : step (486*q+121) = 729*q+182 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+126) = 256*q+63 := by unfold step; split_ifs <;> omega
  have t1_1 : step (256*q+63) = 384*q+95 := by unfold step; split_ifs <;> omega
  have t1_2 : step (384*q+95) = 576*q+143 := by unfold step; split_ifs <;> omega
  have t1_3 : step (576*q+143) = 864*q+215 := by unfold step; split_ifs <;> omega
  have t1_4 : step (864*q+215) = 1296*q+323 := by unfold step; split_ifs <;> omega
  have t1_5 : step (1296*q+323) = 1944*q+485 := by unfold step; split_ifs <;> omega
  have t1_6 : step (1944*q+485) = 2916*q+728 := by unfold step; split_ifs <;> omega
  have t1_7 : step (2916*q+728) = 1458*q+364 := by unfold step; split_ifs <;> omega
  have t1_8 : step (1458*q+364) = 729*q+182 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+126)+2 = 4608*q+1136 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem meet_512_363 (q : ℕ) : (step^[9]) (9*(512*q+363)+2) = (step^[9]) (512*q+363) := by
  have t0_0 : step (4608*q+3269) = 6912*q+4904 := by unfold step; split_ifs <;> omega
  have t0_1 : step (6912*q+4904) = 3456*q+2452 := by unfold step; split_ifs <;> omega
  have t0_2 : step (3456*q+2452) = 1728*q+1226 := by unfold step; split_ifs <;> omega
  have t0_3 : step (1728*q+1226) = 864*q+613 := by unfold step; split_ifs <;> omega
  have t0_4 : step (864*q+613) = 1296*q+920 := by unfold step; split_ifs <;> omega
  have t0_5 : step (1296*q+920) = 648*q+460 := by unfold step; split_ifs <;> omega
  have t0_6 : step (648*q+460) = 324*q+230 := by unfold step; split_ifs <;> omega
  have t0_7 : step (324*q+230) = 162*q+115 := by unfold step; split_ifs <;> omega
  have t0_8 : step (162*q+115) = 243*q+173 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+363) = 768*q+545 := by unfold step; split_ifs <;> omega
  have t1_1 : step (768*q+545) = 1152*q+818 := by unfold step; split_ifs <;> omega
  have t1_2 : step (1152*q+818) = 576*q+409 := by unfold step; split_ifs <;> omega
  have t1_3 : step (576*q+409) = 864*q+614 := by unfold step; split_ifs <;> omega
  have t1_4 : step (864*q+614) = 432*q+307 := by unfold step; split_ifs <;> omega
  have t1_5 : step (432*q+307) = 648*q+461 := by unfold step; split_ifs <;> omega
  have t1_6 : step (648*q+461) = 972*q+692 := by unfold step; split_ifs <;> omega
  have t1_7 : step (972*q+692) = 486*q+346 := by unfold step; split_ifs <;> omega
  have t1_8 : step (486*q+346) = 243*q+173 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+363)+2 = 4608*q+3269 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem meet_512_411 (q : ℕ) : (step^[9]) (9*(512*q+411)+2) = (step^[9]) (512*q+411) := by
  have t0_0 : step (4608*q+3701) = 6912*q+5552 := by unfold step; split_ifs <;> omega
  have t0_1 : step (6912*q+5552) = 3456*q+2776 := by unfold step; split_ifs <;> omega
  have t0_2 : step (3456*q+2776) = 1728*q+1388 := by unfold step; split_ifs <;> omega
  have t0_3 : step (1728*q+1388) = 864*q+694 := by unfold step; split_ifs <;> omega
  have t0_4 : step (864*q+694) = 432*q+347 := by unfold step; split_ifs <;> omega
  have t0_5 : step (432*q+347) = 648*q+521 := by unfold step; split_ifs <;> omega
  have t0_6 : step (648*q+521) = 972*q+782 := by unfold step; split_ifs <;> omega
  have t0_7 : step (972*q+782) = 486*q+391 := by unfold step; split_ifs <;> omega
  have t0_8 : step (486*q+391) = 729*q+587 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+411) = 768*q+617 := by unfold step; split_ifs <;> omega
  have t1_1 : step (768*q+617) = 1152*q+926 := by unfold step; split_ifs <;> omega
  have t1_2 : step (1152*q+926) = 576*q+463 := by unfold step; split_ifs <;> omega
  have t1_3 : step (576*q+463) = 864*q+695 := by unfold step; split_ifs <;> omega
  have t1_4 : step (864*q+695) = 1296*q+1043 := by unfold step; split_ifs <;> omega
  have t1_5 : step (1296*q+1043) = 1944*q+1565 := by unfold step; split_ifs <;> omega
  have t1_6 : step (1944*q+1565) = 2916*q+2348 := by unfold step; split_ifs <;> omega
  have t1_7 : step (2916*q+2348) = 1458*q+1174 := by unfold step; split_ifs <;> omega
  have t1_8 : step (1458*q+1174) = 729*q+587 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+411)+2 = 4608*q+3701 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem meet_512_438 (q : ℕ) : (step^[9]) (9*(512*q+438)+2) = (step^[9]) (512*q+438) := by
  have t0_0 : step (4608*q+3944) = 2304*q+1972 := by unfold step; split_ifs <;> omega
  have t0_1 : step (2304*q+1972) = 1152*q+986 := by unfold step; split_ifs <;> omega
  have t0_2 : step (1152*q+986) = 576*q+493 := by unfold step; split_ifs <;> omega
  have t0_3 : step (576*q+493) = 864*q+740 := by unfold step; split_ifs <;> omega
  have t0_4 : step (864*q+740) = 432*q+370 := by unfold step; split_ifs <;> omega
  have t0_5 : step (432*q+370) = 216*q+185 := by unfold step; split_ifs <;> omega
  have t0_6 : step (216*q+185) = 324*q+278 := by unfold step; split_ifs <;> omega
  have t0_7 : step (324*q+278) = 162*q+139 := by unfold step; split_ifs <;> omega
  have t0_8 : step (162*q+139) = 243*q+209 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+438) = 256*q+219 := by unfold step; split_ifs <;> omega
  have t1_1 : step (256*q+219) = 384*q+329 := by unfold step; split_ifs <;> omega
  have t1_2 : step (384*q+329) = 576*q+494 := by unfold step; split_ifs <;> omega
  have t1_3 : step (576*q+494) = 288*q+247 := by unfold step; split_ifs <;> omega
  have t1_4 : step (288*q+247) = 432*q+371 := by unfold step; split_ifs <;> omega
  have t1_5 : step (432*q+371) = 648*q+557 := by unfold step; split_ifs <;> omega
  have t1_6 : step (648*q+557) = 972*q+836 := by unfold step; split_ifs <;> omega
  have t1_7 : step (972*q+836) = 486*q+418 := by unfold step; split_ifs <;> omega
  have t1_8 : step (486*q+418) = 243*q+209 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+438)+2 = 4608*q+3944 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem meet_512_439 (q : ℕ) : (step^[9]) (9*(512*q+439)+2) = (step^[9]) (512*q+439) := by
  have t0_0 : step (4608*q+3953) = 6912*q+5930 := by unfold step; split_ifs <;> omega
  have t0_1 : step (6912*q+5930) = 3456*q+2965 := by unfold step; split_ifs <;> omega
  have t0_2 : step (3456*q+2965) = 5184*q+4448 := by unfold step; split_ifs <;> omega
  have t0_3 : step (5184*q+4448) = 2592*q+2224 := by unfold step; split_ifs <;> omega
  have t0_4 : step (2592*q+2224) = 1296*q+1112 := by unfold step; split_ifs <;> omega
  have t0_5 : step (1296*q+1112) = 648*q+556 := by unfold step; split_ifs <;> omega
  have t0_6 : step (648*q+556) = 324*q+278 := by unfold step; split_ifs <;> omega
  have t0_7 : step (324*q+278) = 162*q+139 := by unfold step; split_ifs <;> omega
  have t0_8 : step (162*q+139) = 243*q+209 := by unfold step; split_ifs <;> omega
  have t1_0 : step (512*q+439) = 768*q+659 := by unfold step; split_ifs <;> omega
  have t1_1 : step (768*q+659) = 1152*q+989 := by unfold step; split_ifs <;> omega
  have t1_2 : step (1152*q+989) = 1728*q+1484 := by unfold step; split_ifs <;> omega
  have t1_3 : step (1728*q+1484) = 864*q+742 := by unfold step; split_ifs <;> omega
  have t1_4 : step (864*q+742) = 432*q+371 := by unfold step; split_ifs <;> omega
  have t1_5 : step (432*q+371) = 648*q+557 := by unfold step; split_ifs <;> omega
  have t1_6 : step (648*q+557) = 972*q+836 := by unfold step; split_ifs <;> omega
  have t1_7 : step (972*q+836) = 486*q+418 := by unfold step; split_ifs <;> omega
  have t1_8 : step (486*q+418) = 243*q+209 := by unfold step; split_ifs <;> omega
  simp only [show 9*(512*q+439)+2 = 4608*q+3953 by omega, iterate_succ_apply', iterate_zero_apply, t0_0, t1_0, t0_1, t1_1, t0_2, t1_2, t0_3, t1_3, t0_4, t1_4, t0_5, t1_5, t0_6, t1_6, t0_7, t1_7, t0_8, t1_8]

private theorem merge_new_classes (n a v : ℕ) (_hn : 1 < n)
    (ho : ∀ i < a+2, (step^[i]) n % 2 = 1)
    (hx : (step^[a+2]) n = 12*v+2)
    (hv : v % 64 = 46 ∨ v % 128 = 30 ∨ v % 128 = 59 ∨ v % 256 = 118 ∨ v % 256 = 190 ∨ v % 256 = 219 ∨ v % 512 = 66 ∨ v % 512 = 126 ∨ v % 512 = 363 ∨ v % 512 = 411 ∨ v % 512 = 438 ∨ v % 512 = 439) : merges n := by
  have h0 : n % 2 = 1 := ho 0 (by omega)
  have h1 : step n % 2 = 1 := by simpa using ho 1 (by omega)
  have e0 := odd_eq n h0
  let m := 3*(n+1)/4-1
  have em : 4*(m+1)=3*(n+1) := by dsimp [m]; omega
  have hs := sync a n m ho em
  rw [hx] at hs
  have E : (step^[a]) m = 4*v := by omega
  have e1 : step (12*v+2) = 6*v+1 := by unfold step; split_ifs <;> omega
  have e2 : step (6*v+1) = 9*v+2 := by unfold step; split_ifs <;> omega
  have e3 : step (4*v) = 2*v := by unfold step; split_ifs <;> omega
  have e4 : step (2*v) = v := by unfold step; split_ifs <;> omega
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · refine ⟨m, 6+(2+(a+2)), 6+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[6]) (step (step (12*v+2))) = (step^[6]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 64*(v/64)+46 by omega]
    exact meet_64_46 (v/64)
  · refine ⟨m, 7+(2+(a+2)), 7+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[7]) (step (step (12*v+2))) = (step^[7]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 128*(v/128)+30 by omega]
    exact meet_128_30 (v/128)
  · refine ⟨m, 7+(2+(a+2)), 7+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[7]) (step (step (12*v+2))) = (step^[7]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 128*(v/128)+59 by omega]
    exact meet_128_59 (v/128)
  · refine ⟨m, 8+(2+(a+2)), 8+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[8]) (step (step (12*v+2))) = (step^[8]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 256*(v/256)+118 by omega]
    exact meet_256_118 (v/256)
  · refine ⟨m, 8+(2+(a+2)), 8+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[8]) (step (step (12*v+2))) = (step^[8]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 256*(v/256)+190 by omega]
    exact meet_256_190 (v/256)
  · refine ⟨m, 8+(2+(a+2)), 8+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[8]) (step (step (12*v+2))) = (step^[8]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 256*(v/256)+219 by omega]
    exact meet_256_219 (v/256)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+66 by omega]
    exact meet_512_66 (v/512)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+126 by omega]
    exact meet_512_126 (v/512)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+363 by omega]
    exact meet_512_363 (v/512)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+411 by omega]
    exact meet_512_411 (v/512)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+438 by omega]
    exact meet_512_438 (v/512)
  · refine ⟨m, 9+(2+(a+2)), 9+(2+a), by omega, by omega, by omega, ?_⟩
    simp only [iterate_add_apply, hx, E]
    change (step^[9]) (step (step (12*v+2))) = (step^[9]) (step (step (4*v)))
    rw [e1,e2,e3,e4,show v = 512*(v/512)+439 by omega]
    exact meet_512_439 (v/512)

/-- The uncovered H2 slice, optionally split by divisibility of n+1 by 64. -/
private def residual (long : Prop → Prop) : Prop :=
  ∀ n : ℕ, 1 < n → long (n % 64 = 63) →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223,
      231, 239, 251, 255] : List ℕ) →
    n % 9 = 5 → n % 2187 ≠ 410 → n % 2187 ≠ 1139 →
    ¬ (∃ j : ℕ, (∀ i < j, (step^[i]) n % 2 = 1) ∧ (step^[j]) n % 4 = 0) →
    ¬ (∃ a v : ℕ, (∀ i < a+2, (step^[i]) n % 2 = 1) ∧
      (step^[a+2]) n = 12*v+2 ∧
      (v % 64 = 46 ∨ v % 128 = 30 ∨ v % 128 = 59 ∨
      v % 256 = 118 ∨ v % 256 = 190 ∨ v % 256 = 219 ∨ v % 512 = 66 ∨
      v % 512 = 126 ∨ v % 512 = 363 ∨ v % 512 = 411 ∨
      v % 512 = 438 ∨ v % 512 = 439)) → merges n

/-- Uncovered starts with at least six initial odd steps. -/
def H1 : Prop := residual id

/-- Uncovered starts with fewer than six initial odd steps. -/
def H2 : Prop := residual Not

theorem main : H1 → H2 → OMA.R_oeis_a000079_R2.H2 := by
  intro long short
  intro n hn hr h9 h410 h1139 hEven
  change merges n
  by_cases covered : ∃ a v : ℕ, (∀ i < a+2, (step^[i]) n % 2 = 1) ∧
      (step^[a+2]) n = 12*v+2 ∧
      (v % 64 = 46 ∨ v % 128 = 30 ∨ v % 128 = 59 ∨
      v % 256 = 118 ∨ v % 256 = 190 ∨ v % 256 = 219 ∨ v % 512 = 66 ∨
      v % 512 = 126 ∨ v % 512 = 363 ∨ v % 512 = 411 ∨
      v % 512 = 438 ∨ v % 512 = 439)
  · obtain ⟨a,v,hodd,hx,hv⟩ := covered
    exact merge_new_classes n a v hn hodd hx hv
  · by_cases hl : n % 64 = 63
    · exact long n hn hl hr h9 h410 h1139 hEven covered
    · exact short n hn hl hr h9 h410 h1139 hEven covered

end OMA.R_oeis_a000079_R2_H2_R2

