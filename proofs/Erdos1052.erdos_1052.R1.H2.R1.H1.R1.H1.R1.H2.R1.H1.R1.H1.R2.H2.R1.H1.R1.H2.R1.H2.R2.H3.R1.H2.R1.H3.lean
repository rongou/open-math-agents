import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-! Exclude the third window of the reduction without 43. -/

open scoped BigOperators
open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

namespace PublicNo43After53

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (12441408733766425616842752, 7767345935270390765809337, [31231, 9343, 8191, 1471, 53, 11], 31231, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (6525843938158349912113152, 4074057627538800266873387, [16381, 9343, 1471, 61, 53, 11], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (406932318637107547045663604736, 254048728100261389382991022229, [42943, 16381, 13567, 1471, 73], 42943, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (9475882978695686173753344, 5915952031769121611973803, [16381, 13567, 1471, 73, 61, 11], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(406932318637107547045663604736, 254048728100261389382991022229, [42943, 16381, 13567, 1471, 73], 42943, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch2
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (42632120258002944, 26619531558271289, [8191, 1471, 73, 61, 53, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(12441408733766425616842752, 7767345935270390765809337, [31231, 9343, 8191, 1471, 53, 11], 31231, 6),
        (6525843938158349912113152, 4074057627538800266873387, [16381, 9343, 1471, 61, 53, 11], 16381, 6),
        (9475882978695686173753344, 5915952031769121611973803, [16381, 13567, 1471, 73, 61, 11], 16381, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch0
    · exact branch1
    · exact branch3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (469600028363398569104101503730961899932922324705063125123072, 293168986897108495709345120055190367642904036355725400358357, [255721471, 67108351, 16777183, 149503, 6781, 23, 11], 255721471, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (1520085558199533985747831454097031364597308484222976, 948981934708015322157610404974807676587600282881067, [55549951, 16777183, 149503, 131071, 1951, 23, 11], 55549951, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch7 :
    TernarySound.Refuted 12 8 88 (1631042499167855083949609733410783232, 1018251886036215317300201423223722699, [524287, 149503, 131071, 6781, 1951, 23, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1520085558199533985747831454097031364597308484222976, 948981934708015322157610404974807676587600282881067, [55549951, 16777183, 149503, 131071, 1951, 23, 11], 55549951, 6),
        (469600028363398569104101503730961899932922324705063125123072, 293168986897108495709345120055190367642904036355725400358357, [255721471, 67108351, 16777183, 149503, 6781, 23, 11], 255721471, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch6
    · exact branch5
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch8 :
    TernarySound.Refuted 12 8 88 (2367315750611563639610938271031361536, 1477906764432047503503528404291143403, [524287, 216991, 131071, 1951, 73, 23, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch9 :
    TernarySound.Refuted 12 8 88 (1127595954453896645722885880562057216, 703952649143163814680557858231110763, [249727, 216991, 131071, 73, 23, 11], 249727, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch10 :
    TernarySound.Refuted 12 8 88 (2724455407428497661631582696818868224, 1700868803597024424549523426402082891, [524287, 249727, 131071, 6781, 73, 23, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch11 :
    TernarySound.Refuted 12 8 88 (4515296460364463118764759580672, 2818888823167554227939140974869, [216991, 131071, 1951, 73, 23, 11], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2367315750611563639610938271031361536, 1477906764432047503503528404291143403, [524287, 216991, 131071, 1951, 73, 23, 11], 524287, 6),
        (1127595954453896645722885880562057216, 703952649143163814680557858231110763, [249727, 216991, 131071, 73, 23, 11], 249727, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch8
    · exact branch9
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch12 :
    TernarySound.Refuted 12 8 88 (5196486296517367671263852494848, 3244155974870680418453105696693, [249727, 131071, 6781, 73, 23, 11], 249727, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2724455407428497661631582696818868224, 1700868803597024424549523426402082891, [524287, 249727, 131071, 6781, 73, 23, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch10
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch13 :
    TernarySound.Refuted 12 8 88 (20808584926469469467836416, 12990809863854050296736459, [131071, 6781, 1951, 73, 23, 11], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(4515296460364463118764759580672, 2818888823167554227939140974869, [216991, 131071, 1951, 73, 23, 11], 216991, 6),
        (5196486296517367671263852494848, 3244155974870680418453105696693, [249727, 131071, 6781, 73, 23, 11], 249727, 6),
        (1631042499167855083949609733410783232, 1018251886036215317300201423223722699, [524287, 149503, 131071, 6781, 1951, 23, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch11
    · exact branch12
    · exact branch7
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch14 :
    TernarySound.Refuted 12 8 88 (34448978121677117300146176, 21506579053852905890236139, [216991, 1951, 73, 23, 11], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch15 :
    TernarySound.Refuted 12 8 88 (2727422843482206302088254717952, 1702721625067758668972766246431, [524287, 27127, 8191, 1951, 73, 23, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch16 :
    TernarySound.Refuted 12 8 88 (203269601320970188260923156088225792, 126901708377320063962208145269374949, [131071, 94207, 85843, 8191, 3391, 73], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch17 :
    TernarySound.Refuted 12 8 88 (5151520803825160606973952, 3216083435127959579638697, [26863, 8191, 3391, 1951, 11], 26863, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch18 :
    TernarySound.Refuted 12 8 88 (18065607202455357745004544, 11278620115888012810148633, [94207, 8191, 3391, 1951, 73, 11], 94207, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch19 :
    TernarySound.Refuted 12 8 88 (16461701603765898121838592, 10277268001403024017977317, [85843, 8191, 3391, 73, 23], 85843, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(203269601320970188260923156088225792, 126901708377320063962208145269374949, [131071, 94207, 85843, 8191, 3391, 73], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch16
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch20 :
    TernarySound.Refuted 12 8 88 (5202146231617367366959104, 3247689958110269125446113, [27127, 8191, 1951, 73, 23, 11], 27127, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2727422843482206302088254717952, 1702721625067758668972766246431, [524287, 27127, 8191, 1951, 73, 23, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch15
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch21 :
    TernarySound.Refuted 12 8 88 (158756904041057353728, 99112769902221317429, [6781, 1951, 73, 23, 11], 6781, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(20808584926469469467836416, 12990809863854050296736459, [131071, 6781, 1951, 73, 23, 11], 131071, 6),
        (34448978121677117300146176, 21506579053852905890236139, [216991, 1951, 73, 23, 11], 216991, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch13
    · exact branch14
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch22 :
    TernarySound.Refuted 12 8 88 (191762984061389242368, 119721677963293734119, [8191, 3391, 1951, 73, 23, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(5151520803825160606973952, 3216083435127959579638697, [26863, 8191, 3391, 1951, 11], 26863, 6),
        (18065607202455357745004544, 11278620115888012810148633, [94207, 8191, 3391, 1951, 73, 11], 94207, 6),
        (16461701603765898121838592, 10277268001403024017977317, [85843, 8191, 3391, 73, 23], 85843, 6),
        (5202146231617367366959104, 3247689958110269125446113, [27127, 8191, 1951, 73, 23, 11], 27127, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact branch17
    · exact branch18
    · exact branch19
    · exact branch20
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch23 :
    TernarySound.Refuted 12 8 88 (44334975726940137420118779880378645326424178688, 27678123476913543606065007833694976788108158627, [1048573, 249727, 131071, 9343, 8191, 4663, 23], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch24 :
    TernarySound.Refuted 12 8 88 (44377931484147290115304758911296390299648, 27704972223742123179964285515167277172607, [524287, 262111, 131071, 9343, 4663, 1951, 23], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch25 :
    TernarySound.Refuted 12 8 88 (169309041494274547198543977045295104, 105699387754585359561270932983229537, [524287, 131071, 9343, 8191, 4663, 1951, 23], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch26 :
    TernarySound.Refuted 12 8 88 (80645004871906650777431469535002624, 50346453384862371348436078485834977, [249727, 131071, 9343, 8191, 4663, 23], 249727, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(44334975726940137420118779880378645326424178688, 27678123476913543606065007833694976788108158627, [1048573, 249727, 131071, 9343, 8191, 4663, 23], 1048573, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch23
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch27 :
    TernarySound.Refuted 12 8 88 (322931368816899389645660356608, 201605967255692701824136270751, [131071, 9343, 8191, 4663, 1951, 23], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(169309041494274547198543977045295104, 105699387754585359561270932983229537, [524287, 131071, 9343, 8191, 4663, 1951, 23], 524287, 6),
        (80645004871906650777431469535002624, 50346453384862371348436078485834977, [249727, 131071, 9343, 8191, 4663, 23], 249727, 6),
        (44377931484147290115304758911296390299648, 27704972223742123179964285515167277172607, [524287, 262111, 131071, 9343, 4663, 1951, 23], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch25
    · exact branch26
    · exact branch24
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch28 :
    TernarySound.Refuted 12 8 88 (110556787970891771786267983872, 69021495217998274797517191047, [26863, 15607, 8191, 4663], 26863, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch29 :
    TernarySound.Refuted 12 8 88 (2463770819220728985944064, 1538143199149260338474081, [9343, 8191, 4663, 1951, 23], 9343, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(322931368816899389645660356608, 201605967255692701824136270751, [131071, 9343, 8191, 4663, 1951, 23], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch27
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch30 :
    TernarySound.Refuted 12 8 88 (23408567390306304, 14616246851824409, [3391, 1951, 73, 23, 11], 3391, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(158756904041057353728, 99112769902221317429, [6781, 1951, 73, 23, 11], 6781, 6),
        (191762984061389242368, 119721677963293734119, [8191, 3391, 1951, 73, 23, 11], 8191, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch21
    · exact branch22
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch31 :
    TernarySound.Refuted 12 8 88 (56533898603003904, 35305714527659609, [8191, 1951, 73, 53, 23, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch32 :
    TernarySound.Refuted 12 8 88 (32186780161671168, 20098955785920737, [4663, 1951, 73, 23], 4663, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2463770819220728985944064, 1538143199149260338474081, [9343, 8191, 4663, 1951, 23], 9343, 6),
        (110556787970891771786267983872, 69021495217998274797517191047, [26863, 15607, 8191, 4663], 26863, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch29
    · exact branch28
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch33 :
    TernarySound.Refuted 12 8 88 (716340504134368769801820879711079894358163456, 447209847806865344925747258690975337932169847, [216991, 149503, 131071, 94207, 8191, 2683], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch34 :
    TernarySound.Refuted 12 8 88 (431304751263157834362124270613402763770058749509632, 269262625365272533700593581996388397375438483225897, [343423, 262111, 216991, 131071, 94207, 73], 343423, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch35 :
    TernarySound.Refuted 12 8 88 (1255895776833179493460341358243462203486240768, 784055306037372376633462470470493814844778839, [262111, 216991, 131071, 94207, 2683, 73], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(431304751263157834362124270613402763770058749509632, 269262625365272533700593581996388397375438483225897, [343423, 262111, 216991, 131071, 94207, 73], 343423, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch34
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch36 :
    TernarySound.Refuted 12 8 88 (4791447079237804806572539060567475748864, 2991310193152413964440494563259435181449, [216991, 131071, 94207, 8191, 2683, 73], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1255895776833179493460341358243462203486240768, 784055306037372376633462470470493814844778839, [262111, 216991, 131071, 94207, 2683, 73], 262111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch35
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch37 :
    TernarySound.Refuted 12 8 88 (22081215340831942221706510196539392, 13785411344951698293664228300986839, [131071, 94207, 8191, 6781, 2683, 73], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(4791447079237804806572539060567475748864, 2991310193152413964440494563259435181449, [216991, 131071, 94207, 8191, 2683, 73], 216991, 6),
        (716340504134368769801820879711079894358163456, 447209847806865344925747258690975337932169847, [216991, 149503, 131071, 94207, 8191, 2683], 216991, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch36
    · exact branch33
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch38 :
    TernarySound.Refuted 12 8 88 (25186386248136434096633988192927744, 15723999605590204927082902577095127, [149503, 94207, 8191, 6781, 2683], 149503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch39 :
    TernarySound.Refuted 12 8 88 (35041928693059386569229896616247296, 21876934328705019266059667792015831, [149503, 131071, 8191, 6781, 2683, 23], 149503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch40 :
    TernarySound.Refuted 12 8 88 (50860299329545312569766251916689408, 31752525748112284272299240643046007, [216991, 131071, 8191, 2683, 73, 23], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch41 :
    TernarySound.Refuted 12 8 88 (168466303564696824811603623936, 105175144348877313010995783209, [94207, 8191, 6781, 2683, 73], 94207, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(22081215340831942221706510196539392, 13785411344951698293664228300986839, [131071, 94207, 8191, 6781, 2683, 73], 131071, 6),
        (25186386248136434096633988192927744, 15723999605590204927082902577095127, [149503, 94207, 8191, 6781, 2683], 149503, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch37
    · exact branch38
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch42 :
    TernarySound.Refuted 12 8 88 (267348699135279743722762272768, 166909036542828079941861035561, [149503, 8191, 6781, 2683, 23], 149503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch43 :
    TernarySound.Refuted 12 8 88 (388033289562571049268846526464, 242254394550375630553663591817, [216991, 8191, 2683, 73, 23], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch44 :
    TernarySound.Refuted 12 8 88 (1816802828551745290822794619125491564544, 1134224301548424138645552503655477846953, [343423, 131071, 16381, 9343, 3391, 23], 343423, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch45 :
    TernarySound.Refuted 12 8 88 (263674103084410208256, 164640318798317318627, [8191, 3391, 2683, 73, 23], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1816802828551745290822794619125491564544, 1134224301548424138645552503655477846953, [343423, 131071, 16381, 9343, 3391, 23], 343423, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch44
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch46 :
    TernarySound.Refuted 12 8 88 (32186780161671168, 20100148797255197, [3391, 2683, 73, 23], 3391, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(263674103084410208256, 164640318798317318627, [8191, 3391, 2683, 73, 23], 8191, 6),
        (168466303564696824811603623936, 105175144348877313010995783209, [94207, 8191, 6781, 2683, 73], 94207, 6),
        (267348699135279743722762272768, 166909036542828079941861035561, [149503, 8191, 6781, 2683, 23], 149503, 6),
        (388033289562571049268846526464, 242254394550375630553663591817, [216991, 8191, 2683, 73, 23], 216991, 6),
        (35041928693059386569229896616247296, 21876934328705019266059667792015831, [149503, 131071, 8191, 6781, 2683, 23], 149503, 6),
        (50860299329545312569766251916689408, 31752525748112284272299240643046007, [216991, 131071, 8191, 2683, 73, 23], 216991, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact branch45
    · exact branch41
    · exact branch42
    · exact branch43
    · exact branch39
    · exact branch40
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch47 :
    TernarySound.Refuted 12 8 88 (11992093949952, 7491669324359, [3391, 73, 61, 23, 11], 3391, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch48 :
    TernarySound.Refuted 12 8 88 (6901110669312, 4310305765799, [1951, 73, 53, 23, 11], 1951, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(23408567390306304, 14616246851824409, [3391, 1951, 73, 23, 11], 3391, 6),
        (56533898603003904, 35305714527659609, [8191, 1951, 73, 53, 23, 11], 8191, 6),
        (32186780161671168, 20098955785920737, [4663, 1951, 73, 23], 4663, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch30
    · exact branch31
    · exact branch32
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch49 :
    TernarySound.Refuted 12 8 88 (8619317526528, 5384015966813, [2437, 73, 61, 11], 2437, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch50 :
    TernarySound.Refuted 12 8 88 (184488760830696175020382584725158496699493334123619536601088, 115175441737591609974706519948869208098279027653328267595481, [6612127, 1048447, 524287, 499423, 131071, 1471, 211], 6612127, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch51 :
    TernarySound.Refuted 12 8 88 (117026779255768446617350738582247648301541849386663712653312, 73059246320007177654062344860052385914483626160621658697113, [4194271, 1048447, 524287, 499423, 1627, 1471, 211, 127], 4194271, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch52 :
    TernarySound.Refuted 12 8 88 (184510932253470282766358129726603842554112863332602315014144, 115189283262875135553831466676279899835887493467512789427979, [6612127, 1048573, 499423, 131071, 8191, 1471, 211], 6612127, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch53 :
    TernarySound.Refuted 12 8 88 (1275710142397561298090989716740625216279034151323418610865520246784, 796419785269864028378105322385542420083241351075272346331579478663, [6612127, 4194271, 1728511, 524287, 499423, 8191, 1471], 6612127, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch54 :
    TernarySound.Refuted 12 8 88 (45999611625306363694974468006795773266836181141684224, 28717350337423999222199703165639349216528738091679239, [1728511, 524287, 499423, 131071, 8191, 1627, 1471, 127], 1728511, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1275710142397561298090989716740625216279034151323418610865520246784, 796419785269864028378105322385542420083241351075272346331579478663, [6612127, 4194271, 1728511, 524287, 499423, 8191, 1471], 6612127, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch53
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch55 :
    TernarySound.Refuted 12 8 88 (27904924443911291911825985481013652874553073281794048, 17420912100278039964119180813719987507179988144134677, [1048573, 499423, 131071, 8191, 1627, 1471, 211, 127], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(184510932253470282766358129726603842554112863332602315014144, 115189283262875135553831466676279899835887493467512789427979, [6612127, 1048573, 499423, 131071, 8191, 1471, 211], 6612127, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch52
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch56 :
    TernarySound.Refuted 12 8 88 (27901571299088005407696672648375605659704914079645696, 17418818745857665766962207463478727510569447267623303, [1048447, 524287, 499423, 131071, 1627, 1471, 211, 127], 1048447, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(184488760830696175020382584725158496699493334123619536601088, 115175441737591609974706519948869208098279027653328267595481, [6612127, 1048447, 524287, 499423, 131071, 1471, 211], 6612127, 6),
        (117026779255768446617350738582247648301541849386663712653312, 73059246320007177654062344860052385914483626160621658697113, [4194271, 1048447, 524287, 499423, 1627, 1471, 211, 127], 4194271, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch50
    · exact branch51
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch57 :
    TernarySound.Refuted 12 8 88 (43990918202594734078462304455051298848272240045195264, 27463331356076027782450905735398836961261870162484719, [1653031, 524287, 499423, 131071, 8191, 1471, 211], 1653031, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch58 :
    TernarySound.Refuted 12 8 88 (3873003276359726003353123665740810166063029318290133978958823231045238784, 2417897125836565860479620872721704537973533412017577013386857166663772057, [12050431, 4194271, 1728511, 1048447, 833023, 499423, 127], 12050431, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch59 :
    TernarySound.Refuted 12 8 88 (42283347497265177163876323025970505936531357696, 26397337313877232670022988106282969098722352121, [833023, 499423, 131071, 8191, 1471, 211, 127], 833023, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3873003276359726003353123665740810166063029318290133978958823231045238784, 2417897125836565860479620872721704537973533412017577013386857166663772057, [12050431, 4194271, 1728511, 1048447, 833023, 499423, 127], 12050431, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch58
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch60 :
    TernarySound.Refuted 12 8 88 (26612260502273842296133592365454086096501604352, 16613923971223786960105954295714258813816480249, [524287, 499423, 131071, 8191, 1627, 1471, 211, 127], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(45999611625306363694974468006795773266836181141684224, 28717350337423999222199703165639349216528738091679239, [1728511, 524287, 499423, 131071, 8191, 1627, 1471, 127], 1728511, 6),
        (27904924443911291911825985481013652874553073281794048, 17420912100278039964119180813719987507179988144134677, [1048573, 499423, 131071, 8191, 1627, 1471, 211, 127], 1048573, 6),
        (27901571299088005407696672648375605659704914079645696, 17418818745857665766962207463478727510569447267623303, [1048447, 524287, 499423, 131071, 1627, 1471, 211, 127], 1048447, 6),
        (43990918202594734078462304455051298848272240045195264, 27463331356076027782450905735398836961261870162484719, [1653031, 524287, 499423, 131071, 8191, 1471, 211], 1653031, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact branch54
    · exact branch55
    · exact branch56
    · exact branch57
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch61 :
    TernarySound.Refuted 12 8 88 (34850727820011532740538688119061627939875454976, 21757174793909544887246922921524546864131093511, [686593, 499423, 131071, 8191, 1471, 127], 686593, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch62 :
    TernarySound.Refuted 12 8 88 (168680796386356670855896682751229563282250750739461055453633445888, 105306595160254644752568288283399383473100802815638756261385095669, [2096893, 1728511, 833023, 524287, 131071, 15607, 1471, 127], 2096893, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch63 :
    TernarySound.Refuted 12 8 88 (80443168031553655480866788092879069367479114699866114097152, 50220299824671380348242990120811783659490876652093719737433, [1728511, 1048447, 833023, 524287, 131071, 15607, 1471, 127], 1728511, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(168680796386356670855896682751229563282250750739461055453633445888, 105306595160254644752568288283399383473100802815638756261385095669, [2096893, 1728511, 833023, 524287, 131071, 15607, 1471, 127], 2096893, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch62
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch64 :
    TernarySound.Refuted 12 8 88 (48799553879590273450340183613248029104186170079986375983104, 30465325617282819320153702741810711315799162981153066417419, [1048573, 1048447, 833023, 131071, 15607, 1471, 211, 127], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch65 :
    TernarySound.Refuted 12 8 88 (890561272019372398921231242251734886778941854224736857326838389183348736, 555973045717405114721036740104142049864548172094917999476889524466064449, [4194271, 2096893, 1728511, 1048573, 15607, 1627, 1471, 127], 4194271, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch66 :
    TernarySound.Refuted 12 8 88 (101258324460661808954117062002658479567137375654599880343552, 63215121849042755489222022537132797566433732326377384521483, [1728511, 1048573, 1048447, 131071, 15607, 1627, 1471, 127], 1728511, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(890561272019372398921231242251734886778941854224736857326838389183348736, 555973045717405114721036740104142049864548172094917999476889524466064449, [4194271, 2096893, 1728511, 1048573, 15607, 1627, 1471, 127], 4194271, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch65
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch67 :
    TernarySound.Refuted 12 8 88 (58581210000660573345233971186001878822442294675767296, 36572010157321969885769904002423356036747080190046453, [1048573, 1048447, 131071, 15607, 1627, 1471, 211, 127], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(101258324460661808954117062002658479567137375654599880343552, 63215121849042755489222022537132797566433732326377384521483, [1728511, 1048573, 1048447, 131071, 15607, 1627, 1471, 127], 1728511, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch66
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch68 :
    TernarySound.Refuted 12 8 88 (36585783597300503134554101758358794910419648512, 22840365584233112132000383397955921336731985959, [686593, 524287, 131071, 15607, 8191, 1471, 127], 686593, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch69 :
    TernarySound.Refuted 12 8 88 (44388438866866961149032464692605931265722417152, 27711540694522984894304712368630958165446617049, [833023, 524287, 131071, 15607, 8191, 1471, 211, 127], 833023, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(80443168031553655480866788092879069367479114699866114097152, 50220299824671380348242990120811783659490876652093719737433, [1728511, 1048447, 833023, 524287, 131071, 15607, 1471, 127], 1728511, 6),
        (48799553879590273450340183613248029104186170079986375983104, 30465325617282819320153702741810711315799162981153066417419, [1048573, 1048447, 833023, 131071, 15607, 1471, 211, 127], 1048573, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch63
    · exact branch64
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch70 :
    TernarySound.Refuted 12 8 88 (55867501960434431280228168146455928549098389504, 34877886572820366236561406790393569199995689561, [1048447, 524287, 131071, 15607, 1627, 1471, 211, 127], 1048447, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(58581210000660573345233971186001878822442294675767296, 36572010157321969885769904002423356036747080190046453, [1048573, 1048447, 131071, 15607, 1627, 1471, 211, 127], 1048573, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch67
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch71 :
    TernarySound.Refuted 12 8 88 (26639700870721068992723545144298519396352, 16631056451003374953102179466319249676039, [262111, 131071, 15607, 1627, 1471, 211, 127], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch72 :
    TernarySound.Refuted 12 8 88 (50758858685062107651011643153103038971904, 31688605613383103071611453832946952363527, [499423, 131071, 8191, 1627, 1471, 211, 127], 499423, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(42283347497265177163876323025970505936531357696, 26397337313877232670022988106282969098722352121, [833023, 499423, 131071, 8191, 1471, 211, 127], 833023, 6),
        (26612260502273842296133592365454086096501604352, 16613923971223786960105954295714258813816480249, [524287, 499423, 131071, 8191, 1627, 1471, 211, 127], 524287, 6),
        (34850727820011532740538688119061627939875454976, 21757174793909544887246922921524546864131093511, [686593, 499423, 131071, 8191, 1471, 127], 686593, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch59
    · exact branch60
    · exact branch61
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch73 :
    TernarySound.Refuted 12 8 88 (203244788137215187017238961367023616, 126885859198475444248553680572508409, [262111, 15607, 1627, 1471, 211, 127], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch74 :
    TernarySound.Refuted 12 8 88 (101634800660485094130461578044112896, 63450433026478762635304048537906649, [131071, 15607, 8191, 1627, 1471, 211, 127], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(26639700870721068992723545144298519396352, 16631056451003374953102179466319249676039, [262111, 131071, 15607, 1627, 1471, 211, 127], 262111, 6),
        (50758858685062107651011643153103038971904, 31688605613383103071611453832946952363527, [499423, 131071, 8191, 1627, 1471, 211, 127], 499423, 6),
        (36585783597300503134554101758358794910419648512, 22840365584233112132000383397955921336731985959, [686593, 524287, 131071, 15607, 8191, 1471, 127], 686593, 6),
        (44388438866866961149032464692605931265722417152, 27711540694522984894304712368630958165446617049, [833023, 524287, 131071, 15607, 8191, 1471, 211, 127], 833023, 6),
        (55867501960434431280228168146455928549098389504, 34877886572820366236561406790393569199995689561, [1048447, 524287, 131071, 15607, 1627, 1471, 211, 127], 1048447, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact branch71
    · exact branch72
    · exact branch68
    · exact branch69
    · exact branch70
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch75 :
    TernarySound.Refuted 12 8 88 (134504704218079212915503528923271428098839693975678966976423516607274981351988869971574784, 83970625103875974587610364694387365797088244558365349557379831898910736386273097404170713, [127860223, 106626943, 67108351, 12050431, 1048573, 16381, 211, 127], 127860223, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch76 :
    TernarySound.Refuted 12 8 88 (9865862322698493437572211751332882356700131589748454583607414246724337664, 6159209415690036269332730600560313091743388406067188340036971192344208217, [67108351, 12050431, 1048573, 833023, 249727, 16381, 211, 127], 67108351, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(134504704218079212915503528923271428098839693975678966976423516607274981351988869971574784, 83970625103875974587610364694387365797088244558365349557379831898910736386273097404170713, [127860223, 106626943, 67108351, 12050431, 1048573, 16381, 211, 127], 127860223, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch75
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch77 :
    TernarySound.Refuted 12 8 88 (147013926414084694518682439874739918463504089472327596177706975232, 91780073923885214663264942995847314021222014620314368029054553767, [12050431, 1048573, 833023, 249727, 131071, 16381, 211, 127], 12050431, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(9865862322698493437572211751332882356700131589748454583607414246724337664, 6159209415690036269332730600560313091743388406067188340036971192344208217, [67108351, 12050431, 1048573, 833023, 249727, 16381, 211, 127], 67108351, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch76
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch78 :
    TernarySound.Refuted 12 8 88 (16916966926341235911394224562426430156888690851797288345133810029670705599086592, 10561179801578852708125161693129836442636218720230597531262325477291580176866189, [33548287, 5978143, 4194271, 1728511, 833023, 524287, 249727], 33548287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch79 :
    TernarySound.Refuted 12 8 88 (13790706006452149321376491498827272021793251655169829978084521330379016231256506448484801445888, 8609470238495152657509330923000049976038588575670104840036461738000843909008310186887876984479, [33554167, 24100861, 16777183, 1728511, 833023, 249727, 16381, 127], 33554167, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch80 :
    TernarySound.Refuted 12 8 88 (410998300016026304731397050251023122426795134815139209474200681428876920186383594684416, 256584234038507129606565137587830744719086263583003113742518529457186164359505935190937, [24100861, 16777183, 4194271, 1728511, 833023, 249727, 16381, 127], 24100861, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(13790706006452149321376491498827272021793251655169829978084521330379016231256506448484801445888, 8609470238495152657509330923000049976038588575670104840036461738000843909008310186887876984479, [33554167, 24100861, 16777183, 1728511, 833023, 249727, 16381, 127], 33554167, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch79
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch81 :
    TernarySound.Refuted 12 8 88 (17053261415132218288764818878719903148144457854459280729220418814433978344275968, 10646268365205173773939658736168419241083804582043899333825398580456779712538317, [16777183, 12050431, 4194271, 1728511, 833023, 249727, 16381, 127], 16777183, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(410998300016026304731397050251023122426795134815139209474200681428876920186383594684416, 256584234038507129606565137587830744719086263583003113742518529457186164359505935190937, [24100861, 16777183, 4194271, 1728511, 833023, 249727, 16381, 127], 24100861, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch80
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch82 :
    TernarySound.Refuted 12 8 88 (504257234418079274608415921623971695869806854281127202232609009129488384, 314805337201832472344270862268760143927355179721414614441039134942764147, [5978143, 4194271, 1728511, 833023, 524287, 249727, 16381], 5978143, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(16916966926341235911394224562426430156888690851797288345133810029670705599086592, 10561179801578852708125161693129836442636218720230597531262325477291580176866189, [33548287, 5978143, 4194271, 1728511, 833023, 524287, 249727], 33548287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch78
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch83 :
    TernarySound.Refuted 12 8 88 (1016455527645892081100428944375879953879295706267469006075180364859441152, 634568292257715361031685637342599126509128772216640858827456229121228499, [12050431, 4194271, 1728511, 833023, 524287, 249727, 16381, 127], 12050431, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(17053261415132218288764818878719903148144457854459280729220418814433978344275968, 10646268365205173773939658736168419241083804582043899333825398580456779712538317, [16777183, 12050431, 4194271, 1728511, 833023, 249727, 16381, 127], 16777183, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch81
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch84 :
    TernarySound.Refuted 12 8 88 (20110792007888413870216697023219767341869778674966528524288, 12555074663834488075125944343401159032919304103355535069299, [1728511, 833023, 524287, 249727, 131071, 16381, 1471, 127], 1728511, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(504257234418079274608415921623971695869806854281127202232609009129488384, 314805337201832472344270862268760143927355179721414614441039134942764147, [5978143, 4194271, 1728511, 833023, 524287, 249727, 16381], 5978143, 6),
        (1016455527645892081100428944375879953879295706267469006075180364859441152, 634568292257715361031685637342599126509128772216640858827456229121228499, [12050431, 4194271, 1728511, 833023, 524287, 249727, 16381, 127], 12050431, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch82
    · exact branch83
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch85 :
    TernarySound.Refuted 12 8 88 (24209153682452987219504700464384764438404857813118241210368, 15113666278684215636719812249425595501525927641354398294129, [1653031, 1048573, 249727, 131071, 16381, 1471, 211], 1653031, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch86 :
    TernarySound.Refuted 12 8 88 (14645302500165143336308492796500469705610573668941824, 9143002326444099134692460243894757872977534989576359, [1048573, 249727, 131071, 16381, 1627, 1471, 211, 127], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(24209153682452987219504700464384764438404857813118241210368, 15113666278684215636719812249425595501525927641354398294129, [1653031, 1048573, 249727, 131071, 16381, 1471, 211], 1653031, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch85
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch87 :
    TernarySound.Refuted 12 8 88 (11634742488272232920695197385508325855921034204545024, 7263520257513251622422966555261238738381939197005709, [833023, 524287, 249727, 131071, 16381, 1471, 211, 127], 833023, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(20110792007888413870216697023219767341869778674966528524288, 12555074663834488075125944343401159032919304103355535069299, [1728511, 833023, 524287, 249727, 131071, 16381, 1471, 127], 1728511, 6),
        (147013926414084694518682439874739918463504089472327596177706975232, 91780073923885214663264942995847314021222014620314368029054553767, [12050431, 1048573, 833023, 249727, 131071, 16381, 211, 127], 12050431, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch84
    · exact branch77
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch88 :
    TernarySound.Refuted 12 8 88 (26639700870721068992723545144298519396352, 16631103651588204671717813212715323559309, [249727, 131071, 16381, 1627, 1471, 211, 127], 249727, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(14645302500165143336308492796500469705610573668941824, 9143002326444099134692460243894757872977534989576359, [1048573, 249727, 131071, 16381, 1627, 1471, 211, 127], 1048573, 6),
        (11634742488272232920695197385508325855921034204545024, 7263520257513251622422966555261238738381939197005709, [833023, 524287, 249727, 131071, 16381, 1471, 211, 127], 833023, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch86
    · exact branch87
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch89 :
    TernarySound.Refuted 12 8 88 (813864637274215094091327209472, 508099722149013412660978718477, [16381, 1951, 1627, 1471, 211, 127], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(26639700870721068992723545144298519396352, 16631103651588204671717813212715323559309, [249727, 131071, 16381, 1627, 1471, 211, 127], 249727, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch88
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch90 :
    TernarySound.Refuted 12 8 88 (6064504370941434789888, 3786793484164359661487, [1951, 1627, 1471, 211, 127], 1951, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(813864637274215094091327209472, 508099722149013412660978718477, [16381, 1951, 1627, 1471, 211, 127], 16381, 6),
        (203244788137215187017238961367023616, 126885859198475444248553680572508409, [262111, 15607, 1627, 1471, 211, 127], 262111, 6),
        (101634800660485094130461578044112896, 63450433026478762635304048537906649, [131071, 15607, 8191, 1627, 1471, 211, 127], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch89
    · exact branch73
    · exact branch74
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch91 :
    TernarySound.Refuted 12 8 88 (1908363491278848, 1192962518445731, [1471, 211, 127, 61, 37, 11], 1471, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(6064504370941434789888, 3786793484164359661487, [1951, 1627, 1471, 211, 127], 1951, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch90
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch92 :
    TernarySound.Refuted 12 8 88 (3009277209014724801741139690009461679919726592, 1878682246797365649770965911957890746375887611, [1048447, 524287, 36037, 6781, 733, 127, 11], 1048447, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch93 :
    TernarySound.Refuted 12 8 88 (2870220753928401600977005717030755631104, 1791871450628754386030925656669236257413, [524287, 36037, 8191, 6781, 733, 127, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3009277209014724801741139690009461679919726592, 1878682246797365649770965911957890746375887611, [1048447, 524287, 36037, 6781, 733, 127, 11], 1048447, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch92
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch94 :
    TernarySound.Refuted 12 8 88 (1239149929621997315726759327692146868224, 773596918766874346300982509173294293687, [216991, 37591, 8191, 733, 487, 11], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch95 :
    TernarySound.Refuted 12 8 88 (2993987973296977440033509043637831335936, 1869141152165427369794614600545363380759, [524287, 37591, 8191, 6781, 733, 487, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch96 :
    TernarySound.Refuted 12 8 88 (23158349482278845525940444395326122026400362444399537389818467057664, 14457651462676765912399865683225344020546998450350024387996269872697, [1048573, 433981, 262111, 131071, 85711, 733, 127, 37], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch97 :
    TernarySound.Refuted 12 8 88 (50884103476380348539149525278877777422408920664964595712, 31766816118768360880740496944272137552312361463465601427, [524221, 216991, 131071, 85711, 733, 127, 37], 524221, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch98 :
    TernarySound.Refuted 12 8 88 (42124872658695164300081242831430072757976331035367964672, 26298440211359735728604236771079690678339995803823702547, [433981, 262111, 131071, 85711, 733, 127, 37], 433981, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(23158349482278845525940444395326122026400362444399537389818467057664, 14457651462676765912399865683225344020546998450350024387996269872697, [1048573, 433981, 262111, 131071, 85711, 733, 127, 37], 1048573, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch96
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch99 :
    TernarySound.Refuted 12 8 88 (160713254863169806418940158525477935989105157472256, 100333218412656224762044465020848765135152648320077, [433981, 131071, 85711, 8191, 733, 127, 37], 433981, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch100 :
    TernarySound.Refuted 12 8 88 (370281439022795233738841553542703722457464832, 231167081487252578463959710944812582065207529, [216967, 131071, 85711, 8191, 6781, 127], 216967, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch101 :
    TernarySound.Refuted 12 8 88 (370322397848689130929255495678341350537822208, 231192652242047980814930757385343517654350417, [216991, 131071, 85711, 8191, 733, 127, 37], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(160713254863169806418940158525477935989105157472256, 100333218412656224762044465020848765135152648320077, [433981, 131071, 85711, 8191, 733, 127, 37], 433981, 6),
        (50884103476380348539149525278877777422408920664964595712, 31766816118768360880740496944272137552312361463465601427, [524221, 216991, 131071, 85711, 733, 127, 37], 524221, 6),
        (42124872658695164300081242831430072757976331035367964672, 26298440211359735728604236771079690678339995803823702547, [433981, 262111, 131071, 85711, 733, 127, 37], 433981, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch99
    · exact branch97
    · exact branch98
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch102 :
    TernarySound.Refuted 12 8 88 (1706617745579049600580922318234503348224, 1065448116475097957126935022122316214287, [131071, 85711, 8191, 6781, 733, 127, 37], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(370281439022795233738841553542703722457464832, 231167081487252578463959710944812582065207529, [216967, 131071, 85711, 8191, 6781, 127], 216967, 6),
        (370322397848689130929255495678341350537822208, 231192652242047980814930757385343517654350417, [216991, 131071, 85711, 8191, 733, 127, 37], 216991, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch100
    · exact branch101
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch103 :
    TernarySound.Refuted 12 8 88 (2825335676946175620492977109362345508864, 1763873413966842252023184055857844356527, [216991, 85711, 8191, 733, 127, 37], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch104 :
    TernarySound.Refuted 12 8 88 (1132466216456454236117801667015603510268919808, 707005370043698455266912248708214520375441217, [262111, 216991, 131071, 733, 487, 127, 37, 11], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch105 :
    TernarySound.Refuted 12 8 88 (4320543189386423498801282150437994102784, 2697351007945864367641618431535549902047, [216991, 131071, 8191, 733, 487, 127, 37, 11], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1132466216456454236117801667015603510268919808, 707005370043698455266912248708214520375441217, [262111, 216991, 131071, 733, 487, 127, 37, 11], 262111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch104
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch106 :
    TernarySound.Refuted 12 8 88 (4320065323674575715638901828713642459136, 2697052671037003167200939330363810736839, [216967, 131071, 8191, 6781, 487, 127, 11], 216967, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch107 :
    TernarySound.Refuted 12 8 88 (32963128581134212484750992969039872, 20579312036574561631799699640161057, [216991, 8191, 733, 487, 127, 37, 11], 216991, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch108 :
    TernarySound.Refuted 12 8 88 (5710578867525057678286569678569472, 3565110621025177755303134734497257, [37591, 8191, 6781, 733, 487, 11], 37591, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1239149929621997315726759327692146868224, 773596918766874346300982509173294293687, [216991, 37591, 8191, 733, 487, 11], 216991, 6),
        (2993987973296977440033509043637831335936, 1869141152165427369794614600545363380759, [524287, 37591, 8191, 6781, 733, 487, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch94
    · exact branch95
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch109 :
    TernarySound.Refuted 12 8 88 (19911071326990965099180071847985152, 12430704535883351694962548822465217, [131071, 8191, 6781, 733, 487, 127, 37, 11], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(4320543189386423498801282150437994102784, 2697351007945864367641618431535549902047, [216991, 131071, 8191, 733, 487, 127, 37, 11], 216991, 6),
        (4320065323674575715638901828713642459136, 2697052671037003167200939330363810736839, [216967, 131071, 8191, 6781, 487, 127, 11], 216967, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch105
    · exact branch106
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch110 :
    TernarySound.Refuted 12 8 88 (13020460095055004887244585557819392, 8128786050881567678028969200832497, [85711, 8191, 6781, 733, 127, 37], 85711, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1706617745579049600580922318234503348224, 1065448116475097957126935022122316214287, [131071, 85711, 8191, 6781, 733, 127, 37], 131071, 6),
        (2825335676946175620492977109362345508864, 1763873413966842252023184055857844356527, [216991, 85711, 8191, 733, 127, 37], 216991, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch102
    · exact branch103
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch111 :
    TernarySound.Refuted 12 8 88 (5474511630875399782136928018628608, 3417730080335301821389669506719099, [36037, 8191, 6781, 733, 127, 11], 36037, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2870220753928401600977005717030755631104, 1791871450628754386030925656669236257413, [524287, 36037, 8191, 6781, 733, 127, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch93
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch112 :
    TernarySound.Refuted 12 8 88 (5620653980573063972170973061316608, 3509010091416608541330860901330359, [32251, 9397, 6781, 487], 32251, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch113 :
    TernarySound.Refuted 12 8 88 (151909418693473549645844054016, 94839472773407936881251755327, [8191, 6781, 733, 487, 127, 37, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(32963128581134212484750992969039872, 20579312036574561631799699640161057, [216991, 8191, 733, 487, 127, 37, 11], 216991, 6),
        (5710578867525057678286569678569472, 3565110621025177755303134734497257, [37591, 8191, 6781, 733, 487, 11], 37591, 6),
        (19911071326990965099180071847985152, 12430704535883351694962548822465217, [131071, 8191, 6781, 733, 487, 127, 37, 11], 131071, 6),
        (13020460095055004887244585557819392, 8128786050881567678028969200832497, [85711, 8191, 6781, 733, 127, 37], 85711, 6),
        (5474511630875399782136928018628608, 3417730080335301821389669506719099, [36037, 8191, 6781, 733, 127, 11], 36037, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact branch107
    · exact branch108
    · exact branch109
    · exact branch110
    · exact branch111
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch114 :
    TernarySound.Refuted 12 8 88 (288983933217662572959086149632, 180427726068613829864552081951, [15583, 6781, 733, 127, 37, 11], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch115 :
    TernarySound.Refuted 12 8 88 (23769862922201444275884453127288637748472110253078267228839085837871450868665592415592606859264, 14839408402582824829438208110460539510906072952055284557789416893873588596556160819636062363873, [455132315647, 2147483647, 384303103, 33554167, 1994623, 524287, 9397, 8191, 11], 455132315647, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch116 :
    TernarySound.Refuted 12 8 88 (24319751832434983662569428811653749749406225478887531385966275300704649216, 15182701349225393623400973818406914565586723257923730818046177023345795297, [384303103, 33554167, 1994623, 524287, 9397, 8191, 3391, 11], 384303103, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(23769862922201444275884453127288637748472110253078267228839085837871450868665592415592606859264, 14839408402582824829438208110460539510906072952055284557789416893873588596556160819636062363873, [455132315647, 2147483647, 384303103, 33554167, 1994623, 524287, 9397, 8191, 11], 455132315647, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch115
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch117 :
    TernarySound.Refuted 12 8 88 (67948783625464921226855457379045595448974329642322926631783133996883378176, 42420091194200928311903874082155228683706009837100635459331293465113837057, [1073733343, 1994623, 524287, 9397, 8191, 3391, 733, 11], 1073733343, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch118 :
    TernarySound.Refuted 12 8 88 (46715157680857376530556283447214842629145928341437440916017074520316706816, 29164043010063638640426801967603055680376457535268256874641564414664220897, [738197503, 33554167, 1994623, 524287, 9397, 8191, 3391, 733], 738197503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch119 :
    TernarySound.Refuted 12 8 88 (63282735890769655772984411834606856959984964052977129703241416704, 39507100595087814379164598674621980779548176736745554766041472799, [33554167, 1994623, 524287, 9397, 8191, 3391, 733, 11], 33554167, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(24319751832434983662569428811653749749406225478887531385966275300704649216, 15182701349225393623400973818406914565586723257923730818046177023345795297, [384303103, 33554167, 1994623, 524287, 9397, 8191, 3391, 11], 384303103, 6),
        (67948783625464921226855457379045595448974329642322926631783133996883378176, 42420091194200928311903874082155228683706009837100635459331293465113837057, [1073733343, 1994623, 524287, 9397, 8191, 3391, 733, 11], 1073733343, 6),
        (46715157680857376530556283447214842629145928341437440916017074520316706816, 29164043010063638640426801967603055680376457535268256874641564414664220897, [738197503, 33554167, 1994623, 524287, 9397, 8191, 3391, 733], 738197503, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch116
    · exact branch117
    · exact branch118
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch120 :
    TernarySound.Refuted 12 8 88 (26793719635081914052456208532644480976815847290212678387995276510071095296, 16727187303513004901493031504270832049160223451170192329945970254067709209, [738197503, 16777183, 4811263, 1994623, 131071, 8191, 3391, 733], 738197503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch121 :
    TernarySound.Refuted 12 8 88 (26793666933087259057064617278476830201629294591424001111718520947996622848, 16727154401917068859857413877585708730275012618041092597513980326910222053, [738196051, 4811263, 1994623, 131071, 8191, 3391, 733], 738196051, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch122 :
    TernarySound.Refuted 12 8 88 (36296139569556054814913338602462249691941314516030493633307213824, 22659501333362008001120306558759562817378188085215173546781788903, [16777183, 4811263, 1994623, 131071, 8191, 3391, 733, 11], 16777183, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(26793719635081914052456208532644480976815847290212678387995276510071095296, 16727187303513004901493031504270832049160223451170192329945970254067709209, [738197503, 16777183, 4811263, 1994623, 131071, 8191, 3391, 733], 738197503, 6),
        (26793666933087259057064617278476830201629294591424001111718520947996622848, 16727154401917068859857413877585708730275012618041092597513980326910222053, [738196051, 4811263, 1994623, 131071, 8191, 3391, 733], 738196051, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch120
    · exact branch121
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch123 :
    TernarySound.Refuted 12 8 88 (120181073798256762297838175425265320090154607914883973070960197632, 75028456126965668202768161620238641151518273350638594594511220601, [55551361, 4811263, 1994623, 524287, 131071, 733, 11], 55551361, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch124 :
    TernarySound.Refuted 12 8 88 (2163422632162587882144782974452819358239220271770905870336, 1350614184357529389833818142101660500298422451803450766841, [4811263, 1994623, 524287, 131071, 8191, 3391, 733, 11], 4811263, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(36296139569556054814913338602462249691941314516030493633307213824, 22659501333362008001120306558759562817378188085215173546781788903, [16777183, 4811263, 1994623, 131071, 8191, 3391, 733, 11], 16777183, 6),
        (120181073798256762297838175425265320090154607914883973070960197632, 75028456126965668202768161620238641151518273350638594594511220601, [55551361, 4811263, 1994623, 524287, 131071, 733, 11], 55551361, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch122
    · exact branch123
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch125 :
    TernarySound.Refuted 12 8 88 (1885987335187975925166268817471702977704139886674499862528, 1177412647290210315135065003241534226719089069823892655897, [4194271, 1994623, 524287, 9397, 8191, 3391, 733, 11], 4194271, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(63282735890769655772984411834606856959984964052977129703241416704, 39507100595087814379164598674621980779548176736745554766041472799, [33554167, 1994623, 524287, 9397, 8191, 3391, 733, 11], 33554167, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch119
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch126 :
    TernarySound.Refuted 12 8 88 (2974706119223558337949076589872626617578927873684995571712, 1857094608761325047199364507705707985229181994502037220409, [6615487, 1994623, 524287, 131071, 8191, 3391, 733], 6615487, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch127 :
    TernarySound.Refuted 12 8 88 (449657851276210967044166143128462574125888804225024, 280719259029807638832842466126183602995392779776007, [1994623, 524287, 131071, 9397, 8191, 3391, 733, 11], 1994623, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2163422632162587882144782974452819358239220271770905870336, 1350614184357529389833818142101660500298422451803450766841, [4811263, 1994623, 524287, 131071, 8191, 3391, 733, 11], 4811263, 6),
        (1885987335187975925166268817471702977704139886674499862528, 1177412647290210315135065003241534226719089069823892655897, [4194271, 1994623, 524287, 9397, 8191, 3391, 733, 11], 4194271, 6),
        (2974706119223558337949076589872626617578927873684995571712, 1857094608761325047199364507705707985229181994502037220409, [6615487, 1994623, 524287, 131071, 8191, 3391, 733], 6615487, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch124
    · exact branch125
    · exact branch126
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch128 :
    TernarySound.Refuted 12 8 88 (782700964955893862033663468812700945100401207672832, 488636921204529898577591966305255115188969367506439, [1736191, 1048447, 131071, 15583, 9397, 733, 11], 1736191, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch129 :
    TernarySound.Refuted 12 8 88 (225434894634884051853465185984156700273278976, 140738003637683732130253419381097883156562809, [524287, 131071, 15583, 9397, 8191, 3391, 733, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(449657851276210967044166143128462574125888804225024, 280719259029807638832842466126183602995392779776007, [1994623, 524287, 131071, 9397, 8191, 3391, 733, 11], 1994623, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch127
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch130 :
    TernarySound.Refuted 12 8 88 (429982938070076087672167179077447319552, 268436950825947872310878239172624694407, [131071, 15583, 9397, 8191, 3391, 733, 11], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(225434894634884051853465185984156700273278976, 140738003637683732130253419381097883156562809, [524287, 131071, 15583, 9397, 8191, 3391, 733, 11], 524287, 6),
        (782700964955893862033663468812700945100401207672832, 488636921204529898577591966305255115188969367506439, [1736191, 1048447, 131071, 15583, 9397, 733, 11], 1736191, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch129
    · exact branch128
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch131 :
    TernarySound.Refuted 12 8 88 (85194160522835986603304776357321379075291433137388650496, 53186296499854588257406116104626191156145767699054384353, [1048573, 342847, 131071, 16381, 9397, 3391, 733], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch132 :
    TernarySound.Refuted 12 8 88 (121945320907670134078546572765286873803555089130794778624, 76129948045504182155201205258542776100165734929163082429, [720763, 713941, 524287, 131071, 9397, 3391], 720763, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch133 :
    TernarySound.Refuted 12 8 88 (169188972961565968997545067130554347613858473967616, 105624106738975477591387467528914186910490320575783, [713941, 524287, 131071, 16381, 9397, 3391, 11], 713941, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(121945320907670134078546572765286873803555089130794778624, 76129948045504182155201205258542776100165734929163082429, [720763, 713941, 524287, 131071, 9397, 3391], 720763, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch132
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch134 :
    TernarySound.Refuted 12 8 88 (452000801556980651196447813632362807296, 282183513539103644761887726104521922549, [131071, 16381, 9397, 3391, 733, 487, 11], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(169188972961565968997545067130554347613858473967616, 105624106738975477591387467528914186910490320575783, [713941, 524287, 131071, 16381, 9397, 3391, 11], 713941, 6),
        (85194160522835986603304776357321379075291433137388650496, 53186296499854588257406116104626191156145767699054384353, [1048573, 342847, 131071, 16381, 9397, 3391, 733], 1048573, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch133
    · exact branch131
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch135 :
    TernarySound.Refuted 12 8 88 (44446046359489554954408904799698497080131584, 27747502692531558765693576952571573354380367, [131071, 85711, 18793, 8191, 3391, 733], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch136 :
    TernarySound.Refuted 12 8 88 (1581017143900549952652439087910243076348479476066856483722688707367735918592, 987021263648638390046919748587021728061124168112464342647424958898093020867, [33554167, 1048573, 262111, 150343, 3391, 733, 487, 11], 33554167, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch137 :
    TernarySound.Refuted 12 8 88 (216105170750198806513781399274617690594826070519532727469669753373524840056242747973165959104954368, 134913394482593879008623656863198798305308547474829431691153894962797661043612141775664083491398479, [738197503, 33554167, 16777183, 9621943, 262111, 3391, 733, 487], 738197503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch138 :
    TernarySound.Refuted 12 8 88 (314332311323152283623613395376821034664376142075546346988798763081986941506449030010506114548891648, 196236114975416383952828142948361259057173593997679526212828188292958223708511425002982910946327599, [1073733343, 16777183, 9621943, 262111, 3391, 733, 487, 11], 1073733343, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch139 :
    TernarySound.Refuted 12 8 88 (216104745681424895719486627437253490099118699924773314192758584136515474120933704088251852111478784, 134913129114250051481057066704264373726721021003595982595709290681258272008041487285344223571404643, [738196051, 33554167, 9621943, 262111, 3391, 733, 487], 738196051, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch140 :
    TernarySound.Refuted 12 8 88 (292747089470244004663799837603647181384707134582146633036664607001332857468240298971758592, 182760567374330280020770615994888834384622061604060223556667726851952872351577355275426993, [33554167, 16777183, 9621943, 262111, 3391, 733, 487, 11], 33554167, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(216105170750198806513781399274617690594826070519532727469669753373524840056242747973165959104954368, 134913394482593879008623656863198798305308547474829431691153894962797661043612141775664083491398479, [738197503, 33554167, 16777183, 9621943, 262111, 3391, 733, 487], 738197503, 6),
        (314332311323152283623613395376821034664376142075546346988798763081986941506449030010506114548891648, 196236114975416383952828142948361259057173593997679526212828188292958223708511425002982910946327599, [1073733343, 16777183, 9621943, 262111, 3391, 733, 487, 11], 1073733343, 6),
        (216104745681424895719486627437253490099118699924773314192758584136515474120933704088251852111478784, 134913129114250051481057066704264373726721021003595982595709290681258272008041487285344223571404643, [738196051, 33554167, 9621943, 262111, 3391, 733, 487], 738196051, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch137
    · exact branch138
    · exact branch139
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch141 :
    TernarySound.Refuted 12 8 88 (11233976561700247134238428152768544290768312138906126046461952, 7013318456798140753409832269521026613834979120194283358078731, [1048573, 262111, 150343, 131071, 3391, 733, 487, 11], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1581017143900549952652439087910243076348479476066856483722688707367735918592, 987021263648638390046919748587021728061124168112464342647424958898093020867, [33554167, 1048573, 262111, 150343, 3391, 733, 487, 11], 33554167, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch136
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch142 :
    TernarySound.Refuted 12 8 88 (10713575352526619136311245703945114308354309890294939648, 6688440820808985882155874955316441119345032840054324647, [524287, 262111, 150343, 131071, 3391, 733, 487, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(11233976561700247134238428152768544290768312138906126046461952, 7013318456798140753409832269521026613834979120194283358078731, [1048573, 262111, 150343, 131071, 3391, 733, 487, 11], 1048573, 6),
        (292747089470244004663799837603647181384707134582146633036664607001332857468240298971758592, 182760567374330280020770615994888834384622061604060223556667726851952872351577355275426993, [33554167, 16777183, 9621943, 262111, 3391, 733, 487, 11], 33554167, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch141
    · exact branch140
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch143 :
    TernarySound.Refuted 12 8 88 (10712226673988741563559253397776633668812013701076877312, 6687598844764999681719430245172853952175378104828306101, [524221, 150343, 131071, 3391, 733, 487, 11], 524221, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch144 :
    TernarySound.Refuted 12 8 88 (17671330087460536721083465154836595213740248365893081254505589243904, 11032128566936274427043302633555299930010997265213546108313032691199, [1202743, 1048447, 524287, 342847, 131071, 3391, 733], 1202743, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch145 :
    TernarySound.Refuted 12 8 88 (14694277241125192015166709709286068066327883806158006893150208, 9173576053495931734586876415367822836407022545491221148548587, [1048573, 342847, 150343, 131071, 8191, 3391, 733], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch146 :
    TernarySound.Refuted 12 8 88 (1938273301935757400754182821530109723108348490879264342926805052480288227194448797520715841536, 1210054542877547464868413107559083271479976238801693638901190480194922709814330512159061061461, [5711527, 4194271, 2096893, 1202743, 1048573, 3391, 11], 5711527, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch147 :
    TernarySound.Refuted 12 8 88 (339361603748726680628053092190060124560073677460613752209006950938573395279590469926912, 211861826596906127707776415581872110817295661703375233786199466481542100705175780865443, [4194271, 2096893, 1202743, 1048573, 713941, 3391, 11], 4194271, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1938273301935757400754182821530109723108348490879264342926805052480288227194448797520715841536, 1210054542877547464868413107559083271479976238801693638901190480194922709814330512159061061461, [5711527, 4194271, 2096893, 1202743, 1048573, 3391, 11], 5711527, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch146
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch148 :
    TernarySound.Refuted 12 8 88 (66992685288948483055113297776661803540311478407142168318021523542732554610147328, 41823218934868335006847682287734913284503518921946999619466266464224067830615871, [1736191, 1202743, 1048573, 1048447, 713941, 131071, 11], 1736191, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch149 :
    TernarySound.Refuted 12 8 88 (38585988928038191084346257658520373057997893324668106014784956699911389184, 24089065624040405120662232604439784150766545225696366136828417186947788481, [1202743, 1048573, 1048447, 713941, 131071, 3391, 11], 1202743, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(66992685288948483055113297776661803540311478407142168318021523542732554610147328, 41823218934868335006847682287734913284503518921946999619466266464224067830615871, [1736191, 1202743, 1048573, 1048447, 713941, 131071, 11], 1736191, 6),
        (339361603748726680628053092190060124560073677460613752209006950938573395279590469926912, 211861826596906127707776415581872110817295661703375233786199466481542100705175780865443, [4194271, 2096893, 1202743, 1048573, 713941, 3391, 11], 4194271, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch148
    · exact branch147
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch150 :
    TernarySound.Refuted 12 8 88 (36798536801444810842483465791179614464976142193748944771456241238016, 22973188918692742537393421921449230669458917238662798047277983685397, [1202743, 1048447, 713941, 524287, 131071, 3391, 11], 1202743, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch151 :
    TernarySound.Refuted 12 8 88 (30595485657334238077665293521463931198140370846787799208689664, 19100663166356189591120814605821219220946550708391400363400979, [1048447, 713941, 524287, 150343, 131071, 3391, 11], 1048447, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(36798536801444810842483465791179614464976142193748944771456241238016, 22973188918692742537393421921449230669458917238662798047277983685397, [1202743, 1048447, 713941, 524287, 131071, 3391, 11], 1202743, 6),
        (38585988928038191084346257658520373057997893324668106014784956699911389184, 24089065624040405120662232604439784150766545225696366136828417186947788481, [1202743, 1048573, 1048447, 713941, 131071, 3391, 11], 1202743, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch150
    · exact branch149
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch152 :
    TernarySound.Refuted 12 8 88 (29181691087525788668265181984670609508664588846359379968, 18218053145610783941506642306021400434114982167330728557, [713941, 524287, 150343, 131071, 8191, 3391, 11], 713941, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(30595485657334238077665293521463931198140370846787799208689664, 19100663166356189591120814605821219220946550708391400363400979, [1048447, 713941, 524287, 150343, 131071, 3391, 11], 1048447, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch151
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch153 :
    TernarySound.Refuted 12 8 88 (26728785575484390600262609532823483380061211459584, 16686717202308162817080823761482355012826338322937, [342847, 150343, 131071, 8191, 3391, 733], 342847, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(14694277241125192015166709709286068066327883806158006893150208, 9173576053495931734586876415367822836407022545491221148548587, [1048573, 342847, 150343, 131071, 8191, 3391, 733], 1048573, 6),
        (17671330087460536721083465154836595213740248365893081254505589243904, 11032128566936274427043302633555299930010997265213546108313032691199, [1202743, 1048447, 524287, 342847, 131071, 3391, 733], 1202743, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch145
    · exact branch144
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch154 :
    TernarySound.Refuted 12 8 88 (20434523301175344727156154067888477913578624516096, 12757212787669703582495608236169199540223261000281, [262111, 150343, 131071, 3391, 733, 487, 11], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(10713575352526619136311245703945114308354309890294939648, 6688440820808985882155874955316441119345032840054324647, [524287, 262111, 150343, 131071, 3391, 733, 487, 11], 524287, 6),
        (10712226673988741563559253397776633668812013701076877312, 6687598844764999681719430245172853952175378104828306101, [524221, 150343, 131071, 3391, 733, 487, 11], 524221, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch142
    · exact branch143
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch155 :
    TernarySound.Refuted 12 8 88 (40874036108711616165269982694211307793440628015104, 25517589192399349444151046523482193114157867621177, [524287, 150343, 131071, 8191, 3391, 733, 487, 11], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(29181691087525788668265181984670609508664588846359379968, 18218053145610783941506642306021400434114982167330728557, [713941, 524287, 150343, 131071, 8191, 3391, 11], 713941, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch152
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch156 :
    TernarySound.Refuted 12 8 88 (135918449031390309737376643350506025605136384, 84854052318163822608938282701350907858851167, [262111, 131071, 18793, 3391, 733, 487, 11], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch157 :
    TernarySound.Refuted 12 8 88 (155903040322687871758698685210330794628743168, 97330552049421333342200854774658006273113511, [262111, 150343, 3391, 733, 487, 11], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch158 :
    TernarySound.Refuted 12 8 88 (518551035554992940946529130106618642432, 323733274521724851719074295628000762497, [131071, 18793, 8191, 3391, 733, 487, 11], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(135918449031390309737376643350506025605136384, 84854052318163822608938282701350907858851167, [262111, 131071, 18793, 3391, 733, 487, 11], 262111, 6),
        (26728785575484390600262609532823483380061211459584, 16686717202308162817080823761482355012826338322937, [342847, 150343, 131071, 8191, 3391, 733], 342847, 6),
        (20434523301175344727156154067888477913578624516096, 12757212787669703582495608236169199540223261000281, [262111, 150343, 131071, 3391, 733, 487, 11], 262111, 6),
        (40874036108711616165269982694211307793440628015104, 25517589192399349444151046523482193114157867621177, [524287, 150343, 131071, 8191, 3391, 733, 487, 11], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact branch156
    · exact branch153
    · exact branch154
    · exact branch155
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch159 :
    TernarySound.Refuted 12 8 88 (339096423030773582110663641355121590272, 211698260427795307624826063374595244977, [85711, 18793, 8191, 3391, 733], 85711, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(44446046359489554954408904799698497080131584, 27747502692531558765693576952571573354380367, [131071, 85711, 18793, 8191, 3391, 733], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch135
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch160 :
    TernarySound.Refuted 12 8 88 (3956230434837287452289803543904256, 2469907718120139860984308471195007, [18793, 8191, 3391, 733, 487, 11], 18793, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(518551035554992940946529130106618642432, 323733274521724851719074295628000762497, [131071, 18793, 8191, 3391, 733, 487, 11], 131071, 6),
        (339096423030773582110663641355121590272, 211698260427795307624826063374595244977, [85711, 18793, 8191, 3391, 733], 85711, 6),
        (155903040322687871758698685210330794628743168, 97330552049421333342200854774658006273113511, [262111, 150343, 3391, 733, 487, 11], 262111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch158
    · exact branch159
    · exact branch157
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch161 :
    TernarySound.Refuted 12 8 88 (3280509476242645932557427818889216, 2048027029823133052398152445412217, [15583, 9397, 8191, 3391, 733, 11], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(429982938070076087672167179077447319552, 268436950825947872310878239172624694407, [131071, 15583, 9397, 8191, 3391, 733, 11], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch130
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch162 :
    TernarySound.Refuted 12 8 88 (214965224959228102668623130116172546048, 134205633562099747206063794467927245431, [37591, 16381, 15583, 3391, 733, 11], 37591, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch163 :
    TernarySound.Refuted 12 8 88 (113135660539958319692643372197210848327943499741659136, 70630129072720510981964841255621569745595161536100677, [131071, 75181, 32251, 27127, 15583, 8191], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch164 :
    TernarySound.Refuted 12 8 88 (11480894227513426436726776684551604675805184, 7167625220931686954345994976600463551486727, [37591, 32251, 27127, 15583, 8191], 37591, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(113135660539958319692643372197210848327943499741659136, 70630129072720510981964841255621569745595161536100677, [131071, 75181, 32251, 27127, 15583, 8191], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch163
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch165 :
    TernarySound.Refuted 12 8 88 (5718376914216538164200445044588544, 3570153322925693575751211579046241, [16381, 15583, 3391, 733, 127, 37, 11], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(214965224959228102668623130116172546048, 134205633562099747206063794467927245431, [37591, 16381, 15583, 3391, 733, 11], 37591, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch162
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch166 :
    TernarySound.Refuted 12 8 88 (321046741158482687917992416521167568896, 200438317972092125767687859230950252179, [32251, 27127, 16381, 487, 127, 37], 32251, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch167 :
    TernarySound.Refuted 12 8 88 (210504971524810442284229197824, 131427005700002121054877266599, [9397, 8191, 3391, 733, 487, 11], 9397, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3956230434837287452289803543904256, 2469907718120139860984308471195007, [18793, 8191, 3391, 733, 487, 11], 18793, 6),
        (3280509476242645932557427818889216, 2048027029823133052398152445412217, [15583, 9397, 8191, 3391, 733, 11], 15583, 6),
        (452000801556980651196447813632362807296, 282183513539103644761887726104521922549, [131071, 16381, 9397, 3391, 733, 487, 11], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch160
    · exact branch161
    · exact branch134
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch168 :
    TernarySound.Refuted 12 8 88 (366938970368104348318817058816, 229105648650817787059693998527, [16381, 3391, 733, 487, 127, 37, 11], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(321046741158482687917992416521167568896, 200438317972092125767687859230950252179, [32251, 27127, 16381, 487, 127, 37], 32251, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch166
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch169 :
    TernarySound.Refuted 12 8 88 (22398911632774041528434688, 13986059987230192726921067, [8191, 3391, 733, 487, 127, 37, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(210504971524810442284229197824, 131427005700002121054877266599, [9397, 8191, 3391, 733, 487, 11], 9397, 6),
        (366938970368104348318817058816, 229105648650817787059693998527, [16381, 3391, 733, 487, 127, 37, 11], 16381, 6),
        (5718376914216538164200445044588544, 3570153322925693575751211579046241, [16381, 15583, 3391, 733, 127, 37, 11], 16381, 6),
        (11480894227513426436726776684551604675805184, 7167625220931686954345994976600463551486727, [37591, 32251, 27127, 15583, 8191], 37591, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact branch167
    · exact branch168
    · exact branch165
    · exact branch164
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch170 :
    TernarySound.Refuted 12 8 88 (25696407656837212192899072, 16045294310829217562553689, [9397, 3391, 733, 487, 11], 9397, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch171 :
    TernarySound.Refuted 12 8 88 (3759582946174842175488, 2347989153549624532541, [4663, 733, 487, 127, 37], 4663, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch172 :
    TernarySound.Refuted 12 8 88 (6603452721926309412864, 4124464755892124071637, [8191, 733, 487, 127, 53, 37, 11], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch173 :
    TernarySound.Refuted 12 8 88 (806085537344520192, 503536168464427307, [733, 487, 127, 53, 37, 11], 733, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3759582946174842175488, 2347989153549624532541, [4663, 733, 487, 127, 37], 4663, 6),
        (6603452721926309412864, 4124464755892124071637, [8191, 733, 487, 127, 53, 37, 11], 8191, 6),
        (22398911632774041528434688, 13986059987230192726921067, [8191, 3391, 733, 487, 127, 37, 11], 8191, 6),
        (25696407656837212192899072, 16045294310829217562553689, [9397, 3391, 733, 487, 11], 9397, 6),
        (151909418693473549645844054016, 94839472773407936881251755327, [8191, 6781, 733, 487, 127, 37, 11], 8191, 6),
        (288983933217662572959086149632, 180427726068613829864552081951, [15583, 6781, 733, 127, 37, 11], 15583, 6),
        (5620653980573063972170973061316608, 3509010091416608541330860901330359, [32251, 9397, 6781, 487], 32251, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact branch171
    · exact branch172
    · exact branch169
    · exact branch170
    · exact branch113
    · exact branch114
    · exact branch112
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch174 :
    TernarySound.Refuted 12 8 88 (1098209178943488, 686952480851879, [487, 367, 127, 53, 37, 11], 487, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(806085537344520192, 503536168464427307, [733, 487, 127, 53, 37, 11], 733, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch173
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch175 :
    TernarySound.Refuted 12 8 88 (2250428645376, 1410580042817, [367, 127, 61, 53, 37, 11], 367, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1098209178943488, 686952480851879, [487, 367, 127, 53, 37, 11], 487, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch174
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch176 :
    TernarySound.Refuted 12 8 88 (3535405056, 2209280249, [73, 61, 53, 23, 11], 73, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(11992093949952, 7491669324359, [3391, 73, 61, 23, 11], 3391, 6),
        (6901110669312, 4310305765799, [1951, 73, 53, 23, 11], 1951, 6),
        (8619317526528, 5384015966813, [2437, 73, 61, 11], 2437, 6),
        (42632120258002944, 26619531558271289, [8191, 1471, 73, 61, 53, 11], 8191, 6),
        (32186780161671168, 20100148797255197, [3391, 2683, 73, 23], 3391, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact branch47
    · exact branch48
    · exact branch49
    · exact branch4
    · exact branch46
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch177 :
    TernarySound.Refuted 12 8 88 (6115295232, 3843542351, [127, 61, 53, 37, 23, 11], 127, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2250428645376, 1410580042817, [367, 127, 61, 53, 37, 11], 367, 6),
        (1908363491278848, 1192962518445731, [1471, 211, 127, 61, 37, 11], 1471, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch175
    · exact branch91
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch178 :
    TernarySound.Refuted 12 8 88 (47775744, 30264113, [61, 53, 37, 23, 11], 61, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(3535405056, 2209280249, [73, 61, 53, 23, 11], 73, 6),
        (6115295232, 3843542351, [127, 61, 53, 37, 23, 11], 127, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch176
    · exact branch177
  · decide +kernel

private theorem exclude_of_refuted
    (refuted : TernarySound.Refuted 12 8 88 (47775744, 30264113, [61, 53, 37, 23, 11], 61, 6)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro p prime high mod3 far128 T allowed balance window
  have far88 : (2 : ℕ)^88 < p :=
    (by decide : (2 : ℕ)^88 ≤ 2^128).trans_lt far128
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far88 allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine refuted T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (47775744 : ℚ) / 30264113 =
      ∏ r ∈ T.filter (· ≤ 61), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([61, 53, 37, 23, 11] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 61)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 61), ¬ t ∣ r+1)
    have tops :
        ([61, 53, 37, 23, 11] : List ℕ).toFinset =
          (T.filter (· ≤ 61)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 61), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · have spent : (∑ r ∈ T.filter (· ≤ 61), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    exact spent.ge

end PublicNo43After53

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H3 :=
  PublicNo43After53.exclude_of_refuted PublicNo43After53.branch178
