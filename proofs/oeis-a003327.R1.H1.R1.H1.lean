import OMAReductions.R_oeis_a003327_R1_H1_R1
import Mathlib

-- Step oeis-a003327.R1.H1.R1.H1: even targets in (7373170279914, 7373170280034], one witness each.
-- Credit: @joe-salamy-2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  all_goals try omega
  · exact ⟨10150, 1281, 9307, 563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10087, 835, 9374, 483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11320, 3020, 8055, 746, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1370, 13739, 909, 5136, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9814, 1030, 9647, 286, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9795, 1041, 9662, 893, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 10310, 41, 9152, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 10387, 816, 9069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9766, 1085, 9695, 147, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 10331, 182, 9129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1037, 10419, 136, 9040, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10301, 1603, 9152, 459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13142, 1178, 5991, 156, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9803, 432, 9660, 316, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10412, 352, 9049, 190, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10633, 1371, 8820, 285, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14362, 1942, 4077, 342, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10103, 178, 9360, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10320, 1054, 9137, 716, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2133, 9986, 738, 9454, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨589, 10973, 312, 8476, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11015, 1112, 8430, 354, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨676, 10462, 137, 8998, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10433, 940, 9026, 304, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10682, 1970, 8747, 1180, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨592, 10819, 513, 8634, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨494, 10354, 417, 9107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9977, 473, 9486, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 10407, 130, 9054, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 10750, 890, 8700, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2588, 10622, 2139, 8742, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1081, 10240, 194, 9220, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨538, 10352, 379, 9109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1731, 10198, 618, 9252, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨244, 11251, 45, 8187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1225, 10856, 544, 8592, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10422, 280, 9039, 62, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1815, 11045, 668, 8387, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2305, 11666, 345, 7720, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 2939, 9060, 1125, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10670, 573, 8787, 233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 10316, 766, 9142, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨488, 10226, 349, 9236, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10381, 1531, 9072, 507, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9934, 830, 9527, 546, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 10662, 274, 8784, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1548, 9812, 769, 9640, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3145, 11360, 1110, 7994, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10838, 3971, 8487, 867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10071, 302, 9392, 174, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1004, 10489, 307, 8969, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨729, 10933, 266, 8517, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13630, 2290, 5259, 1296, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, 9856, 492, 9602, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨892, 9990, 13, 9472, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1025, 9918, 514, 9542, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1858, 9938, 33, 9514, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨698, 11081, 171, 8364, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 11021, 7, 8427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10545, 489, 8914, 367, by norm_num, by norm_num, by norm_num⟩
