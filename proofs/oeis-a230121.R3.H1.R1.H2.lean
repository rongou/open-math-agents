import OMAReductions.R_oeis_a230121_R3_H1_R1

namespace OMA.R_oeis_a230121_R3_H1_R1

set_option maxHeartbeats 4000000 in
theorem H2_proof : H2 := by
  intro n k hk70 hk h19
  have hr : k % 19 = 1 ∨ k % 19 = 2 ∨ k % 19 = 3 ∨ k % 19 = 6 ∨ k % 19 = 7 ∨
      k % 19 = 11 ∨ k % 19 = 12 ∨ k % 19 = 15 ∨ k % 19 = 16 ∨ k % 19 = 17 := by omega
  have he : k = 19*(k/19-3) + (3*19 + k%19) := by omega
  rw [he] at hk
  generalize k % 19 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/19-3) 19 58 114 672 986 114 710 1104 133 841 1326 209 1289 1988 hk (by decide)
  · exact family n (k/19-3) 19 59 114 744 1210 114 706 1090 133 811 1234 209 1307 2044 hk (by decide)
  · exact family n (k/19-3) 19 60 114 696 1058 114 734 1180 133 869 1416 209 1333 2126 hk (by decide)
  · exact family n (k/19-3) 19 63 57 411 734 76 510 854 228 1492 2438 247 1629 2686 hk (by decide)
  · exact family n (k/19-3) 19 64 114 744 1210 114 782 1338 133 925 1606 209 1421 2416 hk (by decide)
  · exact family n (k/19-3) 19 68 114 852 1588 114 814 1450 133 937 1648 209 1505 2710 hk (by decide)
  · exact family n (k/19-3) 19 69 57 387 650 76 554 1008 228 1700 3166 247 1829 3386 hk (by decide)
  · exact family n (k/19-3) 19 72 114 900 1772 114 862 1628 133 993 1850 209 1593 3036 hk (by decide)
  · exact family n (k/19-3) 19 73 114 852 1588 114 890 1734 133 1051 2074 209 1619 3136 hk (by decide)
  · exact family n (k/19-3) 19 74 114 924 1868 114 886 1720 133 1021 1956 209 1637 3206 hk (by decide)

end OMA.R_oeis_a230121_R3_H1_R1

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1.H2 := by
  exact OMA.R_oeis_a230121_R3_H1_R1.H2_proof
