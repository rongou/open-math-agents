import OMAReductions.R_oeis_a230121_R3_H1_R1

-- Quadratic witnesses for 10 classes modulo 13.
-- Credit: @damred

open OMA.R_oeis_a230121_R3_H1_R1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1.H1 := by
  intro n k hlarge hk hres
  have hr : k % 13 = 0 ∨ k % 13 = 2 ∨ k % 13 = 3 ∨ k % 13 = 4 ∨ k % 13 = 5 ∨
      k % 13 = 7 ∨ k % 13 = 8 ∨ k % 13 = 9 ∨ k % 13 = 10 ∨ k % 13 = 12 := by omega
  have he : k = 13*(k/13-2) + (2*13 + k%13) := by omega
  rw [he] at hk
  generalize k % 13 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/13-2) 13 26 13 31 6 52 228 246 104 430 444 117 487 508 hk (by decide)
  · exact family n (k/13-2) 13 28 0 10 18 0 24 50 169 707 738 169 707 740 hk (by decide)
  · exact family n (k/13-2) 13 29 13 69 86 52 250 298 104 448 480 117 517 572 hk (by decide)
  · exact family n (k/13-2) 13 30 13 83 120 52 228 246 104 482 558 117 539 622 hk (by decide)
  · exact family n (k/13-2) 13 31 30 156 190 33 121 96 106 542 700 115 575 732 hk (by decide)
  · exact family n (k/13-2) 13 33 30 144 160 33 209 316 106 518 640 115 575 732 hk (by decide)
  · exact family n (k/13-2) 13 34 40 184 208 41 207 250 88 506 726 105 575 796 hk (by decide)
  · exact family n (k/13-2) 13 35 13 61 66 52 270 348 104 592 840 117 653 912 hk (by decide)
  · exact family n (k/13-2) 13 36 0 10 26 0 24 64 169 915 1236 169 915 1238 hk (by decide)
  · exact family n (k/13-2) 13 38 13 87 140 52 322 496 104 592 840 117 679 986 hk (by decide)
