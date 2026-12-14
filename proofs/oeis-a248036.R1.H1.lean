import OMAReductions.R_oeis_a248036_R1
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 8192 in
section


private def witnesses : ℕ → List ℕ
  | 0 => [1, 3, 2, 1, 10, 6, 3, 50, 1, 5, 34, 28, 7, 6, 10, 18, 3, 16, 33, 5, 20, 14, 83, 24, 1, 10, 10, 12, 56, 6]
  | 1 => [33, 2, 15, 11, 93, 13, 204, 27, 52, 38, 17, 6, 7, 6, 15, 14, 5, 944, 1, 8, 17, 39, 32, 33, 5, 24, 7, 59, 58, 15]
  | 2 => [36, 66, 32426, 709, 3, 6, 270, 33, 11, 20, 10, 45, 201, 96, 85, 24, 27, 20, 171, 10, 17161, 34, 23, 17, 5, 14, 22, 56, 136, 165]
  | 3 => [57, 56, 35, 62, 6, 6, 148, 55, 18, 393, 145, 42, 358, 60, 15, 17, 55, 284, 741, 130, 325, 96, 32, 30, 21, 58, 53, 170, 201, 24]
  | 4 => [1, 96, 51, 61, 11, 47, 129, 2047, 19, 6, 246, 60, 27, 11, 190, 89, 442, 6, 351, 84, 15, 52, 75, 397, 17, 10, 72, 97, 56, 6]
  | 5 => [249, 88, 17, 54, 70, 26, 13, 27, 33, 44, 34, 875, 6, 68, 15, 14, 125, 5, 1, 10, 79, 28, 160, 114, 330, 58, 15, 26, 90, 24]
  | 6 => [495, 15, 77, 38, 47, 70, 161, 92, 104, 44, 129, 52, 105, 40, 51, 65, 106, 42, 253, 5202, 7, 79, 89, 37, 83, 639, 83, 772, 47, 30]
  | 7 => [30, 68, 187, 43, 35, 24, 55, 56, 71, 14, 143, 66, 33, 46, 8, 476, 85, 118, 124, 42, 65, 119, 11, 60, 21, 55, 340, 239, 136, 51]
  | 8 => [57, 1755, 167, 6, 5, 42, 178, 152, 69, 22, 533, 28, 35, 190, 33, 9, 187, 30, 46, 12, 207, 52, 65, 56, 16, 54, 133, 12, 55, 67]
  | 9 => [238, 187, 23, 665, 115, 60, 69, 130, 77, 86, 72, 24, 2505, 40, 159, 150, 33, 2, 1, 34, 52, 436, 47, 6, 11, 476, 147, 27, 21, 92]
  | 10 => [163, 166, 182, 688, 180, 34, 148, 84, 31, 158, 35, 88, 60, 26, 69, 76, 221, 42, 29, 70, 18, 62, 253, 2293, 111, 204, 1048, 5, 295, 30]
  | 11 => [85, 60, 4055, 71, 115, 52, 73, 735, 17, 76, 202, 66, 57, 56, 71, 23, 145, 44, 351, 118, 5, 155, 915, 158, 341, 166, 123, 86, 266, 540]
  | 12 => [1, 130, 914, 28, 85, 154, 582, 170, 99, 74, 34, 412, 207, 322, 33, 24, 32, 234, 205, 12, 259, 62, 33, 116, 31, 210, 77, 169, 261, 102]
  | 13 => [164, 55, 71, 416, 472, 123, 144, 506, 22, 45, 51, 14, 189, 150, 623, 269, 1702, 168, 475, 22, 69, 372, 149, 166, 20, 26, 623, 94, 39, 28]
  | 14 => [84, 191, 10, 44, 115, 136, 94, 49, 153, 17, 117, 248, 528, 88, 74, 292, 27, 30, 1161, 214, 4, 26, 485, 166, 517, 44, 168, 612, 369, 72]
  | 15 => [155, 160, 4, 27, 65, 120, 6009, 10, 90, 44, 32, 6, 129, 136, 15, 410, 550, 212, 787, 42, 505, 140, 60, 102, 409, 34, 288, 170, 187, 132]
  | 16 => [204, 114, 102, 1641, 299, 6, 345, 140, 184, 10, 105, 96, 247, 143, 122, 82, 115, 78, 1087, 44, 91, 380, 145, 216, 87, 70, 41, 276, 53, 30]
  | 17 => [129, 130253, 319, 386, 205, 44, 445, 565, 297, 24, 395, 378, 1239, 88, 115, 130, 205, 56, 1, 66, 135, 252, 82, 42, 689, 184, 231, 312, 736, 89]
  | 18 => [2064, 40, 245, 44, 777, 30, 24910, 130, 1573, 60, 123, 96, 177, 138, 23, 40, 22, 154, 21, 137, 15, 356, 17, 60, 27, 68, 12017, 119, 931, 318]
  | 19 => [846, 40, 19, 66, 513, 4501, 16, 1343, 77, 76, 219, 138, 345, 485, 116, 26, 246, 24, 259, 22, 318, 814, 136, 222, 107, 104, 115, 39, 42, 24]
  | 20 => [171, 94, 470, 96, 5, 28, 1905, 204, 116, 185, 369, 68, 13567, 166, 217, 62, 1366, 62, 78, 46, 91, 70, 27, 244, 2872, 250, 141, 52, 5, 138]
  | 21 => [201, 88, 455, 146, 265, 204, 13, 658, 133, 428, 44, 78, 36, 140, 105, 20, 173, 153, 119, 682, 1397, 132, 92, 168, 65, 74, 9340, 62, 74, 60]
  | 22 => [687, 382, 105, 56, 135, 855, 133, 55, 605, 230, 213, 138, 2865, 23, 413, 131, 1111, 42, 249, 445, 255, 83, 235, 316, 179, 114, 661, 73, 17, 142]
  | 23 => [21, 582, 459, 170, 1755, 24, 143, 1066, 33, 28, 298, 66, 297, 321, 7, 314, 253, 76, 64, 154, 859, 348, 375, 246, 167, 26, 408, 1808, 465, 74]
  | 24 => [879, 45649, 497, 21, 295, 6, 75, 420, 72448, 170, 85, 308, 2296, 418, 5, 44, 865, 306, 685, 44, 107, 230, 736, 56, 71, 1967, 147, 133, 99, 66]
  | 25 => [561, 184, 161, 290, 415, 28, 15, 410, 393, 440, 178, 390, 87, 132, 288, 56, 108, 65, 5523, 62, 561, 208, 391, 69, 34, 474, 199, 247, 94, 86]
  | 26 => [371, 382, 133, 17285, 192, 142, 241, 265, 195, 119, 489, 408, 21775, 49, 165, 828, 415, 177, 33, 253, 216, 674, 494, 28, 27, 154, 118, 2812, 107, 763]
  | 27 => [736, 84, 2077, 140, 30, 480, 495, 280, 847, 160, 1894, 138, 747, 376, 215, 298, 1055, 158, 157, 142, 197, 148, 704, 390, 38, 89, 47, 44, 145, 120]
  | 28 => [1, 1378, 390, 1116, 1008, 69, 273, 17, 431, 136, 753, 255, 2917, 426, 145, 344, 2523, 306, 711, 56, 115, 110, 161, 90, 7, 879, 1105, 220, 155, 102]
  | 29 => [249, 298, 9172, 54, 162, 284, 39, 736, 141, 112, 442, 288, 2250, 96, 339, 14, 18, 152, 391, 190, 177, 972, 355, 124, 152, 29, 127, 27, 253, 61]
  | _ => []

open scoped BigOperators

private def fastSigma (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 n.sqrt, if d ∣ n then d + (if d < n / d then n / d else 0) else 0

private theorem fastSigma_eq (n : ℕ) : fastSigma n = ArithmeticFunction.sigma 1 n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [fastSigma]
  let w (d : ℕ) := (if d ≤ n / d then d else 0) + (if d < n / d then n / d else 0)
  have hsmall {d : ℕ} (hd : 0 < d) : d ≤ n.sqrt ↔ d ≤ n / d := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hd]
  have hdiv {d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn
  calc
    fastSigma n = ∑ d ∈ (Finset.Icc 1 n.sqrt).filter (· ∣ n), w d := by
      rw [fastSigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      have hh := Finset.mem_Icc.mp hd
      simp [w, (hsmall hh.1).mp hh.2]
    _ = ∑ d ∈ n.divisors, w d := by
      apply Finset.sum_subset
      · intro d hd
        obtain ⟨hl, hmod⟩ := Finset.mem_filter.mp hd
        exact Nat.mem_divisors.mpr ⟨hmod, hn⟩
      · intro d hd hmiss
        have hpos := Nat.pos_of_mem_divisors hd
        have hnotsmall : ¬ d ≤ n / d := by
          intro h
          exact hmiss (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpos, (hsmall hpos).mpr h⟩, (Nat.mem_divisors.mp hd).1⟩)
        simp only [w, if_neg hnotsmall, if_neg (show ¬ d < n / d by omega), Nat.add_zero]
    _ = ArithmeticFunction.sigma 1 n := by
      unfold w
      rw [Finset.sum_add_distrib, ArithmeticFunction.sigma_apply]
      have hlarge :
          (∑ d ∈ n.divisors, if d < n / d then n / d else 0) =
            ∑ d ∈ n.divisors, if n / d < d then d else 0 := by
        rw [← Nat.sum_div_divisors n (fun d => if n / d < d then d else 0)]
        apply Finset.sum_congr rfl
        intro d hd
        rw [hdiv hd]
      rw [hlarge, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hh : d ≤ n / d
      · simp [hh, Nat.not_lt.mpr hh]
      · simp [hh, Nat.lt_of_not_ge hh]

private def valid (n m : ℕ) : Bool :=
  decide (0 < m ∧ m + n ∣ fastSigma m ^ 2 + fastSigma n ^ 2)

private def checkedBlock (k : ℕ) : Bool :=
  (List.range 30).all fun i => valid (30 * k + 1 + i) ((witnesses k).getD i 0)

private theorem chunk_0 : checkedBlock 0 = true := by decide +kernel

private theorem chunk_1 : checkedBlock 1 = true := by decide +kernel

private theorem chunk_2 : checkedBlock 2 = true := by decide +kernel

private theorem chunk_3 : checkedBlock 3 = true := by decide +kernel

private theorem chunk_4 : checkedBlock 4 = true := by decide +kernel

private theorem chunk_5 : checkedBlock 5 = true := by decide +kernel

private theorem chunk_6 : checkedBlock 6 = true := by decide +kernel

private theorem chunk_7 : checkedBlock 7 = true := by decide +kernel

private theorem chunk_8 : checkedBlock 8 = true := by decide +kernel

private theorem chunk_9 : checkedBlock 9 = true := by decide +kernel

private theorem chunk_10 : checkedBlock 10 = true := by decide +kernel

private theorem chunk_11 : checkedBlock 11 = true := by decide +kernel

private theorem chunk_12 : checkedBlock 12 = true := by decide +kernel

private theorem chunk_13 : checkedBlock 13 = true := by decide +kernel

private theorem chunk_14 : checkedBlock 14 = true := by decide +kernel

private theorem chunk_15 : checkedBlock 15 = true := by decide +kernel

private theorem chunk_16 : checkedBlock 16 = true := by decide +kernel

private theorem chunk_17 : checkedBlock 17 = true := by decide +kernel

private theorem chunk_18 : checkedBlock 18 = true := by decide +kernel

private theorem chunk_19 : checkedBlock 19 = true := by decide +kernel

private theorem chunk_20 : checkedBlock 20 = true := by decide +kernel

private theorem chunk_21 : checkedBlock 21 = true := by decide +kernel

private theorem chunk_22 : checkedBlock 22 = true := by decide +kernel

private theorem chunk_23 : checkedBlock 23 = true := by decide +kernel

private theorem chunk_24 : checkedBlock 24 = true := by decide +kernel

private theorem chunk_25 : checkedBlock 25 = true := by decide +kernel

private theorem chunk_26 : checkedBlock 26 = true := by decide +kernel

private theorem chunk_27 : checkedBlock 27 = true := by decide +kernel

private theorem chunk_28 : checkedBlock 28 = true := by decide +kernel

private theorem chunk_29 : checkedBlock 29 = true := by decide +kernel

private theorem blocks (k : ℕ) (hk : k < 30) : checkedBlock k = true := by
  interval_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29

theorem OMA.solution : OMA.R_oeis_a248036_R1.H1 := by
  intro n hn hb
  let k := (n - 1) / 30
  let i := (n - 1) % 30
  have hk : k < 30 := by dsimp [k]; omega
  have hi : i ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 30 * k + 1 + i = n := by dsimp [k, i]; omega
  have hv := List.all_eq_true.mp (blocks k hk) i hi
  change valid (30 * k + 1 + i) ((witnesses k).getD i 0) = true at hv
  rw [he] at hv
  let m := (witnesses k).getD i 0
  change decide (0 < m ∧ m + n ∣ fastSigma m ^ 2 + fastSigma n ^ 2) = true at hv
  exact ⟨m, by simpa only [fastSigma_eq] using of_decide_eq_true hv⟩

end
end
