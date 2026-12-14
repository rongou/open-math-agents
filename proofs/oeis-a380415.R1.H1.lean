import OMAReductions.R_oeis_a380415_R1

/-! Compute the short nests using a totient evaluator justified by prime factorization. -/

open OMA.S_oeis_a380415

private def leastFactorAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if n < d * d then n else
    if d ∣ n then d else leastFactorAux n fuel (d + 2)

private theorem leastFactorAux_eq (n fuel d : ℕ) (hd : 1 ≤ d)
    (h : n < d + 2 * fuel) : leastFactorAux n fuel d = Nat.minFacAux n d := by
  induction fuel generalizing d with
  | zero =>
    have hlt : n < d * d :=
      lt_of_lt_of_le (by omega : n < d) (Nat.le_mul_of_pos_right d (by omega))
    rw [leastFactorAux, Nat.minFacAux, if_pos hlt]
  | succ fuel ih =>
    rw [leastFactorAux, Nat.minFacAux]
    by_cases hlt : n < d * d
    · simp only [if_pos hlt]
    · by_cases hdvd : d ∣ n
      · simp only [if_neg hlt, if_pos hdvd]
      · simp only [if_neg hlt, if_neg hdvd]
        exact ih (d + 2) (by omega) (by omega)

private def leastFactor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else leastFactorAux n n 3

private theorem leastFactor_eq (n : ℕ) : leastFactor n = n.minFac := by
  rw [leastFactor, Nat.minFac]
  by_cases h : 2 ∣ n
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact leastFactorAux_eq n n 3 (by decide) (by omega)

private def totientByFactors : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if n ≤ 1 then n else
    let p := leastFactor n
    let q := n / p
    if p ∣ q then p * totientByFactors fuel q
    else (p - 1) * totientByFactors fuel q

private theorem totientByFactors_eq (fuel n : ℕ) (hn : n ≤ fuel + 1) :
    totientByFactors fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => interval_cases n <;> decide
  | succ fuel ih =>
    by_cases hsmall : n ≤ 1
    · interval_cases n <;> simp [totientByFactors]
    · have hp := Nat.minFac_prime (n := n) (by omega)
      have hdiv : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
      have hmul : n.minFac * (n / n.minFac) = n :=
        Nat.mul_div_cancel' (Nat.minFac_dvd n)
      simp only [totientByFactors, if_neg hsmall, leastFactor_eq,
        ih (n / n.minFac) (by omega)]
      split_ifs with hd
      · rw [← Nat.totient_mul_of_prime_of_dvd hp hd, hmul]
      · rw [← Nat.totient_mul_of_prime_of_not_dvd hp hd, hmul]

private def fastNest : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    let n := x + fastNest xs
    totientByFactors n n

private theorem fastNest_eq (xs : List ℕ) : fastNest xs = nest xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fastNest, nest, ih]
    exact totientByFactors_eq _ _ (Nat.le_succ _)

private def allowed : Finset ℕ := {1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108}

private abbrev suffix (n cut : ℕ) : List ℕ :=
  (List.range' cut (n - cut)).map fun i => 2 * i + 1

private theorem nest_append_eq {initial left right : List ℕ} (h : nest left = nest right) :
    nest (initial ++ left) = nest (initial ++ right) := by
  induction initial with
  | nil => simpa only [List.nil_append] using h
  | cons x xs ih => simp only [List.cons_append, nest, ih]

private theorem a_eq_of_suffix_eq {n m cut : ℕ} (hn : cut ≤ n) (hm : cut ≤ m)
    (heq : nest (suffix n cut) = nest (suffix m cut)) : a n = a m := by
  have splitAt (k : ℕ) (hk : cut ≤ k) :
      (List.range k).map (fun i => 2 * i + 1) =
        ((List.range cut).map (fun i => 2 * i + 1)) ++ suffix k cut := by
    have dropRange : (List.range k).drop cut = List.range' cut (k - cut) := by
      simp only [List.range_eq_range', List.drop_range', Nat.mul_one, Nat.zero_add]
    conv_lhs => rw [← List.take_append_drop cut (List.range k)]
    simp only [suffix, List.map_append, List.take_range, Nat.min_eq_left hk, dropRange]
  unfold a
  rw [splitAt n hn, splitAt m hm]
  exact nest_append_eq heq

-- At index n, (cut, m) means that the suffix may be checked against horizon m.
-- If m = n, the certificate checks that horizon directly.
private def shortcut (n : ℕ) : ℕ × ℕ :=
  ([
    (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (6, 7), (0, 9),
    (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (9, 15), (10, 16), (9, 15),
    (0, 20), (11, 16), (14, 18), (12, 20), (13, 20), (16, 23), (0, 26), (12, 19), (21, 26), (21, 26),
    (0, 30), (21, 30), (23, 29), (16, 27), (7, 11), (0, 35), (0, 36), (22, 25), (35, 37), (36, 38),
    (27, 30), (22, 35), (30, 41), (22, 27), (37, 41), (40, 42), (32, 40), (32, 43), (32, 41), (0, 49),
    (42, 47), (40, 49), (36, 46), (31, 43), (34, 47), (0, 55), (36, 46), (17, 23), (31, 43), (42, 52),
    (36, 46), (56, 60), (44, 53), (49, 58), (49, 57), (51, 59), (49, 53), (36, 41), (57, 62), (44, 53),
    (43, 47), (58, 67), (55, 70), (43, 47), (60, 68), (38, 48), (57, 75), (44, 57), (66, 76), (57, 62),
    (64, 76), (67, 73), (77, 80), (81, 82), (57, 67), (70, 76), (54, 62), (56, 73), (66, 70), (66, 70),
    (17, 23), (71, 78), (62, 73), (83, 85), (65, 75), (90, 93), (78, 84), (54, 62), (54, 62), (66, 70),
    (76, 92), (50, 57), (96, 99), (87, 101), (90, 93), (77, 86), (97, 101), (83, 91), (88, 100), (78, 84),
    (54, 62), (96, 103), (97, 101), (65, 73), (101, 111), (104, 108), (109, 113), (96, 113), (79, 110), (104, 112),
    (88, 96), (108, 118), (97, 108), (112, 116), (112, 114), (122, 124), (98, 118), (104, 118), (103, 111), (103, 111),
    (89, 96), (111, 126), (112, 127), (114, 122), (112, 121), (96, 103), (118, 130), (127, 131), (127, 131), (116, 126),
    (136, 139), (121, 130), (120, 131), (107, 117), (120, 134), (136, 143), (127, 142), (102, 111), (89, 96), (128, 134),
    (140, 144), (127, 129), (80, 87), (144, 150), (140, 144), (129, 144), (135, 147), (140, 144), (140, 144), (122, 148),
    (140, 144), (144, 155), (154, 157), (111, 126), (144, 155), (134, 163), (120, 132), (150, 157), (149, 153), (115, 122),
    (152, 159), (154, 163), (146, 166), (162, 172), (160, 172), (165, 171), (168, 171), (143, 151), (142, 169), (145, 155),
    (139, 169), (165, 171), (157, 177), (158, 165), (176, 181), (165, 180), (173, 181), (180, 184), (160, 178), (124, 136),
    (170, 180), (159, 170), (157, 163), (166, 188), (179, 189), (185, 193), (175, 183), (193, 195), (174, 185), (185, 191),
    (185, 191), (181, 190), (166, 188), (168, 179), (124, 136), (168, 179), (174, 179), (197, 205), (181, 190), (199, 202),
    (174, 185), (174, 179), (199, 203), (199, 202), (183, 198), (208, 212), (166, 188), (208, 212), (216, 217), (179, 191),
    (199, 203), (183, 198), (198, 211), (202, 210), (159, 189), (205, 213), (215, 221), (187, 192), (194, 206), (181, 190),
    (217, 225), (221, 228), (213, 228), (207, 216), (215, 229), (214, 225), (211, 229), (193, 210), (185, 192), (217, 227),
    (194, 201), (216, 229), (221, 237), (220, 227), (184, 191), (232, 236), (229, 232), (211, 224), (228, 235), (232, 237),
    (227, 239), (171, 179), (209, 223), (221, 237), (196, 204), (240, 245), (240, 245), (232, 241), (220, 227), (220, 234),
    (250, 257), (185, 192), (247, 250), (229, 241), (254, 262), (220, 227), (240, 245), (244, 252), (236, 254), (235, 254),
    (220, 227), (202, 210), (244, 249), (236, 241), (252, 258), (269, 274), (230, 252), (227, 239), (260, 272), (254, 267),
    (250, 269), (252, 269), (252, 261), (263, 281), (262, 273), (263, 281), (215, 224), (283, 286), (219, 251), (238, 241),
    (250, 269), (269, 282), (271, 275), (224, 229), (245, 254), (224, 247), (258, 266), (254, 268), (206, 214), (254, 262),
    (282, 285), (277, 289), (276, 280), (287, 299), (299, 301), (282, 290), (287, 298), (276, 295), (296, 303), (283, 292),
    (269, 277), (286, 294), (255, 261), (298, 307), (285, 292), (285, 292), (269, 277), (252, 261), (252, 261), (304, 313),
    (0, 320), (317, 320), (312, 320), (265, 320), (229, 320), (185, 320), (307, 320), (252, 325), (317, 325), (310, 325),
    (307, 320), (257, 325), (313, 322), (317, 325), (328, 333), (217, 320), (0, 336), (329, 336), (277, 336), (310, 326),
    (323, 335), (329, 336), (332, 338), (306, 335), (316, 324), (337, 342), (296, 335), (311, 323), (323, 333), (0, 349),
    (315, 327), (320, 330), (307, 320), (332, 344), (313, 320), (316, 325), (331, 339), (348, 353), (332, 350), (334, 339),
    (275, 323), (353, 360), (324, 330), (332, 338), (347, 363), (346, 355), (0, 366), (362, 366), (361, 365), (316, 324),
    (360, 364), (328, 352), (323, 327), (353, 362), (346, 355), (334, 339), (369, 374), (338, 347), (363, 374), (336, 358),
    (352, 372), (346, 371), (349, 371), (349, 371), (373, 377), (366, 383), (323, 327), (353, 362), (377, 387), (316, 324),
    (362, 379), (334, 339), (377, 384), (334, 339), (362, 383), (381, 394), (391, 394), (364, 386), (396, 397), (357, 380)
  ] : List (ℕ × ℕ))[n]?.getD (0, n)

private abbrev good (n value : ℕ) : Prop :=
  value ∈ allowed ∧ (320 ≤ n → value = 20)

private abbrev checkedAt (n : ℕ) : Prop :=
  1 ≤ n →
    let cut := (shortcut n).1
    let m := (shortcut n).2
    if m = n then good n (fastNest (suffix n 0))
    else 1 ≤ m ∧ m < n ∧ cut ≤ m ∧ (320 ≤ n → 320 ≤ m) ∧
      fastNest (suffix n cut) = fastNest (suffix m cut)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem finiteCheck (block : ℕ) (h : block < 10) :
    ∀ k : Fin 40, checkedAt (40 * block + k.val) := by
  interval_cases block <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a380415_R1.H1 := by
  intro n hn hlt
  change good n (a n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := finiteCheck (n / 40) (by omega) ⟨n % 40, by omega⟩
    change checkedAt (40 * (n / 40) + n % 40) at h
    rw [show 40 * (n / 40) + n % 40 = n by omega] at h
    let cut := (shortcut n).1
    let m := (shortcut n).2
    have cert := h hn
    change (if m = n then good n (fastNest (suffix n 0))
      else 1 ≤ m ∧ m < n ∧ cut ≤ m ∧ (320 ≤ n → 320 ≤ m) ∧
        fastNest (suffix n cut) = fastNest (suffix m cut)) at cert
    by_cases he : m = n
    · rw [if_pos he, fastNest_eq] at cert
      simpa only [a, suffix, Nat.sub_zero, List.range_eq_range'] using cert
    · rw [if_neg he, fastNest_eq, fastNest_eq] at cert
      obtain ⟨hmone, hmn, hcut, h320, heq⟩ := cert
      have ha := a_eq_of_suffix_eq (hcut.trans hmn.le) hcut heq
      obtain ⟨hmem, heven⟩ := ih m hmn hmone (hmn.trans hlt)
      exact ⟨ha ▸ hmem, fun hn320 => ha.trans (heven (h320 hn320))⟩
