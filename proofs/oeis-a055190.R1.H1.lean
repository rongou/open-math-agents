import OMAReductions.R_oeis_a055190_R1

-- Credit: @longvvy

open OMA.S_oeis_a055190

private def addOne : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], x => [(x, 1)]
  | (v, c) :: t, x => if v = x then (v, c + 1) :: t else (v, c) :: addOne t x

private def lookupCount : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (v, c) :: t, x => if v = x then c else lookupCount t x

private def HistOK (W : List ℕ) (h : List (ℕ × ℕ)) : Prop :=
  h.map Prod.fst = W.reverse.dedup.reverse ∧ ∀ y : ℕ, lookupCount h y = W.count y

private lemma addOne_keys (h : List (ℕ × ℕ)) (x : ℕ) :
    (addOne h x).map Prod.fst =
      if x ∈ h.map Prod.fst then h.map Prod.fst else h.map Prod.fst ++ [x] := by
  induction h with
  | nil => simp [addOne]
  | cons p t ih =>
    rcases p with ⟨v, c⟩
    by_cases hv : v = x
    · subst hv
      simp [addOne]
    · simp only [addOne, if_neg hv, List.map_cons, List.mem_cons, Ne.symm hv, false_or]
      rw [ih]
      split_ifs <;> simp

private lemma addOne_lookup (h : List (ℕ × ℕ)) (hnodup : (h.map Prod.fst).Nodup) (x y : ℕ) :
    lookupCount (addOne h x) y = lookupCount h y + if x = y then 1 else 0 := by
  induction h with
  | nil =>
    simp only [addOne, lookupCount, zero_add]
  | cons p t ih =>
    rcases p with ⟨v, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    by_cases hvx : v = x
    · subst hvx
      simp only [addOne, ↓reduceIte, lookupCount]
      by_cases hvy : v = y
      · subst hvy; simp
      · simp [hvy]
    · simp only [addOne, if_neg hvx, lookupCount]
      by_cases hvy : v = y
      · subst hvy
        have hxy : x ≠ v := Ne.symm hvx
        simp [hxy]
      · simp only [if_neg hvy]
        exact ih hnodup.2

private lemma lookupCount_of_mem (h : List (ℕ × ℕ)) (hnodup : (h.map Prod.fst).Nodup)
    {v c : ℕ} (hp : (v, c) ∈ h) : lookupCount h v = c := by
  induction h with
  | nil => simp at hp
  | cons q t ih =>
    rcases q with ⟨w, d⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with hq | ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      simp [lookupCount]
    · have hmem : v ∈ t.map Prod.fst := List.mem_map.mpr ⟨(v, c), ht, rfl⟩
      have hne : w ≠ v := fun e => hnodup.1 (e ▸ hmem)
      simp only [lookupCount, if_neg hne]
      exact ih hnodup.2 ht

private lemma addOne_ok (W : List ℕ) (h : List (ℕ × ℕ)) (hok : HistOK W h) (x : ℕ) :
    HistOK (W ++ [x]) (addOne h x) := by
  have hnodup : (h.map Prod.fst).Nodup := by
    rw [hok.1]
    exact List.nodup_reverse.mpr (List.nodup_dedup _)
  constructor
  · rw [addOne_keys, hok.1]
    have hmem : x ∈ W.reverse.dedup.reverse ↔ x ∈ W := by
      simp [List.mem_dedup]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hx : x ∈ W
    · have hxr : x ∈ W.reverse := List.mem_reverse.mpr hx
      rw [if_pos (hmem.mpr hx), List.dedup_cons_of_mem hxr]
    · have hxr : x ∉ W.reverse := by simpa [List.mem_reverse] using hx
      rw [if_neg (mt hmem.mp hx), List.dedup_cons_of_notMem hxr, List.reverse_cons]
  · intro y
    rw [addOne_lookup h hnodup x y, hok.2 y, List.count_append, List.count_singleton]
    simp

private lemma foldl_addOne_ok (xs : List ℕ) (W : List ℕ) (h : List (ℕ × ℕ)) (hok : HistOK W h) :
    HistOK (W ++ xs) (xs.foldl addOne h) := by
  induction xs generalizing W h with
  | nil => simpa using hok
  | cons a t ih =>
    rw [List.foldl_cons, show W ++ a :: t = (W ++ [a]) ++ t by simp]
    exact ih (W ++ [a]) (addOne h a) (addOne_ok W h hok a)

private def fastSeg (h : List (ℕ × ℕ)) : List ℕ :=
  h.flatMap fun p => [p.2, p.1]

private def fastStep (h : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (fastSeg h).foldl addOne h

private lemma fastSeg_eq (W : List ℕ) (h : List (ℕ × ℕ)) (hok : HistOK W h) :
    fastSeg h = nextSeg W := by
  have hnodup : (h.map Prod.fst).Nodup := by
    rw [hok.1]
    exact List.nodup_reverse.mpr (List.nodup_dedup _)
  unfold fastSeg nextSeg
  rw [← hok.1, List.flatMap_map]
  refine List.flatMap_congr (fun p hp => ?_)
  rcases p with ⟨v, c⟩
  have hc : W.count v = c := by
    rw [← hok.2 v]
    exact lookupCount_of_mem h hnodup hp
  rw [hc]

private def fastState : ℕ → List (ℕ × ℕ)
  | 0 => [(4, 1)]
  | k + 1 => fastStep (fastState k)

private lemma fastState_add (a b : ℕ) : fastState (a + b) = fastStep^[b] (fastState a) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, fastState, Function.iterate_succ_apply', ih]

private lemma fastState_ok (k : ℕ) : HistOK (written k) (fastState k) := by
  induction k with
  | zero =>
    constructor
    · decide
    · intro y
      simp only [written, fastState, lookupCount, List.count_singleton]
      by_cases hy : 4 = y
      · subst hy; simp
      · simp [hy]
  | succ k ih =>
    rw [written, fastState, fastStep, fastSeg_eq (written k) (fastState k) ih]
    exact foldl_addOne_ok (nextSeg (written k)) (written k) (fastState k) ih

private def cp14 : List (ℕ × ℕ) := [(4, 24), (1, 29), (2, 22), (3, 21), (5, 21), (6, 18), (7, 17), (8, 16), (9, 14), (10, 10), (12, 13), (14, 8), (13, 8), (17, 8), (11, 9), (15, 7), (19, 7), (16, 5), (22, 4), (25, 2), (27, 1), (20, 1)]
private def cp24 : List (ℕ × ℕ) := [(4, 41), (1, 63), (2, 53), (3, 50), (5, 46), (6, 40), (7, 44), (8, 40), (9, 36), (10, 36), (12, 33), (14, 27), (13, 26), (17, 27), (11, 30), (15, 24), (19, 25), (16, 23), (22, 22), (25, 20), (27, 15), (20, 20), (24, 16), (29, 11), (21, 16), (18, 16), (26, 12), (32, 12), (23, 15), (36, 10), (28, 13), (40, 8), (31, 9), (30, 10), (43, 6), (34, 9), (46, 6), (35, 8), (49, 4), (37, 7), (52, 3), (42, 4), (38, 4), (33, 5), (55, 2), (45, 2), (44, 3), (41, 2), (39, 3), (58, 1), (50, 1)]
private def cp32 : List (ℕ × ℕ) := [(4, 67), (1, 94), (2, 82), (3, 79), (5, 73), (6, 64), (7, 68), (8, 62), (9, 60), (10, 61), (12, 54), (14, 46), (13, 44), (17, 45), (11, 53), (15, 41), (19, 41), (16, 44), (22, 36), (25, 32), (27, 32), (20, 35), (24, 33), (29, 24), (21, 30), (18, 34), (26, 28), (32, 25), (23, 33), (36, 24), (28, 31), (40, 20), (31, 25), (30, 25), (43, 20), (34, 22), (46, 19), (35, 17), (49, 16), (37, 19), (52, 13), (42, 15), (38, 13), (33, 17), (55, 11), (45, 13), (44, 13), (41, 14), (39, 19), (58, 11), (50, 13), (63, 9), (53, 10), (66, 8), (57, 10), (54, 10), (48, 9), (69, 7), (59, 7), (74, 5), (62, 7), (60, 8), (51, 7), (77, 4), (67, 4), (61, 4), (47, 4), (82, 3), (70, 4), (65, 3), (56, 5), (87, 2), (73, 3), (64, 2), (91, 1), (79, 1)]
private def cp38 : List (ℕ × ℕ) := [(4, 90), (1, 121), (2, 103), (3, 100), (5, 91), (6, 82), (7, 85), (8, 84), (9, 82), (10, 82), (12, 73), (14, 65), (13, 66), (17, 65), (11, 70), (15, 57), (19, 55), (16, 60), (22, 48), (25, 45), (27, 45), (20, 52), (24, 49), (29, 38), (21, 46), (18, 46), (26, 39), (32, 36), (23, 44), (36, 36), (28, 41), (40, 29), (31, 38), (30, 34), (43, 33), (34, 34), (46, 29), (35, 29), (49, 24), (37, 26), (52, 22), (42, 23), (38, 26), (33, 30), (55, 18), (45, 23), (44, 22), (41, 26), (39, 31), (58, 19), (50, 21), (63, 18), (53, 17), (66, 15), (57, 17), (54, 20), (48, 18), (69, 15), (59, 14), (74, 13), (62, 15), (60, 19), (51, 16), (77, 10), (67, 12), (61, 12), (47, 12), (82, 11), (70, 13), (65, 13), (56, 14), (87, 9), (73, 13), (64, 9), (91, 7), (79, 13), (94, 7), (68, 6), (97, 6), (85, 6), (83, 5), (76, 6), (100, 4), (86, 5), (105, 3), (90, 3), (88, 4), (84, 4), (75, 4), (78, 4), (72, 3), (81, 3), (108, 2), (92, 2), (80, 2), (116, 1), (96, 1)]
private def cp43 : List (ℕ × ℕ) := [(4, 110), (1, 141), (2, 122), (3, 118), (5, 107), (6, 102), (7, 106), (8, 100), (9, 98), (10, 97), (12, 86), (14, 76), (13, 83), (17, 86), (11, 86), (15, 75), (19, 71), (16, 78), (22, 60), (25, 57), (27, 55), (20, 65), (24, 63), (29, 51), (21, 60), (18, 64), (26, 50), (32, 45), (23, 57), (36, 47), (28, 52), (40, 37), (31, 48), (30, 45), (43, 42), (34, 47), (46, 41), (35, 38), (49, 30), (37, 35), (52, 30), (42, 32), (38, 34), (33, 38), (55, 26), (45, 31), (44, 33), (41, 35), (39, 42), (58, 27), (50, 30), (63, 24), (53, 26), (66, 22), (57, 26), (54, 27), (48, 28), (69, 20), (59, 20), (74, 21), (62, 22), (60, 26), (51, 24), (77, 17), (67, 18), (61, 19), (47, 21), (82, 19), (70, 19), (65, 21), (56, 19), (87, 17), (73, 20), (64, 15), (91, 14), (79, 19), (94, 13), (68, 13), (97, 13), (85, 14), (83, 12), (76, 12), (100, 11), (86, 10), (105, 11), (90, 9), (88, 12), (84, 11), (75, 11), (78, 11), (72, 12), (81, 9), (108, 7), (92, 10), (80, 8), (116, 6), (96, 7), (121, 5), (103, 6), (124, 4), (107, 5), (127, 3), (110, 3), (109, 3), (99, 4), (71, 4), (130, 2), (113, 2), (111, 2), (101, 2), (98, 2), (135, 1), (117, 1), (114, 1), (93, 2)]
private def cp47 : List (ℕ × ℕ) := [(4, 130), (1, 159), (2, 141), (3, 136), (5, 121), (6, 119), (7, 121), (8, 113), (9, 109), (10, 107), (12, 98), (14, 94), (13, 98), (17, 95), (11, 100), (15, 92), (19, 83), (16, 90), (22, 74), (25, 63), (27, 65), (20, 80), (24, 74), (29, 60), (21, 77), (18, 74), (26, 64), (32, 56), (23, 68), (36, 54), (28, 62), (40, 44), (31, 56), (30, 57), (43, 51), (34, 57), (46, 47), (35, 48), (49, 38), (37, 46), (52, 38), (42, 42), (38, 42), (33, 44), (55, 33), (45, 38), (44, 38), (41, 43), (39, 48), (58, 36), (50, 38), (63, 30), (53, 32), (66, 29), (57, 32), (54, 32), (48, 34), (69, 26), (59, 25), (74, 26), (62, 28), (60, 34), (51, 30), (77, 23), (67, 22), (61, 25), (47, 29), (82, 23), (70, 24), (65, 27), (56, 26), (87, 22), (73, 24), (64, 21), (91, 21), (79, 26), (94, 19), (68, 20), (97, 19), (85, 19), (83, 18), (76, 17), (100, 17), (86, 17), (105, 18), (90, 13), (88, 17), (84, 15), (75, 17), (78, 17), (72, 16), (81, 15), (108, 12), (92, 15), (80, 13), (116, 10), (96, 12), (121, 9), (103, 12), (124, 9), (107, 10), (127, 7), (110, 9), (109, 9), (99, 8), (71, 10), (130, 6), (113, 7), (111, 6), (101, 7), (98, 7), (135, 5), (117, 6), (114, 7), (93, 8), (141, 4), (122, 5), (118, 6), (102, 5), (106, 5), (145, 3), (129, 3), (89, 3), (151, 2), (133, 3), (128, 2), (155, 1), (137, 1), (112, 1), (95, 1)]
private def cp50 : List (ℕ × ℕ) := [(4, 140), (1, 173), (2, 152), (3, 149), (5, 133), (6, 131), (7, 135), (8, 125), (9, 122), (10, 121), (12, 108), (14, 99), (13, 110), (17, 109), (11, 109), (15, 101), (19, 97), (16, 97), (22, 82), (25, 74), (27, 73), (20, 89), (24, 80), (29, 69), (21, 86), (18, 85), (26, 76), (32, 65), (23, 78), (36, 59), (28, 67), (40, 50), (31, 63), (30, 66), (43, 57), (34, 65), (46, 55), (35, 55), (49, 45), (37, 52), (52, 41), (42, 48), (38, 51), (33, 51), (55, 36), (45, 43), (44, 44), (41, 47), (39, 56), (58, 40), (50, 42), (63, 37), (53, 36), (66, 34), (57, 38), (54, 38), (48, 41), (69, 30), (59, 29), (74, 32), (62, 32), (60, 41), (51, 36), (77, 30), (67, 26), (61, 28), (47, 34), (82, 28), (70, 29), (65, 32), (56, 32), (87, 26), (73, 27), (64, 27), (91, 24), (79, 30), (94, 23), (68, 24), (97, 22), (85, 22), (83, 23), (76, 20), (100, 21), (86, 21), (105, 25), (90, 18), (88, 20), (84, 18), (75, 21), (78, 20), (72, 20), (81, 18), (108, 15), (92, 20), (80, 19), (116, 14), (96, 17), (121, 15), (103, 15), (124, 13), (107, 14), (127, 12), (110, 12), (109, 13), (99, 12), (71, 14), (130, 11), (113, 11), (111, 10), (101, 12), (98, 12), (135, 8), (117, 9), (114, 11), (93, 11), (141, 9), (122, 8), (118, 10), (102, 10), (106, 8), (145, 7), (129, 6), (89, 6), (151, 5), (133, 6), (128, 5), (155, 4), (137, 5), (112, 4), (95, 7), (159, 3), (136, 3), (119, 3), (132, 2), (164, 2), (144, 2), (126, 2), (168, 1), (148, 1), (131, 1), (115, 1)]
private def cp53 : List (ℕ × ℕ) := [(4, 154), (1, 190), (2, 166), (3, 163), (5, 144), (6, 142), (7, 143), (8, 136), (9, 131), (10, 134), (12, 123), (14, 111), (13, 120), (17, 116), (11, 122), (15, 115), (19, 105), (16, 106), (22, 94), (25, 83), (27, 80), (20, 98), (24, 89), (29, 77), (21, 98), (18, 95), (26, 86), (32, 74), (23, 88), (36, 68), (28, 76), (40, 56), (31, 70), (30, 77), (43, 64), (34, 74), (46, 62), (35, 60), (49, 48), (37, 60), (52, 48), (42, 56), (38, 57), (33, 58), (55, 42), (45, 48), (44, 50), (41, 56), (39, 63), (58, 44), (50, 47), (63, 42), (53, 40), (66, 39), (57, 43), (54, 45), (48, 46), (69, 34), (59, 35), (74, 36), (62, 37), (60, 44), (51, 42), (77, 33), (67, 30), (61, 31), (47, 40), (82, 32), (70, 35), (65, 37), (56, 39), (87, 30), (73, 33), (64, 31), (91, 28), (79, 34), (94, 26), (68, 29), (97, 27), (85, 27), (83, 28), (76, 26), (100, 24), (86, 25), (105, 29), (90, 23), (88, 23), (84, 21), (75, 25), (78, 25), (72, 25), (81, 23), (108, 20), (92, 23), (80, 24), (116, 18), (96, 21), (121, 19), (103, 20), (124, 16), (107, 17), (127, 16), (110, 16), (109, 19), (99, 17), (71, 18), (130, 15), (113, 15), (111, 14), (101, 17), (98, 16), (135, 13), (117, 12), (114, 17), (93, 14), (141, 12), (122, 12), (118, 14), (102, 13), (106, 11), (145, 10), (129, 10), (89, 11), (151, 8), (133, 10), (128, 8), (155, 7), (137, 9), (112, 7), (95, 12), (159, 7), (136, 6), (119, 7), (132, 5), (164, 5), (144, 5), (126, 5), (168, 4), (148, 4), (131, 5), (115, 4), (140, 5), (173, 3), (152, 3), (149, 3), (125, 5), (143, 2), (178, 2), (157, 2), (153, 2), (138, 2), (147, 1), (184, 1), (161, 1), (139, 1), (134, 1)]
private def cp56 : List (ℕ × ℕ) := [(4, 169), (1, 209), (2, 184), (3, 178), (5, 160), (6, 154), (7, 157), (8, 149), (9, 143), (10, 142), (12, 132), (14, 124), (13, 130), (17, 130), (11, 132), (15, 126), (19, 115), (16, 117), (22, 101), (25, 94), (27, 90), (20, 107), (24, 97), (29, 87), (21, 109), (18, 108), (26, 97), (32, 84), (23, 98), (36, 76), (28, 86), (40, 64), (31, 79), (30, 85), (43, 73), (34, 82), (46, 68), (35, 68), (49, 55), (37, 67), (52, 53), (42, 63), (38, 63), (33, 65), (55, 46), (45, 53), (44, 60), (41, 60), (39, 72), (58, 49), (50, 54), (63, 48), (53, 45), (66, 45), (57, 48), (54, 48), (48, 53), (69, 38), (59, 40), (74, 41), (62, 42), (60, 51), (51, 46), (77, 39), (67, 34), (61, 36), (47, 48), (82, 37), (70, 41), (65, 41), (56, 45), (87, 33), (73, 38), (64, 37), (91, 32), (79, 39), (94, 32), (68, 33), (97, 30), (85, 31), (83, 33), (76, 31), (100, 27), (86, 29), (105, 34), (90, 26), (88, 28), (84, 25), (75, 28), (78, 30), (72, 28), (81, 26), (108, 24), (92, 27), (80, 30), (116, 22), (96, 25), (121, 24), (103, 24), (124, 19), (107, 20), (127, 19), (110, 19), (109, 22), (99, 20), (71, 21), (130, 18), (113, 18), (111, 20), (101, 22), (98, 23), (135, 16), (117, 15), (114, 20), (93, 18), (141, 15), (122, 16), (118, 18), (102, 16), (106, 15), (145, 14), (129, 15), (89, 16), (151, 13), (133, 14), (128, 13), (155, 11), (137, 12), (112, 10), (95, 17), (159, 10), (136, 11), (119, 10), (132, 8), (164, 8), (144, 10), (126, 8), (168, 7), (148, 8), (131, 9), (115, 10), (140, 9), (173, 7), (152, 7), (149, 6), (125, 10), (143, 6), (178, 5), (157, 5), (153, 5), (138, 6), (147, 4), (184, 4), (161, 4), (139, 5), (134, 5), (154, 3), (190, 3), (166, 3), (163, 4), (142, 3), (123, 4), (120, 4), (158, 2), (196, 2), (172, 2), (167, 2), (204, 1), (177, 1), (104, 1)]

private lemma step_0_14 : fastStep^[14] (fastState 0) = cp14 := by decide +kernel
private lemma step_14_24 : fastStep^[10] cp14 = cp24 := by decide +kernel
private lemma step_24_32 : fastStep^[8] cp24 = cp32 := by decide +kernel
private lemma step_32_38 : fastStep^[6] cp32 = cp38 := by decide +kernel
private lemma step_38_43 : fastStep^[5] cp38 = cp43 := by decide +kernel
private lemma step_43_47 : fastStep^[4] cp43 = cp47 := by decide +kernel
private lemma step_47_50 : fastStep^[3] cp47 = cp50 := by decide +kernel
private lemma step_50_53 : fastStep^[3] cp50 = cp53 := by decide +kernel
private lemma step_53_56 : fastStep^[3] cp53 = cp56 := by decide +kernel

private lemma fastState_56 : fastState 56 = cp56 := by
  have h14 : fastState 14 = cp14 := by rw [show (14 : ℕ) = 0 + 14 by rfl, fastState_add]; exact step_0_14
  have h24 : fastState 24 = cp24 := by rw [show (24 : ℕ) = 14 + 10 by rfl, fastState_add, h14]; exact step_14_24
  have h32 : fastState 32 = cp32 := by rw [show (32 : ℕ) = 24 + 8 by rfl, fastState_add, h24]; exact step_24_32
  have h38 : fastState 38 = cp38 := by rw [show (38 : ℕ) = 32 + 6 by rfl, fastState_add, h32]; exact step_32_38
  have h43 : fastState 43 = cp43 := by rw [show (43 : ℕ) = 38 + 5 by rfl, fastState_add, h38]; exact step_38_43
  have h47 : fastState 47 = cp47 := by rw [show (47 : ℕ) = 43 + 4 by rfl, fastState_add, h43]; exact step_43_47
  have h50 : fastState 50 = cp50 := by rw [show (50 : ℕ) = 47 + 3 by rfl, fastState_add, h47]; exact step_47_50
  have h53 : fastState 53 = cp53 := by rw [show (53 : ℕ) = 50 + 3 by rfl, fastState_add, h50]; exact step_50_53
  rw [show (56 : ℕ) = 53 + 3 by rfl, fastState_add, h53]; exact step_53_56

private lemma hit_145 :
    (List.range 145).all (fun i => cp56.any (fun p => p.1 == i + 1)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a055190_R1.H1 := by
  intro m hm1 hm145
  refine ⟨56, ?_⟩
  have hall := List.all_eq_true.mp hit_145 (m - 1) (List.mem_range.mpr (by omega))
  rw [show m - 1 + 1 = m by omega, List.any_eq_true] at hall
  obtain ⟨p, hp, hpm⟩ := hall
  have heq : p.1 = m := by simpa using hpm
  have hmem : m ∈ cp56.map Prod.fst := List.mem_map.mpr ⟨p, hp, heq⟩
  rw [← fastState_56, (fastState_ok 56).1] at hmem
  simpa [List.mem_dedup] using hmem
