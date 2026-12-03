import OMAStatements.S_oeis_a221218
import Mathlib

/-! A semiprime terminates an ordinary Fibonacci run. It suffices to control
the height at its last increasing pair. The absolute threshold 570 is
attained or exceeded on every trajectory, independently of boundedness. -/

namespace OMA.R_oeis_a221218_R2

open OMA.S_oeis_a221218

private lemma state_iter (n k : ℕ) :
    (fun v : ℕ × ℕ => (v.2, f (v.1 + v.2)))^[k] (st n 0) = st n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl


private lemma previous_layer (A B : List (ℕ × ℕ))
    (edges : A.all (fun v => let w := (v.2, f (v.1 + v.2))
      decide (570 ≤ w.2) || B.contains w) = true)
    (next : ∀ w ∈ B, ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2) :
    ∀ w ∈ A, ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  intro w hw
  have h := List.all_eq_true.mp edges w hw
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with large | inside
  · exact ⟨1, large⟩
  · obtain ⟨k,hk⟩ := next _ inside
    exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma layer43 : ∀ w ∈ ([] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  simp

private lemma layer42 : ∀ w ∈ ([(557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer43

private lemma layer41 : ∀ w ∈ ([(2,557)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer42

private lemma layer40 : ∀ w ∈ ([(555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer41

private lemma layer39 : ∀ w ∈ ([(343,555)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer40

private lemma layer38 : ∀ w ∈ ([(212,343)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer39

private lemma layer37 : ∀ w ∈ ([(131,212)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer38

private lemma layer36 : ∀ w ∈ ([(81,131)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer37

private lemma layer35 : ∀ w ∈ ([(50,81)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer36

private lemma layer34 : ∀ w ∈ ([(31,50)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer35

private lemma layer33 : ∀ w ∈ ([(19,31), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer34

private lemma layer32 : ∀ w ∈ ([(2,557), (12,19)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer33

private lemma layer31 : ∀ w ∈ ([(7,12), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer32

private lemma layer30 : ∀ w ∈ ([(5,7), (343,555), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer31

private lemma layer29 : ∀ w ∈ ([(2,5), (2,557), (212,343)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer30

private lemma layer28 : ∀ w ∈ ([(3,2), (53,2), (131,212), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer29

private lemma layer27 : ∀ w ∈ ([(7,3), (29,53), (81,131), (343,555), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer28

private lemma layer26 : ∀ w ∈ ([(2,7), (2,557), (24,29), (50,81), (212,343)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer27

private lemma layer25 : ∀ w ∈ ([(5,24), (31,50), (131,212), (425,2), (555,2), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer26

private lemma layer24 : ∀ w ∈ ([(2,557), (19,5), (19,31), (81,131), (281,425), (343,555), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer25

private lemma layer23 : ∀ w ∈ ([(2,557), (12,19), (16,19), (50,81), (144,281), (212,343), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer24

private lemma layer22 : ∀ w ∈ ([(3,16), (7,12), (31,50), (131,212), (137,144), (343,555), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer23

private lemma layer21 : ∀ w ∈ ([(5,7), (7,137), (13,3), (19,31), (81,131), (212,343), (343,555), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer22

private lemma layer20 : ∀ w ∈ ([(2,5), (2,557), (8,13), (12,19), (50,81), (130,7), (131,212), (212,343)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer21

private lemma layer19 : ∀ w ∈ ([(3,130), (5,8), (7,12), (31,50), (53,2), (81,131), (131,212), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer20

private lemma layer18 : ∀ w ∈ ([(3,5), (5,7), (19,31), (29,53), (50,81), (81,131), (127,3), (343,555)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer19

private lemma layer17 : ∀ w ∈ ([(2,3), (2,5), (2,127), (12,19), (24,29), (31,50), (50,81), (212,343)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer18

private lemma layer16 : ∀ w ∈ ([(3,2), (5,24), (7,12), (13,2), (19,31), (31,50), (53,2), (125,2), (131,212)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer17

private lemma layer15 : ∀ w ∈ ([(5,7), (12,19), (19,5), (19,31), (29,53), (31,3), (81,125), (81,131), (105,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer16

private lemma layer14 : ∀ w ∈ ([(2,5), (2,31), (7,12), (12,19), (16,19), (24,29), (44,81), (50,81), (64,105), (352,359)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer15

private lemma layer13 : ∀ w ∈ ([(3,2), (3,16), (5,7), (5,24), (7,12), (7,352), (29,2), (31,50), (37,44), (41,64), (337,560)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer14

private lemma layer12 : ∀ w ∈ ([(2,5), (5,7), (7,37), (13,3), (17,29), (19,5), (19,31), (23,41), (223,337), (345,7), (499,3), (523,525), (557,13)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer13

private lemma layer11 : ∀ w ∈ ([(2,5), (2,523), (2,557), (8,13), (12,17), (12,19), (16,19), (18,23), (30,7), (53,2), (114,223), (164,13), (208,345), (332,499)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer12

private lemma layer10 : ∀ w ∈ ([(3,2), (3,16), (5,8), (5,12), (5,18), (7,12), (19,30), (29,53), (53,2), (83,164), (109,114), (137,208), (167,332), (367,384), (521,2), (555,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer11

private lemma layer9 : ∀ w ∈ ([(3,5), (5,7), (5,109), (7,3), (7,5), (11,3), (11,19), (13,3), (13,5), (17,367), (17,521), (24,29), (29,53), (31,3), (71,137), (81,83), (165,167), (343,555), (477,479)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer10

private lemma layer8 : ∀ w ∈ ([(2,3), (2,5), (2,7), (2,31), (2,81), (2,165), (2,477), (5,24), (8,11), (8,13), (24,29), (66,71), (88,7), (104,5), (212,343), (250,401), (292,13), (350,17), (370,11), (504,17)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer9

private lemma layer7 : ∀ w ∈ ([(3,2), (3,8), (5,2), (5,8), (5,24), (5,66), (7,2), (7,292), (19,2), (19,5), (29,2), (45,88), (79,2), (101,104), (131,212), (151,250), (163,2), (325,328), (347,350), (367,370), (475,2), (499,504)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer8

private lemma layer6 : ∀ w ∈ ([(3,5), (3,7), (3,79), (3,101), (3,163), (3,325), (3,347), (3,367), (3,475), (5,3), (5,499), (16,19), (17,29), (19,3), (19,5), (43,45), (61,5), (81,131), (99,151), (153,5), (175,3), (195,383), (229,441), (285,7), (385,387), (435,19), (463,465)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer7

private lemma layer5 : ∀ w ∈ ([(2,3), (2,19), (2,43), (2,153), (2,175), (2,285), (2,385), (2,435), (2,463), (3,16), (12,17), (16,19), (50,81), (52,99), (54,61), (76,3), (88,5), (98,3), (160,3), (164,175), (188,195), (212,229), (224,435), (232,459), (256,3), (286,567), (290,297), (322,3), (338,549), (344,3), (364,3), (472,3), (494,5)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer6

private lemma layer4 : ∀ w ∈ ([(3,16), (5,12), (7,2), (7,54), (7,88), (7,188), (7,290), (11,164), (11,256), (11,494), (13,3), (17,2), (17,212), (17,558), (31,50), (41,2), (47,52), (47,76), (61,98), (67,2), (149,160), (151,2), (173,2), (211,224), (211,338), (227,232), (227,364), (281,286), (283,2), (307,2), (311,322), (337,344), (383,2), (433,2), (461,2), (467,472), (487,494), (541,2)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer5

private lemma layer3 : ∀ w ∈ ([(5,41), (5,47), (5,227), (5,281), (5,461), (5,467), (7,5), (7,67), (7,151), (7,337), (7,487), (8,13), (11,149), (11,311), (13,3), (13,211), (19,31), (19,307), (29,47), (37,61), (47,7), (81,7), (105,173), (127,211), (137,227), (153,11), (171,283), (181,7), (195,17), (231,383), (245,11), (261,433), (283,7), (307,7), (317,17), (325,541), (483,11), (541,17)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer4

private lemma layer2 : ∀ w ∈ ([(5,8), (8,13), (12,19), (18,29), (24,37), (30,47), (36,5), (42,5), (52,81), (60,7), (68,105), (78,7), (84,127), (90,137), (100,153), (112,171), (120,181), (128,195), (138,11), (144,7), (152,231), (162,245), (172,261), (186,283), (198,13), (204,307), (210,317), (216,325), (222,5), (240,367), (258,389), (268,405), (276,5), (288,19), (300,11), (308,465), (320,483), (330,7), (340,513), (352,531), (360,541), (372,563), (456,5), (462,5), (480,7)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer3

private lemma layer1 : ∀ w ∈ ([(3,5), (5,8), (7,12), (11,18), (13,24), (17,30), (19,36), (23,42), (29,52), (31,60), (37,68), (41,78), (43,84), (47,90), (53,100), (59,112), (61,120), (67,128), (71,138), (73,144), (79,152), (83,162), (89,172), (97,186), (101,198), (103,204), (107,210), (109,216), (113,222), (127,240), (131,258), (137,268), (139,276), (149,288), (151,300), (157,308), (163,320), (167,330), (173,340), (179,352), (181,360), (191,372), (193,384), (197,390), (199,396), (211,410), (223,434), (227,450), (229,456), (233,462), (239,472), (241,480), (251,492), (257,508), (263,520), (269,532), (271,540), (277,548), (281,558), (283,564)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer2

private lemma layer0 : ∀ w ∈ ([(2,3), (3,5), (5,7), (7,11), (11,13), (13,17), (17,19), (19,23), (23,29), (29,31), (31,37), (37,41), (41,43), (43,47), (47,53), (53,59), (59,61), (61,67), (67,71), (71,73), (73,79), (79,83), (83,89), (89,97), (97,101), (101,103), (103,107), (107,109), (109,113), (113,127), (127,131), (131,137), (137,139), (139,149), (149,151), (151,157), (157,163), (163,167), (167,173), (173,179), (179,181), (181,191), (191,193), (193,197), (197,199), (199,211), (211,223), (223,227), (227,229), (229,233), (233,239), (239,241), (241,251), (251,257), (257,263), (263,269), (269,271), (271,277), (277,281), (281,283), (283,293), (293,307), (307,311), (311,313), (313,317), (317,331), (331,337), (337,347), (347,349), (349,353), (353,359), (359,367), (367,373), (373,379), (379,383), (383,389), (389,397), (397,401), (401,409), (409,419), (419,421), (421,431), (431,433), (433,439), (439,443), (443,449), (449,457), (457,461), (461,463), (463,467), (467,479), (479,487), (487,491), (491,499), (499,503), (503,509), (509,521), (521,523), (523,541), (541,547), (547,557), (557,563), (563,569)] : List (ℕ × ℕ)),
    ∃ k : ℕ, 570 ≤ ((fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[k] w).2 := by
  exact previous_layer _ _ (by decide +kernel) layer1
private lemma reaches_threshold (n : ℕ) (hn : 1 ≤ n) : ∃ m, 570 ≤ b n m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let p := Nat.nth Nat.Prime j
  let q := Nat.nth Nat.Prime (j+1)
  have pi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have pp : p.Prime := Nat.nth_mem_of_infinite pi _
  have qp : q.Prime := Nat.nth_mem_of_infinite pi _
  have order : p < q := Nat.nth_strictMono pi (Nat.lt_succ_self _)
  by_cases big : 570 ≤ q
  · exact ⟨1, big⟩
  have prev : Nat.findGreatest Nat.Prime (q - 1) = p := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => pp, ?_⟩
    intro k hpk hk hp
    have h := Nat.le_nth_of_lt_nth_succ (by change k < q; omega) hp
    exact (Nat.not_lt_of_ge h) hpk
  let starts : List (ℕ × ℕ) := [(2,3), (3,5), (5,7), (7,11), (11,13), (13,17), (17,19), (19,23), (23,29), (29,31), (31,37), (37,41), (41,43), (43,47), (47,53), (53,59), (59,61), (61,67), (67,71), (71,73), (73,79), (79,83), (83,89), (89,97), (97,101), (101,103), (103,107), (107,109), (109,113), (113,127), (127,131), (131,137), (137,139), (139,149), (149,151), (151,157), (157,163), (163,167), (167,173), (173,179), (179,181), (181,191), (191,193), (193,197), (197,199), (199,211), (211,223), (223,227), (227,229), (229,233), (233,239), (239,241), (241,251), (251,257), (257,263), (263,269), (269,271), (271,277), (277,281), (281,283), (283,293), (293,307), (307,311), (311,313), (313,317), (317,331), (331,337), (337,347), (347,349), (349,353), (353,359), (359,367), (367,373), (373,379), (379,383), (383,389), (389,397), (397,401), (401,409), (409,419), (419,421), (421,431), (431,433), (433,439), (439,443), (443,449), (449,457), (457,461), (461,463), (463,467), (467,479), (479,487), (487,491), (491,499), (499,503), (503,509), (509,521), (521,523), (523,541), (541,547), (547,557), (557,563), (563,569)]
  have s0 : ∀ d : Fin 16, 3 ≤ 0+d.val → 0+d.val < 570 → Nat.Prime (0+d.val) →
      (Nat.findGreatest Nat.Prime (0+d.val-1),0+d.val) ∈ ([(2,3), (3,5), (5,7), (7,11), (11,13)] : List (ℕ × ℕ)) := by decide +kernel
  have s1 : ∀ d : Fin 16, 3 ≤ 16+d.val → 16+d.val < 570 → Nat.Prime (16+d.val) →
      (Nat.findGreatest Nat.Prime (16+d.val-1),16+d.val) ∈ ([(13,17), (17,19), (19,23), (23,29), (29,31)] : List (ℕ × ℕ)) := by decide +kernel
  have s2 : ∀ d : Fin 16, 3 ≤ 32+d.val → 32+d.val < 570 → Nat.Prime (32+d.val) →
      (Nat.findGreatest Nat.Prime (32+d.val-1),32+d.val) ∈ ([(31,37), (37,41), (41,43), (43,47)] : List (ℕ × ℕ)) := by decide +kernel
  have s3 : ∀ d : Fin 16, 3 ≤ 48+d.val → 48+d.val < 570 → Nat.Prime (48+d.val) →
      (Nat.findGreatest Nat.Prime (48+d.val-1),48+d.val) ∈ ([(47,53), (53,59), (59,61)] : List (ℕ × ℕ)) := by decide +kernel
  have s4 : ∀ d : Fin 16, 3 ≤ 64+d.val → 64+d.val < 570 → Nat.Prime (64+d.val) →
      (Nat.findGreatest Nat.Prime (64+d.val-1),64+d.val) ∈ ([(61,67), (67,71), (71,73), (73,79)] : List (ℕ × ℕ)) := by decide +kernel
  have s5 : ∀ d : Fin 16, 3 ≤ 80+d.val → 80+d.val < 570 → Nat.Prime (80+d.val) →
      (Nat.findGreatest Nat.Prime (80+d.val-1),80+d.val) ∈ ([(79,83), (83,89)] : List (ℕ × ℕ)) := by decide +kernel
  have s6 : ∀ d : Fin 16, 3 ≤ 96+d.val → 96+d.val < 570 → Nat.Prime (96+d.val) →
      (Nat.findGreatest Nat.Prime (96+d.val-1),96+d.val) ∈ ([(89,97), (97,101), (101,103), (103,107), (107,109)] : List (ℕ × ℕ)) := by decide +kernel
  have s7 : ∀ d : Fin 16, 3 ≤ 112+d.val → 112+d.val < 570 → Nat.Prime (112+d.val) →
      (Nat.findGreatest Nat.Prime (112+d.val-1),112+d.val) ∈ ([(109,113), (113,127)] : List (ℕ × ℕ)) := by decide +kernel
  have s8 : ∀ d : Fin 16, 3 ≤ 128+d.val → 128+d.val < 570 → Nat.Prime (128+d.val) →
      (Nat.findGreatest Nat.Prime (128+d.val-1),128+d.val) ∈ ([(127,131), (131,137), (137,139)] : List (ℕ × ℕ)) := by decide +kernel
  have s9 : ∀ d : Fin 16, 3 ≤ 144+d.val → 144+d.val < 570 → Nat.Prime (144+d.val) →
      (Nat.findGreatest Nat.Prime (144+d.val-1),144+d.val) ∈ ([(139,149), (149,151), (151,157)] : List (ℕ × ℕ)) := by decide +kernel
  have s10 : ∀ d : Fin 16, 3 ≤ 160+d.val → 160+d.val < 570 → Nat.Prime (160+d.val) →
      (Nat.findGreatest Nat.Prime (160+d.val-1),160+d.val) ∈ ([(157,163), (163,167), (167,173)] : List (ℕ × ℕ)) := by decide +kernel
  have s11 : ∀ d : Fin 16, 3 ≤ 176+d.val → 176+d.val < 570 → Nat.Prime (176+d.val) →
      (Nat.findGreatest Nat.Prime (176+d.val-1),176+d.val) ∈ ([(173,179), (179,181), (181,191)] : List (ℕ × ℕ)) := by decide +kernel
  have s12 : ∀ d : Fin 16, 3 ≤ 192+d.val → 192+d.val < 570 → Nat.Prime (192+d.val) →
      (Nat.findGreatest Nat.Prime (192+d.val-1),192+d.val) ∈ ([(191,193), (193,197), (197,199)] : List (ℕ × ℕ)) := by decide +kernel
  have s13 : ∀ d : Fin 16, 3 ≤ 208+d.val → 208+d.val < 570 → Nat.Prime (208+d.val) →
      (Nat.findGreatest Nat.Prime (208+d.val-1),208+d.val) ∈ ([(199,211), (211,223)] : List (ℕ × ℕ)) := by decide +kernel
  have s14 : ∀ d : Fin 16, 3 ≤ 224+d.val → 224+d.val < 570 → Nat.Prime (224+d.val) →
      (Nat.findGreatest Nat.Prime (224+d.val-1),224+d.val) ∈ ([(223,227), (227,229), (229,233), (233,239)] : List (ℕ × ℕ)) := by decide +kernel
  have s15 : ∀ d : Fin 16, 3 ≤ 240+d.val → 240+d.val < 570 → Nat.Prime (240+d.val) →
      (Nat.findGreatest Nat.Prime (240+d.val-1),240+d.val) ∈ ([(239,241), (241,251)] : List (ℕ × ℕ)) := by decide +kernel
  have s16 : ∀ d : Fin 16, 3 ≤ 256+d.val → 256+d.val < 570 → Nat.Prime (256+d.val) →
      (Nat.findGreatest Nat.Prime (256+d.val-1),256+d.val) ∈ ([(251,257), (257,263), (263,269), (269,271)] : List (ℕ × ℕ)) := by decide +kernel
  have s17 : ∀ d : Fin 16, 3 ≤ 272+d.val → 272+d.val < 570 → Nat.Prime (272+d.val) →
      (Nat.findGreatest Nat.Prime (272+d.val-1),272+d.val) ∈ ([(271,277), (277,281), (281,283)] : List (ℕ × ℕ)) := by decide +kernel
  have s18 : ∀ d : Fin 16, 3 ≤ 288+d.val → 288+d.val < 570 → Nat.Prime (288+d.val) →
      (Nat.findGreatest Nat.Prime (288+d.val-1),288+d.val) ∈ ([(283,293)] : List (ℕ × ℕ)) := by decide +kernel
  have s19 : ∀ d : Fin 16, 3 ≤ 304+d.val → 304+d.val < 570 → Nat.Prime (304+d.val) →
      (Nat.findGreatest Nat.Prime (304+d.val-1),304+d.val) ∈ ([(293,307), (307,311), (311,313), (313,317)] : List (ℕ × ℕ)) := by decide +kernel
  have s20 : ∀ d : Fin 16, 3 ≤ 320+d.val → 320+d.val < 570 → Nat.Prime (320+d.val) →
      (Nat.findGreatest Nat.Prime (320+d.val-1),320+d.val) ∈ ([(317,331)] : List (ℕ × ℕ)) := by decide +kernel
  have s21 : ∀ d : Fin 16, 3 ≤ 336+d.val → 336+d.val < 570 → Nat.Prime (336+d.val) →
      (Nat.findGreatest Nat.Prime (336+d.val-1),336+d.val) ∈ ([(331,337), (337,347), (347,349)] : List (ℕ × ℕ)) := by decide +kernel
  have s22 : ∀ d : Fin 16, 3 ≤ 352+d.val → 352+d.val < 570 → Nat.Prime (352+d.val) →
      (Nat.findGreatest Nat.Prime (352+d.val-1),352+d.val) ∈ ([(349,353), (353,359), (359,367)] : List (ℕ × ℕ)) := by decide +kernel
  have s23 : ∀ d : Fin 16, 3 ≤ 368+d.val → 368+d.val < 570 → Nat.Prime (368+d.val) →
      (Nat.findGreatest Nat.Prime (368+d.val-1),368+d.val) ∈ ([(367,373), (373,379), (379,383)] : List (ℕ × ℕ)) := by decide +kernel
  have s24 : ∀ d : Fin 16, 3 ≤ 384+d.val → 384+d.val < 570 → Nat.Prime (384+d.val) →
      (Nat.findGreatest Nat.Prime (384+d.val-1),384+d.val) ∈ ([(383,389), (389,397)] : List (ℕ × ℕ)) := by decide +kernel
  have s25 : ∀ d : Fin 16, 3 ≤ 400+d.val → 400+d.val < 570 → Nat.Prime (400+d.val) →
      (Nat.findGreatest Nat.Prime (400+d.val-1),400+d.val) ∈ ([(397,401), (401,409)] : List (ℕ × ℕ)) := by decide +kernel
  have s26 : ∀ d : Fin 16, 3 ≤ 416+d.val → 416+d.val < 570 → Nat.Prime (416+d.val) →
      (Nat.findGreatest Nat.Prime (416+d.val-1),416+d.val) ∈ ([(409,419), (419,421), (421,431)] : List (ℕ × ℕ)) := by decide +kernel
  have s27 : ∀ d : Fin 16, 3 ≤ 432+d.val → 432+d.val < 570 → Nat.Prime (432+d.val) →
      (Nat.findGreatest Nat.Prime (432+d.val-1),432+d.val) ∈ ([(431,433), (433,439), (439,443)] : List (ℕ × ℕ)) := by decide +kernel
  have s28 : ∀ d : Fin 16, 3 ≤ 448+d.val → 448+d.val < 570 → Nat.Prime (448+d.val) →
      (Nat.findGreatest Nat.Prime (448+d.val-1),448+d.val) ∈ ([(443,449), (449,457), (457,461), (461,463)] : List (ℕ × ℕ)) := by decide +kernel
  have s29 : ∀ d : Fin 16, 3 ≤ 464+d.val → 464+d.val < 570 → Nat.Prime (464+d.val) →
      (Nat.findGreatest Nat.Prime (464+d.val-1),464+d.val) ∈ ([(463,467), (467,479)] : List (ℕ × ℕ)) := by decide +kernel
  have s30 : ∀ d : Fin 16, 3 ≤ 480+d.val → 480+d.val < 570 → Nat.Prime (480+d.val) →
      (Nat.findGreatest Nat.Prime (480+d.val-1),480+d.val) ∈ ([(479,487), (487,491)] : List (ℕ × ℕ)) := by decide +kernel
  have s31 : ∀ d : Fin 16, 3 ≤ 496+d.val → 496+d.val < 570 → Nat.Prime (496+d.val) →
      (Nat.findGreatest Nat.Prime (496+d.val-1),496+d.val) ∈ ([(491,499), (499,503), (503,509)] : List (ℕ × ℕ)) := by decide +kernel
  have s32 : ∀ d : Fin 16, 3 ≤ 512+d.val → 512+d.val < 570 → Nat.Prime (512+d.val) →
      (Nat.findGreatest Nat.Prime (512+d.val-1),512+d.val) ∈ ([(509,521), (521,523)] : List (ℕ × ℕ)) := by decide +kernel
  have s33 : ∀ d : Fin 16, 3 ≤ 528+d.val → 528+d.val < 570 → Nat.Prime (528+d.val) →
      (Nat.findGreatest Nat.Prime (528+d.val-1),528+d.val) ∈ ([(523,541)] : List (ℕ × ℕ)) := by decide +kernel
  have s34 : ∀ d : Fin 16, 3 ≤ 544+d.val → 544+d.val < 570 → Nat.Prime (544+d.val) →
      (Nat.findGreatest Nat.Prime (544+d.val-1),544+d.val) ∈ ([(541,547), (547,557)] : List (ℕ × ℕ)) := by decide +kernel
  have s35 : ∀ d : Fin 16, 3 ≤ 560+d.val → 560+d.val < 570 → Nat.Prime (560+d.val) →
      (Nat.findGreatest Nat.Prime (560+d.val-1),560+d.val) ∈ ([(557,563), (563,569)] : List (ℕ × ℕ)) := by decide +kernel
  have p2 := pp.two_le
  let d : Fin 16 := ⟨q%16, Nat.mod_lt _ (by decide)⟩
  have hi : q/16 < 36 := by omega
  have mem : (Nat.findGreatest Nat.Prime (q-1),q) ∈ starts := by
    generalize he : q / 16 = e at hi
    have hd : 16*e+d.val=q := by dsimp [d]; omega
    interval_cases e
    · have hd' : 0+d.val=q := by omega
      have hh := s0 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 16+d.val=q := by omega
      have hh := s1 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 32+d.val=q := by omega
      have hh := s2 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 48+d.val=q := by omega
      have hh := s3 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 64+d.val=q := by omega
      have hh := s4 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 80+d.val=q := by omega
      have hh := s5 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 96+d.val=q := by omega
      have hh := s6 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 112+d.val=q := by omega
      have hh := s7 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 128+d.val=q := by omega
      have hh := s8 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 144+d.val=q := by omega
      have hh := s9 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 160+d.val=q := by omega
      have hh := s10 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 176+d.val=q := by omega
      have hh := s11 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 192+d.val=q := by omega
      have hh := s12 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 208+d.val=q := by omega
      have hh := s13 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 224+d.val=q := by omega
      have hh := s14 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 240+d.val=q := by omega
      have hh := s15 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 256+d.val=q := by omega
      have hh := s16 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 272+d.val=q := by omega
      have hh := s17 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 288+d.val=q := by omega
      have hh := s18 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 304+d.val=q := by omega
      have hh := s19 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 320+d.val=q := by omega
      have hh := s20 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 336+d.val=q := by omega
      have hh := s21 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 352+d.val=q := by omega
      have hh := s22 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 368+d.val=q := by omega
      have hh := s23 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 384+d.val=q := by omega
      have hh := s24 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 400+d.val=q := by omega
      have hh := s25 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 416+d.val=q := by omega
      have hh := s26 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 432+d.val=q := by omega
      have hh := s27 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 448+d.val=q := by omega
      have hh := s28 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 464+d.val=q := by omega
      have hh := s29 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 480+d.val=q := by omega
      have hh := s30 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 496+d.val=q := by omega
      have hh := s31 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 512+d.val=q := by omega
      have hh := s32 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 528+d.val=q := by omega
      have hh := s33 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 544+d.val=q := by omega
      have hh := s34 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
    · have hd' : 560+d.val=q := by omega
      have hh := s35 d (by omega) (by omega) (hd' ▸ qp)
      rw [hd'] at hh
      exact List.Sublist.subset (by decide +kernel) hh
  change (Nat.findGreatest Nat.Prime (q-1),q) ∈ _ at mem
  rw [prev] at mem
  obtain ⟨k,hk⟩ := layer0 _ mem
  change 570 ≤ ((fun v : ℕ × ℕ => (v.2,f (v.1+v.2)))^[k] (st (j+1) 0)).2 at hk
  rw [state_iter] at hk
  exact ⟨k+1,hk⟩

private lemma bounded_pair (n : ℕ)
    (h1 : ∀ t : ℕ, ∃ j : ℕ, let w := (fun v : ℕ × ℕ => (v.2,v.1+v.2))^[j] (st n t)
      (w.1+w.2).primeFactorsList.length = 2)
    (h2 : ∃ K : ℕ, ∀ t : ℕ, (st n t).1 ≤ (st n t).2 →
      ((st n t).1+(st n t).2).primeFactorsList.length = 2 → (st n t).2 ≤ K) :
    ∃ C : ℕ, ∀ t : ℕ, (st n t).1 ≤ C ∧ (st n t).2 ≤ C := by
  obtain ⟨K, peaks⟩ := h2
  have cap (t : ℕ) (up : (st n t).1 ≤ (st n t).2) : (st n t).2 ≤ K := by
    by_contra! high
    let F : ℕ × ℕ → ℕ × ℕ := fun v => (v.2, v.1 + v.2)
    have run : ∀ j : ℕ, st n (t+j) = F^[j] (st n t) ∧
        (st n (t+j)).1 ≤ (st n (t+j)).2 ∧ K < (st n (t+j)).2 := by
      intro j
      induction j with
      | zero => exact ⟨rfl, up, high⟩
      | succ j ih =>
        obtain ⟨eqj, uj, hj⟩ := ih
        have nz := fun h => hj.not_ge (peaks (t+j) uj h)
        have step : st n (t+j+1) = F (st n (t+j)) := by
          change ((st n (t+j)).2, f ((st n (t+j)).1 + (st n (t+j)).2)) = _
          dsimp only [F]
          unfold f
          rw [if_neg nz]
        change st n (t+j+1) = F^[j+1] (st n t) ∧
          (st n (t+j+1)).1 ≤ (st n (t+j+1)).2 ∧ K < (st n (t+j+1)).2
        rw [Function.iterate_succ_apply', ← eqj, step]
        exact ⟨rfl, Nat.le_add_left _ _, lt_of_lt_of_le hj (Nat.le_add_left _ _)⟩
    obtain ⟨j, hit⟩ := h1 t
    obtain ⟨eqj, uj, hj⟩ := run j
    change ((F^[j] (st n t)).1 + (F^[j] (st n t)).2).primeFactorsList.length = 2 at hit
    rw [← eqj] at hit
    exact hj.not_ge (peaks (t+j) uj hit)
  let C := max K (max (st n 0).1 (st n 0).2)
  refine ⟨C, ?_⟩
  intro t
  induction t with
  | zero => exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
                   le_trans (le_max_right _ _) (le_max_right _ _)⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    rcases le_total (st n (t+1)).1 (st n (t+1)).2 with up | down
    · exact (cap _ up).trans (le_max_left _ _)
    · exact down.trans ih.2

private lemma period_of_bound (n C : ℕ)
    (h : ∀ t : ℕ, (st n t).1 ≤ C ∧ (st n t).2 ≤ C) :
    ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, b n (m+p) = b n m := by
  let z (t : ℕ) : Fin (C+1) × Fin (C+1) :=
    (⟨_, Nat.lt_succ_of_le (h t).1⟩, ⟨_, Nat.lt_succ_of_le (h t).2⟩)
  obtain ⟨i,j, hij, eqij⟩ := Finite.exists_ne_map_eq_of_infinite z
  have same : st n i = st n j := Prod.ext
    (congrArg (fun v : Fin (C+1) × Fin (C+1) => v.1.val) eqij)
    (congrArg (fun v : Fin (C+1) × Fin (C+1) => v.2.val) eqij)
  wlog ij : i < j generalizing i j
  · exact this j i (Ne.symm hij) eqij.symm same.symm (by omega)
  have ext (k : ℕ) : st n (i+k) = st n (j+k) := by
    induction k with
    | zero => exact same
    | succ k ih => exact congrArg (fun v : ℕ × ℕ => (v.2, f (v.1 + v.2))) ih
  refine ⟨i,j-i,by omega,?_⟩
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have eq : i+k+(j-i) = j+k := by omega
  exact (congrArg Prod.fst ((eq ▸ (ext k).symm) : st n (i+k+(j-i)) = st n (i+k)))

/-- Every ordinary Fibonacci continuation from an observed pair encounters a semiprime sum. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, ∃ j : ℕ,
  let w := (fun v : ℕ × ℕ => (v.2, v.1 + v.2))^[j] (st n t)
  (w.1 + w.2).primeFactorsList.length = 2

/-- On any fixed orbit, bound only the larger input of a semiprime reset at an increasing pair. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ t : ℕ,
  (st n t).1 ≤ (st n t).2 → ((st n t).1 + (st n t).2).primeFactorsList.length = 2 →
    (st n t).2 ≤ K

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221218.main := by
  intro h1 h2 n hn
  obtain ⟨C, hc⟩ := bounded_pair n (h1 n hn) (h2 n hn)
  have hb : BddAbove (Set.range (b n)) := ⟨C, by rintro _ ⟨m,rfl⟩; exact (hc m).1⟩
  obtain ⟨m, hm⟩ := reaches_threshold n hn
  refine ⟨?_, period_of_bound n C hc⟩
  rw [a, if_pos hb]
  exact hm.trans (le_csSup hb (Set.mem_range_self m))

end OMA.R_oeis_a221218_R2
