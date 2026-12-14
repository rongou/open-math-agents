import OMAReductions.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1

/-! # A checked finite packing of 1,023 reciprocal rectangles -/
-- The grid, rounding and passage to real rectangles follow @steveDOTdigital (PR #437).
-- The slicing tree and its bounding-box verification are by @scsa007316.

namespace OMA.FinitePacking

open Mathoverflow34145 Set

private structure Box where
  index : ℕ
  x : ℕ
  y : ℕ

-- All coordinates use this integer grid. The cell dimensions round the
-- exact side lengths up, and the verifier checks these bounds independently.
private def D : ℕ := 720720000000
private def Box.w (b : Box) := (D+b.index)/(b.index+1)
private def Box.h (b : Box) := (D+b.index+1)/(b.index+2)
private def Box.right (b : Box) := b.x+b.w
private def Box.top (b : Box) := b.y+b.h
private def Fits (b : Box) : Prop :=
  b.right ≤ D ∧ b.top ≤ D ∧ D ≤ b.w*(b.index+1) ∧ D ≤ b.h*(b.index+2)
private def Apart (a b : Box) : Prop :=
  (a.right ≤ b.x ∨ b.right ≤ a.x) ∨ (a.top ≤ b.y ∨ b.top ≤ a.y)

private instance : Std.Symm Apart where
  symm a b h := by
    rcases h with (h|h)|(h|h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

-- A slicing tree lays out two subpackings next to or above each other.
-- Its bounding box is computed recursively and no pair of boxes crosses a cut.
private inductive Shape where
  | tile (i : ℕ)
  | beside (left right : Shape)
  | above (lower upper : Shape)
open Shape


private def size : Shape → ℕ × ℕ
  | tile i => let b : Box := ⟨i, 0, 0⟩; (b.w, b.h)
  | beside l r => ((size l).1 + (size r).1, max (size l).2 (size r).2)
  | above l r => (max (size l).1 (size r).1, (size l).2 + (size r).2)

private def cells : Shape → ℕ → ℕ → List Box
  | tile i, x, y => [⟨i, x, y⟩]
  | beside l r, x, y => cells l x y ++ cells r (x+(size l).1) y
  | above l r, x, y => cells l x y ++ cells r x (y+(size l).2)

private def mask : Shape → ℕ
  | tile i => 2^i
  | beside l r | above l r => mask l ||| mask r

private def inside (x y : ℕ) (wh : ℕ × ℕ) (b : Box) : Prop :=
  x ≤ b.x ∧ b.right ≤ x+wh.1 ∧ y ≤ b.y ∧ b.top ≤ y+wh.2

private theorem geometry (p : Shape) (x y : ℕ) :
    (∀ b ∈ cells p x y, inside x y (size p) b) ∧ (cells p x y).Pairwise Apart := by
  induction p generalizing x y with
  | tile i => simp [cells, size, inside, Box.right, Box.top, Box.w, Box.h]
  | beside l r hl hr =>
    obtain ⟨al, pl⟩ := hl x y
    obtain ⟨ar, pr⟩ := hr (x+(size l).1) y
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have := al b hb; simp only [inside, size] at *; omega
      · have := ar b hb; simp only [inside, size] at *; omega
    · apply List.pairwise_append.mpr
      refine ⟨pl, pr, ?_⟩
      intro a ha b hb
      exact Or.inl (Or.inl ((al a ha).2.1.trans (ar b hb).1))
  | above l r hl hr =>
    obtain ⟨al, pl⟩ := hl x y
    obtain ⟨ar, pr⟩ := hr x (y+(size l).2)
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have := al b hb; simp only [inside, size] at *; omega
      · have := ar b hb; simp only [inside, size] at *; omega
    · apply List.pairwise_append.mpr
      refine ⟨pl, pr, ?_⟩
      intro a ha b hb
      exact Or.inr (Or.inl ((al a ha).2.2.2.trans (ar b hb).2.2.1))

private def indices : List Box → ℕ
  | [] => 0
  | b :: bs => 2^b.index ||| indices bs

private lemma covered {xs : List Box} {n : ℕ} (h : (indices xs).testBit n = true) :
    ∃ b ∈ xs, b.index = n := by
  induction xs with
  | nil => simp [indices] at h
  | cons b bs ih =>
    simp only [indices, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨v,hv,eq⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, eq⟩

private theorem indices_append (xs ys : List Box) :
    indices (xs ++ ys) = indices xs ||| indices ys := by
  induction xs with
  | nil => simp [indices]
  | cons b bs ih => simp [indices, ih, Nat.or_assoc]

private theorem indices_cells (p : Shape) (x y : ℕ) : indices (cells p x y) = mask p := by
  induction p generalizing x y <;> simp_all [cells, mask, indices, indices_append]

private theorem rounded (d k : ℕ) : d ≤ ((d+k)/(k+1))*(k+1) := by
  rw [Nat.div_mul_self_eq_mod_sub_self]
  have h : (d+k)%(k+1) < k+1 := Nat.mod_lt _ (by omega)
  omega

private noncomputable def scaled (u : ℕ) : ℝ := u / D

private lemma scaled_mono {u v : ℕ} (h : u ≤ v) : scaled u ≤ scaled v :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private lemma scaled_add (u v : ℕ) : scaled (u+v) = scaled u + scaled v := by
  simp [scaled, Nat.cast_add, add_div]

private lemma from_certificate (p : Shape) (bounds : (size p).1 ≤ D ∧ (size p).2 ≤ D)
    (coverage : mask p = 2^1023-1) :
OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H1 := by
  classical
  let xs := cells p 0 0
  obtain ⟨boundsOf, pair⟩ := geometry p 0 0
  have ids : indices xs = 2^1023-1 := (indices_cells p 0 0).trans coverage
  have all (b : Box) (hb : b ∈ xs) : Fits b := by
    have h := boundsOf b hb
    obtain ⟨_, hx, _, hy⟩ := h
    refine ⟨by omega, by omega, rounded D b.index, ?_⟩
    simpa [Box.h, Nat.add_assoc] using rounded D (b.index+1)
  have has (n : ℕ) (hn : n < 1023) : ∃ b ∈ xs, b.index = n := by
    apply covered
    simpa only [ids, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hn
  let pick (n : ℕ) : Box := if hn : n < 1023 then (has n hn).choose else ⟨n,0,0⟩
  have spec (n : ℕ) (hn : n < 1023) : pick n ∈ xs ∧ (pick n).index = n := by
    simpa only [pick, dif_pos hn] using (has n hn).choose_spec
  let f : Configuration := {
    rect n := ⟨1/(n+1), 1/(n+2), (scaled (pick n).x, scaled (pick n).y), 0⟩
    rect_width _ := rfl
    rect_height _ := rfl }
  have cell (n : ℕ) (hn : n < 1023) : (f.rect n).toSet ⊆
      Icc (scaled (pick n).x) (scaled (pick n).right) ×ˢ
      Icc (scaled (pick n).y) (scaled (pick n).top) := by
    obtain ⟨hb,hi⟩ := spec n hn
    obtain ⟨_, _, hw, hh⟩ := all _ hb
    rw [hi] at hw hh
    have Dpos : 0 < (D : ℝ) := by norm_num [D]
    have coord {k a t : ℝ} {v : ℕ} (hk : 0 < k) (size : (D : ℝ) ≤ v*k)
        (ht : t ∈ Icc 0 1) : a + (1/k)*t ∈ Icc a (a+scaled v) := by
      have hk' : 1/k ≤ scaled v := (div_le_div_iff₀ hk Dpos).2 (by simpa using size)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) ht.1),
        add_le_add_right ((mul_le_of_le_one_right (by positivity) ht.2).trans hk') a⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
    simp only [f, rigidMotion, scale, Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one,
      mul_zero, sub_zero, add_zero, Box.right, Box.top, scaled_add]
    have hw' : (D : ℝ) ≤ ((pick n).w : ℝ) * ((n : ℝ)+1) := by exact_mod_cast hw
    have hh' : (D : ℝ) ≤ ((pick n).h : ℝ) * ((n : ℝ)+2) := by exact_mod_cast hh
    exact ⟨coord (k := (n : ℝ)+1) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hw' ⟨hp.1,hp.2.1⟩,
      coord (k := (n : ℝ)+2) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 2)) hh' hp.2.2⟩
  refine ⟨f, ?_, ?_⟩
  · intro n hn p hp
    obtain ⟨hx, hy⟩ := cell n hn hp
    obtain ⟨xr,yt,_,_⟩ := all _ (spec n hn).1
    have one : scaled D = 1 := by norm_num [scaled,D]
    have nonneg (u : ℕ) : 0 ≤ scaled u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact ⟨⟨(nonneg _).trans hx.1, one ▸ hx.2.trans (scaled_mono xr)⟩,
      ⟨(nonneg _).trans hy.1, one ▸ hy.2.trans (scaled_mono yt)⟩⟩
  · intro m hm n hn hmn
    have different : pick m ≠ pick n := fun e =>
      hmn ((spec m hm).2.symm.trans ((congrArg Box.index e).trans (spec n hn).2))
    have sep := pair.forall (spec m hm).1 (spec n hn).1 different
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hm' := interior_mono (cell m hm) hp.1
    have hn' := interior_mono (cell n hn) hp.2
    simp only [interior_prod_eq, interior_Icc] at hm' hn'
    rcases sep with (h|h)|(h|h)
    · exact (scaled_mono h).not_gt (hn'.1.1.trans hm'.1.2)
    · exact (scaled_mono h).not_gt (hm'.1.1.trans hn'.1.2)
    · exact (scaled_mono h).not_gt (hn'.2.1.trans hm'.2.2)
    · exact (scaled_mono h).not_gt (hm'.2.1.trans hn'.2.2)

-- Postfix encoding of a slicing floorplan. Tokens 0 and 1 join the two
-- preceding subpackings beside and above respectively. Token n+2 places tile n.
-- The bounding box and index mask below verify the decoded tree independently.
private def cuts : List ℕ := [
  2, 3, 6, 7, 42, 43, 44, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938,
  939, 940, 941, 942, 943, 944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 45, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 46, 484, 485, 486, 487, 488, 489, 490, 491, 492,
  493, 587, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 47, 395, 396, 397, 398, 399, 400, 401, 402,
  622, 0, 0, 0, 0, 0, 0, 0, 0, 1, 48, 336, 337, 338, 339, 340, 341, 342, 0, 0, 0, 0,
  0, 0, 1, 140, 141, 142, 403, 404, 441, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1,
  9, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 836, 837, 838, 839, 840, 841, 857,
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 18,
  19, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 710, 711,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 54,
  55, 56, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0,
  1, 0, 0, 1, 4, 8, 49, 362, 363, 364, 365, 366, 367, 368, 814, 815, 0, 1, 1, 1, 1, 1,
  1, 1, 0, 50, 296, 297, 298, 299, 300, 311, 1, 1, 1, 1, 1, 0, 51, 264, 265, 266, 267, 268,
  1, 1, 1, 1, 0, 52, 240, 241, 242, 243, 375, 656, 875, 1, 0, 1, 1, 1, 1, 0, 53, 220,
  221, 222, 223, 1, 1, 1, 0, 57, 169, 170, 175, 1, 1, 0, 108, 109, 194, 239, 999, 1000, 1001, 1021,
  1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 10, 40, 41, 58, 135, 136, 376, 377,
  409, 1, 1, 0, 0, 1, 59, 137, 138, 388, 389, 390, 1, 1, 0, 0, 1, 60, 120, 139, 878, 879,
  880, 881, 882, 883, 0, 0, 0, 0, 0, 1, 771, 772, 773, 774, 775, 776, 1, 1, 1, 1, 1, 0,
  0, 1, 116, 117, 143, 592, 593, 594, 595, 916, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0,
  1, 20, 369, 370, 371, 372, 373, 374, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 391, 392, 393, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 21, 181, 182, 183,
  184, 185, 186, 187, 188, 236, 777, 778, 779, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 37,
  38, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965,
  966, 967, 968, 969, 970, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 5, 22, 224, 225, 226, 227, 228,
  229, 230, 231, 232, 233, 275, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 23, 154, 155, 156, 157,
  158, 159, 160, 0, 0, 0, 0, 0, 0, 1, 24, 144, 720, 721, 722, 723, 724, 0, 0, 0, 0, 1,
  145, 697, 698, 699, 700, 828, 0, 0, 0, 0, 1, 146, 674, 675, 676, 677, 0, 0, 0, 1, 147, 654,
  655, 657, 658, 0, 0, 0, 1, 148, 644, 645, 646, 647, 0, 0, 0, 1, 149, 617, 618, 619, 620, 0,
  0, 0, 1, 449, 450, 451, 601, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 25, 100, 101, 102, 103,
  539, 540, 541, 542, 543, 1, 1, 1, 1, 0, 0, 0, 0, 1, 26, 87, 88, 89, 189, 190, 1022, 1023,
  1024, 0, 0, 1, 1, 0, 0, 0, 1, 33, 61, 303, 304, 305, 306, 307, 0, 0, 0, 0, 1, 68,
  201, 202, 203, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 11, 12, 150, 151, 152, 153, 971, 972,
  973, 974, 975, 976, 0, 0, 0, 0, 0, 1, 161, 733, 734, 735, 736, 0, 0, 0, 1, 162, 713, 714,
  715, 716, 0, 0, 0, 1, 163, 695, 696, 701, 702, 0, 0, 0, 1, 164, 678, 679, 680, 681, 0, 0,
  0, 1, 165, 660, 661, 662, 663, 0, 0, 0, 1, 166, 648, 649, 650, 703, 0, 0, 0, 1, 167, 651,
  652, 653, 708, 0, 0, 0, 1, 168, 616, 621, 623, 884, 0, 0, 0, 1, 171, 579, 580, 581, 0, 0,
  1, 172, 568, 569, 570, 0, 0, 1, 276, 277, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 27, 62, 238, 244, 245, 269, 1, 1, 1, 0, 63, 234, 235, 237, 321, 729, 730, 1,
  0, 1, 1, 1, 0, 199, 200, 204, 205, 0, 0, 0, 1, 1, 0, 28, 64, 405, 406, 407, 408, 410,
  411, 891, 892, 1, 0, 0, 0, 0, 0, 0, 1, 65, 394, 412, 413, 414, 415, 416, 0, 0, 0, 0,
  0, 1, 191, 192, 193, 417, 418, 0, 1, 1, 1, 0, 0, 1, 66, 173, 174, 278, 328, 0, 1, 1,
  0, 67, 176, 843, 844, 845, 846, 1, 1, 1, 0, 177, 821, 822, 823, 824, 1, 1, 1, 0, 279, 308,
  0, 1, 1, 0, 69, 178, 590, 591, 596, 1, 1, 0, 179, 582, 583, 584, 1, 1, 0, 309, 310, 0,
  1, 1, 0, 110, 111, 270, 271, 524, 534, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 13,
  14, 180, 195, 798, 799, 800, 801, 1, 1, 1, 0, 196, 781, 782, 783, 791, 1, 1, 1, 0, 197, 766,
  767, 768, 859, 1, 1, 1, 0, 198, 751, 752, 753, 977, 1, 1, 1, 0, 206, 659, 664, 665, 1, 1,
  0, 207, 666, 667, 668, 1, 1, 0, 208, 669, 670, 671, 1, 1, 0, 209, 625, 626, 672, 1, 1, 0,
  210, 624, 627, 673, 1, 1, 0, 211, 608, 609, 689, 1, 1, 0, 212, 600, 602, 725, 1, 1, 0, 213,
  597, 598, 743, 1, 1, 0, 214, 585, 586, 796, 1, 1, 0, 419, 420, 615, 978, 1, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 94, 95, 96, 97, 98, 99, 104, 890, 893,
  894, 895, 896, 897, 898, 899, 0, 0, 0, 0, 0, 0, 0, 1, 105, 862, 863, 864, 865, 866, 867, 868,
  869, 1, 1, 1, 1, 1, 1, 1, 0, 825, 826, 827, 829, 830, 831, 832, 833, 900, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 15, 16, 215, 216, 217, 218, 219, 246,
  247, 248, 249, 250, 251, 252, 253, 254, 290, 770, 780, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 0, 34, 35, 740, 741, 742, 744, 745, 746, 747, 748, 749, 750, 754, 755, 756, 757,
  758, 759, 760, 761, 762, 763, 764, 765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 90, 91, 255, 257, 1, 256, 261, 0, 258, 259, 0, 1, 0, 1,
  1, 0, 0, 1, 1, 17, 32, 39, 518, 519, 520, 521, 522, 523, 525, 526, 527, 528, 529, 530, 531, 682,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 260, 421, 683, 915, 0, 1, 0, 262,
  422, 692, 876, 0, 1, 0, 263, 423, 704, 847, 0, 1, 0, 272, 424, 769, 784, 0, 1, 0, 273, 425,
  785, 786, 0, 1, 0, 274, 426, 787, 788, 0, 1, 0, 280, 684, 685, 0, 1, 427, 428, 1, 0, 1,
  1, 1, 1, 1, 1, 0, 1, 0, 29, 30, 870, 871, 872, 873, 874, 877, 885, 886, 887, 888, 889, 901,
  902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 917, 918, 919, 920, 921, 979, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 70, 106, 980, 981, 982, 983, 984, 985, 986, 987, 988, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 281, 789, 790, 989, 0, 0, 1, 282, 792, 793, 990, 0, 0, 1, 294, 690, 691, 0,
  1, 0, 0, 1, 0, 71, 283, 429, 834, 835, 1, 0, 1, 284, 430, 842, 848, 1, 0, 1, 285, 431,
  849, 850, 1, 0, 1, 286, 432, 737, 795, 1, 0, 1, 0, 0, 0, 1, 107, 794, 797, 802, 803, 804,
  805, 806, 1, 1, 1, 1, 1, 1, 0, 112, 574, 575, 576, 577, 578, 1, 1, 1, 1, 0, 532, 533,
  535, 536, 537, 726, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 31, 36, 287, 807, 808, 993, 1,
  1, 0, 288, 809, 810, 1, 0, 289, 811, 812, 1, 0, 291, 813, 816, 1, 0, 292, 817, 818, 1, 0,
  293, 819, 820, 1, 0, 295, 738, 739, 1, 0, 301, 705, 706, 1, 0, 1, 1, 1, 1, 1, 1, 1,
  0, 302, 433, 994, 995, 1, 0, 1, 312, 434, 1, 313, 435, 1, 314, 436, 1, 315, 437, 1, 316, 438,
  1, 317, 439, 1, 318, 440, 1, 319, 442, 1, 320, 707, 709, 1, 0, 443, 444, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 1, 72, 73, 74, 75, 322, 323, 0, 324, 325, 0, 326, 327, 0, 329,
  629, 688, 0, 1, 330, 628, 686, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 76, 77, 78, 79, 1,
  1, 1, 80, 81, 82, 92, 614, 687, 693, 694, 712, 717, 718, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 83, 84, 85, 331, 332, 333, 334, 0, 0, 0, 1, 1, 1, 86, 93, 113, 445, 446, 447, 459, 0,
  0, 0, 1, 335, 551, 855, 1, 0, 448, 452, 0, 453, 454, 0, 455, 499, 1, 456, 498, 1, 0, 1,
  1, 1, 0, 0, 0, 114, 115, 118, 548, 549, 550, 552, 719, 0, 0, 0, 0, 1, 1, 1, 119, 457,
  458, 460, 544, 1, 1, 1, 461, 462, 463, 538, 1, 1, 1, 464, 465, 466, 513, 1, 1, 1, 467, 468,
  469, 502, 1, 1, 1, 470, 471, 472, 494, 1, 1, 1, 473, 474, 475, 545, 0, 0, 0, 476, 477, 479,
  1, 1, 478, 480, 512, 0, 0, 481, 482, 1, 483, 506, 0, 495, 496, 0, 1, 0, 1, 0, 1, 0,
  0, 0, 0, 0, 0, 497, 500, 501, 503, 504, 505, 507, 508, 509, 727, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 510, 511, 514, 515, 516, 517, 546, 547, 553, 554, 1, 1, 1, 1, 1, 1, 1, 1, 1, 555,
  556, 557, 558, 559, 560, 561, 562, 563, 564, 728, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 565, 566,
  567, 571, 572, 573, 588, 589, 599, 603, 604, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 605, 606, 607,
  610, 611, 612, 613, 731, 732, 851, 852, 853, 854, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  856, 858, 860, 861, 922, 923, 991, 992, 996, 997, 998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1
]

private def readCut : Option (List Shape) → ℕ → Option (List Shape)
  | some (b :: a :: rest), 0 => some (beside a b :: rest)
  | some (b :: a :: rest), 1 => some (above a b :: rest)
  | some rest, n+2 => some (tile n :: rest)
  | _, _ => none

private def plan : Shape :=
  match cuts.foldl readCut (some []) with
  | some [p] => p
  | _ => tile 0

set_option maxRecDepth 20000 in
private theorem extent_ok : (size plan).1 ≤ D ∧ (size plan).2 ≤ D := by decide +kernel
set_option maxRecDepth 20000 in
private theorem complete : mask plan = 2^1023-1 := by decide +kernel

end OMA.FinitePacking

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H1 :=
  OMA.FinitePacking.from_certificate _ OMA.FinitePacking.extent_ok OMA.FinitePacking.complete
