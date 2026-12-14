import OMAReductions.R_oeis_a254639_R1
import Mathlib

-- Step oeis-a254639.R1.H1
-- Credit: @mjsechrest2

namespace OMA.P_oeis_a254639_R1_H1

def tx (x : ℕ) : ℕ := x * (x + 1) / 2
def ty (y : ℕ) : ℕ := y * (3 * y + 2)
def tz (z : ℕ) : ℕ := z * (3 * z - 2)

def countZX (m vy : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, z, x, acc =>
    let vz := vy + tz z
    if m < vz then acc
    else
      let s := vz + tx x
      if s == m then countZX m vy fuel (z + 1) x (acc + 1)
      else if s < m then countZX m vy fuel (z + 1) x acc
      else if x == 0 then countZX m vy fuel (z + 1) 0 acc
      else countZX m vy fuel z (x - 1) acc

def countY (m X Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 =>
    let vy := ty y
    (if vy ≤ m then countZX m vy (X + Z + 2) 0 X 0 else 0) + countY m X Z y

private lemma tx_strictMono : StrictMono tx := by
  intro a b hab
  dsimp [tx]
  have h1 : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
  have h2 : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  have hlt : a * (a + 1) < b * (b + 1) := by nlinarith
  omega

private lemma ty_strictMono : StrictMono ty := by
  intro a b hab
  dsimp [ty]
  nlinarith

private lemma tz_strictMono : StrictMono tz := by
  intro a b hab
  dsimp [tz]
  rcases a with _ | a
  · rcases b with _ | b
    · omega
    · simp; nlinarith
  · have hb : 1 ≤ b := by omega
    nlinarith [Nat.sub_add_cancel (show 2 ≤ 3 * (a + 1) by omega),
      Nat.sub_add_cancel (show 2 ≤ 3 * b by omega)]

private lemma countZX_eq (m vy X Z : ℕ) (htzZ : m < tz Z) :
    ∀ fuel z x acc,
      (Z - z) + x ≤ fuel →
      x ≤ X →
      (∀ z', z ≤ z' → ∀ x', x < x' → m < vy + tz z' + tx x') →
      countZX m vy fuel z x acc =
        acc + ((Finset.range (X + 1) ×ˢ Finset.Ico z Z).filter
          fun p => tx p.1 + vy + tz p.2 = m).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro z x acc hfuel _ _
    have hz : Z ≤ z := by omega
    have hIco : Finset.Ico z Z = ∅ := Finset.Ico_eq_empty_of_le hz
    simp [countZX, hIco]
  | succ fuel ih =>
    intro z x acc hfuel hxX hinv
    simp only [countZX]
    split_ifs with hvz hs_eq hs_lt hx0
    · have hempty : ((Finset.range (X + 1) ×ˢ Finset.Ico z Z).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨x', z'⟩ hp
        simp only [Finset.mem_product, Finset.mem_Ico] at hp ⊢
        have := tz_strictMono.monotone hp.2.1
        omega
      rw [hempty, Finset.card_empty, add_zero]
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      have hs : vy + tz z + tx x = m := by simpa using hs_eq
      rw [ih (z + 1) x (acc + 1) (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = {(x, z)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, rfl⟩, heq⟩
          refine ⟨?_, rfl⟩
          have : tx a = tx x := by omega
          exact tx_strictMono.injective this
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨by omega, rfl⟩, by omega⟩
      rw [hslice, Finset.card_singleton]
      omega
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      rw [ih (z + 1) x acc (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_singleton] at hp ⊢
        obtain ⟨_, hb⟩ := hp
        rw [hb]
        rcases le_or_gt a x with hle | hgt
        · have := tx_strictMono.monotone hle
          omega
        · have := hinv z (le_refl z) a hgt
          omega
      rw [hslice, Finset.card_empty, zero_add]
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      have hx_eq : x = 0 := by simpa using hx0
      subst hx_eq
      have hgt : m < vy + tz z + tx 0 := by
        have hne : vy + tz z + tx 0 ≠ m := by simpa using hs_eq
        omega
      rw [ih (z + 1) 0 acc (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_singleton] at hp ⊢
        obtain ⟨_, hb⟩ := hp
        rw [hb]
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · omega
        · have := hinv z (le_refl z) a hpos
          omega
      rw [hslice, Finset.card_empty, zero_add]
    · have hx_pos : 0 < x := by
        have hne : x ≠ 0 := by simpa using hx0
        omega
      have hgt : m < vy + tz z + tx x := by
        have hne : vy + tz z + tx x ≠ m := by simpa using hs_eq
        omega
      apply ih z (x - 1) acc (by omega) (by omega)
      intro z' hz' x' hx'
      rcases lt_or_eq_of_le (show x ≤ x' by omega) with hlt | rfl
      · exact hinv z' hz' x' hlt
      · have := tz_strictMono.monotone hz'
        omega

private lemma countY_eq_r (m X Y Z : ℕ)
    (htx : m < tx (X + 1)) (hty : m < ty Y) (htz : m < tz Z) :
    countY m X Z Y = OMA.S_oeis_a254639.r m := by
  have hY : ∀ y ≤ Y,
      countY m X Z y =
        ((Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z).filter
          fun p => tx p.1 + ty p.2.1 + tz p.2.2 = m).card := by
    intro y
    induction y with
    | zero => intro _; simp [countY]
    | succ y ih =>
      intro hy
      simp only [countY]
      rw [ih (by omega)]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.range (y + 1) ×ˢ Finset.range Z) =
          (Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z) ∪
          (Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z)
          (Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b, c⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      have hrow : ((Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z).filter
          fun p => tx p.1 + ty p.2.1 + tz p.2.2 = m).card =
          ((Finset.range (X + 1) ×ˢ Finset.Ico 0 Z).filter
            fun p => tx p.1 + ty y + tz p.2 = m).card := by
        apply Finset.card_bij (fun p _ => (p.1, p.2.2))
        · intro ⟨a, b, c⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_singleton, Finset.mem_Ico] at hp ⊢
          rcases hp with ⟨⟨ha, rfl, hc⟩, heq⟩
          exact ⟨⟨ha, by omega, hc⟩, heq⟩
        · intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [h1.1.2.1, h2.1.2.1]
        · intro ⟨a, c⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_Ico] at hp
          exact ⟨(a, y, c), by simp [hp.1.1, hp.1.2.2, hp.2], rfl⟩
      rw [hrow]
      split_ifs with hvy
      · rw [countZX_eq m (ty y) X Z htz (X + Z + 2) 0 X 0 (by omega) (le_refl X)]
        · omega
        · intro z' _ x' hx'
          have : tx (X + 1) ≤ tx x' := tx_strictMono.monotone (by omega)
          omega
      · have hempty : ((Finset.range (X + 1) ×ˢ Finset.Ico 0 Z).filter
            fun p => tx p.1 + ty y + tz p.2 = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨a, c⟩ _
          omega
        rw [hempty, Finset.card_empty]
  rw [hY Y (le_refl Y)]
  unfold OMA.S_oeis_a254639.r
  apply congrArg Finset.card
  apply Finset.ext
  rintro ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  dsimp only [tx, ty, tz]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, heq⟩
    have hx_le : x ≤ m := by
      rcases x with _ | x
      · omega
      · have : 2 * (x + 1) ≤ (x + 1) * (x + 1 + 1) := by nlinarith
        omega
    have hy_le : y ≤ m := by
      have : y ≤ y * (3 * y + 2) := by nlinarith
      omega
    have hz_le : z ≤ m := by
      rcases z with _ | z
      · omega
      · have h1 : 3 * (z + 1) - 2 = 3 * z + 1 := by omega
        have h2 : z + 1 ≤ (z + 1) * (3 * (z + 1) - 2) := by rw [h1]; nlinarith
        omega
    exact ⟨⟨by omega, by omega, by omega⟩, heq⟩
  · rintro ⟨⟨_, _, _⟩, heq⟩
    have hx_lt : x < X + 1 := by
      by_contra hge
      have : tx (X + 1) ≤ tx x := tx_strictMono.monotone (by omega)
      dsimp [tx] at this htx
      omega
    have hy_lt : y < Y := by
      by_contra hge
      have : ty Y ≤ ty y := ty_strictMono.monotone (by omega)
      dsimp [ty] at this hty
      omega
    have hz_lt : z < Z := by
      by_contra hge
      have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
      dsimp [tz] at this htz
      omega
    exact ⟨⟨hx_lt, hy_lt, hz_lt⟩, heq⟩

private def wits : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 2, 1, 1, 2), (2, 1, 1, 1, 2), (3, 6, 3, 2, 2), (4, 16, 5, 3, 3),
  (5, 27, 6, 3, 4), (6, 62, 10, 5, 5), (7, 71, 11, 5, 6), (8, 92, 13, 6, 6),
  (9, 122, 15, 7, 7), (10, 161, 17, 8, 8), (11, 176, 18, 8, 9), (12, 216, 20, 9, 9),
  (13, 286, 23, 10, 11), (14, 386, 27, 12, 12), (15, 351, 26, 11, 12), (16, 491, 30, 13, 14),
  (17, 577, 33, 14, 15), (18, 492, 30, 13, 14), (19, 781, 39, 16, 17), (20, 866, 41, 17, 18),
  (21, 1023, 44, 19, 19), (22, 617, 34, 15, 15), (23, 736, 37, 16, 17), (24, 1002, 44, 18, 19),
  (25, 1504, 54, 23, 23), (26, 1441, 53, 22, 23), (27, 1402, 52, 22, 22), (28, 1297, 50, 21, 22),
  (29, 1451, 53, 22, 23), (30, 1562, 55, 23, 24), (31, 1842, 60, 25, 26), (32, 2166, 65, 27, 28),
  (33, 1682, 57, 24, 25), (34, 1331, 51, 21, 22), (35, 2626, 71, 30, 30), (36, 2311, 67, 28, 29),
  (37, 2332, 67, 28, 29), (38, 2969, 76, 32, 32), (39, 3177, 79, 33, 33), (40, 2761, 73, 31, 31),
  (41, 2876, 75, 31, 32), (42, 3641, 84, 35, 36), (43, 3261, 80, 33, 34), (44, 3697, 85, 35, 36),
  (45, 3586, 84, 35, 35), (46, 4894, 98, 41, 41), (47, 3576, 84, 35, 35), (48, 3921, 88, 36, 37),
  (49, 4482, 94, 39, 39), (50, 4542, 94, 39, 40), (51, 5742, 106, 44, 45), (52, 6212, 110, 46, 46),
  (53, 5497, 104, 43, 44), (54, 5081, 100, 41, 42), (55, 5552, 104, 43, 44), (56, 5686, 106, 44, 44),
  (57, 5307, 102, 42, 43), (58, 5286, 102, 42, 43), (59, 4936, 98, 41, 41), (60, 7421, 121, 50, 51),
  (61, 7246, 119, 49, 50), (62, 6336, 112, 46, 47), (63, 7512, 122, 50, 51), (64, 9087, 134, 55, 56),
  (65, 8091, 126, 52, 53), (66, 7316, 120, 50, 50), (67, 6446, 113, 47, 47), (68, 7666, 123, 51, 51),
  (69, 9036, 133, 55, 56), (70, 9501, 137, 56, 57), (71, 8282, 128, 53, 53), (72, 8744, 131, 54, 55),
  (73, 10957, 147, 61, 61), (74, 9732, 139, 57, 58), (75, 11461, 150, 62, 63), (76, 9591, 138, 57, 57),
  (77, 9927, 140, 58, 58), (78, 11822, 153, 63, 64), (79, 10681, 145, 60, 61), (80, 11272, 149, 61, 62),
  (81, 11671, 152, 63, 63), (82, 10942, 147, 61, 61), (83, 13931, 166, 68, 69), (84, 13089, 161, 66, 67),
  (85, 12671, 158, 65, 66), (86, 13021, 160, 66, 67), (87, 13607, 164, 68, 68), (88, 14421, 169, 70, 70),
  (89, 14981, 172, 71, 72), (90, 16771, 182, 75, 76), (91, 13491, 163, 67, 68), (92, 13497, 163, 67, 68),
  (93, 19137, 195, 80, 81), (94, 15247, 174, 71, 72), (95, 17821, 188, 77, 78), (96, 16816, 182, 75, 76),
  (97, 15401, 175, 72, 72), (98, 16351, 180, 74, 75), (99, 15962, 178, 73, 74), (100, 20476, 201, 83, 83)
]

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, m, X, Y, Z) := row
  0 < m && m < tx (X + 1) && m < ty Y && m < tz Z && countY m X Z Y == n

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_0 : (wits.drop 0 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_1 : (wits.drop 10 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_2 : (wits.drop 20 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_3 : (wits.drop 30 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_4 : (wits.drop 40 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_5 : (wits.drop 50 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_6 : (wits.drop 60 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_7 : (wits.drop 70 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_8 : (wits.drop 80 |>.take 10).all checkRow = true := rfl
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma wits_ok_9 : (wits.drop 90 |>.take 10).all checkRow = true := rfl

private lemma wits_ok : wits.all checkRow = true := by
  have hlen : wits.length = 100 := rfl
  rw [List.all_eq_true]
  intro row hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hchunk : ∀ k < 10, (wits.drop (10 * k) |>.take 10).all checkRow = true := by
    intro k hk
    interval_cases k
    · exact wits_ok_0
    · exact wits_ok_1
    · exact wits_ok_2
    · exact wits_ok_3
    · exact wits_ok_4
    · exact wits_ok_5
    · exact wits_ok_6
    · exact wits_ok_7
    · exact wits_ok_8
    · exact wits_ok_9
  have hk : i / 10 < 10 := by omega
  have hmem_c : wits[i] ∈ (wits.drop (10 * (i / 10)) |>.take 10) := by
    rw [List.mem_iff_getElem]
    refine ⟨i % 10, ?_, ?_⟩
    · simp [hlen]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1
      omega
  exact List.all_eq_true.mp (hchunk (i / 10) hk) _ hmem_c

set_option maxRecDepth 2000 in
private lemma wits_cover : (List.range' 1 100).all (fun n => wits.any (fun r => r.1 == n)) = true := rfl

end OMA.P_oeis_a254639_R1_H1

theorem OMA.solution : OMA.R_oeis_a254639_R1.H1 := by
  intro n hn hpos
  have hmem_range : n ∈ List.range' 1 100 := by
    rw [List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  have hany : OMA.P_oeis_a254639_R1_H1.wits.any (fun r => r.1 == n) = true :=
    List.all_eq_true.mp OMA.P_oeis_a254639_R1_H1.wits_cover n hmem_range
  rw [List.any_eq_true] at hany
  obtain ⟨⟨n', m, X, Y, Z⟩, hrow_mem, hneq⟩ := hany
  have hn' : n' = n := by simpa using hneq
  subst n'
  have hchk := List.all_eq_true.mp OMA.P_oeis_a254639_R1_H1.wits_ok (n, m, X, Y, Z) hrow_mem
  simp only [OMA.P_oeis_a254639_R1_H1.checkRow, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hm_pos, htx⟩, hty⟩, htz⟩, hcnt⟩
  refine ⟨m, hm_pos, ?_⟩
  rw [← OMA.P_oeis_a254639_R1_H1.countY_eq_r m X Y Z htx hty htz]
  exact hcnt
