import OMAStatements.S_mo_138136

namespace OMASol138136

open OMA.S_mo_138136

noncomputable def insertSorted (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertSorted x ys

noncomputable def sortDedup : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

lemma mem_insertSorted (x z : ℝ) : ∀ l : List ℝ, z ∈ insertSorted x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
    simp only [insertSorted]
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp [mem_insertSorted x z ys, or_left_comm]

lemma pairwise_insertSorted (x : ℝ) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → (insertSorted x l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    simp only [insertSorted]
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact lt_trans h1 (h.1 z hz)
    · exact List.pairwise_cons.mpr h
    · have hyx : y < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, pairwise_insertSorted x ys h.2⟩
      rcases (mem_insertSorted x z ys).mp hz with rfl | hz
      · exact hyx
      · exact h.1 z hz

lemma mem_sortDedup (z : ℝ) : ∀ l : List ℝ, z ∈ sortDedup l ↔ z ∈ l
  | [] => by simp [sortDedup]
  | x :: xs => by simp [sortDedup, mem_insertSorted, mem_sortDedup]

lemma pairwise_sortDedup : ∀ l : List ℝ, (sortDedup l).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertSorted x _ (pairwise_sortDedup xs)

lemma strictMono_get_of_pairwise {l : List ℝ} (hl : l.Pairwise (· < ·)) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
  fun hi hj hij => List.pairwise_iff_getElem.mp hl _ _ hi hj hij

lemma mono_get_of_pairwise {l : List ℝ} (hl : l.Pairwise (· < ·)) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
  intro i j hi hj hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strictMono_get_of_pairwise hl hi hj hlt)

lemma exists_adj_Icc {l : List ℝ}
    {i j : ℕ} (_hi : i < l.length) (hj : j < l.length) (hij : i < j)
    {x : ℝ} (hxi : l[i] ≤ x) (hxj : x ≤ l[j]) :
    ∃ a : ℕ, ∃ ha : a + 1 < l.length, i ≤ a ∧ a < j ∧ l[a] ≤ x ∧ x ≤ l[a + 1] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero =>
    exact ⟨i, hj, le_rfl, by omega, hxi, hxj⟩
  | succ d ih =>
    have hj' : i + d + 1 < l.length := by
      omega
    by_cases hx : x ≤ l[i + d + 1]
    · obtain ⟨a, ha, hia, haj, h1, h2⟩ := ih hj' (by omega) hx
      exact ⟨a, ha, hia, by omega, h1, h2⟩
    · exact ⟨i + d + 1, hj, by omega, by omega, le_of_not_ge hx, hxj⟩

lemma adj_Ioo_disjoint_Icc {l : List ℝ} (hl : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a + 1 < l.length) (hb : b + 1 < l.length) (hab : a ≠ b)
    {x : ℝ} (hxa : x ∈ Set.Ioo l[a] l[a + 1]) (hxb : x ∈ Set.Icc l[b] l[b + 1]) : False := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : l[a + 1] ≤ l[b] := mono_get_of_pairwise hl ha (by omega) (by omega)
    linarith [hxa.2, hxb.1]
  · have hle : l[b + 1] ≤ l[a] := mono_get_of_pairwise hl hb (by omega) (by omega)
    linarith [hxa.1, hxb.2]

noncomputable def coverRect (g : ℕ) (r : Rect) : List Tile :=
  let w := r.right - r.left
  let h := r.top - r.bottom
  if h ≤ w then
    let N := Nat.floor (w / h)
    (List.range N).map (fun i : ℕ => Tile.mk g (r.left + (i : ℝ) * h) r.bottom h) ++
      [Tile.mk g (r.right - h) r.bottom h]
  else
    let N := Nat.floor (h / w)
    (List.range N).map (fun i : ℕ => Tile.mk g r.left (r.bottom + (i : ℝ) * w) w) ++
      [Tile.mk g r.left (r.top - w) w]

lemma coverRect_group_side (g : ℕ) (r : Rect) (hr : r.left < r.right ∧ r.bottom < r.top) :
    ∀ s ∈ coverRect g r, s.group = g ∧ 0 < s.side := by
  have hw : 0 < r.right - r.left := sub_pos.mpr hr.1
  have hh : 0 < r.top - r.bottom := sub_pos.mpr hr.2
  intro s hs
  dsimp only [coverRect] at hs
  split_ifs at hs with hle
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hs
    rcases hs with ⟨i, _, rfl⟩ | rfl <;> exact ⟨rfl, hh⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hs
    rcases hs with ⟨i, _, rfl⟩ | rfl <;> exact ⟨rfl, hw⟩

lemma coverRect_nonempty (g : ℕ) (r : Rect) : ∃ s ∈ coverRect g r, s.group = g := by
  dsimp only [coverRect]
  split_ifs
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

lemma coverRect_union (g : ℕ) (r : Rect) (hr : r.left < r.right ∧ r.bottom < r.top) :
    {p | ∃ s ∈ coverRect g r, p ∈ s.region} = r.region := by
  have hw : 0 < r.right - r.left := sub_pos.mpr hr.1
  have hh : 0 < r.top - r.bottom := sub_pos.mpr hr.2
  ext ⟨x, y⟩
  dsimp only [coverRect]
  split_ifs with hle
  · constructor
    · rintro ⟨s, hs, hps⟩
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hs
      rcases hs with ⟨i, hi, rfl⟩ | rfl
      · have hi1 : ((i : ℝ) + 1) ≤ (Nat.floor ((r.right - r.left) / (r.top - r.bottom)) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hi
        have hfl : (Nat.floor ((r.right - r.left) / (r.top - r.bottom)) : ℝ) *
            (r.top - r.bottom) ≤ r.right - r.left := by
          rw [← le_div_iff₀ hh]
          exact Nat.floor_le (div_nonneg hw.le hh.le)
        have hmul : ((i : ℝ) + 1) * (r.top - r.bottom) ≤ r.right - r.left :=
          le_trans (mul_le_mul_of_nonneg_right hi1 hh.le) hfl
        have hi0 : (0 : ℝ) ≤ (i : ℝ) * (r.top - r.bottom) :=
          mul_nonneg (Nat.cast_nonneg i) hh.le
        exact ⟨⟨by linarith [hps.1.1], by linarith [hps.1.2]⟩,
          ⟨hps.2.1, by linarith [hps.2.2]⟩⟩
      · exact ⟨⟨by linarith [hps.1.1], by linarith [hps.1.2]⟩,
          ⟨hps.2.1, by linarith [hps.2.2]⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      by_cases hlast : r.right - (r.top - r.bottom) ≤ x
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        exact ⟨⟨hlast, by linarith⟩, ⟨hy1, by linarith⟩⟩
      · let i := Nat.floor ((x - r.left) / (r.top - r.bottom))
        have hnn : 0 ≤ (x - r.left) / (r.top - r.bottom) :=
          div_nonneg (sub_nonneg.mpr hx1) hh.le
        have hlt : (x - r.left) / (r.top - r.bottom) <
            (r.right - r.left) / (r.top - r.bottom) := by
          apply div_lt_div_of_pos_right _ hh
          linarith
        have hiN : i < Nat.floor ((r.right - r.left) / (r.top - r.bottom)) := by
          have h1 : (i : ℝ) ≤ (x - r.left) / (r.top - r.bottom) := Nat.floor_le hnn
          have h2 : (x - r.left) / (r.top - r.bottom) + 1 <
              (r.right - r.left) / (r.top - r.bottom) + 0 := by
            rw [← div_self hh.ne', ← add_div, add_zero]
            apply div_lt_div_of_pos_right _ hh
            linarith
          have h3 : (r.right - r.left) / (r.top - r.bottom) <
              (Nat.floor ((r.right - r.left) / (r.top - r.bottom)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h4 : (i : ℝ) < (Nat.floor ((r.right - r.left) / (r.top - r.bottom)) : ℝ) := by
            linarith
          exact_mod_cast h4
        refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hiN, rfl⟩), ?_⟩
        have hfl1 : (i : ℝ) * (r.top - r.bottom) ≤ x - r.left :=
          (le_div_iff₀ hh).mp (Nat.floor_le hnn)
        have hfl2 : x - r.left < ((i : ℝ) + 1) * (r.top - r.bottom) :=
          (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
        exact ⟨⟨by linarith, by linarith⟩, ⟨hy1, by linarith⟩⟩
  · have hlt' : r.right - r.left < r.top - r.bottom := lt_of_not_ge hle
    constructor
    · rintro ⟨s, hs, hps⟩
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hs
      rcases hs with ⟨i, hi, rfl⟩ | rfl
      · have hi1 : ((i : ℝ) + 1) ≤ (Nat.floor ((r.top - r.bottom) / (r.right - r.left)) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hi
        have hfl : (Nat.floor ((r.top - r.bottom) / (r.right - r.left)) : ℝ) *
            (r.right - r.left) ≤ r.top - r.bottom := by
          rw [← le_div_iff₀ hw]
          exact Nat.floor_le (div_nonneg hh.le hw.le)
        have hmul : ((i : ℝ) + 1) * (r.right - r.left) ≤ r.top - r.bottom :=
          le_trans (mul_le_mul_of_nonneg_right hi1 hw.le) hfl
        have hi0 : (0 : ℝ) ≤ (i : ℝ) * (r.right - r.left) :=
          mul_nonneg (Nat.cast_nonneg i) hw.le
        exact ⟨⟨hps.1.1, by linarith [hps.1.2]⟩,
          ⟨by linarith [hps.2.1], by linarith [hps.2.2]⟩⟩
      · exact ⟨⟨hps.1.1, by linarith [hps.1.2]⟩,
          ⟨by linarith [hps.2.1], by linarith [hps.2.2]⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      by_cases hlast : r.top - (r.right - r.left) ≤ y
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        exact ⟨⟨hx1, by linarith⟩, ⟨hlast, by linarith⟩⟩
      · let i := Nat.floor ((y - r.bottom) / (r.right - r.left))
        have hnn : 0 ≤ (y - r.bottom) / (r.right - r.left) :=
          div_nonneg (sub_nonneg.mpr hy1) hw.le
        have hiN : i < Nat.floor ((r.top - r.bottom) / (r.right - r.left)) := by
          have h1 : (i : ℝ) ≤ (y - r.bottom) / (r.right - r.left) := Nat.floor_le hnn
          have h2 : (y - r.bottom) / (r.right - r.left) + 1 <
              (r.top - r.bottom) / (r.right - r.left) := by
            rw [← div_self hw.ne', ← add_div]
            apply div_lt_div_of_pos_right _ hw
            linarith
          have h3 : (r.top - r.bottom) / (r.right - r.left) <
              (Nat.floor ((r.top - r.bottom) / (r.right - r.left)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h4 : (i : ℝ) < (Nat.floor ((r.top - r.bottom) / (r.right - r.left)) : ℝ) := by
            linarith
          exact_mod_cast h4
        refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hiN, rfl⟩), ?_⟩
        have hfl1 : (i : ℝ) * (r.right - r.left) ≤ y - r.bottom :=
          (le_div_iff₀ hw).mp (Nat.floor_le hnn)
        have hfl2 : y - r.bottom < ((i : ℝ) + 1) * (r.right - r.left) :=
          (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
        exact ⟨⟨hx1, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma interior_rect_eq (r : Rect) :
    interior r.region = Set.Ioo r.left r.right ×ˢ Set.Ioo r.bottom r.top := by
  rw [Rect.region, interior_prod_eq, interior_Icc, interior_Icc]

lemma exists_covers (rs : List Rect) (k : ℕ) (hpoly : Polygon rs) (hk : 0 < k) :
    ∃ ts : List Tile, Covers rs k ts := by
  classical
  have hrs_ne : rs ≠ [] := by
    intro h
    subst h
    have hne := hpoly.2.1.1
    have hempty : region [] = ∅ := by
      ext p; simp [region]
    rw [hempty, interior_empty] at hne
    exact Set.not_nonempty_empty hne
  let xs := sortDedup (rs.flatMap (fun r => [r.left, r.right]))
  let ys := sortDedup (rs.flatMap (fun r => [r.bottom, r.top]))
  have hxs : xs.Pairwise (· < ·) := pairwise_sortDedup _
  have hys : ys.Pairwise (· < ·) := pairwise_sortDedup _
  let cellSub (a b : ℕ) : Prop :=
    ∃ h : a + 1 < xs.length ∧ b + 1 < ys.length,
      ∃ r ∈ rs, r.left ≤ xs[a] ∧ xs[a + 1] ≤ r.right ∧ r.bottom ≤ ys[b] ∧ ys[b + 1] ≤ r.top
  let pairs : List (ℕ × ℕ) :=
    ((List.range (xs.length - 1)).flatMap (fun a =>
      (List.range (ys.length - 1)).map (fun b => (a, b)))).filter
      (fun ab => if cellSub ab.1 ab.2 then true else false)
  have hpairs_nodup : pairs.Nodup := by
    apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => List.nodup_range.map (fun b1 b2 h => (Prod.mk.inj h).2), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun a1 _ a2 _ hne p hp1 hp2 => by
      rcases List.mem_map.mp hp1 with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨b2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hmem_pairs : ∀ a b, (a, b) ∈ pairs ↔ cellSub a b := by
    intro a b
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨_, h⟩
      split_ifs at h with hc
      exact hc
    · intro hc
      rcases hc with ⟨⟨ha, hb⟩, hr⟩
      refine ⟨⟨a, by omega, b, by omega, rfl⟩, ?_⟩
      have hc' : cellSub a b := ⟨⟨ha, hb⟩, hr⟩
      simp [hc']
  let mkCell (ab : ℕ × ℕ) : Rect :=
    if h : ab.1 + 1 < xs.length ∧ ab.2 + 1 < ys.length then
      Rect.mk xs[ab.1] ys[ab.2] xs[ab.1 + 1] ys[ab.2 + 1]
    else Rect.mk 0 0 1 1
  have hcell_pos : ∀ ab ∈ pairs, (mkCell ab).left < (mkCell ab).right ∧
      (mkCell ab).bottom < (mkCell ab).top := by
    rintro ⟨a, b⟩ hab
    obtain ⟨⟨ha, hb⟩, _⟩ := (hmem_pairs a b).mp hab
    simp only [mkCell, ha, hb, and_self, dite_true]
    exact ⟨strictMono_get_of_pairwise hxs (by omega) ha (by omega),
      strictMono_get_of_pairwise hys (by omega) hb (by omega)⟩
  have hcell_union : {p | ∃ ab ∈ pairs, p ∈ (mkCell ab).region} = region rs := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, hab, hp⟩
      obtain ⟨⟨ha, hb⟩, r, hr, h1, h2, h3, h4⟩ := (hmem_pairs a b).mp hab
      simp only [mkCell, ha, hb, and_self, dite_true, Rect.region] at hp
      exact ⟨r, hr, ⟨le_trans h1 hp.1.1, le_trans hp.1.2 h2⟩,
        ⟨le_trans h3 hp.2.1, le_trans hp.2.2 h4⟩⟩
    · rintro ⟨r, hr, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      have hpos := hpoly.1 r hr
      have hrl : r.left ∈ xs := (mem_sortDedup _ _).mpr
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      have hrr : r.right ∈ xs := (mem_sortDedup _ _).mpr
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      have hrb : r.bottom ∈ ys := (mem_sortDedup _ _).mpr
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      have hrt : r.top ∈ ys := (mem_sortDedup _ _).mpr
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      obtain ⟨ix1, hix1, hex1⟩ := List.getElem_of_mem hrl
      obtain ⟨ix2, hix2, hex2⟩ := List.getElem_of_mem hrr
      obtain ⟨iy1, hiy1, hey1⟩ := List.getElem_of_mem hrb
      obtain ⟨iy2, hiy2, hey2⟩ := List.getElem_of_mem hrt
      have hixlt : ix1 < ix2 := by
        by_contra h
        have hle := mono_get_of_pairwise hxs hix2 hix1 (by omega)
        linarith [hpos.1]
      have hiylt : iy1 < iy2 := by
        by_contra h
        have hle := mono_get_of_pairwise hys hiy2 hiy1 (by omega)
        linarith [hpos.2]
      obtain ⟨a, ha, hia, haj, hax1, hax2⟩ := exists_adj_Icc hix1 hix2 hixlt
        (hex1.symm ▸ hx1) (hex2.symm ▸ hx2)
      obtain ⟨b, hb, hib, hbj, hby1, hby2⟩ := exists_adj_Icc hiy1 hiy2 hiylt
        (hey1.symm ▸ hy1) (hey2.symm ▸ hy2)
      have hcs : cellSub a b := ⟨⟨ha, hb⟩, r, hr,
        hex1 ▸ mono_get_of_pairwise hxs hix1 (by omega) hia,
        hex2 ▸ mono_get_of_pairwise hxs ha hix2 (by omega),
        hey1 ▸ mono_get_of_pairwise hys hiy1 (by omega) hib,
        hey2 ▸ mono_get_of_pairwise hys hb hiy2 (by omega)⟩
      refine ⟨(a, b), (hmem_pairs a b).mpr hcs, ?_⟩
      simp only [mkCell, ha, hb, and_self, dite_true, Rect.region]
      exact ⟨⟨hax1, hax2⟩, ⟨hby1, hby2⟩⟩
  have hcell_disj : ∀ ab1 ∈ pairs, ∀ ab2 ∈ pairs, ab1 ≠ ab2 →
      Disjoint (interior (mkCell ab1).region) (mkCell ab2).region := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hne
    obtain ⟨⟨ha1, hb1⟩, _⟩ := (hmem_pairs a1 b1).mp h1
    obtain ⟨⟨ha2, hb2⟩, _⟩ := (hmem_pairs a2 b2).mp h2
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    rw [interior_rect_eq] at hp1
    simp only [mkCell, ha1, hb1, and_self, dite_true] at hp1
    simp only [mkCell, ha2, hb2, and_self, dite_true, Rect.region] at hp2
    by_cases ha : a1 = a2
    · have hb : b1 ≠ b2 := fun h => hne (Prod.ext ha h)
      exact adj_Ioo_disjoint_Icc hys hb1 hb2 hb hp1.2 hp2.2
    · exact adj_Ioo_disjoint_Icc hxs ha1 ha2 ha hp1.1 hp2.1
  rcases h : pairs with _ | ⟨ab0, rest⟩
  · rcases List.exists_cons_of_ne_nil hrs_ne with ⟨r0, _, hr0⟩
    have hr0m : r0 ∈ rs := hr0 ▸ List.mem_cons_self
    have hp0 : (r0.left, r0.bottom) ∈ region rs := by
      have hp := hpoly.1 r0 hr0m
      exact ⟨r0, hr0m, ⟨le_rfl, hp.1.le⟩, ⟨le_rfl, hp.2.le⟩⟩
    rw [← hcell_union, h] at hp0
    simp at hp0
  · have hab0 : ab0 ∈ pairs := h ▸ List.mem_cons_self
    have hrest_mem : ∀ ab ∈ rest, ab ∈ pairs := fun ab hm => h ▸ List.mem_cons_of_mem _ hm
    have hrest_ne : ∀ ab ∈ rest, ab0 ≠ ab := by
      have hnd := h ▸ hpairs_nodup
      rw [List.nodup_cons] at hnd
      exact fun ab hm heq => hnd.1 (heq ▸ hm)
    let c0 := mkCell ab0
    have hc0 : c0.left < c0.right ∧ c0.bottom < c0.top := hcell_pos ab0 hab0
    let δ := (c0.top - c0.bottom) / (k : ℝ)
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hδ : 0 < δ := div_pos (sub_pos.mpr hc0.2) hkR
    let strip (g : ℕ) : Rect :=
      Rect.mk c0.left (c0.bottom + (g : ℝ) * δ) c0.right (c0.bottom + ((g : ℝ) + 1) * δ)
    have hstrip_pos : ∀ g : ℕ, (strip g).left < (strip g).right ∧
        (strip g).bottom < (strip g).top := fun g => ⟨hc0.1, by simp [strip]; linarith⟩
    have hstrip_union : {p | ∃ g < k, p ∈ (strip g).region} = c0.region := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨g, hgk, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        have hg1 : ((g : ℝ) + 1) ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgk
        have htop : ((g : ℝ) + 1) * δ ≤ c0.top - c0.bottom := by
          calc ((g : ℝ) + 1) * δ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hg1 hδ.le
            _ = c0.top - c0.bottom := mul_div_cancel₀ _ hkR.ne'
        have hbot : (0 : ℝ) ≤ (g : ℝ) * δ := mul_nonneg (Nat.cast_nonneg g) hδ.le
        exact ⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        by_cases htop : y = c0.top
        · refine ⟨k - 1, by omega, ⟨hx1, hx2⟩, ?_⟩
          have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hk
          have heq : c0.bottom + (((k - 1 : ℕ) : ℝ) + 1) * δ = c0.top := by
            rw [hk1, mul_div_cancel₀ _ hkR.ne']; ring
          simp only [strip, Set.mem_Icc]
          exact ⟨by linarith, by linarith⟩
        · have hylt : y < c0.top := lt_of_le_of_ne hy2 htop
          let g := Nat.floor ((y - c0.bottom) / δ)
          have hnn : 0 ≤ (y - c0.bottom) / δ := div_nonneg (sub_nonneg.mpr hy1) hδ.le
          have hgk : g < k := by
            have hlt : (y - c0.bottom) / δ < (k : ℝ) := by
              rw [div_lt_iff₀ hδ]
              have : (k : ℝ) * δ = c0.top - c0.bottom := mul_div_cancel₀ _ hkR.ne'
              linarith
            exact_mod_cast lt_of_le_of_lt (Nat.floor_le hnn) hlt
          have h1 : (g : ℝ) * δ ≤ y - c0.bottom := (le_div_iff₀ hδ).mp (Nat.floor_le hnn)
          have h2 : y - c0.bottom < ((g : ℝ) + 1) * δ :=
            (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
          exact ⟨g, hgk, ⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩
    let ts : List Tile :=
      (List.range k).flatMap (fun g => coverRect g (strip g)) ++
        rest.flatMap (fun ab => coverRect 0 (mkCell ab))
    refine ⟨ts, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [ts, List.mem_append, List.mem_flatMap, List.mem_range] at hs
      rcases hs with ⟨g, hgk, hs⟩ | ⟨ab, hab, hs⟩
      · obtain ⟨rfl, hside⟩ := coverRect_group_side g (strip g) (hstrip_pos g) s hs
        exact ⟨hgk, hside⟩
      · obtain ⟨hsg, hside⟩ :=
          coverRect_group_side 0 (mkCell ab) (hcell_pos ab (hrest_mem ab hab)) s hs
        exact ⟨hsg ▸ hk, hside⟩
    · intro g hgk
      obtain ⟨s, hs, hsg⟩ := coverRect_nonempty g (strip g)
      refine ⟨s, List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hgk, hs⟩),
        hsg⟩
    · have hpart_pos : ∀ g, 0 < g → g < k → part ts g = (strip g).region := by
        intro g hg0 hgk
        ext p
        constructor
        · rintro ⟨s, hs, hsg, hps⟩
          simp only [ts, List.mem_append, List.mem_flatMap, List.mem_range] at hs
          rcases hs with ⟨g', _, hs⟩ | ⟨ab, hab, hs⟩
          · obtain ⟨heq, _⟩ := coverRect_group_side g' (strip g') (hstrip_pos g') s hs
            have : g' = g := heq.symm.trans hsg
            subst this
            rw [← coverRect_union g' (strip g') (hstrip_pos g')]
            exact ⟨s, hs, hps⟩
          · obtain ⟨heq, _⟩ :=
              coverRect_group_side 0 (mkCell ab) (hcell_pos ab (hrest_mem ab hab)) s hs
            omega
        · intro hp
          rw [← coverRect_union g (strip g) (hstrip_pos g)] at hp
          rcases hp with ⟨s, hs, hps⟩
          obtain ⟨hsg, _⟩ := coverRect_group_side g (strip g) (hstrip_pos g) s hs
          exact ⟨s, List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hgk, hs⟩),
            hsg, hps⟩
      have hpart_zero : part ts 0 ⊆ (strip 0).region ∪ {p | ∃ ab ∈ rest,
        p ∈ (mkCell ab).region} := by
        rintro p ⟨s, hs, hsg, hps⟩
        simp only [ts, List.mem_append, List.mem_flatMap, List.mem_range] at hs
        rcases hs with ⟨g', _, hs⟩ | ⟨ab, hab, hs⟩
        · obtain ⟨heq, _⟩ := coverRect_group_side g' (strip g') (hstrip_pos g') s hs
          have : g' = 0 := heq.symm.trans hsg
          subst this
          left
          rw [← coverRect_union 0 (strip 0) (hstrip_pos 0)]
          exact ⟨s, hs, hps⟩
        · right
          refine ⟨ab, hab, ?_⟩
          rw [← coverRect_union 0 (mkCell ab) (hcell_pos ab (hrest_mem ab hab))]
          exact ⟨s, hs, hps⟩
      have hstrip_disj : ∀ g h : ℕ, g ≠ h →
        Disjoint (interior (strip g).region) (strip h).region := by
        intro g1 g2 hne
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ hp1 hp2
        rw [interior_rect_eq] at hp1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((g1 : ℝ) + 1) * δ ≤ (g2 : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hδ.le
          linarith [hp1.2.2, hp2.2.1]
        · have hle : ((g2 : ℝ) + 1) * δ ≤ (g1 : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hδ.le
          linarith [hp1.2.1, hp2.2.2]
      have hstrip_rest : ∀ g < k, ∀ ab ∈ rest,
          Disjoint (interior (strip g).region) (mkCell ab).region := by
        intro g hgk ab hab
        have hsub : interior (strip g).region ⊆ interior c0.region := by
          apply interior_mono
          intro p hp
          rw [← hstrip_union]
          exact ⟨g, hgk, hp⟩
        exact (hcell_disj ab0 hab0 ab (hrest_mem ab hab) (hrest_ne ab hab)).mono_left hsub
      have haux : ∀ g h, 0 < g → g < k → h < k → g ≠ h →
          Disjoint (interior (part ts g)) (interior (part ts h)) := by
        intro g1 g2 hg1pos hg1k hg2k hne
        rw [hpart_pos g1 hg1pos hg1k]
        apply Disjoint.mono_right interior_subset
        by_cases hg2 : g2 = 0
        · subst hg2
          apply Disjoint.mono_right hpart_zero
          rw [Set.disjoint_union_right]
          refine ⟨hstrip_disj g1 0 hne, ?_⟩
          rw [Set.disjoint_left]
          rintro p hp1 ⟨ab, hab, hp2⟩
          exact Set.disjoint_left.mp (hstrip_rest g1 hg1k ab hab) hp1 hp2
        · rw [hpart_pos g2 (Nat.pos_of_ne_zero hg2) hg2k]
          exact hstrip_disj g1 g2 hne
      intro g1 hg1 g2 hg2 hne
      by_cases hg10 : 0 < g1
      · exact haux g1 g2 hg10 hg1 hg2 hne
      · have hg20 : 0 < g2 := by
          omega
        exact (haux g2 g1 hg20 hg2 hg1 hne.symm).symm
    · rw [← hcell_union, h]
      ext p
      constructor
      · rintro ⟨ab, hab, hpab⟩
        rcases List.mem_cons.mp hab with rfl | hab
        · rw [← hstrip_union] at hpab
          rcases hpab with ⟨g, hgk, hpg⟩
          rw [← coverRect_union g (strip g) (hstrip_pos g)] at hpg
          rcases hpg with ⟨s, hs, hps⟩
          exact ⟨s, List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨g, List.mem_range.mpr hgk, hs⟩), hps⟩
        · rw [← coverRect_union 0 (mkCell ab) (hcell_pos ab (hrest_mem ab hab))] at hpab
          rcases hpab with ⟨s, hs, hps⟩
          exact ⟨s, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ab, hab, hs⟩), hps⟩
      · rintro ⟨s, hs, hps⟩
        rcases List.mem_append.mp hs with hs | hs
        · obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
          refine ⟨ab0, List.mem_cons_self, ?_⟩
          rw [← hstrip_union]
          refine ⟨g, List.mem_range.mp hg, ?_⟩
          rw [← coverRect_union g (strip g) (hstrip_pos g)]
          exact ⟨s, hs, hps⟩
        · obtain ⟨ab, hab, hs⟩ := List.mem_flatMap.mp hs
          refine ⟨ab, List.mem_cons_of_mem _ hab, ?_⟩
          rw [← coverRect_union 0 (mkCell ab) (hcell_pos ab (hrest_mem ab hab))]
          exact ⟨s, hs, hps⟩

def termVal (rs : List Rect) (m : ℕ) (v : Fin (3 * m) → ℝ) (isY : Bool) (t : ℕ) : ℝ :=
  let n := rs.length
  if ht1 : t < n then
    if isY then rs[t].bottom else rs[t].left
  else if ht2 : t < 2 * n then
    have hsub : t - n < rs.length := by
      omega
        if isY then rs[t - n].top else rs[t - n].right
  else if ht3 : t < 2 * n + m then
    let i := t - 2 * n
    if isY then v ⟨3 * i + 1, by omega⟩ else v ⟨3 * i, by omega⟩
  else if ht4 : t < 2 * n + 2 * m then
    let i := t - (2 * n + m)
    (if isY then v ⟨3 * i + 1, by omega⟩ else v ⟨3 * i, by omega⟩) +
      v ⟨3 * i + 2, by omega⟩
  else 0

lemma termVal_first (rs : List Rect) (m : ℕ) (v : Fin (3 * m) → ℝ) (isY : Bool)
    {j : ℕ} (hj : j < rs.length) :
    termVal rs m v isY j = if isY then rs[j].bottom else rs[j].left := by
  dsimp only [termVal]
  rw [dif_pos hj]

lemma termVal_second (rs : List Rect) (m : ℕ) (v : Fin (3 * m) → ℝ) (isY : Bool)
    {j : ℕ} (hj : j < rs.length) :
    termVal rs m v isY (rs.length + j) = if isY then rs[j].top else rs[j].right := by
  have h1 : ¬ (rs.length + j < rs.length) := by
    omega
  have h2 : rs.length + j < 2 * rs.length := by
    omega
  have hsub : rs.length + j - rs.length = j := by
    omega
  dsimp only [termVal]
  rw [dif_neg h1, dif_pos h2]
  simp only [hsub]

lemma termVal_third (rs : List Rect) (m : ℕ) (v : Fin (3 * m) → ℝ) (isY : Bool)
    {i : ℕ} (hi : i < m) :
    termVal rs m v isY (2 * rs.length + i) =
      if isY then v ⟨3 * i + 1, by omega⟩ else v ⟨3 * i, by omega⟩ := by
  have h1 : ¬ (2 * rs.length + i < rs.length) := by
    omega
  have h2 : ¬ (2 * rs.length + i < 2 * rs.length) := by
    omega
  have h3 : 2 * rs.length + i < 2 * rs.length + m := by
    omega
  have hsub : 2 * rs.length + i - 2 * rs.length = i := by
    omega
  dsimp only [termVal]
  rw [dif_neg h1, dif_neg h2, dif_pos h3]
  simp only [hsub]

lemma termVal_fourth (rs : List Rect) (m : ℕ) (v : Fin (3 * m) → ℝ) (isY : Bool)
    {i : ℕ} (hi : i < m) :
    termVal rs m v isY (2 * rs.length + m + i) =
      (if isY then v ⟨3 * i + 1, by omega⟩ else v ⟨3 * i, by omega⟩) +
        v ⟨3 * i + 2, by omega⟩ := by
  have h1 : ¬ (2 * rs.length + m + i < rs.length) := by
    omega
  have h2 : ¬ (2 * rs.length + m + i < 2 * rs.length) := by
    omega
  have h3 : ¬ (2 * rs.length + m + i < 2 * rs.length + m) := by
    omega
  have h4 : 2 * rs.length + m + i < 2 * rs.length + 2 * m := by
    omega
  have hsub : 2 * rs.length + m + i - (2 * rs.length + m) = i := by
    omega
  dsimp only [termVal]
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  simp only [hsub]

def HasRankVal (rk : List ℕ) (a : ℕ) : Prop :=
  ∃ t, ∃ ht : t < rk.length, rk[t] = a

def IsSurjRank (rk : List ℕ) : Prop :=
  HasRankVal rk 0 ∧ ∀ a, a + 1 < rk.length → HasRankVal rk (a + 1) → HasRankVal rk a

def InRectCell (n : ℕ) (rx ry : List ℕ) (j a b : ℕ) : Prop :=
  rx.getD j 0 ≤ a ∧ a + 1 ≤ rx.getD (n + j) 0 ∧
  ry.getD j 0 ≤ b ∧ b + 1 ≤ ry.getD (n + j) 0

def InTileCell (n m : ℕ) (rx ry : List ℕ) (i a b : ℕ) : Prop :=
  rx.getD (2 * n + i) 0 ≤ a ∧ a + 1 ≤ rx.getD (2 * n + m + i) 0 ∧
  ry.getD (2 * n + i) 0 ≤ b ∧ b + 1 ≤ ry.getD (2 * n + m + i) 0

def ValidConfig (n k m : ℕ) (gs rx ry : List ℕ) : Prop :=
  let nx := 2 * n + 2 * m
  gs.length = m ∧ rx.length = nx ∧ ry.length = nx ∧
  (∀ i, ∀ hi : i < gs.length, gs[i] < k) ∧
  (∀ t, ∀ ht : t < rx.length, rx[t] < nx) ∧
  (∀ t, ∀ ht : t < ry.length, ry[t] < nx) ∧
  (∀ g < k, ∃ i, ∃ hi : i < gs.length, gs[i] = g) ∧
  IsSurjRank rx ∧ IsSurjRank ry ∧
  (∀ i < m, rx.getD (2 * n + i) 0 < rx.getD (2 * n + m + i) 0 ∧
    ry.getD (2 * n + i) 0 < ry.getD (2 * n + m + i) 0) ∧
  (∀ a, a + 1 < nx → HasRankVal rx (a + 1) →
    ∀ b, b + 1 < nx → HasRankVal ry (b + 1) →
      ((∃ j < n, InRectCell n rx ry j a b) ↔ (∃ i < m, InTileCell n m rx ry i a b)) ∧
      (∀ i1 < m, ∀ i2 < m, InTileCell n m rx ry i1 a b → InTileCell n m rx ry i2 a b →
        gs.getD i1 0 = gs.getD i2 0))

def Realizes (rs : List Rect) (m : ℕ) (rx ry : List ℕ) (v : Fin (3 * m) → ℝ) : Prop :=
  let nx := 2 * rs.length + 2 * m
  (∀ t1 < nx, ∀ t2 < nx,
    (rx.getD t1 0 ≤ rx.getD t2 0 →
      termVal rs m v false t1 - termVal rs m v false t2 ≤ 0) ∧
    (rx.getD t1 0 < rx.getD t2 0 →
      termVal rs m v false t1 - termVal rs m v false t2 < 0)) ∧
  (∀ t1 < nx, ∀ t2 < nx,
    (ry.getD t1 0 ≤ ry.getD t2 0 →
      termVal rs m v true t1 - termVal rs m v true t2 ≤ 0) ∧
    (ry.getD t1 0 < ry.getD t2 0 →
      termVal rs m v true t1 - termVal rs m v true t2 < 0))

def buildTiles (m : ℕ) (gs : List ℕ) (v : Fin (3 * m) → ℝ) : List Tile :=
  (List.range m).attach.map fun ⟨i, hi⟩ =>
    have hlt : i < m := List.mem_range.mp hi
    Tile.mk (gs.getD i 0) (v ⟨3 * i, by omega⟩) (v ⟨3 * i + 1, by omega⟩)
      (v ⟨3 * i + 2, by omega⟩)

lemma buildTiles_length (m : ℕ) (gs : List ℕ) (v : Fin (3 * m) → ℝ) :
    (buildTiles m gs v).length = m := by
  simp [buildTiles]

lemma rank_levels_of_realizes {nx : ℕ} {rk : List ℕ} {val : ℕ → ℝ}
    (hlen : rk.length = nx) (_hbd : ∀ t (ht : t < rk.length), rk[t] < nx)
    (hsurj : IsSurjRank rk)
    (hord : ∀ t1 < nx, ∀ t2 < nx,
      (rk.getD t1 0 ≤ rk.getD t2 0 → val t1 - val t2 ≤ 0) ∧
      (rk.getD t1 0 < rk.getD t2 0 → val t1 - val t2 < 0)) :
    ∃ f : ℕ → ℝ,
      (∀ t < nx, val t = f (rk.getD t 0)) ∧
      (∀ a b, a < b → b < nx → HasRankVal rk b → f a < f b) ∧
      (∀ a b, a ≤ b → b < nx → HasRankVal rk b → f a ≤ f b) := by
  have hhas_down : ∀ a b, a ≤ b → b < nx → HasRankVal rk b → HasRankVal rk a := by
    intro a b hab hbn hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact hb
    | succ d ih =>
      have had : a + d + 1 < rk.length := by
        omega
      exact ih (by omega) (hsurj.2 (a + d) had hb)
  let f (a : ℕ) : ℝ :=
    if h : ∃ t < nx, rk.getD t 0 = a then val (Classical.choose h) else 0
  have hhas_iff : ∀ a, HasRankVal rk a ↔ ∃ t < nx, rk.getD t 0 = a := by
    intro a
    constructor
    · rintro ⟨t, ht, hta⟩
      exact ⟨t, hlen ▸ ht, by simp [List.getD, ht, hta]⟩
    · rintro ⟨t, ht, hta⟩
      have ht' : t < rk.length := hlen.symm ▸ ht
      exact ⟨t, ht', by simpa [List.getD, ht'] using hta⟩
  have hf_eq : ∀ t < nx, val t = f (rk.getD t 0) := by
    intro t ht
    have hex : ∃ s < nx, rk.getD s 0 = rk.getD t 0 := ⟨t, ht, rfl⟩
    simp only [f, hex, dite_true]
    have hs := Classical.choose_spec hex
    have h1 := (hord t ht _ hs.1).1 (le_of_eq hs.2.symm)
    have h2 := (hord _ hs.1 t ht).1 (le_of_eq hs.2)
    linarith
  have hf_lt : ∀ a b, a < b → b < nx → HasRankVal rk b → f a < f b := by
    intro a b hab hbn hb
    have ha : HasRankVal rk a := hhas_down a b hab.le hbn hb
    obtain ⟨ta, hta, hrae⟩ := (hhas_iff a).mp ha
    obtain ⟨tb, htb, hrbe⟩ := (hhas_iff b).mp hb
    rw [← hrae, ← hf_eq ta hta, ← hrbe, ← hf_eq tb htb]
    have hlt := (hord ta hta tb htb).2 (by omega)
    linarith
  refine ⟨f, hf_eq, hf_lt, ?_⟩
  intro a b hab hbn hb
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (hf_lt a b hlt hbn hb).le

lemma Icc_iff_exists_rank_step {nx : ℕ} {rk : List ℕ} {f : ℕ → ℝ}
    (hlen : rk.length = nx)
    (hsurj : IsSurjRank rk)
    (_hflt : ∀ a b, a < b → b < nx → HasRankVal rk b → f a < f b)
    (hfle : ∀ a b, a ≤ b → b < nx → HasRankVal rk b → f a ≤ f b)
    {lo hi : ℕ} (hlohi : lo < hi) (hhin : hi < nx) (hhi : HasRankVal rk hi) (x : ℝ) :
    x ∈ Set.Icc (f lo) (f hi) ↔
      ∃ a, a + 1 < nx ∧ HasRankVal rk (a + 1) ∧ lo ≤ a ∧ a + 1 ≤ hi ∧
        x ∈ Set.Icc (f a) (f (a + 1)) := by
  have hhas_down : ∀ a b, a ≤ b → b < nx → HasRankVal rk b → HasRankVal rk a := by
    intro a b hab hbn hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact hb
    | succ d ih =>
      have had : a + d + 1 < rk.length := by
        omega
      exact ih (by omega) (hsurj.2 (a + d) had hb)
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlohi
    induction d with
    | zero =>
      exact ⟨lo, hhin, hhi, le_rfl, le_rfl, hx1, hx2⟩
    | succ d ih =>
      have hmid : HasRankVal rk (lo + d + 1) :=
        hhas_down (lo + d + 1) (lo + (d + 1) + 1) (by omega) hhin hhi
      by_cases hxm : x ≤ f (lo + d + 1)
      · obtain ⟨a, ha1, ha2, ha3, ha4, hxa⟩ := ih (by omega) (by omega) hmid hxm
        exact ⟨a, ha1, ha2, ha3, by omega, hxa⟩
      · exact ⟨lo + d + 1, hhin, hhi, by omega, by omega, le_of_not_ge hxm, hx2⟩
  · rintro ⟨a, ha1, ha2, hloa, hahi, hxa1, hxa2⟩
    have hha : HasRankVal rk a := hsurj.2 a (hlen.symm ▸ ha1) ha2
    exact ⟨le_trans (hfle lo a hloa (by omega) hha) hxa1,
      le_trans hxa2 (hfle (a + 1) hi hahi hhin hhi)⟩

lemma covers_of_valid_realizes (rs : List Rect) (k m : ℕ)
    (hrs : ∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top)
    (gs rx ry : List ℕ) (v : Fin (3 * m) → ℝ)
    (hvc : ValidConfig rs.length k m gs rx ry)
    (hre : Realizes rs m rx ry v) :
    Covers rs k (buildTiles m gs v) := by
  set n := rs.length
  set nx := 2 * n + 2 * m
  rcases hvc with ⟨hgsl, hrxl, hryl, hgs_lt, hrx_lt, hry_lt, hgs_surj,
    hrx_surj, hry_surj, htile_lt, hcells⟩
  obtain ⟨fx, hfx_eq, hfx_lt, hfx_le⟩ :=
    rank_levels_of_realizes hrxl hrx_lt hrx_surj hre.1
  obtain ⟨fy, hfy_eq, hfy_lt, hfy_le⟩ :=
    rank_levels_of_realizes hryl hry_lt hry_surj hre.2
  have hrx_has : ∀ t < nx, rx.getD t 0 < nx ∧ HasRankVal rx (rx.getD t 0) := by
    intro t ht
    have ht' : t < rx.length := hrxl.symm ▸ ht
    have heq : rx.getD t 0 = rx[t] := by
      simp [List.getD, ht']
    rw [heq]
    exact ⟨hrx_lt t ht', ⟨t, ht', rfl⟩⟩
  have hry_has : ∀ t < nx, ry.getD t 0 < nx ∧ HasRankVal ry (ry.getD t 0) := by
    intro t ht
    have ht' : t < ry.length := hryl.symm ▸ ht
    have heq : ry.getD t 0 = ry[t] := by
      simp [List.getD, ht']
    rw [heq]
    exact ⟨hry_lt t ht', ⟨t, ht', rfl⟩⟩
  have htv_xl : ∀ j (hj : j < n), rs[j].left = fx (rx.getD j 0) := fun j hj => by
    have h := hfx_eq j (by omega)
    rw [termVal_first rs m v false hj, if_neg Bool.false_ne_true] at h; exact h
  have htv_xr : ∀ j (hj : j < n), rs[j].right = fx (rx.getD (n + j) 0) := fun j hj => by
    have h := hfx_eq (rs.length + j) (by omega)
    rw [termVal_second rs m v false hj, if_neg Bool.false_ne_true] at h; exact h
  have htv_yb : ∀ j (hj : j < n), rs[j].bottom = fy (ry.getD j 0) := fun j hj => by
    have h := hfy_eq j (by omega)
    rw [termVal_first rs m v true hj, if_pos rfl] at h; exact h
  have htv_yt : ∀ j (hj : j < n), rs[j].top = fy (ry.getD (n + j) 0) := fun j hj => by
    have h := hfy_eq (rs.length + j) (by omega)
    rw [termVal_second rs m v true hj, if_pos rfl] at h; exact h
  have htv_tx1 : ∀ i (hi : i < m), v ⟨3 * i, by omega⟩ = fx (rx.getD (2 * n + i) 0) :=
    fun i hi => by
      have h := hfx_eq (2 * rs.length + i) (by omega)
      rw [termVal_third rs m v false hi, if_neg Bool.false_ne_true] at h; exact h
  have htv_tx2 : ∀ i (hi : i < m),
      v ⟨3 * i, by omega⟩ + v ⟨3 * i + 2, by omega⟩ = fx (rx.getD (2 * n + m + i) 0) :=
    fun i hi => by
      have h := hfx_eq (2 * rs.length + m + i) (by omega)
      rw [termVal_fourth rs m v false hi, if_neg Bool.false_ne_true] at h; exact h
  have htv_ty1 : ∀ i (hi : i < m), v ⟨3 * i + 1, by omega⟩ = fy (ry.getD (2 * n + i) 0) :=
    fun i hi => by
      have h := hfy_eq (2 * rs.length + i) (by omega)
      rw [termVal_third rs m v true hi, if_pos rfl] at h; exact h
  have htv_ty2 : ∀ i (hi : i < m),
      v ⟨3 * i + 1, by omega⟩ + v ⟨3 * i + 2, by omega⟩ = fy (ry.getD (2 * n + m + i) 0) :=
    fun i hi => by
      have h := hfy_eq (2 * rs.length + m + i) (by omega)
      rw [termVal_fourth rs m v true hi, if_pos rfl] at h; exact h
  have htile_cell : ∀ i (hi : i < m) (p : Point),
      p ∈ (Tile.mk (gs.getD i 0) (v ⟨3 * i, by omega⟩) (v ⟨3 * i + 1, by omega⟩)
        (v ⟨3 * i + 2, by omega⟩)).region ↔
      ∃ a, a + 1 < nx ∧ HasRankVal rx (a + 1) ∧
      ∃ b, b + 1 < nx ∧ HasRankVal ry (b + 1) ∧
        InTileCell n m rx ry i a b ∧
        p.1 ∈ Set.Icc (fx a) (fx (a + 1)) ∧ p.2 ∈ Set.Icc (fy b) (fy (b + 1)) := by
    intro i hi ⟨px, py⟩
    have hxhi := hrx_has (2 * n + m + i) (by omega)
    have hyhi := hry_has (2 * n + m + i) (by omega)
    have hix := Icc_iff_exists_rank_step hrxl hrx_surj hfx_lt hfx_le
      (htile_lt i hi).1 hxhi.1 hxhi.2 px
    have hiy := Icc_iff_exists_rank_step hryl hry_surj hfy_lt hfy_le
      (htile_lt i hi).2 hyhi.1 hyhi.2 py
    have hiff : (px ∈ Set.Icc (fx (rx.getD (2 * n + i) 0)) (fx (rx.getD (2 * n + m + i) 0)) ∧
        py ∈ Set.Icc (fy (ry.getD (2 * n + i) 0)) (fy (ry.getD (2 * n + m + i) 0))) ↔
        (px ∈ Set.Icc (v ⟨3 * i, by omega⟩) (v ⟨3 * i, by omega⟩ + v ⟨3 * i + 2, by omega⟩) ∧
        py ∈ Set.Icc (v ⟨3 * i + 1, by omega⟩) (v ⟨3 * i + 1, by omega⟩ + v ⟨3 * i + 2,
          by omega⟩)) := by
      rw [← htv_tx2 i hi, ← htv_tx1 i hi, ← htv_ty2 i hi, ← htv_ty1 i hi]
    change (px ∈ Set.Icc (v ⟨3 * i, by omega⟩) (v ⟨3 * i, by omega⟩ + v ⟨3 * i + 2, by omega⟩) ∧
      py ∈ Set.Icc (v ⟨3 * i + 1, by omega⟩) (v ⟨3 * i + 1, by omega⟩ + v ⟨3 * i + 2,
        by omega⟩)) ↔ _
    rw [← hiff, hix, hiy]
    constructor
    · rintro ⟨⟨a, ha1, ha2, ha3, ha4, hpa⟩, ⟨b, hb1, hb2, hb3, hb4, hpb⟩⟩
      exact ⟨a, ha1, ha2, b, hb1, hb2, ⟨ha3, ha4, hb3, hb4⟩, hpa, hpb⟩
    · rintro ⟨a, ha1, ha2, b, hb1, hb2, ⟨ha3, ha4, hb3, hb4⟩, hpa, hpb⟩
      exact ⟨⟨a, ha1, ha2, ha3, ha4, hpa⟩, ⟨b, hb1, hb2, hb3, hb4, hpb⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [buildTiles, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      List.mem_range] at hs
    rcases hs with ⟨i, hi, rfl⟩
    have hig : i < gs.length := hgsl.symm ▸ hi
    have hgk : gs.getD i 0 < k := by
      simpa [List.getD, hig] using hgs_lt i hig
    have hxlt : fx (rx.getD (2 * n + i) 0) < fx (rx.getD (2 * n + m + i) 0) :=
      hfx_lt _ _ (htile_lt i hi).1 (hrx_has (2 * n + m + i) (by omega)).1
        (hrx_has (2 * n + m + i) (by omega)).2
    rw [← htv_tx1 i hi, ← htv_tx2 i hi] at hxlt
    exact ⟨hgk, by linarith⟩
  · intro g hgk
    obtain ⟨i, hig, hgi⟩ := hgs_surj g hgk
    have him : i < m := hgsl ▸ hig
    refine ⟨_, List.mem_map.mpr ⟨⟨i, List.mem_range.mpr him⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    simp [List.getD, hig, hgi]
  · intro g1 _ g2 _ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hopen : IsOpen (interior (part (buildTiles m gs v) g1) ∩
        interior (part (buildTiles m gs v) g2)) := isOpen_interior.inter isOpen_interior
    obtain ⟨s1, hs1, hsg1, hps1⟩ := interior_subset hp1
    simp only [buildTiles, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      List.mem_range] at hs1
    rcases hs1 with ⟨i1, hi1, rfl⟩
    obtain ⟨a, ha1, ha2, b, hb1, hb2, hit1, hpa, hpb⟩ := (htile_cell i1 hi1 p).mp hps1
    have hax : fx a < fx (a + 1) := hfx_lt a (a + 1) (by omega) ha1 ha2
    have hby : fy b < fy (b + 1) := hfy_lt b (b + 1) (by omega) hb1 hb2
    have hcl : p ∈ closure (Set.Ioo (fx a) (fx (a + 1)) ×ˢ Set.Ioo (fy b) (fy (b + 1))) := by
      rw [closure_prod_eq, closure_Ioo hax.ne, closure_Ioo hby.ne]
      exact ⟨hpa, hpb⟩
    obtain ⟨q, ⟨_, hq2⟩, hqoo⟩ := mem_closure_iff.mp hcl _ hopen ⟨hp1, hp2⟩
    obtain ⟨s2, hs2, hsg2, hqs2⟩ := interior_subset hq2
    simp only [buildTiles, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      List.mem_range] at hs2
    rcases hs2 with ⟨i2, hi2, rfl⟩
    obtain ⟨a', ha'1, ha'2, b', hb'1, hb'2, hit2, hqa, hqb⟩ := (htile_cell i2 hi2 q).mp hqs2
    have haeq : a = a' := by
      by_contra hnea
      rcases lt_or_gt_of_ne hnea with hlt | hgt
      · have hha' : HasRankVal rx a' := hrx_surj.2 a' (hrxl.symm ▸ ha'1) ha'2
        have hle := hfx_le (a + 1) a' (by omega) (by omega) hha'
        linarith [hqoo.1.2, hqa.1]
      · have hha : HasRankVal rx a := hrx_surj.2 a (hrxl.symm ▸ ha1) ha2
        have hle := hfx_le (a' + 1) a (by omega) (by omega) hha
        linarith [hqoo.1.1, hqa.2]
    have hbeq : b = b' := by
      by_contra hneb
      rcases lt_or_gt_of_ne hneb with hlt | hgt
      · have hhb' : HasRankVal ry b' := hry_surj.2 b' (hryl.symm ▸ hb'1) hb'2
        have hle := hfy_le (b + 1) b' (by omega) (by omega) hhb'
        linarith [hqoo.2.2, hqb.1]
      · have hhb : HasRankVal ry b := hry_surj.2 b (hryl.symm ▸ hb1) hb2
        have hle := hfy_le (b' + 1) b (by omega) (by omega) hhb
        linarith [hqoo.2.1, hqb.2]
    subst haeq; subst hbeq
    have hgeq := (hcells a ha1 ha2 b hb1 hb2).2 i1 hi1 i2 hi2 hit1 hit2
    exact hne (hsg1.symm.trans (hgeq.trans hsg2))
  · have hrect_cell : ∀ j (hj : j < n) (p : Point),
        p ∈ rs[j].region ↔
        ∃ a, a + 1 < nx ∧ HasRankVal rx (a + 1) ∧
        ∃ b, b + 1 < nx ∧ HasRankVal ry (b + 1) ∧
          InRectCell n rx ry j a b ∧
          p.1 ∈ Set.Icc (fx a) (fx (a + 1)) ∧ p.2 ∈ Set.Icc (fy b) (fy (b + 1)) := by
      intro j hj ⟨px, py⟩
      have hpos := hrs rs[j] (List.getElem_mem hj)
      have hxlt : rx.getD j 0 < rx.getD (n + j) 0 := by
        by_contra h
        have hle := (hre.1 (n + j) (by omega) j (by omega)).1 (by omega)
        rw [termVal_second rs m v false hj, termVal_first rs m v false hj] at hle
        simp only [Bool.false_eq_true, if_false] at hle
        linarith [hpos.1]
      have hylt : ry.getD j 0 < ry.getD (n + j) 0 := by
        by_contra h
        have hle := (hre.2 (n + j) (by omega) j (by omega)).1 (by omega)
        rw [termVal_second rs m v true hj, termVal_first rs m v true hj] at hle
        simp only [if_true] at hle
        linarith [hpos.2]
      have hxhi := hrx_has (n + j) (by omega)
      have hyhi := hry_has (n + j) (by omega)
      have hix := Icc_iff_exists_rank_step hrxl hrx_surj hfx_lt hfx_le hxlt hxhi.1 hxhi.2 px
      have hiy := Icc_iff_exists_rank_step hryl hry_surj hfy_lt hfy_le hylt hyhi.1 hyhi.2 py
      simp only [Rect.region, Set.mem_prod, htv_xl j hj, htv_xr j hj,
        htv_yb j hj, htv_yt j hj, hix, hiy, InRectCell]
      constructor
      · rintro ⟨⟨a, ha1, ha2, ha3, ha4, hpa⟩, ⟨b, hb1, hb2, hb3, hb4, hpb⟩⟩
        exact ⟨a, ha1, ha2, b, hb1, hb2, ⟨ha3, ha4, hb3, hb4⟩, hpa, hpb⟩
      · rintro ⟨a, ha1, ha2, b, hb1, hb2, ⟨ha3, ha4, hb3, hb4⟩, hpa, hpb⟩
        exact ⟨⟨a, ha1, ha2, ha3, ha4, hpa⟩, ⟨b, hb1, hb2, hb3, hb4, hpb⟩⟩
    ext p
    constructor
    · rintro ⟨r, hr, hpr⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨a, ha1, ha2, b, hb1, hb2, hirc, hpa, hpb⟩ := (hrect_cell j hj p).mp hpr
      obtain ⟨i, hi, hitc⟩ := (hcells a ha1 ha2 b hb1 hb2).1.mp ⟨j, hj, hirc⟩
      refine ⟨_, List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      exact (htile_cell i hi p).mpr ⟨a, ha1, ha2, b, hb1, hb2, hitc, hpa, hpb⟩
    · rintro ⟨s, hs, hps⟩
      simp only [buildTiles, List.mem_map, List.mem_attach, true_and, Subtype.exists,
        List.mem_range] at hs
      rcases hs with ⟨i, hi, rfl⟩
      obtain ⟨a, ha1, ha2, b, hb1, hb2, hitc, hpa, hpb⟩ := (htile_cell i hi p).mp hps
      obtain ⟨j, hj, hirc⟩ := (hcells a ha1 ha2 b hb1 hb2).1.mpr ⟨i, hi, hitc⟩
      exact ⟨rs[j], List.getElem_mem hj,
        (hrect_cell j hj p).mpr ⟨a, ha1, ha2, b, hb1, hb2, hirc, hpa, hpb⟩⟩

noncomputable def indexIn (x : ℝ) : List ℝ → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else indexIn x ys + 1

lemma indexIn_spec {l : List ℝ} (hl : l.Pairwise (· < ·)) {x : ℝ} (hx : x ∈ l) :
    ∃ h : indexIn x l < l.length, l[indexIn x l] = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [indexIn]
    split_ifs with hxy
    · exact ⟨Nat.zero_lt_succ _, hxy.symm⟩
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hxy
      · obtain ⟨h, heq⟩ := ih hl.2 hxs
        exact ⟨Nat.succ_lt_succ h, heq⟩

lemma sortDedup_length_le : ∀ l : List ℝ, (sortDedup l).length ≤ l.length
  | [] => le_rfl
  | x :: xs => by
    have hins : ∀ (y : ℝ) (m : List ℝ), (insertSorted y m).length ≤ m.length + 1 := by
      intro y m
      induction m with
      | nil => simp [insertSorted]
      | cons z zs ih =>
        simp only [insertSorted]
        split_ifs
        · simp
        · simp
        · simp; omega
    exact le_trans (hins x (sortDedup xs)) (Nat.succ_le_succ (sortDedup_length_le xs))

lemma exists_valid_realizes_of_covers (rs : List Rect) (k : ℕ) (ts : List Tile)
    (hk : 0 < k) (hcov : Covers rs k ts) :
    ∃ gs rx ry : List ℕ, ∃ v : Fin (3 * ts.length) → ℝ,
      ValidConfig rs.length k ts.length gs rx ry ∧ Realizes rs ts.length rx ry v := by
  set n := rs.length
  set m := ts.length
  set nx := 2 * n + 2 * m
  have hm_pos : 0 < m := by
    obtain ⟨s, hs, _⟩ := hcov.2.1 0 hk
    exact List.length_pos_of_mem hs
  have hnx_pos : 0 < nx := by
    omega
  let v : Fin (3 * m) → ℝ := fun idx =>
    have hi : idx.1 / 3 < ts.length := by
      omega
        if idx.1 % 3 = 0 then ts[idx.1 / 3].x
    else if idx.1 % 3 = 1 then ts[idx.1 / 3].y
    else ts[idx.1 / 3].side
  have hv0 : ∀ i (hi : i < m), v ⟨3 * i, by omega⟩ = ts[i].x := by
    intro i hi
    have h1 : 3 * i / 3 = i := by
      omega
    have h2 : 3 * i % 3 = 0 := by
      omega
    simp [v, h1, h2]
  have hv1 : ∀ i (hi : i < m), v ⟨3 * i + 1, by omega⟩ = ts[i].y := by
    intro i hi
    have h1 : (3 * i + 1) / 3 = i := by
      omega
    have h2 : (3 * i + 1) % 3 = 1 := by
      omega
    simp [v, h1, h2]
  have hv2 : ∀ i (hi : i < m), v ⟨3 * i + 2, by omega⟩ = ts[i].side := by
    intro i hi
    have h1 : (3 * i + 2) / 3 = i := by
      omega
    have h2 : (3 * i + 2) % 3 = 2 := by
      omega
    simp [v, h1, h2]
  let gs : List ℕ := ts.map Tile.group
  let xs := sortDedup ((List.range nx).map (termVal rs m v false))
  let ys := sortDedup ((List.range nx).map (termVal rs m v true))
  have hxs_pw : xs.Pairwise (· < ·) := pairwise_sortDedup _
  have hys_pw : ys.Pairwise (· < ·) := pairwise_sortDedup _
  have hxs_len : xs.length ≤ nx := by
    simpa using sortDedup_length_le ((List.range nx).map (termVal rs m v false))
  have hys_len : ys.length ≤ nx := by
    simpa using sortDedup_length_le ((List.range nx).map (termVal rs m v true))
  let rx : List ℕ := (List.range nx).map (fun t => indexIn (termVal rs m v false t) xs)
  let ry : List ℕ := (List.range nx).map (fun t => indexIn (termVal rs m v true t) ys)
  have hrx_spec : ∀ t < nx, ∃ h : rx.getD t 0 < xs.length,
      xs[rx.getD t 0] = termVal rs m v false t := by
    intro t ht
    have hmem : termVal rs m v false t ∈ xs :=
      (mem_sortDedup _ _).mpr (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    have hget : rx.getD t 0 = indexIn (termVal rs m v false t) xs := by
      simp [rx, List.getD, ht]
    rw [hget]
    exact indexIn_spec hxs_pw hmem
  have hry_spec : ∀ t < nx, ∃ h : ry.getD t 0 < ys.length,
      ys[ry.getD t 0] = termVal rs m v true t := by
    intro t ht
    have hmem : termVal rs m v true t ∈ ys :=
      (mem_sortDedup _ _).mpr (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    have hget : ry.getD t 0 = indexIn (termVal rs m v true t) ys := by
      simp [ry, List.getD, ht]
    rw [hget]
    exact indexIn_spec hys_pw hmem
  have hrx_has_iff : ∀ a, HasRankVal rx a ↔ a < xs.length := by
    intro a
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t < nx := by
        simpa [rx] using ht
      have hget : rx.getD t 0 = rx[t] := by
        simp [List.getD, ht]
      exact hget ▸ (hrx_spec t ht').1
    · intro ha
      have hmem : xs[a] ∈ (List.range nx).map (termVal rs m v false) :=
        (mem_sortDedup _ _).mp (List.getElem_mem ha)
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
      have ht' : t < nx := List.mem_range.mp ht
      obtain ⟨hi, hieq⟩ := hrx_spec t ht'
      have haeq : rx.getD t 0 = a := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [strictMono_get_of_pairwise hxs_pw hi ha hlt]
        · linarith [strictMono_get_of_pairwise hxs_pw ha hi hgt]
      have htl : t < rx.length := by
        simp [rx, ht']
      exact ⟨t, htl, by simpa [List.getD, htl] using haeq⟩
  have hry_has_iff : ∀ a, HasRankVal ry a ↔ a < ys.length := by
    intro a
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t < nx := by
        simpa [ry] using ht
      have hget : ry.getD t 0 = ry[t] := by
        simp [List.getD, ht]
      exact hget ▸ (hry_spec t ht').1
    · intro ha
      have hmem : ys[a] ∈ (List.range nx).map (termVal rs m v true) :=
        (mem_sortDedup _ _).mp (List.getElem_mem ha)
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
      have ht' : t < nx := List.mem_range.mp ht
      obtain ⟨hi, hieq⟩ := hry_spec t ht'
      have haeq : ry.getD t 0 = a := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [strictMono_get_of_pairwise hys_pw hi ha hlt]
        · linarith [strictMono_get_of_pairwise hys_pw ha hi hgt]
      have htl : t < ry.length := by
        simp [ry, ht']
      exact ⟨t, htl, by simpa [List.getD, htl] using haeq⟩
  have hreal : Realizes rs m rx ry v := by
    refine ⟨fun t1 ht1 t2 ht2 => ?_, fun t1 ht1 t2 ht2 => ?_⟩
    · obtain ⟨h1, e1⟩ := hrx_spec t1 ht1
      obtain ⟨h2, e2⟩ := hrx_spec t2 ht2
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · linarith [mono_get_of_pairwise hxs_pw h1 h2 hle]
      · linarith [strictMono_get_of_pairwise hxs_pw h1 h2 hlt]
    · obtain ⟨h1, e1⟩ := hry_spec t1 ht1
      obtain ⟨h2, e2⟩ := hry_spec t2 ht2
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · linarith [mono_get_of_pairwise hys_pw h1 h2 hle]
      · linarith [strictMono_get_of_pairwise hys_pw h1 h2 hlt]
  refine ⟨gs, rx, ry, v, ?_, hreal⟩
  refine ⟨by simp [gs, m], by simp [rx, nx], by simp [ry, nx], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < ts.length := by
      simpa [gs] using hi
    simpa [gs] using (hcov.1 ts[i] (List.getElem_mem hi')).1
  · intro t ht
    have ht' : t < nx := by
      simpa [rx] using ht
    have h1 : rx[t] < xs.length := by
      simpa [List.getD, ht] using (hrx_spec t ht').1
    omega
  · intro t ht
    have ht' : t < nx := by
      simpa [ry] using ht
    have h1 : ry[t] < ys.length := by
      simpa [List.getD, ht] using (hry_spec t ht').1
    omega
  · intro g hgk
    obtain ⟨s, hs, hsg⟩ := hcov.2.1 g hgk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ⟨i, by simp [gs, hi], by simpa [gs] using hsg⟩
  · refine ⟨(hrx_has_iff 0).mpr ?_, fun a _ h => (hrx_has_iff a).mpr (by
      have :=
        (hrx_has_iff (a + 1)).mp h; omega)⟩
    have := (hrx_spec 0 hnx_pos).1; omega
  · refine ⟨(hry_has_iff 0).mpr ?_, fun a _ h => (hry_has_iff a).mpr (by
      have :=
        (hry_has_iff (a + 1)).mp h; omega)⟩
    have := (hry_spec 0 hnx_pos).1; omega
  · intro i hi
    have hside : 0 < ts[i].side := (hcov.1 ts[i] (List.getElem_mem hi)).2
    have htx1 : termVal rs m v false (2 * n + i) = ts[i].x := by
      simpa [hv0 i hi] using termVal_third rs m v false hi
    have htx2 : termVal rs m v false (2 * n + m + i) = ts[i].x + ts[i].side := by
      simpa [hv0 i hi, hv2 i hi] using termVal_fourth rs m v false hi
    have hty1 : termVal rs m v true (2 * n + i) = ts[i].y := by
      simpa [hv1 i hi] using termVal_third rs m v true hi
    have hty2 : termVal rs m v true (2 * n + m + i) = ts[i].y + ts[i].side := by
      simpa [hv1 i hi, hv2 i hi] using termVal_fourth rs m v true hi
    refine ⟨?_, ?_⟩
    · by_contra h
      have hle := (hreal.1 (2 * n + m + i) (by omega) (2 * n + i) (by omega)).1 (by omega)
      linarith
    · by_contra h
      have hle := (hreal.2 (2 * n + m + i) (by omega) (2 * n + i) (by omega)).1 (by omega)
      linarith
  · intro a _ hax b _ hby
    have hax' : a + 1 < xs.length := (hrx_has_iff (a + 1)).mp hax
    have hby' : b + 1 < ys.length := (hry_has_iff (b + 1)).mp hby
    have hxlt : xs[a] < xs[a + 1] := strictMono_get_of_pairwise hxs_pw (by omega) hax' (by omega)
    have hylt : ys[b] < ys[b + 1] := strictMono_get_of_pairwise hys_pw (by omega) hby' (by omega)
    let mx := (xs[a] + xs[a + 1]) / 2
    let my := (ys[b] + ys[b + 1]) / 2
    have hmx1 : xs[a] < mx := by
      dsimp only [mx]; linarith
    have hmx2 : mx < xs[a + 1] := by
      dsimp only [mx]; linarith
    have hmy1 : ys[b] < my := by
      dsimp only [my]; linarith
    have hmy2 : my < ys[b + 1] := by
      dsimp only [my]; linarith
    have hmx_iff : ∀ t < nx, termVal rs m v false t ≤ mx ↔ rx.getD t 0 ≤ a := by
      intro t ht
      obtain ⟨h, e⟩ := hrx_spec t ht
      rw [← e]
      constructor
      · intro hle
        by_contra hgt
        have := mono_get_of_pairwise hxs_pw hax' h (by omega)
        linarith [hmx2]
      · intro hle
        have := mono_get_of_pairwise hxs_pw h (by omega) hle
        linarith
    have hmx_ge : ∀ t < nx, mx ≤ termVal rs m v false t ↔ a + 1 ≤ rx.getD t 0 := by
      intro t ht
      obtain ⟨h, e⟩ := hrx_spec t ht
      rw [← e]
      constructor
      · intro hle
        by_contra hlt
        have := mono_get_of_pairwise hxs_pw h (by omega : a < xs.length) (by omega)
        linarith [hmx1]
      · intro hle
        have := mono_get_of_pairwise hxs_pw hax' h hle
        linarith
    have hmy_iff : ∀ t < nx, termVal rs m v true t ≤ my ↔ ry.getD t 0 ≤ b := by
      intro t ht
      obtain ⟨h, e⟩ := hry_spec t ht
      rw [← e]
      constructor
      · intro hle
        by_contra hgt
        have := mono_get_of_pairwise hys_pw hby' h (by omega)
        linarith [hmy2]
      · intro hle
        have := mono_get_of_pairwise hys_pw h (by omega) hle
        linarith
    have hmy_ge : ∀ t < nx, my ≤ termVal rs m v true t ↔ b + 1 ≤ ry.getD t 0 := by
      intro t ht
      obtain ⟨h, e⟩ := hry_spec t ht
      rw [← e]
      constructor
      · intro hle
        by_contra hlt
        have := mono_get_of_pairwise hys_pw h (by omega : b < ys.length) (by omega)
        linarith [hmy1]
      · intro hle
        have := mono_get_of_pairwise hys_pw hby' h hle
        linarith
    have hrect_mid : ∀ j (hj : j < n), (mx, my) ∈ rs[j].region ↔ InRectCell n rx ry j a b := by
      intro j hj
      have ex1 : rs[j].left = termVal rs m v false j := by
        rw [termVal_first rs m v false hj, if_neg Bool.false_ne_true]
      have ex2 : rs[j].right = termVal rs m v false (n + j) := by
        change rs[j].right = termVal rs m v false (rs.length + j)
        rw [termVal_second rs m v false hj, if_neg Bool.false_ne_true]
      have ey1 : rs[j].bottom = termVal rs m v true j := by
        rw [termVal_first rs m v true hj, if_pos rfl]
      have ey2 : rs[j].top = termVal rs m v true (n + j) := by
        change rs[j].top = termVal rs m v true (rs.length + j)
        rw [termVal_second rs m v true hj, if_pos rfl]
      change (rs[j].left ≤ mx ∧ mx ≤ rs[j].right) ∧ (rs[j].bottom ≤ my ∧ my ≤ rs[j].top) ↔ _
      rw [ex1, ex2, ey1, ey2, hmx_iff j (by omega), hmx_ge (n + j) (by omega),
        hmy_iff j (by omega), hmy_ge (n + j) (by omega)]
      simp only [InRectCell, and_assoc]
    have htile_mid : ∀ i (hi : i < m), (mx, my) ∈ ts[i].region ↔ InTileCell n m rx ry i a b := by
      intro i hi
      have ex1 : ts[i].x = termVal rs m v false (2 * n + i) := by
        change ts[i].x = termVal rs m v false (2 * rs.length + i)
        rw [termVal_third rs m v false hi, if_neg Bool.false_ne_true, hv0 i hi]
      have ex2 : ts[i].x + ts[i].side = termVal rs m v false (2 * n + m + i) := by
        change ts[i].x + ts[i].side = termVal rs m v false (2 * rs.length + m + i)
        rw [termVal_fourth rs m v false hi, if_neg Bool.false_ne_true, hv0 i hi, hv2 i hi]
      have ey1 : ts[i].y = termVal rs m v true (2 * n + i) := by
        change ts[i].y = termVal rs m v true (2 * rs.length + i)
        rw [termVal_third rs m v true hi, if_pos rfl, hv1 i hi]
      have ey2 : ts[i].y + ts[i].side = termVal rs m v true (2 * n + m + i) := by
        change ts[i].y + ts[i].side = termVal rs m v true (2 * rs.length + m + i)
        rw [termVal_fourth rs m v true hi, if_pos rfl, hv1 i hi, hv2 i hi]
      change (ts[i].x ≤ mx ∧ mx ≤ ts[i].x + ts[i].side) ∧
        (ts[i].y ≤ my ∧ my ≤ ts[i].y + ts[i].side) ↔ _
      have hiff : ((termVal rs m v false (2 * n + i) ≤ mx ∧
          mx ≤ termVal rs m v false (2 * n + m + i)) ∧
          (termVal rs m v true (2 * n + i) ≤ my ∧
          my ≤ termVal rs m v true (2 * n + m + i))) ↔
          ((ts[i].x ≤ mx ∧ mx ≤ ts[i].x + ts[i].side) ∧
          (ts[i].y ≤ my ∧ my ≤ ts[i].y + ts[i].side)) := by
        rw [← ex2, ← ex1, ← ey2, ← ey1]
      rw [← hiff, hmx_iff (2 * n + i) (by omega), hmx_ge (2 * n + m + i) (by omega),
        hmy_iff (2 * n + i) (by omega), hmy_ge (2 * n + m + i) (by omega)]
      simp only [InTileCell, and_assoc]
    refine ⟨?_, ?_⟩
    · have hcov_eq := Set.ext_iff.mp hcov.2.2.2 (mx, my)
      constructor
      · rintro ⟨j, hj, hirc⟩
        have hm1 : (mx, my) ∈ region rs := ⟨rs[j], List.getElem_mem hj, (hrect_mid j hj).mpr hirc⟩
        obtain ⟨s, hs, hms⟩ := hcov_eq.mp hm1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        exact ⟨i, hi, (htile_mid i hi).mp hms⟩
      · rintro ⟨i, hi, hitc⟩
        have hm2 : ∃ s ∈ ts, (mx, my) ∈ s.region :=
          ⟨ts[i], List.getElem_mem hi, (htile_mid i hi).mpr hitc⟩
        obtain ⟨r, hr, hmr⟩ := hcov_eq.mpr hm2
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        exact ⟨j, hj, (hrect_mid j hj).mp hmr⟩
    · intro i1 hi1 i2 hi2 hit1 hit2
      have hsub : ∀ i (hi : i < m), InTileCell n m rx ry i a b →
          (mx, my) ∈ interior (part ts ts[i].group) := by
        intro i hi hit
        have hopen : IsOpen (Set.Ioo xs[a] xs[a + 1] ×ˢ Set.Ioo ys[b] ys[b + 1]) :=
          isOpen_Ioo.prod isOpen_Ioo
        have hmem_mid : (mx, my) ∈ Set.Ioo xs[a] xs[a + 1] ×ˢ Set.Ioo ys[b] ys[b + 1] :=
          ⟨⟨hmx1, hmx2⟩, ⟨hmy1, hmy2⟩⟩
        apply mem_interior.mpr ⟨_, ?_, hopen, hmem_mid⟩
        rintro ⟨qx, qy⟩ ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
        refine ⟨ts[i], List.getElem_mem hi, rfl, ?_⟩
        obtain ⟨hxl, exl⟩ := hrx_spec (2 * rs.length + i) (by omega)
        obtain ⟨hxr, exr⟩ := hrx_spec (2 * rs.length + m + i) (by omega)
        obtain ⟨hyl, eyl⟩ := hry_spec (2 * rs.length + i) (by omega)
        obtain ⟨hyr, eyr⟩ := hry_spec (2 * rs.length + m + i) (by omega)
        rw [termVal_third rs m v false hi, if_neg Bool.false_ne_true, hv0 i hi] at exl
        rw [termVal_fourth rs m v false hi, if_neg Bool.false_ne_true, hv0 i hi, hv2 i hi] at exr
        rw [termVal_third rs m v true hi, if_pos rfl, hv1 i hi] at eyl
        rw [termVal_fourth rs m v true hi, if_pos rfl, hv1 i hi, hv2 i hi] at eyr
        have bl := mono_get_of_pairwise hxs_pw hxl (by omega) hit.1
        have br := mono_get_of_pairwise hxs_pw hax' hxr hit.2.1
        have cl := mono_get_of_pairwise hys_pw hyl (by omega) hit.2.2.1
        have cr := mono_get_of_pairwise hys_pw hby' hyr hit.2.2.2
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hg1k : ts[i1].group < k := (hcov.1 ts[i1] (List.getElem_mem hi1)).1
      have hg2k : ts[i2].group < k := (hcov.1 ts[i2] (List.getElem_mem hi2)).1
      have heq : ts[i1].group = ts[i2].group := by
        by_contra hne
        exact Set.disjoint_left.mp (hcov.2.2.1 _ hg1k _ hg2k hne)
          (hsub i1 hi1 hit1) (hsub i2 hi2 hit2)
      have hg1 : gs.getD i1 0 = ts[i1].group := by
        simp [List.getD, gs,
          List.getElem?_eq_getElem hi1]
      have hg2 : gs.getD i2 0 = ts[i2].group := by
        simp [List.getD, gs,
          List.getElem?_eq_getElem hi2]
      rw [hg1, hg2, heq]

structure Ineq (d : ℕ) where
  coeff : Fin d → ℝ
  const : ℝ
  strict : Bool

def Ineq.lin {d : ℕ} (q : Ineq d) (v : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, q.coeff i * v i) + q.const

def Ineq.holds {d : ℕ} (q : Ineq d) (v : Fin d → ℝ) : Prop :=
  if q.strict then q.lin v < 0 else q.lin v ≤ 0

noncomputable def splitStep {d : ℕ} :
    List (Ineq (d + 1)) → List (Ineq d) × List (Ineq d) × List (Ineq d)
  | [] => ([], [], [])
  | q :: qs =>
    let (zs, ls, us) := splitStep qs
    let a := q.coeff (Fin.last d)
    if 0 < a then
      (zs, ls, Ineq.mk (fun i => q.coeff i.castSucc / a) (q.const / a) q.strict :: us)
    else if a < 0 then
      let na := -a
      (zs, Ineq.mk (fun i => q.coeff i.castSucc / na) (q.const / na) q.strict :: ls, us)
    else
      (Ineq.mk (fun i => q.coeff i.castSucc) q.const q.strict :: zs, ls, us)

def pairIneq {d : ℕ} (l u : Ineq d) : Ineq d :=
  Ineq.mk (fun i => l.coeff i + u.coeff i) (l.const + u.const) (l.strict || u.strict)

lemma pairIneq_lin {d : ℕ} (l u : Ineq d) (v : Fin d → ℝ) :
    (pairIneq l u).lin v = l.lin v + u.lin v := by
  simp only [pairIneq, Ineq.lin, add_mul, Finset.sum_add_distrib]
  ring

lemma splitStep_iff {d : ℕ} (sys : List (Ineq (d + 1))) (v : Fin d → ℝ) (z : ℝ) :
    let (zs, ls, us) := splitStep sys
    (∀ q ∈ sys, q.holds (Fin.snoc v z)) ↔
      (∀ q ∈ zs, q.holds v) ∧
      (∀ l ∈ ls, if l.strict then l.lin v < z else l.lin v ≤ z) ∧
      (∀ u ∈ us, if u.strict then z < -u.lin v else z ≤ -u.lin v) := by
  induction sys with
  | nil => simp [splitStep]
  | cons q qs ih =>
    have hlin : q.lin (Fin.snoc v z) =
        (∑ i : Fin d, q.coeff i.castSucc * v i) + q.const + q.coeff (Fin.last d) * z := by
      simp only [Ineq.lin, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rcases hsp : splitStep qs with ⟨zs, ls, us⟩
    simp only [hsp] at ih
    simp only [splitStep, hsp, List.forall_mem_cons]
    split_ifs with hpos hneg
    · set a := q.coeff (Fin.last d)
      set S := (∑ i : Fin d, q.coeff i.castSucc * v i) + q.const
      have hsum : (∑ i : Fin d, (q.coeff i.castSucc / a) * v i) + q.const / a = S / a := by
        simp only [S, div_eq_mul_inv, add_mul, Finset.sum_mul, mul_right_comm]
      have hu : q.holds (Fin.snoc v z) ↔
          (if q.strict then z < -(S / a) else z ≤ -(S / a)) := by
        unfold Ineq.holds; rw [hlin]
        cases q.strict
        · simp only [Bool.false_eq_true, if_false, ← neg_div, le_div_iff₀ hpos]
          constructor <;> intro h <;> linarith
        · simp only [if_true, ← neg_div, lt_div_iff₀ hpos]
          constructor <;> intro h <;> linarith
      have hul : (Ineq.mk (fun i : Fin d =>
        q.coeff i.castSucc / a) (q.const / a) q.strict).lin v =
          S / a := hsum
      simp only [List.forall_mem_cons, hul]
      rw [hu, ih]; tauto
    · set na := -q.coeff (Fin.last d)
      have hna : 0 < na := neg_pos.mpr hneg
      set S := (∑ i : Fin d, q.coeff i.castSucc * v i) + q.const
      have hsum : (∑ i : Fin d, (q.coeff i.castSucc / na) * v i) + q.const / na = S / na := by
        simp only [S, div_eq_mul_inv, add_mul, Finset.sum_mul, mul_right_comm]
      have hl : q.holds (Fin.snoc v z) ↔
          (if q.strict then S / na < z else S / na ≤ z) := by
        unfold Ineq.holds; rw [hlin]
        have haeq : q.coeff (Fin.last d) = -na := by
          simp [na]
        rw [haeq]
        cases q.strict
        · simp only [Bool.false_eq_true, if_false, div_le_iff₀ hna]
          constructor <;> intro h <;> linarith
        · simp only [if_true, div_lt_iff₀ hna]
          constructor <;> intro h <;> linarith
      have hll : (Ineq.mk (fun i : Fin d =>
        q.coeff i.castSucc / na) (q.const / na) q.strict).lin v =
          S / na := hsum
      simp only [List.forall_mem_cons, hll]
      rw [hl, ih]; tauto
    · have ha0 : q.coeff (Fin.last d) = 0 := by
        linarith
      have hz : q.holds (Fin.snoc v z) ↔
          (Ineq.mk (fun i : Fin d => q.coeff i.castSucc) q.const q.strict).holds v := by
        unfold Ineq.holds; rw [hlin, ha0]; simp [Ineq.lin]
      simp only [List.forall_mem_cons]
      rw [hz, ih]; tauto

noncomputable def pickWitness {d : ℕ} (v : Fin d → ℝ) (ls us : List (Ineq d)) : ℝ :=
  match ls.map (fun l => l.lin v), us.map (fun u => -u.lin v) with
  | [], [] => 0
  | l0 :: lrest, [] => lrest.foldl max l0 + 1
  | [], u0 :: urest => urest.foldl min u0 - 1
  | l0 :: lrest, u0 :: urest => (lrest.foldl max l0 + urest.foldl min u0) / 2

lemma foldl_max_mem (a : ℝ) (l : List ℝ) : l.foldl max a ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (max _ _)) with h | h
    · rw [h]
      rcases max_choice a b with hm | hm
      · rw [hm]; exact List.mem_cons_self
      · rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

lemma foldl_max_ge (a : ℝ) (l : List ℝ) : ∀ y ∈ a :: l, y ≤ l.foldl max a := by
  induction l generalizing a with
  | nil =>
    intro y hy
    rcases List.mem_singleton.mp hy with rfl
    exact le_rfl
  | cons b bs ih =>
    intro y hy
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans (le_max_left _ _) (ih (max _ _) _ List.mem_cons_self)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right _ _) (ih (max _ _) _ List.mem_cons_self)
      · exact ih (max _ _) y (List.mem_cons_of_mem _ hy)

lemma foldl_min_mem (a : ℝ) (l : List ℝ) : l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min _ _)) with h | h
    · rw [h]
      rcases min_choice a b with hm | hm
      · rw [hm]; exact List.mem_cons_self
      · rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

lemma foldl_min_le (a : ℝ) (l : List ℝ) : ∀ y ∈ a :: l, l.foldl min a ≤ y := by
  induction l generalizing a with
  | nil =>
    intro y hy
    rcases List.mem_singleton.mp hy with rfl
    exact le_rfl
  | cons b bs ih =>
    intro y hy
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans (ih (min _ _) _ List.mem_cons_self) (min_le_left _ _)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (ih (min _ _) _ List.mem_cons_self) (min_le_right _ _)
      · exact ih (min _ _) y (List.mem_cons_of_mem _ hy)

lemma pickWitness_spec {d : ℕ} (v : Fin d → ℝ) (ls us : List (Ineq d))
    (hpair : ∀ l ∈ ls, ∀ u ∈ us, (pairIneq l u).holds v) :
    (∀ l ∈ ls,
      if l.strict then l.lin v < pickWitness v ls us else l.lin v ≤ pickWitness v ls us) ∧
    (∀ u ∈ us, if u.strict then pickWitness v ls us < -u.lin v
      else pickWitness v ls us ≤ -u.lin v) := by
  rcases hls : ls.map (fun l => l.lin v) with _ | ⟨l0, lrest⟩ <;>
  rcases hus : us.map (fun u => -u.lin v) with _ | ⟨u0, urest⟩
  · simp [List.map_eq_nil_iff.mp hls, List.map_eq_nil_iff.mp hus]
  · have hpw : pickWitness v ls us = urest.foldl min u0 - 1 := by
      simp [pickWitness, hls, hus]
    rw [hpw]
    refine ⟨by simp [List.map_eq_nil_iff.mp hls], fun u hu => ?_⟩
    have hle : urest.foldl min u0 ≤ -u.lin v :=
      foldl_min_le u0 urest _ (hus ▸ List.mem_map_of_mem hu)
    split_ifs <;> linarith
  · have hpw : pickWitness v ls us = lrest.foldl max l0 + 1 := by
      simp [pickWitness, hls, hus]
    rw [hpw]
    refine ⟨fun l hl => ?_, by simp [List.map_eq_nil_iff.mp hus]⟩
    have hle : l.lin v ≤ lrest.foldl max l0 :=
      foldl_max_ge l0 lrest _ (hls ▸ List.mem_map_of_mem hl)
    split_ifs <;> linarith
  · have hpw : pickWitness v ls us = (lrest.foldl max l0 + urest.foldl min u0) / 2 := by
      simp [pickWitness, hls, hus]
    rw [hpw]
    obtain ⟨lstar, hlstar, hlstareq⟩ :=
      List.mem_map.mp (hls.symm ▸ foldl_max_mem l0 lrest)
    obtain ⟨ustar, hustar, hustareq⟩ :=
      List.mem_map.mp (hus.symm ▸ foldl_min_mem u0 urest)
    set L := lrest.foldl max l0
    set U := urest.foldl min u0
    have hLU : L ≤ U := by
      have hp := hpair lstar hlstar ustar hustar
      unfold Ineq.holds at hp; rw [pairIneq_lin] at hp
      split_ifs at hp <;> linarith
    refine ⟨fun l hl => ?_, fun u hu => ?_⟩
    · have hlL : l.lin v ≤ L := foldl_max_ge l0 lrest _ (hls ▸ List.mem_map_of_mem hl)
      split_ifs with hs
      · have hp := hpair l hl ustar hustar
        have hstr : (pairIneq l ustar).strict = true := by
          simp [pairIneq, hs]
        have hlt : l.lin v + ustar.lin v < 0 := by
          unfold Ineq.holds at hp; rw [hstr, if_pos rfl, pairIneq_lin] at hp; exact hp
        linarith
      · linarith
    · have hUu : U ≤ -u.lin v := foldl_min_le u0 urest _ (hus ▸ List.mem_map_of_mem hu)
      split_ifs with hs
      · have hp := hpair lstar hlstar u hu
        have hstr : (pairIneq lstar u).strict = true := by
          simp [pairIneq, hs]
        have hlt : lstar.lin v + u.lin v < 0 := by
          unfold Ineq.holds at hp; rw [hstr, if_pos rfl, pairIneq_lin] at hp; exact hp
        linarith
      · linarith

lemma pairIneq_of_exists {d : ℕ} (v : Fin d → ℝ) (z : ℝ) (l u : Ineq d)
    (hl : if l.strict then l.lin v < z else l.lin v ≤ z)
    (hu : if u.strict then z < -u.lin v else z ≤ -u.lin v) :
    (pairIneq l u).holds v := by
  unfold Ineq.holds
  rw [pairIneq_lin]
  change (if l.strict || u.strict then l.lin v + u.lin v < 0 else l.lin v + u.lin v ≤ 0)
  cases hls : l.strict <;> cases hus : u.strict <;>
    simp only [hls, hus, Bool.false_eq_true, if_true, if_false,
      Bool.or_self, Bool.or_true, Bool.true_or] at hl hu ⊢ <;>
    linarith

lemma holds_zero_iff (q : Ineq 0) (v : Fin 0 → ℝ) :
    q.holds v ↔ (if q.strict then q.const < 0 else q.const ≤ 0) := by
  simp [Ineq.holds, Ineq.lin]

inductive Prog where
  | skip
  | raw (op : Op)
  | seq (p q : Prog)
  | ifLE (a b : ℕ) (t e : Prog)
  | whileLE (a b : ℕ) (body : Prog)

def Prog.compile : Prog → ℕ → List Op
  | .skip, _ => []
  | .raw op, _ => [op]
  | .seq p q, base =>
    let cp := p.compile base
    cp ++ q.compile (base + cp.length)
  | .ifLE a b t e, base =>
    let ct := t.compile (base + 1)
    let ce := e.compile (base + 2 + ct.length)
    [.ifLE a b (base + 1) (base + 2 + ct.length)] ++ ct ++
      [.jump (base + 2 + ct.length + ce.length)] ++ ce
  | .whileLE a b body, base =>
    let cb := body.compile (base + 1)
    [.ifLE a b (base + 1) (base + 2 + cb.length)] ++ cb ++ [.jump base]

def opWrites (op : Op) (s : ℕ) : Bool :=
  match op with
  | .push d _ => d == s
  | .copy _ d => d == s
  | .pop d => d == s
  | .add _ _ d => d == s
  | .sub _ _ d => d == s
  | .mul _ _ d => d == s
  | .div _ _ d => d == s
  | .jump _ => false
  | .ifLE _ _ _ _ => false
  | .halt => false

def Prog.writes : Prog → ℕ → Bool
  | .skip, _ => false
  | .raw op, s => opWrites op s
  | .seq p q, s => p.writes s || q.writes s
  | .ifLE _ _ t e, s => t.writes s || e.writes s
  | .whileLE _ _ b, s => b.writes s

def Reach (prog : List Op) (pc1 : ℕ) (st1 : Stacks) (pc2 : ℕ) (st2 : Stacks) : Prop :=
  ∀ out, (∃ fuel, run prog fuel pc2 st2 = some out) → (∃ fuel, run prog fuel pc1 st1 = some out)

def SliceAt (prog : List Op) (base : ℕ) (code : List Op) : Prop :=
  ∀ i (hi : i < code.length), prog[base + i]? = some code[i]

def Exec (p : Prog) (st1 st2 : Stacks) : Prop :=
  ∀ prog base, SliceAt prog base (p.compile base) →
    Reach prog base st1 (base + (p.compile base).length) st2

def SafeExec (p : Prog) (st1 st2 : Stacks) : Prop :=
  Exec p st1 st2 ∧ ∀ s, p.writes s = false → st2 s = st1 s

lemma sliceAt_sub {prog : List Op} {base : ℕ} {pre mid post : List Op}
    (h : SliceAt prog base (pre ++ mid ++ post)) :
    SliceAt prog (base + pre.length) mid := by
  intro i hi
  have hlt : pre.length + i < (pre ++ mid ++ post).length := by
    simp; omega
  have h1 := h (pre.length + i) hlt
  rw [← Nat.add_assoc] at h1
  rw [h1]
  congr 1
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  congr 1; omega

lemma sliceAt_get {prog : List Op} {base : ℕ} {code : List Op}
    (h : SliceAt prog base code) (i : ℕ) (hi : i < code.length) :
    prog[base + i]? = some code[i] := h i hi

lemma reach_step_jump {prog : List Op} {pc tgt : ℕ} {st : Stacks}
    (h : prog[pc]? = some (.jump tgt)) : Reach prog pc st tgt st := by
  rintro out ⟨fuel, hf⟩
  exact ⟨fuel + 1, by simp [run, h, hf]⟩

lemma safeExec_skip (st : Stacks) : SafeExec .skip st st :=
  ⟨fun _ _ _ _ h => h, fun _ _ => rfl⟩

lemma safeExec_seq {p q : Prog} {st1 st2 st3 : Stacks}
    (hp : SafeExec p st1 st2) (hq : SafeExec q st2 st3) :
    SafeExec (Prog.seq p q) st1 st3 := by
  refine ⟨fun prog base hsl out hout => ?_, fun s hs => ?_⟩
  · dsimp only [Prog.compile] at hsl ⊢
    have hslp : SliceAt prog base (p.compile base) := by
      intro i hi
      have h1 := hsl i (by simp; omega)
      rwa [List.getElem_append_left hi] at h1
    have hslq : SliceAt prog (base + (p.compile base).length)
        (q.compile (base + (p.compile base).length)) := by
      intro i hi
      have h1 := hsl ((p.compile base).length + i) (by simp; omega)
      rw [← Nat.add_assoc] at h1
      rw [h1, List.getElem_append_right (by omega)]
      simp
    have hout' : ∃ fuel, run prog fuel (base + (p.compile base).length +
        (q.compile (base + (p.compile base).length)).length) st3 = some out := by
      rcases hout with ⟨fl, hfl⟩; refine ⟨fl, ?_⟩; convert hfl using 2; dsimp only [Prog.compile];
        rw [List.length_append, Nat.add_assoc]
    clear hout; rename' hout' => hout
    exact hp.1 prog base hslp out (hq.1 prog _ hslq out hout)
  · simp only [Prog.writes, Bool.or_eq_false_iff] at hs
    exact (hq.2 s hs.2).trans (hp.2 s hs.1)

lemma safeExec_push (d : ℕ) (q : ℚ) (st : Stacks) :
    SafeExec (.raw (.push d q)) st (put st d (q : ℝ)) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.push d q) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_copy {a d : ℕ} {x : ℝ} {st : Stacks} (ha : (st a).head? = some x) :
    SafeExec (.raw (.copy a d)) st (put st d x) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.copy a d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, ha, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_pop {d : ℕ} {x : ℝ} {xs : List ℝ} {st : Stacks} (hd : st d = x :: xs) :
    SafeExec (.raw (.pop d)) st (Function.update st d xs) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.pop d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, hd, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    exact Function.update_of_ne hne _ _

lemma safeExec_add {a b d : ℕ} {x y : ℝ} {st : Stacks}
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (.raw (.add a b d)) st (put st d (x + y)) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.add a b d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, ha, hb, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_sub {a b d : ℕ} {x y : ℝ} {st : Stacks}
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (.raw (.sub a b d)) st (put st d (x - y)) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.sub a b d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, ha, hb, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_mul {a b d : ℕ} {x y : ℝ} {st : Stacks}
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (.raw (.mul a b d)) st (put st d (x * y)) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.mul a b d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, ha, hb, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_div {a b d : ℕ} {x y : ℝ} {st : Stacks}
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) (hy : y ≠ 0) :
    SafeExec (.raw (.div a b d)) st (put st d (x / y)) := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun s hs => ?_⟩
  · have h0 : prog[base]? = some (.div a b d) :=
      by simpa [Prog.compile] using hsl 0 (by simp [Prog.compile])
    exact ⟨fuel + 1, by simpa [run, h0, ha, hb, hy, Prog.compile] using hf⟩
  · have hne : s ≠ d := by
      exact Ne.symm (beq_eq_false_iff_ne.mp hs)
    simp [put, Function.update_of_ne hne]

lemma safeExec_ifLE_true {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hle : x ≤ y)
    (ht : SafeExec t st1 st2) :
    SafeExec (.ifLE a b t e) st1 st2 := by
  refine ⟨fun prog base hsl out hout => ?_, fun s hs => ?_⟩
  · dsimp only [Prog.compile] at hsl ⊢
    set ct := t.compile (base + 1)
    set ce := e.compile (base + 2 + ct.length)
    have hout' : ∃ fuel, run prog fuel (base + 2 + ct.length + ce.length) st2 = some out := by
      rcases hout with ⟨fl, hfl⟩; refine ⟨fl, ?_⟩; convert hfl using 2; simp [Prog.compile, ct,
        ce]; omega
    clear hout; rename' hout' => hout
    have h0 : prog[base]? = some (.ifLE a b (base + 1) (base + 2 + ct.length)) := by
      simpa using hsl 0 (by simp)
    have hslt : SliceAt prog (base + 1) ct := by
      have hsl' : SliceAt prog base
          ([Op.ifLE a b (base + 1) (base + 2 + ct.length)] ++ ct ++
            ([Op.jump (base + 2 + ct.length + ce.length)] ++ ce)) := by
        simpa [List.append_assoc] using hsl
      exact sliceAt_sub hsl'
    have hjmp : prog[base + 1 + ct.length]? =
        some (.jump (base + 2 + ct.length + ce.length)) := by
      have h1 := hsl (1 + ct.length) (by simp; omega)
      rw [← Nat.add_assoc] at h1; rw [h1]; congr 1
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_singleton]
    obtain ⟨fuel, hf⟩ := ht.1 prog (base + 1) hslt out (reach_step_jump hjmp out hout)
    exact ⟨fuel + 1, by simp [run, h0, ha, hb, hle, hf]⟩
  · simp only [Prog.writes, Bool.or_eq_false_iff] at hs
    exact ht.2 s hs.1

lemma safeExec_ifLE_false {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hnle : ¬ x ≤ y)
    (he : SafeExec e st1 st2) :
    SafeExec (.ifLE a b t e) st1 st2 := by
  refine ⟨fun prog base hsl out hout => ?_, fun s hs => ?_⟩
  · dsimp only [Prog.compile] at hsl ⊢
    set ct := t.compile (base + 1)
    set ce := e.compile (base + 2 + ct.length)
    have hout' : ∃ fuel, run prog fuel (base + 2 + ct.length + ce.length) st2 = some out := by
      rcases hout with ⟨fl, hfl⟩; refine ⟨fl, ?_⟩; convert hfl using 2; simp [Prog.compile, ct,
        ce]; omega
    clear hout; rename' hout' => hout
    have h0 : prog[base]? = some (.ifLE a b (base + 1) (base + 2 + ct.length)) := by
      simpa using hsl 0 (by simp)
    have hsle : SliceAt prog (base + 2 + ct.length) ce := by
      intro i hi
      have h1 := hsl (2 + ct.length + i) (by simp; omega)
      have had : base + (2 + ct.length + i) = base + 2 + ct.length + i := by
        omega
      rw [had] at h1; rw [h1]; congr 1
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    have hlen2 : base + 2 + ct.length + ce.length = (base + 2 + ct.length) + ce.length := rfl
    obtain ⟨fuel, hf⟩ := he.1 prog (base + 2 + ct.length) hsle out (hlen2 ▸ hout)
    exact ⟨fuel + 1, by simp [run, h0, ha, hb, hnle, hf]⟩
  · simp only [Prog.writes, Bool.or_eq_false_iff] at hs
    exact he.2 s hs.2

lemma safeExec_whileLE_false {a b : ℕ} {body : Prog} {x y : ℝ} {st : Stacks}
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) (hnle : ¬ x ≤ y) :
    SafeExec (.whileLE a b body) st st := by
  refine ⟨fun prog base hsl out ⟨fuel, hf⟩ => ?_, fun _ _ => rfl⟩
  dsimp only [Prog.compile] at hsl hf
  set cb := body.compile (base + 1)
  have hf' : run prog fuel (base + 2 + cb.length) st = some out := by
    convert hf using 2; simp [cb]; omega
  clear hf; rename' hf' => hf
  have h0 : prog[base]? = some (.ifLE a b (base + 1) (base + 2 + cb.length)) := by
    simpa using hsl 0 (by simp)
  exact ⟨fuel + 1, by simp [run, h0, ha, hb, hnle, hf]⟩

lemma safeExec_whileLE_step {a b : ℕ} {body : Prog} {x y : ℝ} {st1 st2 st3 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hle : x ≤ y)
    (hbody : SafeExec body st1 st2) (hrest : SafeExec (.whileLE a b body) st2 st3) :
    SafeExec (.whileLE a b body) st1 st3 := by
  refine ⟨fun prog base hsl out hout => ?_, fun s hs => ?_⟩
  · have hrec := hrest.1 prog base hsl out hout
    dsimp only [Prog.compile] at hsl
    set cb := body.compile (base + 1)
    have h0 : prog[base]? = some (.ifLE a b (base + 1) (base + 2 + cb.length)) := by
      simpa using hsl 0 (by simp)
    have hslb : SliceAt prog (base + 1) cb := sliceAt_sub hsl
    have hjmp : prog[base + 1 + cb.length]? = some (.jump base) := by
      have h1 := hsl (1 + cb.length) (by simp; omega)
      rw [← Nat.add_assoc] at h1
      rw [h1]; congr 1
      rw [List.getElem_append_right (by simp), List.getElem_singleton]
    obtain ⟨fuel, hf⟩ := hbody.1 prog (base + 1) hslb out (reach_step_jump hjmp out hrec)
    exact ⟨fuel + 1, by simp [run, h0, ha, hb, hle, hf]⟩
  · exact (hrest.2 s hs).trans (hbody.2 s hs)

def ifLt (a b : ℕ) (t e : Prog) : Prog := .ifLE b a e t
def ifEq (a b : ℕ) (t e : Prog) : Prog := .ifLE a b (.ifLE b a t e) e

lemma safeExec_ifLt_true {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hlt : x < y)
    (ht : SafeExec t st1 st2) : SafeExec (ifLt a b t e) st1 st2 :=
  safeExec_ifLE_false hb ha (not_le.mpr hlt) ht

lemma safeExec_ifLt_false {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hge : y ≤ x)
    (he : SafeExec e st1 st2) : SafeExec (ifLt a b t e) st1 st2 :=
  safeExec_ifLE_true hb ha hge he

lemma safeExec_ifEq_true {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (heq : x = y)
    (ht : SafeExec t st1 st2) : SafeExec (ifEq a b t e) st1 st2 :=
  safeExec_ifLE_true ha hb heq.le (safeExec_ifLE_true hb ha heq.ge ht)

lemma safeExec_ifEq_false {a b : ℕ} {t e : Prog} {x y : ℝ} {st1 st2 : Stacks}
    (ha : (st1 a).head? = some x) (hb : (st1 b).head? = some y) (hne : x ≠ y)
    (he : SafeExec e st1 st2) : SafeExec (ifEq a b t e) st1 st2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact safeExec_ifLE_true ha hb hlt.le (safeExec_ifLE_false hb ha (not_le.mpr hlt) he)
  · exact safeExec_ifLE_false ha hb (not_le.mpr hgt) he

def IsReg (st : Stacks) (r : ℕ) : Prop := (st r).length = 1

def ConstOK (st : Stacks) : Prop :=
  st 1 = [0] ∧ st 2 = [1] ∧ st 3 = [1 / 2] ∧ st 4 = [-1] ∧
  st 5 = [2] ∧ st 6 = [3] ∧ st 7 = [4] ∧ st 8 = [] ∧ IsReg st 9

lemma isReg_singleton (x : ℝ) : ([x] : List ℝ).length = 1 := rfl

lemma isReg_head {st : Stacks} {r : ℕ} (h : IsReg st r) : ∃ x, st r = [x] := by
  rcases hr : st r with _ | ⟨x, _ | _⟩
  · simp [IsReg, hr] at h
  · exact ⟨x, rfl⟩
  · simp [IsReg, hr] at h

lemma constOK_update {st : Stacks} {r : ℕ} {v : List ℝ} (hc : ConstOK st)
    (hr : r = 0 ∨ 9 < r ∨ (r = 9 ∧ v.length = 1)) :
    ConstOK (Function.update st r v) := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hup : ∀ {k : ℕ} (_ : k = 0 ∨ 9 < k), ConstOK (Function.update st k v) := fun {k} hk =>
    ⟨by rwa [Function.update_of_ne (by omega : 1 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 2 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 3 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 4 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 5 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 6 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 7 ≠ _)],
     by rwa [Function.update_of_ne (by omega : 8 ≠ _)],
     by unfold IsReg; rwa [Function.update_of_ne (by omega : 9 ≠ k)]⟩
  rcases hr with rfl | hgt | ⟨rfl, hv⟩
  · exact hup (Or.inl rfl)
  · exact hup (Or.inr hgt)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Function.update_of_ne (by omega : 1 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 2 ≠ 9)]
    · rwa [Function.update_of_ne (by omega : 3 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 4 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 5 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 6 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 7 ≠ 9)]
    · simpa [Function.update_of_ne (by omega : 8 ≠ 9)]
    · simpa [IsReg]

def setQ (r : ℕ) (q : ℚ) : Prog := Prog.seq (.raw (.pop r)) (.raw (.push r q))
def setCopy (r a : ℕ) : Prog :=
  Prog.seq (.raw (.copy a 8))
  (Prog.seq (.raw (.pop r))
  (Prog.seq (.raw (.copy 8 r))
  (.raw (.pop 8))))
def setAdd (r a b : ℕ) : Prog :=
  Prog.seq (.raw (.add a b 8))
  (Prog.seq (.raw (.pop r))
  (Prog.seq (.raw (.copy 8 r))
  (.raw (.pop 8))))
def setSub (r a b : ℕ) : Prog :=
  Prog.seq (.raw (.sub a b 8))
  (Prog.seq (.raw (.pop r))
  (Prog.seq (.raw (.copy 8 r))
  (.raw (.pop 8))))
def setMul (r a b : ℕ) : Prog :=
  Prog.seq (.raw (.mul a b 8))
  (Prog.seq (.raw (.pop r))
  (Prog.seq (.raw (.copy 8 r))
  (.raw (.pop 8))))
def setDiv (r a b : ℕ) : Prog :=
  Prog.seq (.raw (.div a b 8))
  (Prog.seq (.raw (.pop r))
  (Prog.seq (.raw (.copy 8 r))
  (.raw (.pop 8))))
def incReg (r : ℕ) : Prog := setAdd r r 2
def decReg (r : ℕ) : Prog := setSub r r 2

lemma finish_tmp_update {r : ℕ} {old val : ℝ} {st : Stacks}
    (htmp : st 8 = []) (hr : st r = [old]) (hne : r ≠ 8) :
    let st1 := put st 8 val
    let st2 := Function.update st1 r []
    let st3 := put st2 r val
    let st4 := Function.update st3 8 []
    SafeExec (Prog.seq (.raw (.pop r)) (Prog.seq (.raw (.copy 8 r)) (.raw (.pop 8)))) st1 st4 ∧
      st4 = Function.update st r [val] := by
  intro st1 st2 st3 st4
  have hr1 : st1 r = [old] := by
    simp [st1, put, Function.update_of_ne hne, hr]
  have ht2 : st2 8 = [val] := by
    simp [st2, st1, put, htmp, Function.update_of_ne hne.symm]
  have hr2 : st2 r = [] := by
    simp [st2]
  have ht3 : st3 8 = [val] := by
    simp [st3, put, ht2, Function.update_of_ne hne.symm]
  have h1 := safeExec_pop hr1
  have h2 := safeExec_copy (a := 8) (d := r) (x := val) (st := st2) (by simp [ht2])
  have h3 := safeExec_pop (d := 8) (x := val) (xs := []) (st := st3) ht3
  refine ⟨safeExec_seq h1 (safeExec_seq h2 h3), ?_⟩
  funext s
  by_cases hs1 : s = 8
  · subst hs1; simp [st4, Function.update_of_ne hne.symm, htmp]
  · by_cases hs2 : s = r
    · subst hs2; simp [st4, st3, put, hr2, Function.update_of_ne hne]
    · simp [st4, st3, st2, st1, put, hs1, hs2]

lemma safeExec_setQ {r : ℕ} (q : ℚ) {st : Stacks} (hr : IsReg st r) :
    SafeExec (setQ r q) st (Function.update st r [(q : ℝ)]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  have h1 := safeExec_pop hold
  have h2 := safeExec_push r q (Function.update st r [])
  have heq : put (Function.update st r []) r (q : ℝ) = Function.update st r [(q : ℝ)] := by
    funext s; by_cases hs : s = r <;> simp [put, hs]
  exact heq ▸ safeExec_seq h1 h2

lemma safeExec_setCopy {r a : ℕ} {x : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : IsReg st r) (hne : r ≠ 8) (ha : (st a).head? = some x) :
    SafeExec (setCopy r a) st (Function.update st r [x]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  obtain ⟨hrest, heq⟩ := finish_tmp_update hc.2.2.2.2.2.2.2.1 hold hne (val := x)
  exact heq ▸ safeExec_seq (safeExec_copy ha) hrest

lemma safeExec_setAdd {r a b : ℕ} {x y : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : IsReg st r) (hne : r ≠ 8)
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (setAdd r a b) st (Function.update st r [x + y]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  obtain ⟨hrest, heq⟩ := finish_tmp_update hc.2.2.2.2.2.2.2.1 hold hne (val := x + y)
  exact heq ▸ safeExec_seq (safeExec_add ha hb) hrest

lemma safeExec_setSub {r a b : ℕ} {x y : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : IsReg st r) (hne : r ≠ 8)
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (setSub r a b) st (Function.update st r [x - y]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  obtain ⟨hrest, heq⟩ := finish_tmp_update hc.2.2.2.2.2.2.2.1 hold hne (val := x - y)
  exact heq ▸ safeExec_seq (safeExec_sub ha hb) hrest

lemma safeExec_setMul {r a b : ℕ} {x y : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : IsReg st r) (hne : r ≠ 8)
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) :
    SafeExec (setMul r a b) st (Function.update st r [x * y]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  obtain ⟨hrest, heq⟩ := finish_tmp_update hc.2.2.2.2.2.2.2.1 hold hne (val := x * y)
  exact heq ▸ safeExec_seq (safeExec_mul ha hb) hrest

lemma safeExec_setDiv {r a b : ℕ} {x y : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : IsReg st r) (hne : r ≠ 8)
    (ha : (st a).head? = some x) (hb : (st b).head? = some y) (hy : y ≠ 0) :
    SafeExec (setDiv r a b) st (Function.update st r [x / y]) := by
  obtain ⟨old, hold⟩ := isReg_head hr
  obtain ⟨hrest, heq⟩ := finish_tmp_update hc.2.2.2.2.2.2.2.1 hold hne (val := x / y)
  exact heq ▸ safeExec_seq (safeExec_div ha hb hy) hrest

lemma safeExec_incReg {r : ℕ} {x : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : st r = [x]) (hne : r ≠ 8) :
    SafeExec (incReg r) st (Function.update st r [x + 1]) :=
  safeExec_setAdd hc (by simp [IsReg, hr]) hne (by simp [hr]) (by simp [hc.2.1])

lemma safeExec_decReg {r : ℕ} {x : ℝ} {st : Stacks}
    (hc : ConstOK st) (hr : st r = [x]) (hne : r ≠ 8) :
    SafeExec (decReg r) st (Function.update st r [x - 1]) :=
  safeExec_setSub hc (by simp [IsReg, hr]) hne (by simp [hr]) (by simp [hc.2.1])

def forNat (idx lim : ℕ) (body : Prog) : Prog :=
  Prog.seq (setQ idx 1)
  (Prog.seq (.whileLE idx lim (Prog.seq (decReg idx) (Prog.seq body (Prog.seq (incReg idx)
    (incReg idx)))))
  (decReg idx))

lemma safeExec_forNat {idx lim : ℕ} {body : Prog} (n : ℕ) (P : ℕ → Stacks → Prop) {st0 : Stacks}
    (hidx : idx = 9 ∨ 9 < idx) (hlim : 9 < lim) (hne : idx ≠ lim)
    (hwlim : body.writes lim = false)
    (hc0 : ConstOK st0) (hidx0 : IsReg st0 idx) (hlim0 : st0 lim = [(n : ℝ)])
    (hP0 : P 0 st0)
    (hP_idx : ∀ t st (v : ℝ), P t st → P t (Function.update st idx [v]))
    (hstep : ∀ t < n, ∀ st, ConstOK st → st idx = [(t : ℝ)] → st lim = [(n : ℝ)] → P t st →
      ∃ st', SafeExec body st st' ∧ ConstOK st' ∧ st' idx = [(t : ℝ)] ∧ P (t + 1) st') :
    ∃ stf, SafeExec (forNat idx lim body) st0 stf ∧ ConstOK stf ∧
      stf idx = [(n : ℝ)] ∧ stf lim = [(n : ℝ)] ∧ P n stf := by
  have hidx_tmp : idx ≠ 8 := by
    omega
  have hcu : ∀ {st : Stacks} (hc : ConstOK st) (v : ℝ),
      ConstOK (Function.update st idx [v]) := fun hc v => by
    apply constOK_update hc
    rcases hidx with rfl | h
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl h)
  have hloop : ∀ k, k ≤ n → ∀ st, ConstOK st → st idx = [((n - k : ℕ) : ℝ) + 1] →
      st lim = [(n : ℝ)] → P (n - k) st →
      ∃ stf, SafeExec (.whileLE idx lim (Prog.seq (decReg idx) (Prog.seq body (Prog.seq
        (incReg idx) (incReg idx))))) st stf ∧
        ConstOK stf ∧ stf idx = [(n : ℝ) + 1] ∧ stf lim = [(n : ℝ)] ∧ P n stf := by
    intro k
    induction k with
    | zero =>
      intro _ st hc hi hl hp
      simp only [Nat.sub_zero] at hi hp
      refine ⟨st, safeExec_whileLE_false (x := (n : ℝ) + 1) (y :=
        (n : ℝ)) (by simp [hi]) (by simp [hl]) (by linarith),
        hc, hi, hl, hp⟩
    | succ k ih =>
      intro hk st hc hi hl hp
      set t := n - (k + 1)
      have htn : t < n := by
        omega
      have hle : ((t : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt htn
      have hdec := safeExec_decReg hc hi hidx_tmp
      have heq_sub : ((t : ℝ) + 1) - 1 = (t : ℝ) := by
        ring
      rw [heq_sub] at hdec
      set st1 := Function.update st idx [(t : ℝ)]
      have hc1 : ConstOK st1 := hcu hc _
      have hl1 : st1 lim = [(n : ℝ)] := by
        simp [st1, Function.update_of_ne hne.symm, hl]
      obtain ⟨st2, hb, hc2, hi2, hp2⟩ :=
        hstep t htn st1 hc1 (by simp [st1]) hl1 (hP_idx t st _ hp)
      have hl2 : st2 lim = [(n : ℝ)] := (hb.2 lim hwlim).trans hl1
      have hinc1 := safeExec_incReg hc2 hi2 hidx_tmp
      set st3 := Function.update st2 idx [(t : ℝ) + 1]
      have hc3 : ConstOK st3 := hcu hc2 _
      have hinc2 := safeExec_incReg hc3 (by simp [st3] : st3 idx = [(t : ℝ) + 1]) hidx_tmp
      set st4 := Function.update st3 idx [((t : ℝ) + 1) + 1]
      have hc4 : ConstOK st4 := hcu hc3 _
      have hnk : n - k = t + 1 := by
        omega
      have hi4 : st4 idx = [((n - k : ℕ) : ℝ) + 1] := by
        simp [st4, hnk, Nat.cast_add, Nat.cast_one]
      have hl4 : st4 lim = [(n : ℝ)] := by
        simp [st4, st3, Function.update_of_ne hne.symm, hl2]
      have hp4 : P (n - k) st4 := by
        rw [hnk]
        exact hP_idx (t + 1) st3 _ (hP_idx (t + 1) st2 _ hp2)
      have hbody := safeExec_seq hdec (safeExec_seq hb (safeExec_seq hinc1 hinc2))
      obtain ⟨stf, hw, hcf, hif, hlf, hpf⟩ := ih (by omega) st4 hc4 hi4 hl4 hp4
      exact ⟨stf, safeExec_whileLE_step (by simp [hi]) (by simp [hl]) hle hbody hw,
        hcf, hif, hlf, hpf⟩
  have hinit : SafeExec (setQ idx 1) st0 (Function.update st0 idx [(1 : ℝ)]) :=
    by simpa using safeExec_setQ (r := idx) 1 hidx0
  set sti := Function.update st0 idx [(1 : ℝ)]
  have hci : ConstOK sti := hcu hc0 _
  have hii : sti idx = [((n - n : ℕ) : ℝ) + 1] := by
    simp [sti]
  have hli : sti lim = [(n : ℝ)] := by
    simp [sti, Function.update_of_ne hne.symm, hlim0]
  have hpi : P (n - n) sti := by
    simpa only [Nat.sub_self] using hP_idx 0 st0 _ hP0
  obtain ⟨stm, hw, hcm, him, hlm, hpm⟩ := hloop n le_rfl sti hci hii hli hpi
  have hfin := safeExec_decReg hcm him hidx_tmp
  have hsub : ((n : ℝ) + 1) - 1 = (n : ℝ) := by
    ring
  rw [hsub] at hfin
  refine ⟨Function.update stm idx [(n : ℝ)],
    safeExec_seq hinit (safeExec_seq hw hfin), hcu hcm _,
    by simp, by simp [Function.update_of_ne hne.symm, hlm], hP_idx n stm _ hpm⟩

def revMove (src dst cnt : ℕ) : Prog :=
  forNat 9 cnt (Prog.seq (.raw (.copy src dst)) (.raw (.pop src)))

def moveKeep (src dst cnt : ℕ) : Prog :=
  Prog.seq (revMove src 55 cnt)
  (revMove 55 dst cnt)

def clearN (src cnt : ℕ) : Prog :=
  forNat 9 cnt (.raw (.pop src))

def pushZeros (dst cnt : ℕ) : Prog :=
  forNat 9 cnt (.raw (.push dst 0))

def readAt (arr idx dst : ℕ) : Prog :=
  Prog.seq (revMove arr 55 idx)
  (Prog.seq (setCopy dst arr)
  (revMove 55 arr idx))

def writeAt (arr idx val : ℕ) : Prog :=
  Prog.seq (revMove arr 55 idx)
  (Prog.seq (.raw (.pop arr))
  (Prog.seq (.raw (.copy val arr))
  (revMove 55 arr idx)))

lemma safeExec_revMove {src dst cnt : ℕ} {pre rest dst0 : List ℝ} {st0 : Stacks}
    (hsrc : src = 0 ∨ 9 < src) (hdst : dst = 0 ∨ 9 < dst) (hcnt : 9 < cnt)
    (hsd : src ≠ dst) (hsc : src ≠ cnt) (hdc : dst ≠ cnt)
    (hc0 : ConstOK st0) (hsrc0 : st0 src = pre ++ rest) (hdst0 : st0 dst = dst0)
    (hcnt0 : st0 cnt = [(pre.length : ℝ)]) :
    ∃ stf, SafeExec (revMove src dst cnt) st0 stf ∧ ConstOK stf ∧
      stf src = rest ∧ stf dst = pre.reverse ++ dst0 := by
  have hwl : (Prog.seq (Prog.raw (.copy src dst)) (.raw (.pop src))).writes cnt = false := by
    simp [Prog.writes, opWrites, hsc, hdc]
  let P (t : ℕ) (st : Stacks) : Prop :=
    st src = pre.drop t ++ rest ∧ st dst = (pre.take t).reverse ++ dst0
  obtain ⟨stf, hex, hcf, _, _, hp⟩ := safeExec_forNat (idx := 9) (lim := cnt)
    pre.length P (Or.inl rfl) hcnt (by omega) hwl hc0 hc0.2.2.2.2.2.2.2.2 hcnt0
    ⟨by simpa using hsrc0, by simpa using hdst0⟩
    (fun t st v ⟨h1, h2⟩ =>
      ⟨by simpa [Function.update_of_ne (by rcases hsrc with rfl | h <;> omega : src ≠ 9)]
        using h1,
       by simpa [Function.update_of_ne (by rcases hdst with rfl | h <;> omega : dst ≠ 9)]
         using h2⟩)
    (fun t htn st hc hi _ ⟨hs1, hs2⟩ => by
      have hdrop : pre.drop t = pre[t] :: pre.drop (t + 1) := List.drop_eq_getElem_cons htn
      rw [hdrop, List.cons_append] at hs1
      have h1 := safeExec_copy (a := src) (d := dst) (x := pre[t]) (st := st) (by simp [hs1])
      set st1 := put st dst pre[t]
      have hs1' : st1 src = pre[t] :: (pre.drop (t + 1) ++ rest) := by
        simp [st1, put, Function.update_of_ne hsd, hs1]
      have h2 := safeExec_pop hs1'
      set st2 := Function.update st1 src (pre.drop (t + 1) ++ rest)
      have hc1 : ConstOK st1 := constOK_update hc (by rcases hdst with rfl | h <;> omega)
      have hc2 : ConstOK st2 := constOK_update hc1 (by rcases hsrc with rfl | h <;> omega)
      have hi2 : st2 9 = [(t : ℝ)] := by
        simp [st2, st1, put,
          Function.update_of_ne (by rcases hsrc with rfl | h <;> omega : 9 ≠ src),
          Function.update_of_ne (by rcases hdst with rfl | h <;> omega : 9 ≠ dst), hi]
      have htake : (pre.take (t + 1)).reverse = pre[t] :: (pre.take t).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem htn, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hd2 : st2 dst = (pre.take (t + 1)).reverse ++ dst0 := by
        simp [st2, st1, put, Function.update_of_ne hsd.symm, hs2, htake]
      exact ⟨st2, safeExec_seq h1 h2, hc2, hi2, by simp [st2], hd2⟩)
  exact ⟨stf, hex, hcf, by simpa using hp.1, by simpa using hp.2⟩

lemma revMove_writes_false {src dst cnt r : ℕ} (h1 : src ≠ r) (h2 : dst ≠ r)
    (h3 : 9 ≠ r) (h4 : 8 ≠ r) : (revMove src dst cnt).writes r = false := by
  simp [revMove, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes, opWrites,
    h1, h2, h3, h4]

lemma safeExec_moveKeep {src dst cnt : ℕ} {pre rest dst0 : List ℝ} {st0 : Stacks}
    (hsrc : (src = 0 ∨ 9 < src) ∧ src ≠ 55)
    (hdst : (dst = 0 ∨ 9 < dst) ∧ dst ≠ 55)
    (hcnt : 9 < cnt ∧ cnt ≠ 55)
    (hsd : src ≠ dst) (hsc : src ≠ cnt) (hdc : dst ≠ cnt)
    (hc0 : ConstOK st0) (hrev0 : st0 55 = [])
    (hsrc0 : st0 src = pre ++ rest) (hdst0 : st0 dst = dst0)
    (hcnt0 : st0 cnt = [(pre.length : ℝ)]) :
    ∃ stf, SafeExec (moveKeep src dst cnt) st0 stf ∧ ConstOK stf ∧ stf 55 = [] ∧
      stf src = rest ∧ stf dst = pre ++ dst0 := by
  obtain ⟨st1, h1, hc1, hs1, hr1⟩ := safeExec_revMove hsrc.1 (Or.inr (by omega)) hcnt.1
    hsrc.2 hsc hcnt.2.symm hc0 hsrc0 hrev0 hcnt0
  rw [List.append_nil] at hr1
  have hcnt1 : st1 cnt = [(pre.reverse.length : ℝ)] := by
    rw [List.length_reverse]
    refine (h1.2 cnt ?_).trans hcnt0
    exact revMove_writes_false hsc hcnt.2.symm (by omega) (by omega)
  have hdst1 : st1 dst = dst0 := by
    refine (h1.2 dst ?_).trans hdst0
    simp [revMove, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes, opWrites,
      hsd, hdst.2.symm, (by rcases hdst with rfl | h <;> omega : 9 ≠ dst),
        (by rcases hdst.1 with rfl | h <;> omega : 8 ≠ dst)]
  obtain ⟨st2, h2, hc2, hr2, hd2⟩ := safeExec_revMove (src := 55) (dst := dst) (cnt := cnt)
    (pre := pre.reverse) (rest := []) (Or.inr (by omega)) hdst.1 hcnt.1
    hdst.2.symm hcnt.2.symm hdc hc1 (by simp [hr1]) hdst1 hcnt1
  rw [List.reverse_reverse] at hd2
  have hs2 : st2 src = rest := by
    refine (h2.2 src ?_).trans hs1
    simp [revMove, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes, opWrites,
      hsd.symm, hsrc.2.symm, (by rcases hsrc with rfl | h <;> omega : 9 ≠ src),
        (by rcases hsrc.1 with rfl | h <;> omega : 8 ≠ src)]
  exact ⟨st2, safeExec_seq h1 h2, hc2, hr2, hs2, hd2⟩

def isScalar (r : ℕ) : Bool :=
  (10 ≤ r && r ≤ 54) &&
    !(r == 12 || r == 17 || r == 18 || r == 19 || r == 35 || r == 37 ||
      r == 39 || r == 41 || r == 43 || r == 44 || r == 45 ||
      r == 46 || r == 47)

def isArr (s : ℕ) : Bool :=
  s == 0 || s == 12 || s == 17 || s == 18 || s == 19 || s == 35 ||
  s == 37 || s == 39 || s == 41 || s == 43 || s == 44 ||
  s == 45 || s == 46 || s == 47

lemma isArr_bounds {s : ℕ} (h : isArr s = true) :
    (s = 0 ∨ 9 < s) ∧ s ≠ 55 ∧ isScalar s = false := by
  simp only [isArr, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> simp [isScalar]

lemma isScalar_bounds {r : ℕ} (h : isScalar r = true) :
    9 < r ∧ r ≠ 55 ∧ r ≠ 8 ∧ r ≠ 9 ∧ isArr r = false := by
  have h1 : 9 < r := by
    by_contra hle
    have hf : isScalar r = false :=
      match r, Nat.not_lt.mp hle with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
      | _ + 10, h' => absurd h' (by omega)
    rw [hf] at h; cases h
  have h2 : r ≠ 55 := fun e => by subst e; cases h
  have h3 : r ≠ 8 := fun e => by subst e; cases h
  have h4 : r ≠ 9 := fun e => by subst e; cases h
  have h5 : isArr r = false := by
    cases ha : isArr r
    · rfl
    · simp only [isArr, Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha with
        (((((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;>
        cases h
  exact ⟨h1, h2, h3, h4, h5⟩

def MOK (st : Stacks) : Prop :=
  ConstOK st ∧ st 55 = [] ∧ ∀ r, isScalar r = true → IsReg st r

lemma mok_reg {st : Stacks} (hm : MOK st) {r : ℕ} (hr : isScalar r = true) : IsReg st r :=
  hm.2.2 r hr

lemma mok_upd_reg {st : Stacks} (hm : MOK st) {r : ℕ} (hr : isScalar r = true) (v : ℝ) :
    MOK (Function.update st r [v]) := by
  obtain ⟨h1, h2, _, _, _⟩ := isScalar_bounds hr
  refine ⟨constOK_update hm.1 (Or.inr (Or.inl h1)),
    by simp [Function.update_of_ne h2.symm, hm.2.1], fun s hs => ?_⟩
  by_cases heq : s = r
  · subst heq; simp [IsReg]
  · simpa [IsReg, Function.update_of_ne heq] using hm.2.2 s hs

lemma mok_upd_arr {st : Stacks} (hm : MOK st) {a : ℕ} (ha : isArr a = true) (l : List ℝ) :
    MOK (Function.update st a l) := by
  obtain ⟨h1, h2, h3⟩ := isArr_bounds ha
  refine ⟨constOK_update hm.1 (by
    rcases h1 with rfl | h; exact Or.inl rfl;
    exact Or.inr (Or.inl h)),
    by simp [Function.update_of_ne h2.symm, hm.2.1], fun s hs => ?_⟩
  have hne : s ≠ a := fun e => by rw [e, h3] at hs; cases hs
  simpa [IsReg, Function.update_of_ne hne] using hm.2.2 s hs

lemma mok_of_revMove {p : Prog} {st0 stf : Stacks} (hex : SafeExec p st0 stf)
    (hcf : ConstOK stf) (hrev : stf 55 = []) (hm0 : MOK st0)
    (hpres : ∀ r, isScalar r = true → p.writes r = false) : MOK stf :=
  ⟨hcf, hrev, fun r hr => by unfold IsReg; rw [hex.2 r (hpres r hr)]; exact hm0.2.2 r hr⟩

lemma moveKeep_mok {src dst cnt : ℕ} {pre rest dst0 : List ℝ} {st0 : Stacks}
    (hsrc : isArr src = true) (hdst : isArr dst = true) (hcnt : isScalar cnt = true)
    (hsd : src ≠ dst)
    (hm0 : MOK st0) (hsrc0 : st0 src = pre ++ rest) (hdst0 : st0 dst = dst0)
    (hcnt0 : st0 cnt = [(pre.length : ℝ)]) :
    ∃ stf, SafeExec (moveKeep src dst cnt) st0 stf ∧ MOK stf ∧
      stf src = rest ∧ stf dst = pre ++ dst0 := by
  have bs := isArr_bounds hsrc
  have bd := isArr_bounds hdst
  have bc := isScalar_bounds hcnt
  have hsc : src ≠ cnt := fun e => by rw [e, bc.2.2.2.2] at hsrc; cases hsrc
  have hdc : dst ≠ cnt := fun e => by rw [e, bc.2.2.2.2] at hdst; cases hdst
  obtain ⟨stf, hex, hcf, hrev, hs, hd⟩ := safeExec_moveKeep ⟨bs.1, bs.2.1⟩ ⟨bd.1, bd.2.1⟩
    ⟨bc.1, bc.2.1⟩ hsd hsc hdc hm0.1 hm0.2.1 hsrc0 hdst0 hcnt0
  refine ⟨stf, hex, mok_of_revMove hex hcf hrev hm0 fun r hr => ?_, hs, hd⟩
  have br := isScalar_bounds hr
  have hsr : src ≠ r := fun e => by rw [← e, bs.2.2] at hr; cases hr
  have hdr : dst ≠ r := fun e => by rw [← e, bd.2.2] at hr; cases hr
  simp [moveKeep, Prog.writes,
    revMove_writes_false hsr br.2.1.symm br.2.2.2.1.symm br.2.2.1.symm,
    revMove_writes_false br.2.1.symm hdr br.2.2.2.1.symm br.2.2.1.symm]

lemma clearN_mok {src cnt : ℕ} {pre rest : List ℝ} {st0 : Stacks}
    (hsrc : isArr src = true) (hcnt : isScalar cnt = true)
    (hm0 : MOK st0) (hsrc0 : st0 src = pre ++ rest) (hcnt0 : st0 cnt = [(pre.length : ℝ)]) :
    ∃ stf, SafeExec (clearN src cnt) st0 stf ∧ MOK stf ∧ stf src = rest := by
  have bs := isArr_bounds hsrc
  have bc := isScalar_bounds hcnt
  have hsc : src ≠ cnt := fun e => by rw [e, bc.2.2.2.2] at hsrc; cases hsrc
  have hwl : (Prog.raw (.pop src)).writes cnt = false := by
    simp [Prog.writes, opWrites, hsc]
  obtain ⟨stf, hex, hcf, _, _, hp⟩ := safeExec_forNat (idx := 9) (lim := cnt)
    pre.length (fun t st => MOK st ∧ st src = pre.drop t ++ rest)
    (Or.inl rfl) bc.1 (by omega) hwl hm0.1 hm0.1.2.2.2.2.2.2.2.2 hcnt0
    ⟨hm0, by simpa using hsrc0⟩
    (fun _ st v ⟨hm, hs⟩ =>
      ⟨⟨constOK_update hm.1 (Or.inr (Or.inr ⟨rfl, isReg_singleton v⟩)),
        by simp [hm.2.1],
        fun r hr => by
          unfold IsReg; rw [Function.update_of_ne (isScalar_bounds hr).2.2.2.1];
                        exact hm.2.2 r hr⟩,
       by rwa [Function.update_of_ne (by rcases bs.1 with rfl | h <;> omega : src ≠ 9)]⟩)
    (fun t htn st _ hi _ ⟨hm, hs⟩ => by
      rw [List.drop_eq_getElem_cons htn, List.cons_append] at hs
      have hp := safeExec_pop hs
      have hm' := mok_upd_arr hm hsrc (pre.drop (t + 1) ++ rest)
      have hi' : Function.update st src (pre.drop (t + 1) ++ rest) 9 = [(t : ℝ)] := by
        simp [Function.update_of_ne (by rcases bs.1 with rfl | h <;> omega : 9 ≠ src), hi]
      exact ⟨_, hp, hm'.1, hi', hm', by simp⟩)
  exact ⟨stf, hex, hp.1, by simpa using hp.2⟩

lemma pushZeros_mok {dst cnt : ℕ} (n : ℕ) {st0 : Stacks}
    (hdst : isArr dst = true) (hcnt : isScalar cnt = true)
    (hm0 : MOK st0) (hcnt0 : st0 cnt = [(n : ℝ)]) :
    ∃ stf, SafeExec (pushZeros dst cnt) st0 stf ∧ MOK stf ∧
      stf dst = List.replicate n (0 : ℝ) ++ st0 dst := by
  have bd := isArr_bounds hdst
  have bc := isScalar_bounds hcnt
  have hdc : dst ≠ cnt := fun e => by rw [e, bc.2.2.2.2] at hdst; cases hdst
  have hwl : (Prog.raw (.push dst 0)).writes cnt = false := by
    simp [Prog.writes, opWrites, hdc]
  obtain ⟨stf, hex, _, _, _, hp⟩ := safeExec_forNat (idx := 9) (lim := cnt)
    n (fun t st => MOK st ∧ st dst = List.replicate t (0 : ℝ) ++ st0 dst)
    (Or.inl rfl) bc.1 (by omega) hwl hm0.1 hm0.1.2.2.2.2.2.2.2.2 hcnt0
    ⟨hm0, by simp⟩
    (fun _ st v ⟨hm, hd⟩ =>
      ⟨⟨constOK_update hm.1 (Or.inr (Or.inr ⟨rfl, isReg_singleton v⟩)),
        by simp [hm.2.1],
        fun r hr => by
          unfold IsReg; rw [Function.update_of_ne (isScalar_bounds hr).2.2.2.1];
                        exact hm.2.2 r hr⟩,
       by rwa [Function.update_of_ne (by rcases bd.1 with rfl | h <;> omega : dst ≠ 9)]⟩)
    (fun t _ st _ hi _ ⟨hm, hd⟩ => by
      have hp := safeExec_push dst 0 st
      have hm' : MOK (put st dst ((0 : ℚ) : ℝ)) := mok_upd_arr hm hdst _
      have hi' : put st dst ((0 : ℚ) : ℝ) 9 = [(t : ℝ)] := by
        simp [put, Function.update_of_ne (by rcases bd.1 with rfl | h <;> omega : 9 ≠ dst), hi]
      refine ⟨_, hp, hm'.1, hi', hm', ?_⟩
      simp [put, hd, List.replicate_succ])
  exact ⟨stf, hex, hp.1, hp.2⟩

lemma readAt_mok {arr idx dst : ℕ} {l : List ℝ} {i : ℕ} {st0 : Stacks}
    (harr : isArr arr = true) (hidx : isScalar idx = true) (hdst : isScalar dst = true)
    (hid : idx ≠ dst)
    (hm0 : MOK st0) (harr0 : st0 arr = l) (hidx0 : st0 idx = [(i : ℝ)]) (hi : i < l.length) :
    ∃ stf, SafeExec (readAt arr idx dst) st0 stf ∧ MOK stf ∧
      stf dst = [l[i]] ∧ stf arr = l := by
  have ba := isArr_bounds harr
  have bi := isScalar_bounds hidx
  have bd := isScalar_bounds hdst
  have hai : arr ≠ idx := fun e => by rw [e, bi.2.2.2.2] at harr; cases harr
  have had : arr ≠ dst := fun e => by rw [e, bd.2.2.2.2] at harr; cases harr
  have hsplit : l = l.take i ++ (l[i] :: l.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : (l.take i).length = i := List.length_take_of_le hi.le
  obtain ⟨st1, h1, hc1, ha1, hr1⟩ := safeExec_revMove ba.1 (Or.inr (by omega)) bi.1
    ba.2.1 hai bi.2.1.symm hm0.1 (hsplit ▸ harr0) hm0.2.1 (hlen.symm ▸ hidx0)
  rw [List.append_nil] at hr1
  have hdst1 : IsReg st1 dst := by
    unfold IsReg;
      rw [h1.2 dst (revMove_writes_false had bd.2.1.symm bd.2.2.2.1.symm bd.2.2.1.symm)]
    exact hm0.2.2 dst hdst
  have h2 := safeExec_setCopy hc1 hdst1 bd.2.2.1 (a := arr) (x := l[i]) (by simp [ha1])
  set st2 := Function.update st1 dst [l[i]]
  have hc2 : ConstOK st2 := constOK_update hc1 (Or.inr (Or.inl bd.1))
  have hr2 : st2 55 = (l.take i).reverse ++ [] := by
    simp [st2, Function.update_of_ne bd.2.1.symm, hr1]
  have ha2 : st2 arr = l[i] :: l.drop (i + 1) := by
    simp [st2, Function.update_of_ne had, ha1]
  have hidx2 : st2 idx = [((l.take i).reverse.length : ℝ)] := by
    rw [List.length_reverse, hlen]
    simp only [st2, Function.update_of_ne hid]
    exact (h1.2 idx
      (revMove_writes_false hai bi.2.1.symm bi.2.2.2.1.symm bi.2.2.1.symm)).trans hidx0
  obtain ⟨st3, h3, hc3, hr3, ha3⟩ := safeExec_revMove (src := 55) (dst := arr) (cnt := idx)
    (Or.inr (by omega)) ba.1 bi.1 ba.2.1.symm bi.2.1.symm hai hc2 hr2 ha2 hidx2
  rw [List.reverse_reverse, ← hsplit] at ha3
  have hd3 : st3 dst = [l[i]] := by
    rw [h3.2 dst (revMove_writes_false bd.2.1.symm had bd.2.2.2.1.symm bd.2.2.1.symm)]
    simp [st2]
  have hex := safeExec_seq h1 (safeExec_seq h2 h3)
  refine ⟨st3, hex, ⟨hc3, hr3, fun r hr => ?_⟩, hd3, ha3⟩
  by_cases hrd : r = dst
  · subst hrd; simp [IsReg, hd3]
  · have br := isScalar_bounds hr
    have har : arr ≠ r := fun e => by rw [← e, ba.2.2] at hr; cases hr
    have hw : (readAt arr idx dst).writes r = false := by
      have h1w := revMove_writes_false (cnt := idx) har br.2.1.symm br.2.2.2.1.symm br.2.2.1.symm
      have h2w := revMove_writes_false (cnt := idx) br.2.1.symm har br.2.2.2.1.symm br.2.2.1.symm
      simp [readAt, setCopy, Prog.writes, h1w, h2w, opWrites, Ne.symm hrd, br.2.2.1.symm]
    unfold IsReg; rw [hex.2 r hw]; exact hm0.2.2 r hr

lemma writeAt_mok {arr idx val : ℕ} {l : List ℝ} {i : ℕ} {x : ℝ} {st0 : Stacks}
    (harr : isArr arr = true) (hidx : isScalar idx = true)
    (hval : val = 1 ∨ isScalar val = true)
    (hm0 : MOK st0) (harr0 : st0 arr = l) (hidx0 : st0 idx = [(i : ℝ)])
    (hval0 : st0 val = [x]) (hi : i < l.length) :
    ∃ stf, SafeExec (writeAt arr idx val) st0 stf ∧ MOK stf ∧ stf arr = l.set i x := by
  have ba := isArr_bounds harr
  have bi := isScalar_bounds hidx
  have hai : arr ≠ idx := fun e => by rw [e, bi.2.2.2.2] at harr; cases harr
  have hsplit : l = l.take i ++ (l[i] :: l.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : (l.take i).length = i := List.length_take_of_le hi.le
  obtain ⟨st1, h1, hc1, ha1, hr1⟩ := safeExec_revMove ba.1 (Or.inr (by omega)) bi.1
    ba.2.1 hai bi.2.1.symm hm0.1 (hsplit ▸ harr0) hm0.2.1 (hlen.symm ▸ hidx0)
  rw [List.append_nil] at hr1
  have h2 := safeExec_pop ha1
  set st2 := Function.update st1 arr (l.drop (i + 1))
  have hv2 : st2 val = [x] := by
    rcases hval with rfl | hvs
    · have hva : 1 ≠ arr := by
        rcases ba.1 with rfl | h <;> omega
      simp only [st2, Function.update_of_ne hva]
      exact (h1.2 1 (revMove_writes_false hva.symm (by omega) (by omega) (by omega))).trans hval0
    · have bv := isScalar_bounds hvs
      have hva : val ≠ arr := fun e => by rw [e, ba.2.2] at hvs; cases hvs
      simp only [st2, Function.update_of_ne hva]
      exact (h1.2 val (revMove_writes_false hva.symm bv.2.1.symm bv.2.2.2.1.symm
        bv.2.2.1.symm)).trans hval0
  have h3 := safeExec_copy (a := val) (d := arr) (x := x) (st := st2) (by simp [hv2])
  set st3 := put st2 arr x
  have hc3 : ConstOK st3 := constOK_update
    (constOK_update hc1 (by rcases ba.1 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)))
    (by rcases ba.1 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h))
  have hr3 : st3 55 = (l.take i).reverse ++ [] := by
    simp [st3, st2, put, Function.update_of_ne ba.2.1.symm, hr1]
  have ha3 : st3 arr = x :: l.drop (i + 1) := by
    simp [st3, st2, put]
  have hidx3 : st3 idx = [((l.take i).reverse.length : ℝ)] := by
    rw [List.length_reverse, hlen]
    simp only [st3, st2, put, Function.update_of_ne hai.symm]
    exact (h1.2 idx
      (revMove_writes_false hai bi.2.1.symm bi.2.2.2.1.symm bi.2.2.1.symm)).trans hidx0
  obtain ⟨st4, h4, hc4, hr4, ha4⟩ := safeExec_revMove (src := 55) (dst := arr) (cnt := idx)
    (Or.inr (by omega)) ba.1 bi.1 ba.2.1.symm bi.2.1.symm hai hc3 hr3 ha3 hidx3
  rw [List.reverse_reverse] at ha4
  have hset : l.take i ++ (x :: l.drop (i + 1)) = l.set i x :=
    by rw [List.set_eq_take_append_cons_drop, if_pos hi]
  rw [hset] at ha4
  have hex := safeExec_seq h1 (safeExec_seq h2 (safeExec_seq h3 h4))
  refine ⟨st4, hex, mok_of_revMove hex hc4 hr4 hm0 fun r hr => ?_, ha4⟩
  have br := isScalar_bounds hr
  have har : arr ≠ r := fun e => by rw [← e, ba.2.2] at hr; cases hr
  have h1w := revMove_writes_false (cnt := idx) har br.2.1.symm br.2.2.2.1.symm br.2.2.1.symm
  have h2w := revMove_writes_false (cnt := idx) br.2.1.symm har br.2.2.2.1.symm br.2.2.1.symm
  simp [Prog.writes, h1w, h2w, opWrites, har]

lemma forNat_mok {idx lim : ℕ} {body : Prog} (n : ℕ) (P : ℕ → Stacks → Prop) {st0 : Stacks}
    (hidx : isScalar idx = true) (hlim : isScalar lim = true) (hne : idx ≠ lim)
    (hwlim : body.writes lim = false)
    (hm0 : MOK st0) (hlim0 : st0 lim = [(n : ℝ)])
    (hP0 : P 0 st0)
    (hP_idx : ∀ t st (v : ℝ), P t st → P t (Function.update st idx [v]))
    (hstep : ∀ t < n, ∀ st, MOK st → st idx = [(t : ℝ)] → st lim = [(n : ℝ)] → P t st →
      ∃ st', SafeExec body st st' ∧ MOK st' ∧ st' idx = [(t : ℝ)] ∧ P (t + 1) st') :
    ∃ stf, SafeExec (forNat idx lim body) st0 stf ∧ MOK stf ∧
      stf idx = [(n : ℝ)] ∧ stf lim = [(n : ℝ)] ∧ P n stf := by
  have bi := isScalar_bounds hidx
  have bl := isScalar_bounds hlim
  obtain ⟨stf, hex, _, hif, hlf, hpf⟩ := safeExec_forNat n (fun t st => MOK st ∧ P t st)
    (Or.inr bi.1) bl.1 hne hwlim hm0.1 (mok_reg hm0 hidx) hlim0 ⟨hm0, hP0⟩
    (fun t st v ⟨hm, hp⟩ => ⟨mok_upd_reg hm hidx v, hP_idx t st v hp⟩)
    (fun t htn st _ hi hl ⟨hm, hp⟩ => by
      obtain ⟨st', hb, hm', hi', hp'⟩ := hstep t htn st hm hi hl hp
      exact ⟨st', hb, hm'.1, hi', hm', hp'⟩)
  exact ⟨stf, hex, hpf.1, hif, hlf, hpf.2⟩

def natListCast (l : List ℕ) : List ℝ := l.map (fun x : ℕ => (x : ℝ))

def tupleOfIdx (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, q => (q % base) :: tupleOfIdx base len (q / base)

def idxOfTuple (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + base * idxOfTuple base xs

lemma tupleOfIdx_len (base : ℕ) : ∀ len q, (tupleOfIdx base len q).length = len
  | 0, _ => rfl
  | len + 1, q => by simp [tupleOfIdx, tupleOfIdx_len base len]

lemma tupleOfIdx_lt {base : ℕ} (hb : 0 < base) :
    ∀ len q i (hi : i < (tupleOfIdx base len q).length), (tupleOfIdx base len q)[i] < base
  | 0, _, _, hi => nomatch hi
  | _ + 1, q, 0, _ => Nat.mod_lt q hb
  | len + 1, q, i + 1, hi => tupleOfIdx_lt hb len (q / base) i (Nat.lt_of_succ_lt_succ hi)

lemma tupleOfIdx_zero (base : ℕ) : ∀ len, tupleOfIdx base len 0 = List.replicate len 0
  | 0 => rfl
  | len + 1 => by simp [tupleOfIdx, tupleOfIdx_zero base len, List.replicate_succ]

lemma tupleOfIdx_idxOfTuple {base : ℕ} (hb : 0 < base) :
    ∀ l : List ℕ, (∀ i (hi : i < l.length), l[i] < base) →
      idxOfTuple base l < base ^ l.length ∧ tupleOfIdx base l.length (idxOfTuple base l) = l
  | [], _ => ⟨by simp [idxOfTuple], rfl⟩
  | x :: xs, h => by
    have hx : x < base := h 0 (Nat.zero_lt_succ _)
    obtain ⟨hidx, heq⟩ := tupleOfIdx_idxOfTuple hb xs
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨?_, ?_⟩
    · simp only [idxOfTuple, List.length_cons, pow_succ']
      have h1 : idxOfTuple base xs + 1 ≤ base ^ xs.length := Nat.succ_le_of_lt hidx
      have h2 := Nat.mul_le_mul_left base h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · simp only [List.length_cons, tupleOfIdx, idxOfTuple]
      have hm : (x + base * idxOfTuple base xs) % base = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hd : (x + base * idxOfTuple base xs) / base = idxOfTuple base xs := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, zero_add]
      rw [hm, hd, heq]

def stepOdo (base : ℕ) : List ℕ → List ℕ × Bool
  | [] => ([], true)
  | x :: xs =>
    if x + 1 < base then ((x + 1) :: xs, false)
    else (0 :: (stepOdo base xs).1, (stepOdo base xs).2)

lemma stepOdo_tupleOfIdx {base : ℕ} (hb : 0 < base) :
    ∀ len q, q < base ^ len →
      stepOdo base (tupleOfIdx base len q) =
        if q + 1 < base ^ len then (tupleOfIdx base len (q + 1), false)
        else (List.replicate len 0, true)
  | 0, q, hq => by
    have hq0 : q = 0 := by
      simpa using hq
    subst hq0; simp [tupleOfIdx, stepOdo]
  | len + 1, q, hq => by
    rw [pow_succ'] at hq
    have hmod : q % base < base := Nat.mod_lt q hb
    have hdiv : q / base < base ^ len := by
      rw [Nat.div_lt_iff_lt_mul hb]; rwa [Nat.mul_comm]
    have hqeq : base * (q / base) + q % base = q := Nat.div_add_mod q base
    simp only [tupleOfIdx, stepOdo]
    by_cases hlt : q % base + 1 < base
    · have hq1 : q + 1 < base * base ^ len := by
        have h1 : q / base + 1 ≤ base ^ len := Nat.succ_le_of_lt hdiv
        have h2 := Nat.mul_le_mul_left base h1
        rw [Nat.mul_add, Nat.mul_one] at h2; omega
      have h1e : q + 1 = (q % base + 1) + base * (q / base) := by
        omega
      have hm1 : (q + 1) % base = q % base + 1 := by
        rw [h1e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hd1 : (q + 1) / base = q / base := by
        rw [h1e, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, zero_add]
      rw [pow_succ', if_pos hlt, if_pos hq1, hm1, hd1]
    · have hmeq : q % base + 1 = base := by
        omega
      have h1e : q + 1 = base * (q / base + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [stepOdo_tupleOfIdx hb len (q / base) hdiv]
      by_cases hdlt : q / base + 1 < base ^ len
      · have hq1 : q + 1 < base * base ^ len := by
          rw [h1e]; exact Nat.mul_lt_mul_of_pos_left hdlt hb
        have hm1 : (q + 1) % base = 0 := by
          rw [h1e, Nat.mul_mod_right]
        have hd1 : (q + 1) / base = q / base + 1 := by
          rw [h1e, Nat.mul_div_cancel_left _ hb]
        rw [pow_succ', if_neg hlt, if_pos hdlt, if_pos hq1, hm1, hd1]
      · have hdeq : q / base + 1 = base ^ len := by
          omega
        have hnq1 : ¬ (q + 1 < base * base ^ len) := by
          rw [h1e, hdeq]; omega
        rw [pow_succ', if_neg hlt, if_neg hdlt, if_neg hnq1, List.replicate_succ]

lemma stepOdo_prefix (base : ℕ) (l : List ℕ) :
    ∀ t ≤ l.length,
      (stepOdo base (l.take t)).1 ++ l.drop t =
        if t = 0 then l
        else
          let prev := stepOdo base (l.take (t - 1))
          if prev.2 then
            if h : t - 1 < l.length then
              if l[t - 1] + 1 < base then (prev.1 ++ l.drop (t - 1)).set (t - 1) (l[t - 1] + 1)
              else (prev.1 ++ l.drop (t - 1)).set (t - 1) 0
            else l
          else prev.1 ++ l.drop (t - 1) := by
  have hstep_snoc : ∀ (xs : List ℕ) (x : ℕ),
      stepOdo base (xs ++ [x]) =
        let p := stepOdo base xs
        if p.2 then
          if x + 1 < base then (p.1 ++ [x + 1], false) else (p.1 ++ [0], true)
        else (p.1 ++ [x], false) := by
    intro xs x
    induction xs with
    | nil =>
      simp only [List.nil_append, stepOdo]
      split_ifs <;> rfl
    | cons y ys ih =>
      simp only [List.cons_append, stepOdo]
      by_cases hy : y + 1 < base
      · simp [hy]
      · simp only [hy, if_false, ih]
        rcases stepOdo base ys with ⟨r, c⟩
        cases c
        · rfl
        · dsimp only; split_ifs <;> rfl
  have hstep_len : ∀ xs : List ℕ, (stepOdo base xs).1.length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [stepOdo]
      split_ifs <;> simp [ih]
  intro t ht
  cases t with
  | zero => simp [stepOdo]
  | succ s =>
    have hs : s < l.length := ht
    have htk : l.take (s + 1) = l.take s ++ [l[s]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some]
    have hdp : l.drop s = l[s] :: l.drop (s + 1) := List.drop_eq_getElem_cons hs
    have hlen : (stepOdo base (l.take s)).1.length = s := by
      rw [hstep_len, List.length_take_of_le hs.le]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hs, dite_true, htk, hstep_snoc]
    rcases hp : stepOdo base (l.take s) with ⟨r, c⟩
    simp only [hp] at hlen ⊢
    cases c
    · rw [if_neg Bool.false_ne_true, hdp]; simp [List.append_assoc]
    · rw [if_pos rfl, hdp]
      have hmid : ∀ (u v : List ℕ) (a x : ℕ), (u ++ a :: v).set u.length x = u ++ [x] ++ v := by
        intro u v a x; induction u with
        | nil => rfl
        | cons hd tl ih => simp [List.cons_append, List.set_cons_succ, ih]
      by_cases hlt : l[s] + 1 < base
      · rw [if_pos hlt, if_pos rfl, if_pos hlt]; dsimp only
        have := hmid r (l.drop (s + 1)) l[s] (l[s] + 1); rw [hlen] at this; exact this.symm
      · rw [if_neg hlt, if_pos rfl, if_neg hlt]; dsimp only
        have := hmid r (l.drop (s + 1)) l[s] 0; rw [hlen] at this; exact this.symm

lemma stepOdo_carry_step (base : ℕ) (l : List ℕ) {s : ℕ} (hs : s < l.length) :
    (stepOdo base (l.take (s + 1))).2 =
      if (stepOdo base (l.take s)).2 then
        if l[s] + 1 < base then false else true
      else false := by
  have htk : l.take (s + 1) = l.take s ++ [l[s]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some]
  rw [htk]
  set xs := l.take s
  set x := l[s]
  induction xs with
  | nil => simp only [List.nil_append, stepOdo]; split_ifs <;> rfl
  | cons y ys ih =>
    simp only [List.cons_append, stepOdo]
    by_cases hy : y + 1 < base
    · simp [hy]
    · simp only [hy, if_false]; exact ih

def stepOdoProg (arr lenReg baseReg : ℕ) : Prog :=
  Prog.seq (setQ 20 1)
  (forNat 21 lenReg (
    .ifLE 2 20 (
      Prog.seq (readAt arr 21 32)
      (Prog.seq (incReg 32)
      (.ifLE baseReg 32 (
        writeAt arr 21 1
      ) (
        Prog.seq (writeAt arr 21 32)
        (setQ 20 0))))) .skip
  ))

lemma stepOdoProg_spec {arr lenReg baseReg : ℕ} {l : List ℕ} {base : ℕ} {st0 : Stacks}
    (harr : isArr arr = true)
    (hlen : isScalar lenReg = true ∧ lenReg ≠ 20 ∧ lenReg ≠ 21 ∧ lenReg ≠ 32)
    (hbase : isScalar baseReg = true ∧ baseReg ≠ 20 ∧ baseReg ≠ 21 ∧ baseReg ≠ 32)
    (hm0 : MOK st0) (harr0 : st0 arr = natListCast l)
    (hlen0 : st0 lenReg = [(l.length : ℝ)]) (hbase0 : st0 baseReg = [(base : ℝ)]) :
    ∃ stf, SafeExec (stepOdoProg arr lenReg baseReg) st0 stf ∧ MOK stf ∧
      stf arr = natListCast (stepOdo base l).1 ∧
      stf 20 = [if (stepOdo base l).2 then 1 else 0] := by
  have hstep_len : ∀ xs : List ℕ, (stepOdo base xs).1.length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons y ys ih => simp only [stepOdo]; split_ifs <;> simp [ih]
  have h1 : SafeExec (setQ 20 1) st0 (Function.update st0 20 [(1 : ℝ)]) :=
    by simpa using safeExec_setQ (r := 20) 1 (mok_reg hm0 rfl)
  set st1 := Function.update st0 20 [(1 : ℝ)]
  have hm1 : MOK st1 := mok_upd_reg hm0 rfl 1
  have ba := isArr_bounds harr
  have hca : 20 ≠ arr := fun e => by have := ba.2.2; rw [← e] at this; cases this
  have hia : 21 ≠ arr := fun e => by have := ba.2.2; rw [← e] at this; cases this
  have hwa : 32 ≠ arr := fun e => by have := ba.2.2; rw [← e] at this; cases this
  let body : Prog :=
    .ifLE 2 20 (
      Prog.seq (readAt arr 21 32)
      (Prog.seq (incReg 32)
      (.ifLE baseReg 32 (writeAt arr 21 1) (Prog.seq (writeAt arr 21 32) (setQ 20 0))))) .skip
  have hwlim : body.writes lenReg = false := by
    have bl := isScalar_bounds hlen.1
    have hal : arr ≠ lenReg := fun e => by rw [e, bl.2.2.2.2] at harr; cases harr
    simp [body, readAt, writeAt, setCopy, incReg, setAdd, setQ, Prog.writes, opWrites,
      hlen.2.1.symm, hlen.2.2.2.symm, bl.2.2.1.symm, hal,
      revMove_writes_false hal bl.2.1.symm bl.2.2.2.1.symm bl.2.2.1.symm,
      revMove_writes_false bl.2.1.symm hal bl.2.2.2.1.symm bl.2.2.1.symm]
  have hwbase : body.writes baseReg = false := by
    have bb := isScalar_bounds hbase.1
    have hab : arr ≠ baseReg := fun e => by rw [e, bb.2.2.2.2] at harr; cases harr
    simp [body, readAt, writeAt, setCopy, incReg, setAdd, setQ, Prog.writes, opWrites,
      hbase.2.1.symm, hbase.2.2.2.symm, bb.2.2.1.symm, hab,
      revMove_writes_false hab bb.2.1.symm bb.2.2.2.1.symm bb.2.2.1.symm,
      revMove_writes_false bb.2.1.symm hab bb.2.2.2.1.symm bb.2.2.1.symm]
  let P (t : ℕ) (st : Stacks) : Prop :=
    st arr = natListCast ((stepOdo base (l.take t)).1 ++ l.drop t) ∧
    st 20 = [if (stepOdo base (l.take t)).2 then 1 else 0] ∧
    st baseReg = [(base : ℝ)]
  obtain ⟨stf, hfor, hmf, _, _, hpf⟩ := forNat_mok (idx := 21) (lim := lenReg) l.length P
    (by rfl) hlen.1 hlen.2.2.1.symm hwlim hm1
    (by simp [st1, Function.update_of_ne hlen.2.1, hlen0])
    ⟨by simp [st1, Function.update_of_ne hca.symm, harr0, stepOdo],
     by simp [st1, stepOdo],
     by simp [st1, Function.update_of_ne hbase.2.1, hbase0]⟩
    (fun _ st v ⟨ha, hc, hb⟩ =>
      ⟨by simpa [Function.update_of_ne hia.symm] using ha,
       by simpa [Function.update_of_ne (by omega : 20 ≠ 21)] using hc,
       by simpa [Function.update_of_ne hbase.2.2.1] using hb⟩)
    (fun t htl st hm hi _ ⟨ha, hc, hb⟩ => by
      have hcur_len : ((stepOdo base (l.take t)).1 ++ l.drop t).length = l.length := by
        simp [hstep_len, List.length_take_of_le htl.le]; omega
      have hpref := stepOdo_prefix base l (t + 1) (Nat.succ_le_of_lt htl)
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, htl, dite_true] at hpref
      have hcar := stepOdo_carry_step base l htl
      cases hcc : (stepOdo base (l.take t)).2
      · simp only [hcc, Bool.false_eq_true, if_false] at hc hpref hcar
        refine ⟨st, safeExec_ifLE_false (x := 1) (y :=
          0) (by simp [hm.1.2.1]) (by simp [hc]) (by norm_num)
          (safeExec_skip st), hm, hi, ?_, ?_, hb⟩
        · rw [hpref]; exact ha
        · simp [hcar, hc]
      · simp only [hcc, if_true] at hc hpref hcar
        set cur := (stepOdo base (l.take t)).1 ++ l.drop t
        have hlen_c : t < (natListCast cur).length := by
          simp [natListCast, hcur_len, htl]
        have hval_c : (natListCast cur)[t] = (l[t] : ℝ) := by
          have hrl : (stepOdo base (l.take t)).1.length = t := by
            rw [hstep_len, List.length_take_of_le htl.le]
          simp only [natListCast, List.getElem_map, cur]
          rw [List.getElem_append_right (by omega)]
          simp [hrl]
        obtain ⟨s1, hr1, hm_1, hw1, ha1⟩ := readAt_mok (arr := arr) (idx := 21) (dst :=
          32) harr (by rfl) (by rfl) (by omega) hm ha hi hlen_c
        rw [hval_c] at hw1
        have hinc := safeExec_incReg hm_1.1 hw1 (by omega)
        set s2 := Function.update s1 32 [(l[t] : ℝ) + 1]
        have hm_2 : MOK s2 := mok_upd_reg hm_1 rfl _
        have ha2 : s2 arr = natListCast cur := by
          simp [s2, Function.update_of_ne hwa.symm, ha1]
        have hi2 : s2 21 = [(t : ℝ)] := by
          simp only [s2, Function.update_of_ne (by omega : 21 ≠ 32)]
          refine (hr1.2 21 ?_).trans hi
          have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt :=
            21) hia.symm (by omega) (by omega) (by omega)
          have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt :=
            21) (by omega) hia.symm (by omega) (by omega)
          simp [readAt, setCopy, Prog.writes, w1, w2, opWrites]
        have hb2 : s2 baseReg = [(base : ℝ)] := by
          have bb := isScalar_bounds hbase.1
          have hab : arr ≠ baseReg := fun e => by rw [e, bb.2.2.2.2] at harr; cases harr
          simp only [s2, Function.update_of_ne hbase.2.2.2]
          refine (hr1.2 baseReg ?_).trans hb
          have h1w := revMove_writes_false (cnt :=
            21) hab bb.2.1.symm bb.2.2.2.1.symm bb.2.2.1.symm
          have h2w := revMove_writes_false (cnt :=
            21) bb.2.1.symm hab bb.2.2.2.1.symm bb.2.2.1.symm
          simp [readAt, setCopy, Prog.writes, h1w, h2w, opWrites, hbase.2.2.2.symm, bb.2.2.1.symm]
        have hc2 : s2 20 = [1] := by
          simp only [s2, Function.update_of_ne (by omega : 20 ≠ 32)]
          refine (hr1.2 20 ?_).trans hc
          have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt :=
            21) hca.symm (by omega) (by omega) (by omega)
          have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt :=
            21) (by omega) hca.symm (by omega) (by omega)
          simp [readAt, setCopy, Prog.writes, w1, w2, opWrites]
        by_cases hlt : l[t] + 1 < base
        · have hnle : ¬ ((base : ℝ) ≤ (l[t] : ℝ) + 1) := by
            apply not_le.mpr; exact_mod_cast hlt
          obtain ⟨s3, hw3, hm_3, ha3⟩ := writeAt_mok (arr := arr) (idx := 21) (val :=
            32) harr (by rfl) (Or.inr (by rfl))
            (x := (l[t] : ℝ) + 1) hm_2 ha2 hi2 (by simp [s2]) hlen_c
          have hs4 : SafeExec (setQ 20 0) s3 (Function.update s3 20 [(0 : ℝ)]) :=
            by simpa using safeExec_setQ (r := 20) 0 (mok_reg hm_3 rfl)
          set s4 := Function.update s3 20 [(0 : ℝ)]
          have hm_4 : MOK s4 := mok_upd_reg hm_3 rfl 0
          have hbr := safeExec_ifLE_false (a := baseReg) (b := 32) (t := writeAt arr 21 1) (x :=
            (base : ℝ)) (y := (l[t] : ℝ) + 1) (by rw [hb2]; rfl) (by simp [s2]) hnle
            (safeExec_seq hw3 hs4)
          have hfull := safeExec_ifLE_true (e := .skip) (x := 1) (y := 1) (by
            rw [hm.1.2.1];
            rfl) (by rw [hc]; rfl) le_rfl
            (safeExec_seq hr1 (safeExec_seq hinc hbr))
          have hi4 : s4 21 = [(t : ℝ)] := by
            simp only [s4, Function.update_of_ne (by omega : 21 ≠ 20)]
            refine (hw3.2 21 ?_).trans hi2
            have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt := 21)
              hia.symm (by omega) (by omega) (by omega)
            have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt := 21)
              (by omega) hia.symm (by omega) (by omega)
            have ha' : (arr == 21) = false := beq_eq_false_iff_ne.mpr hia.symm
            simp only [writeAt, Prog.writes, w1, w2, opWrites, ha']; rfl
          have ha4 : s4 arr = natListCast ((stepOdo base (l.take (t + 1))).1 ++ l.drop (t + 1)) :=
            by
            simp only [s4, Function.update_of_ne hca.symm, ha3, hpref, hlt, if_true, natListCast,
              List.map_set, Nat.cast_add, Nat.cast_one]
          have hb4 : s4 baseReg = [(base : ℝ)] := (hfull.2 baseReg hwbase).trans hb
          exact ⟨s4, hfull, hm_4, hi4, ha4, by simp [s4, hcar, hlt], hb4⟩
        · have hle : (base : ℝ) ≤ (l[t] : ℝ) + 1 := by
            have : base ≤ l[t] + 1 := by
              omega
            exact_mod_cast this
          obtain ⟨s3, hw3, hm_3, ha3⟩ := writeAt_mok (arr := arr) (idx := 21) (val :=
            1) harr (by rfl) (Or.inl rfl)
            hm_2 ha2 hi2 hm_2.1.1 hlen_c
          have hbr := safeExec_ifLE_true (a := baseReg) (b := 32) (e :=
            Prog.seq (writeAt arr 21 32) (setQ 20 0)) (x := (base : ℝ)) (y :=
            (l[t] : ℝ) + 1) (by rw [hb2]; rfl) (by simp [s2]) hle hw3
          have hfull := safeExec_ifLE_true (e := .skip) (x := 1) (y := 1) (by
            rw [hm.1.2.1];
            rfl) (by rw [hc]; rfl) le_rfl
            (safeExec_seq hr1 (safeExec_seq hinc hbr))
          have hi3 : s3 21 = [(t : ℝ)] := by
            refine (hw3.2 21 ?_).trans hi2
            have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt := 21)
              hia.symm (by omega) (by omega) (by omega)
            have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt := 21)
              (by omega) hia.symm (by omega) (by omega)
            have ha' : (arr == 21) = false := beq_eq_false_iff_ne.mpr hia.symm
            simp only [writeAt, Prog.writes, w1, w2, opWrites, ha']; rfl
          have hc3 : s3 20 = [1] := by
            refine (hw3.2 20 ?_).trans hc2
            have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt := 21)
              hca.symm (by omega) (by omega) (by omega)
            have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt := 21)
              (by omega) hca.symm (by omega) (by omega)
            have ha' : (arr == 20) = false := beq_eq_false_iff_ne.mpr hca.symm
            simp only [writeAt, Prog.writes, w1, w2, opWrites, ha']; rfl
          have ha3' : s3 arr =
            natListCast ((stepOdo base (l.take (t + 1))).1 ++ l.drop (t + 1)) := by
            simp only [ha3, hpref, hlt, if_false, natListCast, List.map_set, Nat.cast_zero]
          have hb3 : s3 baseReg = [(base : ℝ)] := (hfull.2 baseReg hwbase).trans hb
          exact ⟨s3, hfull, hm_3, hi3, ha3', by simp [hc3, hcar, hlt], hb3⟩)
  refine ⟨stf, safeExec_seq h1 hfor, hmf, ?_, ?_⟩
  · simpa using hpf.1
  · simpa using hpf.2.1

def iterTuples (arr lenReg baseReg : ℕ) (body : Prog) : Prog :=
  Prog.seq (pushZeros arr lenReg)
  (Prog.seq (setQ 20 0)
  (Prog.seq (.whileLE 20 1 (
    Prog.seq body
    (.ifLE 16 1 (stepOdoProg arr lenReg baseReg) (setQ 20 1))))
  (clearN arr lenReg)))

lemma iterTuples_spec {arr lenReg baseReg : ℕ} {body : Prog}
    (len base : ℕ) (hlen_pos : 0 < len) (hbase_pos : 0 < base)
    (Good : List ℕ → Prop) (Inv Win : Stacks → Prop) {st0 : Stacks}
    (harr : isArr arr = true)
    (hlen : isScalar lenReg = true ∧ lenReg ≠ 20 ∧ lenReg ≠ 21 ∧ lenReg ≠ 32 ∧
      lenReg ≠ 16)
    (hbase : isScalar baseReg = true ∧ baseReg ≠ 20 ∧ baseReg ≠ 21 ∧ baseReg ≠ 32 ∧
      baseReg ≠ 16)
    (hinv_ign : ∀ {st1 st2 : Stacks},
      (∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 → s ≠ 55 →
        st2 s = st1 s) → Inv st1 → Inv st2)
    (hwin_ign : ∀ {st1 st2 : Stacks},
      (∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 → s ≠ 55 →
        st2 s = st1 s) → Win st1 → Win st2)
    (hbody_len : body.writes lenReg = false)
    (hbody_base : body.writes baseReg = false)
    (hm0 : MOK st0) (harr0 : st0 arr = []) (hd0 : st0 16 = [0])
    (hlen0 : st0 lenReg = [(len : ℝ)]) (hbase0 : st0 baseReg = [(base : ℝ)]) (hinv0 : Inv st0)
    (hbody : ∀ (l : List ℕ), l.length = len → (∀ i (hi : i < l.length), l[i] < base) →
      ∀ st, MOK st → st arr = natListCast l → st 16 = [0] →
        st lenReg = [(len : ℝ)] → st baseReg = [(base : ℝ)] → Inv st →
      ∃ st', SafeExec body st st' ∧ MOK st' ∧ st' arr = natListCast l ∧
        ((st' 16 = [0] ∧ Inv st' ∧ ¬ Good l) ∨ (st' 16 = [1] ∧ Win st'))) :
    ∃ stf, SafeExec (iterTuples arr lenReg baseReg body) st0 stf ∧ MOK stf ∧ stf arr = [] ∧
      ((stf 16 = [0] ∧ Inv stf ∧
        ∀ l : List ℕ, l.length = len → (∀ i (hi : i < l.length), l[i] < base) → ¬ Good l) ∨
       (stf 16 = [1] ∧ Win stf)) := by
  have _ := hlen_pos
  have ba := isArr_bounds harr
  have hca : 20 ≠ arr := fun e => by have := ba.2.2; rw [← e] at this; cases this
  have hstep_pres : ∀ {s1 s2 : Stacks}, SafeExec (stepOdoProg arr lenReg baseReg) s1 s2 →
      ∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 → s ≠ 55 →
        s2 s = s1 s := by
    intro s1 s2 hex s h1 h2 h3 h4 h5 h6 h7
    refine hex.2 s ?_
    have h1w := revMove_writes_false (cnt := 21) h1.symm h7.symm h6.symm h5.symm
    have h2w := revMove_writes_false (cnt := 21) h7.symm h1.symm h6.symm h5.symm
    simp [stepOdoProg, forNat, readAt, writeAt, setCopy, incReg, decReg, setAdd, setSub, setQ,
      Prog.writes, h1w, h2w, opWrites, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]
  have htot : 0 < base ^ len := Nat.pow_pos hbase_pos
  let wbody : Prog := Prog.seq body
    (.ifLE 16 1 (stepOdoProg arr lenReg baseReg) (setQ 20 1))
  have hloop : ∀ rem, rem < base ^ len →
      let q := base ^ len - 1 - rem
      ∀ st, MOK st → st arr = natListCast (tupleOfIdx base len q) →
        st 20 = [0] → st 16 = [0] →
        st lenReg = [(len : ℝ)] → st baseReg = [(base : ℝ)] → Inv st →
        (∀ p < q, ¬ Good (tupleOfIdx base len p)) →
      ∃ stm, SafeExec (.whileLE 20 1 wbody) st stm ∧ MOK stm ∧
        (stm arr).length = len ∧ stm lenReg = [(len : ℝ)] ∧
        ((stm 16 = [0] ∧ Inv stm ∧ ∀ p < base ^ len, ¬ Good (tupleOfIdx base len p)) ∨
         (stm 16 = [1] ∧ Win stm)) := by
    intro rem
    induction rem with
    | zero =>
      intro hrem q st hm ha hc hd hl hb hinv hprev
      have hq : q < base ^ len := by
        omega
      have hnq1 : ¬ (q + 1 < base ^ len) := by
        omega
      have htlen : (tupleOfIdx base len q).length = len := tupleOfIdx_len base len q
      obtain ⟨s1, hb1, hm1, ha1, hres⟩ :=
        hbody _ htlen (tupleOfIdx_lt hbase_pos len q) st hm ha hd hl hb hinv
      have hl1 : s1 lenReg = [(len : ℝ)] := (hb1.2 lenReg hbody_len).trans hl
      have hba1 : s1 baseReg = [(base : ℝ)] := (hb1.2 baseReg hbody_base).trans hb
      rcases hres with ⟨hd1, hinv1, hng⟩ | ⟨hd1, hwin1⟩
      · obtain ⟨s2, hs2, hm2, ha2, hc2⟩ := stepOdoProg_spec harr
          ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1⟩
          ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1⟩
          hm1 ha1 (htlen.symm ▸ hl1) hba1
        rw [stepOdo_tupleOfIdx hbase_pos len q hq, if_neg hnq1] at ha2 hc2
        simp only [if_true] at hc2
        have hbr := safeExec_ifLE_true (a := 16) (b := 1) (e := setQ 20 1) (x := 0) (y :=
          0) (by rw [hd1]; rfl) (by rw [hm1.1.1]; rfl) le_rfl hs2
        have hend := safeExec_whileLE_false (a := 20) (b := 1) (body := wbody) (x := 1) (y :=
          0) (st := s2)
          (by rw [hc2]; rfl) (by rw [hm2.1.1]; rfl) (by norm_num)
        have hfull := safeExec_whileLE_step (x := 0) (y := 0) (by rw [hc]; rfl) (by
          rw [hm.1.1];
          rfl) le_rfl
          (safeExec_seq hb1 hbr) hend
        have hd2 : s2 16 = [0] :=
          (hstep_pres hs2 16 (by intro e; have := ba.2.2; rw [← e] at this; cases this)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hd1
        have hl2 : s2 lenReg = [(len : ℝ)] :=
          (hstep_pres hs2 lenReg (by intro e; have h0 := hlen.1; rw [e, ba.2.2] at h0; cases h0)
            hlen.2.1 hlen.2.2.1 hlen.2.2.2.1 (isScalar_bounds hlen.1).2.2.1
            (isScalar_bounds hlen.1).2.2.2.1 (isScalar_bounds hlen.1).2.1).trans hl1
        have hinv2 : Inv s2 := hinv_ign (hstep_pres hs2) hinv1
        refine ⟨s2, hfull, hm2, by simp [ha2, natListCast], hl2, Or.inl ⟨hd2, hinv2, ?_⟩⟩
        intro p hp
        rcases eq_or_lt_of_le (show p ≤ q by omega) with rfl | hplt
        · exact hng
        · exact hprev p hplt
      · have hs2 : SafeExec (setQ 20 1) s1 (Function.update s1 20 [(1 : ℝ)]) :=
          by simpa using safeExec_setQ (r := 20) 1 (mok_reg hm1 rfl)
        set s2 := Function.update s1 20 [(1 : ℝ)]
        have hm2 : MOK s2 := mok_upd_reg hm1 rfl 1
        have hbr := safeExec_ifLE_false (a := 16) (b := 1) (t :=
          stepOdoProg arr lenReg baseReg) (x := 1) (y := 0) (by rw [hd1]; rfl) (by
            rw [hm1.1.1];
            rfl) (by norm_num) hs2
        have hend := safeExec_whileLE_false (a := 20) (b := 1) (body := wbody) (x := 1) (y := 0)
          (st := s2) (by simp [s2]) (by rw [hm2.1.1]; rfl) (by norm_num)
        have hfull := safeExec_whileLE_step (x := 0) (y := 0) (by rw [hc]; rfl) (by
          rw [hm.1.1];
          rfl) le_rfl
          (safeExec_seq hb1 hbr) hend
        have hwin2 : Win s2 := hwin_ign
          (fun s _ h2 _ _ _ _ _ => Function.update_of_ne h2 _ _) hwin1
        exact ⟨s2, hfull, hm2,
          by simp [s2, Function.update_of_ne hca.symm, ha1, natListCast, htlen],
          by simp [s2, Function.update_of_ne hlen.2.1, hl1],
          Or.inr ⟨by simp [s2, hd1], hwin2⟩⟩
    | succ rem ih =>
      intro hrem q st hm ha hc hd hl hb hinv hprev
      have hq : q < base ^ len := by
        omega
      have hq1 : q + 1 < base ^ len := by
        omega
      have htlen : (tupleOfIdx base len q).length = len := tupleOfIdx_len base len q
      obtain ⟨s1, hb1, hm1, ha1, hres⟩ :=
        hbody _ htlen (tupleOfIdx_lt hbase_pos len q) st hm ha hd hl hb hinv
      have hl1 : s1 lenReg = [(len : ℝ)] := (hb1.2 lenReg hbody_len).trans hl
      have hba1 : s1 baseReg = [(base : ℝ)] := (hb1.2 baseReg hbody_base).trans hb
      rcases hres with ⟨hd1, hinv1, hng⟩ | ⟨hd1, hwin1⟩
      · obtain ⟨s2, hs2, hm2, ha2, hc2⟩ := stepOdoProg_spec harr
          ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1⟩
          ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1⟩
          hm1 ha1 (htlen.symm ▸ hl1) hba1
        rw [stepOdo_tupleOfIdx hbase_pos len q hq, if_pos hq1] at ha2 hc2
        simp only [Bool.false_eq_true, if_false] at hc2
        have hbr := safeExec_ifLE_true (a := 16) (b := 1) (e := setQ 20 1) (x := 0) (y :=
          0) (by rw [hd1]; rfl) (by rw [hm1.1.1]; rfl) le_rfl hs2
        have hd2 : s2 16 = [0] :=
          (hstep_pres hs2 16 (by intro e; have := ba.2.2; rw [← e] at this; cases this)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hd1
        have hl2 : s2 lenReg = [(len : ℝ)] :=
          (hstep_pres hs2 lenReg (by intro e; have h0 := hlen.1; rw [e, ba.2.2] at h0; cases h0)
            hlen.2.1 hlen.2.2.1 hlen.2.2.2.1 (isScalar_bounds hlen.1).2.2.1
            (isScalar_bounds hlen.1).2.2.2.1 (isScalar_bounds hlen.1).2.1).trans hl1
        have hba2 : s2 baseReg = [(base : ℝ)] :=
          (hstep_pres hs2 baseReg (by intro e; have h0 := hbase.1; rw [e, ba.2.2] at h0; cases h0)
            hbase.2.1 hbase.2.2.1 hbase.2.2.2.1 (isScalar_bounds hbase.1).2.2.1
            (isScalar_bounds hbase.1).2.2.2.1 (isScalar_bounds hbase.1).2.1).trans hba1
        have hinv2 : Inv s2 := hinv_ign (hstep_pres hs2) hinv1
        have hqn : base ^ len - 1 - rem = q + 1 := by
          omega
        obtain ⟨stm, hwm, hmm, halm, hllm, hrm⟩ := ih (by omega) s2 hm2 (hqn.symm ▸ ha2)
          hc2 hd2 hl2 hba2 hinv2 (fun p hp => by
            rcases eq_or_lt_of_le (show p ≤ q by omega) with rfl | hplt
            · exact hng
            · exact hprev p hplt)
        exact ⟨stm, safeExec_whileLE_step (x := 0) (y := 0) (by rw [hc]; rfl) (by
          rw [hm.1.1];
          rfl) le_rfl
          (safeExec_seq hb1 hbr) hwm, hmm, halm, hllm, hrm⟩
      · have hs2 : SafeExec (setQ 20 1) s1 (Function.update s1 20 [(1 : ℝ)]) :=
          by simpa using safeExec_setQ (r := 20) 1 (mok_reg hm1 rfl)
        set s2 := Function.update s1 20 [(1 : ℝ)]
        have hm2 : MOK s2 := mok_upd_reg hm1 rfl 1
        have hbr := safeExec_ifLE_false (a := 16) (b := 1) (t :=
          stepOdoProg arr lenReg baseReg) (x := 1) (y := 0) (by rw [hd1]; rfl) (by
            rw [hm1.1.1];
            rfl) (by norm_num) hs2
        have hend := safeExec_whileLE_false (a := 20) (b := 1) (body := wbody) (x := 1) (y := 0)
          (st := s2) (by simp [s2]) (by rw [hm2.1.1]; rfl) (by norm_num)
        have hfull := safeExec_whileLE_step (x := 0) (y := 0) (by rw [hc]; rfl) (by
          rw [hm.1.1];
          rfl) le_rfl
          (safeExec_seq hb1 hbr) hend
        have hwin2 : Win s2 := hwin_ign
          (fun s _ h2 _ _ _ _ _ => Function.update_of_ne h2 _ _) hwin1
        exact ⟨s2, hfull, hm2,
          by simp [s2, Function.update_of_ne hca.symm, ha1, natListCast, htlen],
          by simp [s2, Function.update_of_ne hlen.2.1, hl1],
          Or.inr ⟨by simp [s2, hd1], hwin2⟩⟩
  obtain ⟨si1, hpz, hmi1, hai1⟩ := pushZeros_mok len harr hlen.1 hm0 hlen0
  rw [harr0, List.append_nil] at hai1
  have hpz_pres : ∀ s, s ≠ arr → s ≠ 8 → s ≠ 9 → s ≠ 55 → si1 s = st0 s := by
    intro s h1 h2 h3 _
    refine hpz.2 s ?_
    simp [pushZeros, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes, opWrites,
      h1.symm, h2.symm, h3.symm]
  have hsc0 : SafeExec (setQ 20 0) si1 (Function.update si1 20 [(0 : ℝ)]) :=
    by simpa using safeExec_setQ (r := 20) 0 (mok_reg hmi1 rfl)
  set si2 := Function.update si1 20 [(0 : ℝ)]
  have hmi2 : MOK si2 := mok_upd_reg hmi1 rfl 0
  have hq0 : base ^ len - 1 - (base ^ len - 1) = 0 := by
    omega
  have hai2 : si2 arr = natListCast (tupleOfIdx base len (base ^ len - 1 - (base ^ len - 1))) :=
    by
    simp [si2, Function.update_of_ne hca.symm, hai1, tupleOfIdx_zero, natListCast]
  have hdi2 : si2 16 = [0] := by
    simp only [si2, Function.update_of_ne (by omega : 16 ≠ 20)]
    exact (hpz_pres 16 (by intro e; have := ba.2.2; rw [← e] at this; cases this)
      (by omega) (by omega) (by omega)).trans hd0
  have hli2 : si2 lenReg = [(len : ℝ)] := by
    simp only [si2, Function.update_of_ne hlen.2.1]
    exact (hpz_pres lenReg (by intro e; have h0 := hlen.1; rw [e, ba.2.2] at h0; cases h0)
      (isScalar_bounds hlen.1).2.2.1 (isScalar_bounds hlen.1).2.2.2.1
      (isScalar_bounds hlen.1).2.1).trans hlen0
  have hbi2 : si2 baseReg = [(base : ℝ)] := by
    simp only [si2, Function.update_of_ne hbase.2.1]
    exact (hpz_pres baseReg (by intro e; have h0 := hbase.1; rw [e, ba.2.2] at h0; cases h0)
      (isScalar_bounds hbase.1).2.2.1 (isScalar_bounds hbase.1).2.2.2.1
      (isScalar_bounds hbase.1).2.1).trans hbase0
  have hinvi2 : Inv si2 := hinv_ign (fun s h1 h2 _ _ h5 h6 h7 => by
    simp only [si2, Function.update_of_ne h2]
    exact hpz_pres s h1 h5 h6 h7) hinv0
  obtain ⟨stm, hwm, hmm, halm, hllm, hrm⟩ := hloop (base ^ len - 1) (by omega) si2 hmi2 hai2
    (by simp [si2]) hdi2 hli2 hbi2 hinvi2 (fun p hp => by omega)
  obtain ⟨stf, hcl, hmf, haf⟩ := clearN_mok (pre := stm arr) (rest := []) harr hlen.1 hmm
    (by simp) (by rw [halm]; exact hllm)
  have hcl_pres : ∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 →
      s ≠ 55 → stf s = stm s := by
    intro s h1 _ _ _ h5 h6 _
    refine hcl.2 s ?_
    simp [clearN, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes, opWrites,
      h1.symm, h5.symm, h6.symm]
  have hdf : stf 16 = stm 16 :=
    hcl_pres 16 (by intro e; have := ba.2.2; rw [← e] at this; cases this)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨stf, safeExec_seq hpz (safeExec_seq hsc0 (safeExec_seq hwm hcl)), hmf, haf, ?_⟩
  rcases hrm with ⟨hdm, hinvm, hall⟩ | ⟨hdm, hwinm⟩
  · refine Or.inl ⟨hdf.trans hdm, hinv_ign hcl_pres hinvm, fun l hll hlb => ?_⟩
    obtain ⟨hidx, heq⟩ := tupleOfIdx_idxOfTuple hbase_pos l hlb
    rw [hll] at hidx heq
    rw [← heq]
    exact hall _ hidx
  · exact Or.inr ⟨hdf.trans hdm, hwin_ign hcl_pres hwinm⟩

section MachineVerify
open Classical

lemma setZero_mok (r : ℕ) (hr : isScalar r = true) {st : Stacks} (hm : MOK st) :
    SafeExec (setQ r 0) st (Function.update st r [0]) ∧ MOK (Function.update st r [0]) :=
  ⟨by simpa using safeExec_setQ (r := r) 0 (mok_reg hm hr), mok_upd_reg hm hr 0⟩

lemma setOne_mok (r : ℕ) (hr : isScalar r = true) {st : Stacks} (hm : MOK st) :
    SafeExec (setQ r 1) st (Function.update st r [1]) ∧ MOK (Function.update st r [1]) :=
  ⟨by simpa using safeExec_setQ (r := r) 1 (mok_reg hm hr), mok_upd_reg hm hr 1⟩

lemma setTwo_mok (r : ℕ) (hr : isScalar r = true) {st : Stacks} (hm : MOK st) :
    SafeExec (setQ r 2) st (Function.update st r [2]) ∧ MOK (Function.update st r [2]) :=
  ⟨by simpa using safeExec_setQ (r := r) 2 (mok_reg hm hr), mok_upd_reg hm hr 2⟩

lemma setCopy_mok (r a : ℕ) (hr : isScalar r = true) {x : ℝ} {st : Stacks}
    (hm : MOK st) (ha : (st a).head? = some x) :
    SafeExec (setCopy r a) st (Function.update st r [x]) ∧ MOK (Function.update st r [x]) :=
  ⟨safeExec_setCopy hm.1 (mok_reg hm hr) (isScalar_bounds hr).2.2.1 ha, mok_upd_reg hm hr x⟩

lemma setAdd_mok (r a b : ℕ) (hr : isScalar r = true) {x y : ℝ} {st : Stacks}
    (hm : MOK st) (ha : st a = [x]) (hb : st b = [y]) :
    SafeExec (setAdd r a b) st (Function.update st r [x + y]) ∧
      MOK (Function.update st r [x + y]) :=
  ⟨safeExec_setAdd hm.1 (mok_reg hm hr) (isScalar_bounds hr).2.2.1
    (by rw [ha]; rfl) (by rw [hb]; rfl), mok_upd_reg hm hr (x + y)⟩

lemma setSub_mok (r a b : ℕ) (hr : isScalar r = true) {x y : ℝ} {st : Stacks}
    (hm : MOK st) (ha : st a = [x]) (hb : st b = [y]) :
    SafeExec (setSub r a b) st (Function.update st r [x - y]) ∧
      MOK (Function.update st r [x - y]) :=
  ⟨safeExec_setSub hm.1 (mok_reg hm hr) (isScalar_bounds hr).2.2.1
    (by rw [ha]; rfl) (by rw [hb]; rfl), mok_upd_reg hm hr (x - y)⟩

lemma setMul_mok (r a b : ℕ) (hr : isScalar r = true) {x y : ℝ} {st : Stacks}
    (hm : MOK st) (ha : st a = [x]) (hb : st b = [y]) :
    SafeExec (setMul r a b) st (Function.update st r [x * y]) ∧
      MOK (Function.update st r [x * y]) :=
  ⟨safeExec_setMul hm.1 (mok_reg hm hr) (isScalar_bounds hr).2.2.1
    (by rw [ha]; rfl) (by rw [hb]; rfl), mok_upd_reg hm hr (x * y)⟩

lemma setDiv_mok (r a b : ℕ) (hr : isScalar r = true) {x y : ℝ} {st : Stacks}
    (hm : MOK st) (ha : st a = [x]) (hb : st b = [y]) (hy : y ≠ 0) :
    SafeExec (setDiv r a b) st (Function.update st r [x / y]) ∧
      MOK (Function.update st r [x / y]) :=
  ⟨safeExec_setDiv hm.1 (mok_reg hm hr) (isScalar_bounds hr).2.2.1
    (by rw [ha]; rfl) (by rw [hb]; rfl) hy, mok_upd_reg hm hr (x / y)⟩

lemma ifLE_go (a b : ℕ) (t e : Prog) {x y : ℝ} {st : Stacks}
    (ha : st a = [x]) (hb : st b = [y]) {Q : Stacks → Prop}
    (ht : x ≤ y → ∃ s', SafeExec t st s' ∧ Q s')
    (he : ¬ x ≤ y → ∃ s', SafeExec e st s' ∧ Q s') :
    ∃ s', SafeExec (.ifLE a b t e) st s' ∧ Q s' := by
  by_cases h : x ≤ y
  · obtain ⟨s', hs, hq⟩ := ht h
    exact ⟨s', safeExec_ifLE_true (by rw [ha]; rfl) (by rw [hb]; rfl) h hs, hq⟩
  · obtain ⟨s', hs, hq⟩ := he h
    exact ⟨s', safeExec_ifLE_false (by rw [ha]; rfl) (by rw [hb]; rfl) h hs, hq⟩

lemma ifLt_go (a b : ℕ) (t e : Prog) {x y : ℝ} {st : Stacks}
    (ha : st a = [x]) (hb : st b = [y]) {Q : Stacks → Prop}
    (ht : x < y → ∃ s', SafeExec t st s' ∧ Q s')
    (he : y ≤ x → ∃ s', SafeExec e st s' ∧ Q s') :
    ∃ s', SafeExec (ifLt a b t e) st s' ∧ Q s' := by
  by_cases h : x < y
  · obtain ⟨s', hs, hq⟩ := ht h
    exact ⟨s', safeExec_ifLt_true (by rw [ha]; rfl) (by rw [hb]; rfl) h hs, hq⟩
  · obtain ⟨s', hs, hq⟩ := he (le_of_not_gt h)
    exact ⟨s', safeExec_ifLt_false (by rw [ha]; rfl) (by rw [hb]; rfl) (le_of_not_gt h) hs, hq⟩

lemma ifEq_go (a b : ℕ) (t e : Prog) {x y : ℝ} {st : Stacks}
    (ha : st a = [x]) (hb : st b = [y]) {Q : Stacks → Prop}
    (ht : x = y → ∃ s', SafeExec t st s' ∧ Q s')
    (he : x ≠ y → ∃ s', SafeExec e st s' ∧ Q s') :
    ∃ s', SafeExec (ifEq a b t e) st s' ∧ Q s' := by
  by_cases h : x = y
  · obtain ⟨s', hs, hq⟩ := ht h
    exact ⟨s', safeExec_ifEq_true (by rw [ha]; rfl) (by rw [hb]; rfl) h hs, hq⟩
  · obtain ⟨s', hs, hq⟩ := he h
    exact ⟨s', safeExec_ifEq_false (by rw [ha]; rfl) (by rw [hb]; rfl) h hs, hq⟩

lemma readAt_wf (arr idx dst s : ℕ) (h1 : arr ≠ s) (h2 : dst ≠ s)
    (h3 : 55 ≠ s) (h4 : 9 ≠ s) (h5 : 8 ≠ s) :
    (readAt arr idx dst).writes s = false := by
  have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt := idx) h1 h3 h4 h5
  have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt := idx) h3 h1 h4 h5
  simp [readAt, setCopy, Prog.writes, w1, w2, opWrites, h2, h5]

lemma writeAt_wf (arr idx val s : ℕ) (h1 : arr ≠ s)
    (h3 : 55 ≠ s) (h4 : 9 ≠ s) (h5 : 8 ≠ s) :
    (writeAt arr idx val).writes s = false := by
  have w1 := revMove_writes_false (src := arr) (dst := 55) (cnt := idx) h1 h3 h4 h5
  have w2 := revMove_writes_false (src := 55) (dst := arr) (cnt := idx) h3 h1 h4 h5
  simp [writeAt, Prog.writes, w1, w2, opWrites, h1]

lemma readAt_pres {arr idx dst : ℕ} {l : List ℝ} {i : ℕ} {st0 : Stacks}
    (harr : isArr arr = true) (hidx : isScalar idx = true) (hdst : isScalar dst = true)
    (hid : idx ≠ dst)
    (hm0 : MOK st0) (harr0 : st0 arr = l) (hidx0 : st0 idx = [(i : ℝ)]) (hi : i < l.length) :
    ∃ stf, SafeExec (readAt arr idx dst) st0 stf ∧ MOK stf ∧ stf dst = [l[i]] ∧
      (∀ s, s ≠ dst → s ≠ 55 → s ≠ 9 → s ≠ 8 → stf s = st0 s) := by
  obtain ⟨stf, hex, hmf, hd, ha⟩ := readAt_mok harr hidx hdst hid hm0 harr0 hidx0 hi
  refine ⟨stf, hex, hmf, hd, fun s h1 h2 h3 h4 => ?_⟩
  by_cases hsa : s = arr
  · subst hsa; exact ha.trans harr0.symm
  · exact hex.2 s (readAt_wf arr idx dst s (Ne.symm hsa) (Ne.symm h1)
      (Ne.symm h2) (Ne.symm h3) (Ne.symm h4))

lemma readNat_pres {arr idx dst : ℕ} {l : List ℕ} {i : ℕ} {st0 : Stacks}
    (harr : isArr arr = true) (hidx : isScalar idx = true) (hdst : isScalar dst = true)
    (hid : idx ≠ dst)
    (hm0 : MOK st0) (harr0 : st0 arr = natListCast l) (hidx0 : st0 idx = [(i : ℝ)])
    (hi : i < l.length) :
    ∃ stf, SafeExec (readAt arr idx dst) st0 stf ∧ MOK stf ∧
      stf dst = [((l.getD i 0 : ℕ) : ℝ)] ∧
      (∀ s, s ≠ dst → s ≠ 55 → s ≠ 9 → s ≠ 8 → stf s = st0 s) := by
  have hi' : i < (natListCast l).length := by
    simp [natListCast, hi]
  obtain ⟨stf, hex, hmf, hd, hp⟩ := readAt_pres harr hidx hdst hid hm0 harr0 hidx0 hi'
  have hval : (natListCast l)[i] = ((l.getD i 0 : ℕ) : ℝ) := by
    simp [natListCast, List.getD, List.getElem?_eq_getElem hi]
  exact ⟨stf, hex, hmf, hval ▸ hd, hp⟩

def Ctx (rs : List Rect) (k m : ℕ) (gs rx ry : List ℕ) (st : Stacks) : Prop :=
  let n := rs.length
  let nx := 2 * n + 2 * m
  MOK st ∧
  st 12 = rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]) ∧
  st 17 = natListCast gs ∧ st 18 = natListCast rx ∧ st 19 = natListCast ry ∧
  st 10 = [(k : ℝ)] ∧ st 11 = [(n : ℝ)] ∧ st 13 = [(m : ℝ)] ∧
  st 14 = [(nx : ℝ)] ∧ st 15 = [((3 * m : ℕ) : ℝ)] ∧
  gs.length = m ∧ rx.length = nx ∧ ry.length = nx ∧
  (∀ i (hi : i < gs.length), gs[i] < k) ∧
  (∀ t (ht : t < rx.length), rx[t] < nx) ∧
  (∀ t (ht : t < ry.length), ry[t] < nx)

def isCtxStack (s : ℕ) : Bool :=
  s == 12 || s == 17 || s == 18 || s == 19 ||
  s == 10 || s == 11 || s == 13 || s == 14 || s == 15

lemma ctx_transfer {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {s1 s2 : Stacks}
    (hc : Ctx rs k m gs rx ry s1) (hm : MOK s2)
    (hp : ∀ s, isCtxStack s = true → s2 s = s1 s) :
    Ctx rs k m gs rx ry s2 :=
  ⟨hm, (hp 12 rfl).trans hc.2.1, (hp 17 rfl).trans hc.2.2.1,
   (hp 18 rfl).trans hc.2.2.2.1, (hp 19 rfl).trans hc.2.2.2.2.1,
   (hp 10 rfl).trans hc.2.2.2.2.2.1, (hp 11 rfl).trans hc.2.2.2.2.2.2.1,
   (hp 13 rfl).trans hc.2.2.2.2.2.2.2.1, (hp 14 rfl).trans hc.2.2.2.2.2.2.2.2.1,
   (hp 15 rfl).trans hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2⟩

lemma ctx_upd {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {st : Stacks}
    (hc : Ctx rs k m gs rx ry st) (r : ℕ) (hr : isScalar r = true)
    (hnc : isCtxStack r = false) (v : ℝ) :
    Ctx rs k m gs rx ry (Function.update st r [v]) :=
  ctx_transfer hc (mok_upd_reg hc.1 hr v) fun s hs =>
    Function.update_of_ne (fun e => by rw [e, hnc] at hs; cases hs) _ _

lemma ctx_read {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {s1 s2 : Stacks}
    (hc : Ctx rs k m gs rx ry s1) (hm : MOK s2) {dst : ℕ} (hnc : isCtxStack dst = false)
    (hp : ∀ s, s ≠ dst → s ≠ 55 → s ≠ 9 → s ≠ 8 → s2 s = s1 s) :
    Ctx rs k m gs rx ry s2 :=
  ctx_transfer hc hm fun s hs => hp s
    (fun e => by rw [e, hnc] at hs; cases hs)
    (fun e => by rw [e] at hs; cases hs)
    (fun e => by rw [e] at hs; cases hs)
    (fun e => by rw [e] at hs; cases hs)

def hasValProg (arr valReg outReg : ℕ) : Prog :=
  Prog.seq (setQ outReg 0)
  (forNat 27 14 (Prog.seq (readAt arr 27 29) (ifEq 29 valReg (setQ outReg 1) .skip)))

lemma hasValProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry rk : List ℕ}
    {arr valReg outReg v : ℕ} {st0 : Stacks}
    (harr : isArr arr = true)
    (hval : isScalar valReg = true ∧ valReg ≠ outReg ∧ valReg ≠ 27 ∧ valReg ≠ 29 ∧
      isCtxStack valReg = false)
    (hout : isScalar outReg = true ∧ outReg ≠ 27 ∧ outReg ≠ 29 ∧ isCtxStack outReg = false)
    (hctx0 : Ctx rs k m gs rx ry st0)
    (harr0 : st0 arr = natListCast rk) (hrkl : rk.length = 2 * rs.length + 2 * m)
    (hval0 : st0 valReg = [(v : ℝ)]) :
    ∃ stf, SafeExec (hasValProg arr valReg outReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf arr = natListCast rk ∧ stf valReg = [(v : ℝ)] ∧
      stf outReg = [if HasRankVal rk v then 1 else 0] ∧
      (∀ s, s ≠ outReg → s ≠ 27 → s ≠ 29 → s ≠ 55 → s ≠ 9 → s ≠ 8 → stf s = st0 s) := by
  classical
  set nx := 2 * rs.length + 2 * m
  obtain ⟨h0, _⟩ := setZero_mok outReg hout.1 hctx0.1
  set st1 := Function.update st0 outReg [(0 : ℝ)]
  have hctx1 : Ctx rs k m gs rx ry st1 := ctx_upd hctx0 outReg hout.1 hout.2.2.2 0
  have bao : arr ≠ outReg := fun e => by
    have := (isArr_bounds harr).2.2; rw [e, hout.1] at this; cases this
  have bap : arr ≠ 27 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have bax : arr ≠ 29 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have banx : arr ≠ 14 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  let body : Prog := Prog.seq (readAt arr 27 29) (ifEq 29 valReg (setQ outReg 1) .skip)
  have hwlim : body.writes 14 = false := by
    have hr := readAt_wf arr 27 29 14 banx (by omega) (by omega) (by omega) (by omega)
    have ho : outReg ≠ 14 := fun e => by have := hout.2.2.2; rw [e] at this; cases this
    simp [body, ifEq, setQ, Prog.writes, hr, opWrites, ho]
  let P (t : ℕ) (st : Stacks) : Prop :=
    Ctx rs k m gs rx ry st ∧ st arr = natListCast rk ∧ st valReg = [(v : ℝ)] ∧
    st outReg = [if ∃ j < t, rk.getD j 0 = v then 1 else 0] ∧
    (∀ s, s ≠ outReg → s ≠ 27 → s ≠ 29 → s ≠ 55 → s ≠ 9 → s ≠ 8 → st s = st0 s)
  obtain ⟨stf, hfor, _, _, _, hpf⟩ := forNat_mok (idx := 27) (lim := 14) nx P
    (by rfl) (by rfl) (by omega) hwlim hctx1.1 hctx1.2.2.2.2.2.2.2.2.1
    ⟨hctx1, by simp [st1, Function.update_of_ne bao, harr0],
     by simp [st1, Function.update_of_ne hval.2.1, hval0],
     by simp [st1],
     fun s h1 _ _ _ _ _ => Function.update_of_ne h1 _ _⟩
    (fun _ st u ⟨hc, ha, hv, ho, hp⟩ =>
      ⟨ctx_upd hc 27 rfl rfl u, by simp [Function.update_of_ne bap, ha],
       by simp [Function.update_of_ne hval.2.2.1, hv],
       by simp [Function.update_of_ne hout.2.1, ho],
       fun s h1 h2 h3 h4 h5 h6 => (Function.update_of_ne h2 _ _).trans (hp s h1 h2 h3 h4 h5 h6)⟩)
    (fun t htn st _ hp _ ⟨hc, ha, hv, ho, hpr⟩ => by
      obtain ⟨s1, hr1, hm1, hx1, hpr1⟩ := readNat_pres (arr := arr) (idx := 27) (dst := 29)
        harr rfl rfl (by omega) hc.1 ha hp (hrkl.symm ▸ htn)
      have hc1 := ctx_read hc hm1 (dst := 29) rfl hpr1
      have hv1 : s1 valReg = [(v : ℝ)] :=
        (hpr1 valReg hval.2.2.2.1 (isScalar_bounds hval.1).2.1
          (isScalar_bounds hval.1).2.2.2.1 (isScalar_bounds hval.1).2.2.1).trans hv
      have ho1 : s1 outReg = _ :=
        (hpr1 outReg hout.2.2.1 (isScalar_bounds hout.1).2.1
          (isScalar_bounds hout.1).2.2.2.1 (isScalar_bounds hout.1).2.2.1).trans ho
      have ha1 : s1 arr = natListCast rk :=
        (hpr1 arr bax (isArr_bounds harr).2.1 (by have b := (isArr_bounds harr).1; omega)
          (by have b := (isArr_bounds harr).1; omega)).trans ha
      have hp1 : s1 27 = [(t : ℝ)] :=
        (hpr1 27 (by omega) (by omega) (by omega) (by omega)).trans hp
      obtain ⟨s2, hif, hc2, hp2, ha2, hv2, ho2, hpr2⟩ :=
        ifEq_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 27 = [(t : ℝ)] ∧
            s' arr = natListCast rk ∧ s' valReg = [(v : ℝ)] ∧
            s' outReg = [if ∃ j < t + 1, rk.getD j 0 = v then 1 else 0] ∧
            ∀ s, s ≠ outReg → s ≠ 27 → s ≠ 29 → s ≠ 55 → s ≠ 9 → s ≠ 8 → s' s = st0 s)
          29 valReg (setQ outReg 1) .skip hx1 hv1
          (fun heq => by
            have heqn : rk.getD t 0 = v := Nat.cast_injective heq
            have hex : ∃ j < t + 1, rk.getD j 0 = v := ⟨t, Nat.lt_succ_self t, heqn⟩
            obtain ⟨hs, _⟩ := setOne_mok outReg hout.1 hc1.1
            refine ⟨_, hs, ctx_upd hc1 outReg hout.1 hout.2.2.2 1,
              by simp [Function.update_of_ne hout.2.1.symm, hp1],
              by simp [Function.update_of_ne bao, ha1],
              by simp [Function.update_of_ne hval.2.1, hv1],
              by simp only [Function.update_self, if_pos hex],
              fun s k1 k2 k3 k4 k5 k6 => (Function.update_of_ne k1 _ _).trans
                ((hpr1 s k3 k4 k5 k6).trans (hpr s k1 k2 k3 k4 k5 k6))⟩)
          (fun hne => by
            have hnen : rk.getD t 0 ≠ v := fun e => hne (by rw [e])
            have hiff : (∃ j < t + 1, rk.getD j 0 = v) ↔ (∃ j < t, rk.getD j 0 = v) :=
              ⟨fun ⟨j, hj, ej⟩ => ⟨j, by by_cases h : j = t; exact absurd (h ▸ ej) hnen; omega,
                ej⟩,
               fun ⟨j, hj, ej⟩ => ⟨j, by omega, ej⟩⟩
            refine ⟨s1, safeExec_skip s1, hc1, hp1, ha1, hv1, by simp only [hiff]; exact ho1,
              fun s k1 k2 k3 k4 k5 k6 => (hpr1 s k3 k4 k5 k6).trans (hpr s k1 k2 k3 k4 k5 k6)⟩)
      exact ⟨s2, safeExec_seq hr1 hif, hc2.1, hp2, hc2, ha2, hv2, ho2, hpr2⟩)
  have hiff : (∃ j < nx, rk.getD j 0 = v) ↔ HasRankVal rk v := by
    constructor
    · rintro ⟨j, hj, ej⟩
      have hj' : j < rk.length := hrkl.symm ▸ hj
      exact ⟨j, hj', by simpa [List.getD, List.getElem?_eq_getElem hj'] using ej⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hrkl ▸ hj, by simp [List.getD, List.getElem?_eq_getElem hj]⟩
  refine ⟨stf, safeExec_seq h0 hfor, hpf.1, hpf.2.1, hpf.2.2.1, ?_, hpf.2.2.2.2⟩
  simp only [← hiff]; exact hpf.2.2.2.1

def inBoxProg (x1 x2 y1 y2 aReg a1Reg bReg b1Reg outReg : ℕ) : Prog :=
  Prog.seq (setQ outReg 0)
  (.ifLE x1 aReg (
    .ifLE a1Reg x2 (
      .ifLE y1 bReg (
        .ifLE b1Reg y2 (setQ outReg 1) .skip
      ) .skip
    ) .skip
  ) .skip)

lemma inBoxProg_spec (x1 x2 y1 y2 aReg a1Reg bReg b1Reg outReg : ℕ)
    (hout : isScalar outReg = true)
    (hne : outReg ≠ x1 ∧ outReg ≠ x2 ∧ outReg ≠ y1 ∧ outReg ≠ y2 ∧
      outReg ≠ aReg ∧ outReg ≠ a1Reg ∧ outReg ≠ bReg ∧ outReg ≠ b1Reg)
    {vx1 vx2 vy1 vy2 va va1 vb vb1 : ℕ} {st0 : Stacks} (hm0 : MOK st0)
    (hx1 : st0 x1 = [(vx1 : ℝ)]) (hx2 : st0 x2 = [(vx2 : ℝ)])
    (hy1 : st0 y1 = [(vy1 : ℝ)]) (hy2 : st0 y2 = [(vy2 : ℝ)])
    (ha : st0 aReg = [(va : ℝ)]) (ha1 : st0 a1Reg = [(va1 : ℝ)])
    (hb : st0 bReg = [(vb : ℝ)]) (hb1 : st0 b1Reg = [(vb1 : ℝ)]) :
    let cond := vx1 ≤ va ∧ va1 ≤ vx2 ∧ vy1 ≤ vb ∧ vb1 ≤ vy2
    ∃ stf, SafeExec (inBoxProg x1 x2 y1 y2 aReg a1Reg bReg b1Reg outReg) st0 stf ∧
      stf = Function.update st0 outReg [if cond then 1 else 0] ∧ MOK stf := by
  classical
  intro cond
  obtain ⟨h0, hm1⟩ := setZero_mok outReg hout hm0
  set st1 := Function.update st0 outReg [(0 : ℝ)]
  have e1 : st1 x1 = [(vx1 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.1.symm, hx1]
  have e2 : st1 x2 = [(vx2 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.1.symm, hx2]
  have e3 : st1 y1 = [(vy1 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.1.symm, hy1]
  have e4 : st1 y2 = [(vy2 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.2.1.symm, hy2]
  have ea : st1 aReg = [(va : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.2.2.1.symm, ha]
  have ea1 : st1 a1Reg = [(va1 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.2.2.2.1.symm, ha1]
  have eb : st1 bReg = [(vb : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.2.2.2.2.1.symm, hb]
  have eb1 : st1 b1Reg = [(vb1 : ℝ)] := by
    simp [st1, Function.update_of_ne hne.2.2.2.2.2.2.2.symm, hb1]
  have hcast : ∀ p q : ℕ, ((p : ℝ) ≤ (q : ℝ)) ↔ p ≤ q := fun _ _ => Nat.cast_le
  obtain ⟨stf, hif, heq, hmf⟩ := ifLE_go (Q := fun s' => s' =
    Function.update st0 outReg [if cond then 1 else 0] ∧ MOK s') x1 aReg _ .skip e1 ea
    (fun c1 => ifLE_go a1Reg x2 _ .skip ea1 e2
      (fun c2 => ifLE_go y1 bReg _ .skip e3 eb
        (fun c3 => ifLE_go b1Reg y2 (setQ outReg 1) .skip eb1 e4
          (fun c4 => by
            have hc : cond := ⟨(hcast _ _).mp c1, (hcast _ _).mp c2,
              (hcast _ _).mp c3, (hcast _ _).mp c4⟩
            obtain ⟨hs, hms⟩ := setOne_mok outReg hout hm1
            exact ⟨_, hs, by simp [st1, hc], hms⟩)
          (fun c4 => ⟨st1, safeExec_skip st1,
            by have : ¬ cond := fun h => c4 ((hcast _ _).mpr h.2.2.2); simp [st1, this], hm1⟩))
        (fun c3 => ⟨st1, safeExec_skip st1,
          by have : ¬ cond := fun h => c3 ((hcast _ _).mpr h.2.2.1); simp [st1, this], hm1⟩))
      (fun c2 => ⟨st1, safeExec_skip st1,
        by have : ¬ cond := fun h => c2 ((hcast _ _).mpr h.2.1); simp [st1, this], hm1⟩))
    (fun c1 => ⟨st1, safeExec_skip st1,
      by have : ¬ cond := fun h => c1 ((hcast _ _).mpr h.1); simp [st1, this], hm1⟩)
  exact ⟨stf, safeExec_seq h0 hif, heq, hmf⟩

def inTileAtProg (idxReg outReg : ℕ) : Prog :=
  Prog.seq (setMul 27 5 11)
  (Prog.seq (setAdd 27 27 idxReg)
  (Prog.seq (setAdd 28 27 13)
  (Prog.seq (readAt 18 27 29)
  (Prog.seq (readAt 18 28 30)
  (Prog.seq (readAt 19 27 31)
  (Prog.seq (readAt 19 28 32)
  (inBoxProg 29 30 31 32 25 48 26 49 outReg)))))))

lemma inTileAtProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {idxReg outReg i a b : ℕ} {st0 : Stacks}
    (hidx : isScalar idxReg = true ∧ idxReg ≠ 27 ∧ idxReg ≠ 28 ∧ idxReg ≠ 29 ∧ idxReg ≠ 30 ∧
      idxReg ≠ 31 ∧ idxReg ≠ 32 ∧ idxReg ≠ outReg)
    (hout : isScalar outReg = true ∧ outReg ≠ 29 ∧ outReg ≠ 30 ∧ outReg ≠ 31 ∧ outReg ≠ 32 ∧
      outReg ≠ 25 ∧ outReg ≠ 48 ∧ outReg ≠ 26 ∧ outReg ≠ 49 ∧ isCtxStack outReg = false)
    (hctx0 : Ctx rs k m gs rx ry st0) (hi : i < m)
    (hidx0 : st0 idxReg = [(i : ℝ)])
    (ha : st0 25 = [(a : ℝ)]) (ha1 : st0 48 = [((a + 1 : ℕ) : ℝ)])
    (hb : st0 26 = [(b : ℝ)]) (hb1 : st0 49 = [((b + 1 : ℕ) : ℝ)]) :
    ∃ stf, SafeExec (inTileAtProg idxReg outReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf outReg = [if InTileCell rs.length m rx ry i a b then 1 else 0] ∧
      (∀ s, s ≠ 27 → s ≠ 28 → s ≠ 29 → s ≠ 30 → s ≠ 31 → s ≠ 32 → s ≠ outReg →
        s ≠ 55 → s ≠ 9 → s ≠ 8 → stf s = st0 s) := by
  classical
  set n := rs.length
  obtain ⟨e1, _⟩ := setMul_mok 27 5 11 (by rfl) hctx0.1 hctx0.1.1.2.2.2.2.1 hctx0.2.2.2.2.2.2.1
  set s1 := Function.update st0 27 [2 * (n : ℝ)]
  have c1 := ctx_upd hctx0 27 rfl rfl (2 * (n : ℝ))
  obtain ⟨e2, _⟩ := setAdd_mok 27 27 idxReg (by rfl) c1.1 (Function.update_self ..)
    (by rw [Function.update_of_ne hidx.2.1]; exact hidx0)
  have hpv : 2 * (n : ℝ) + (i : ℝ) = ((2 * n + i : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpv] at e2
  set s2 := Function.update s1 27 [((2 * n + i : ℕ) : ℝ)]
  have c2 := ctx_upd c1 27 rfl rfl ((2 * n + i : ℕ) : ℝ)
  obtain ⟨e3, _⟩ := setAdd_mok 28 27 13 (by rfl) c2.1 (Function.update_self ..) c2.2.2.2.2.2.2.2.1
  have hqv : ((2 * n + i : ℕ) : ℝ) + (m : ℝ) = ((2 * n + m + i : ℕ) : ℝ) := by
    push_cast; ring
  rw [hqv] at e3
  set s3 := Function.update s2 28 [((2 * n + m + i : ℕ) : ℝ)]
  have c3 := ctx_upd c2 28 rfl rfl ((2 * n + m + i : ℕ) : ℝ)
  have hrxl : rx.length = 2 * n + 2 * m := c3.2.2.2.2.2.2.2.2.2.2.2.1
  have hryl : ry.length = 2 * n + 2 * m := c3.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s4, e4, m4, hx4, p4⟩ := readNat_pres (arr := 18) (idx := 27) (dst := 29)
    rfl rfl rfl (by omega) c3.1 c3.2.2.2.1 (by
      rw [Function.update_of_ne (by omega)];
      exact Function.update_self ..) (by omega)
  have c4 := ctx_read c3 m4 (dst := 29) rfl p4
  obtain ⟨s5, e5, m5, hy5, p5⟩ := readNat_pres (arr := 18) (idx := 28) (dst := 30)
    rfl rfl rfl (by omega) c4.1 c4.2.2.2.1
    (by
      rw [p4 28 (by omega) (by omega) (by omega) (by omega)];
      exact Function.update_self ..) (by omega)
  have c5 := ctx_read c4 m5 (dst := 30) rfl p5
  obtain ⟨s6, e6, m6, hz6, p6⟩ := readNat_pres (arr := 19) (idx := 27) (dst := 31)
    rfl rfl rfl (by omega) c5.1 c5.2.2.2.2.1
    (by
      rw [p5 27 (by omega) (by omega) (by omega) (by omega),
        p4 27 (by omega) (by omega) (by omega) (by omega)];
              (repeat rw [Function.update_of_ne (by omega)]);
              exact Function.update_self ..) (by omega)
  have c6 := ctx_read c5 m6 (dst := 31) rfl p6
  obtain ⟨s7, e7, m7, hw7, p7⟩ := readNat_pres (arr := 19) (idx := 28) (dst := 32)
    rfl rfl rfl (by omega) c6.1 c6.2.2.2.2.1
    (by
      rw [p6 28 (by omega) (by omega) (by omega) (by omega),
        p5 28 (by omega) (by omega) (by omega) (by omega),
            p4 28 (by omega) (by omega) (by omega) (by omega)];
      exact Function.update_self ..) (by omega)
  have c7 := ctx_read c6 m7 (dst := 32) rfl p7
  have hpr7 : ∀ s, s ≠ 27 → s ≠ 28 → s ≠ 29 → s ≠ 30 → s ≠ 31 → s ≠ 32 →
      s ≠ 55 → s ≠ 9 → s ≠ 8 → s7 s = st0 s := fun s k1 k2 k3 k4 k5 k6 k7 k8 k9 => by
    rw [p7 s k6 k7 k8 k9, p6 s k5 k7 k8 k9, p5 s k4 k7 k8 k9, p4 s k3 k7 k8 k9]
    rw [Function.update_of_ne k2, Function.update_of_ne k1, Function.update_of_ne k1]
  obtain ⟨s8, e8, heq8, _⟩ := inBoxProg_spec 29 30 31 32 25 48 26 49 outReg hout.1
    ⟨hout.2.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2.1, hout.2.2.2.2.2.1,
     hout.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2.2.1⟩ c7.1
    (by
      rw [p7 29 (by omega) (by omega) (by omega) (by omega),
        p6 29 (by omega) (by omega) (by omega) (by omega),
            p5 29 (by omega) (by omega) (by omega) (by omega)]; exact hx4)
    (by
      rw [p7 30 (by omega) (by omega) (by omega) (by omega),
        p6 30 (by omega) (by omega) (by omega) (by omega)]; exact hy5)
    (by rw [p7 31 (by omega) (by omega) (by omega) (by omega)]; exact hz6)
    hw7
    (by
      rw [hpr7 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact ha)
    (by
      rw [hpr7 48 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact ha1)
    (by
      rw [hpr7 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hb)
    (by
      rw [hpr7 49 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hb1)
  subst heq8
  refine ⟨_, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 (safeExec_seq e6 (safeExec_seq e7 e8)))))),
    ctx_upd c7 outReg hout.1 hout.2.2.2.2.2.2.2.2.2
      (if rx.getD (2 * n + i) 0 ≤ a ∧ a + 1 ≤ rx.getD (2 * n + m + i) 0 ∧
          ry.getD (2 * n + i) 0 ≤ b ∧ b + 1 ≤ ry.getD (2 * n + m + i) 0 then 1 else 0),
    by rw [Function.update_self]; congr 1; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl),
    fun s k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      (Function.update_of_ne k7 _ _).trans (hpr7 s k1 k2 k3 k4 k5 k6 k8 k9 k10)⟩

def inRectAtProg (idxReg outReg : ℕ) : Prog :=
  Prog.seq (setAdd 28 11 idxReg)
  (Prog.seq (readAt 18 idxReg 29)
  (Prog.seq (readAt 18 28 30)
  (Prog.seq (readAt 19 idxReg 31)
  (Prog.seq (readAt 19 28 32)
  (inBoxProg 29 30 31 32 25 48 26 49 outReg)))))

lemma inRectAtProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {idxReg outReg j a b : ℕ} {st0 : Stacks}
    (hidx : isScalar idxReg = true ∧ idxReg ≠ 28 ∧ idxReg ≠ 29 ∧ idxReg ≠ 30 ∧
      idxReg ≠ 31 ∧ idxReg ≠ 32 ∧ idxReg ≠ outReg)
    (hout : isScalar outReg = true ∧ outReg ≠ 29 ∧ outReg ≠ 30 ∧ outReg ≠ 31 ∧ outReg ≠ 32 ∧
      outReg ≠ 25 ∧ outReg ≠ 48 ∧ outReg ≠ 26 ∧ outReg ≠ 49 ∧ isCtxStack outReg = false)
    (hctx0 : Ctx rs k m gs rx ry st0) (hj : j < rs.length)
    (hidx0 : st0 idxReg = [(j : ℝ)])
    (ha : st0 25 = [(a : ℝ)]) (ha1 : st0 48 = [((a + 1 : ℕ) : ℝ)])
    (hb : st0 26 = [(b : ℝ)]) (hb1 : st0 49 = [((b + 1 : ℕ) : ℝ)]) :
    ∃ stf, SafeExec (inRectAtProg idxReg outReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf outReg = [if InRectCell rs.length rx ry j a b then 1 else 0] ∧
      (∀ s, s ≠ 28 → s ≠ 29 → s ≠ 30 → s ≠ 31 → s ≠ 32 → s ≠ outReg →
        s ≠ 55 → s ≠ 9 → s ≠ 8 → stf s = st0 s) := by
  classical
  set n := rs.length
  obtain ⟨e1, _⟩ := setAdd_mok 28 11 idxReg (by rfl) hctx0.1 hctx0.2.2.2.2.2.2.1 hidx0
  have hqv : (n : ℝ) + (j : ℝ) = ((n + j : ℕ) : ℝ) := by
    push_cast; ring
  rw [hqv] at e1
  set s1 := Function.update st0 28 [((n + j : ℕ) : ℝ)]
  have c1 := ctx_upd hctx0 28 rfl rfl ((n + j : ℕ) : ℝ)
  have hrxl : rx.length = 2 * n + 2 * m := c1.2.2.2.2.2.2.2.2.2.2.2.1
  have hryl : ry.length = 2 * n + 2 * m := c1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bi := isScalar_bounds hidx.1
  obtain ⟨s2, e2, m2, hx2, p2⟩ := readNat_pres (arr := 18) (idx := idxReg) (dst := 29)
    rfl hidx.1 rfl hidx.2.2.1 c1.1 c1.2.2.2.1
    (by rw [Function.update_of_ne hidx.2.1]; exact hidx0) (by omega)
  have c2 := ctx_read c1 m2 (dst := 29) rfl p2
  obtain ⟨s3, e3, m3, hy3, p3⟩ := readNat_pres (arr := 18) (idx := 28) (dst := 30)
    rfl rfl rfl (by omega) c2.1 c2.2.2.2.1
    (by rw [p2 28 (by omega) (by omega) (by omega) (by omega)]; exact Function.update_self ..)
    (by omega)
  have c3 := ctx_read c2 m3 (dst := 30) rfl p3
  obtain ⟨s4, e4, m4, hz4, p4⟩ := readNat_pres (arr := 19) (idx := idxReg) (dst := 31)
    rfl hidx.1 rfl hidx.2.2.2.2.1 c3.1 c3.2.2.2.2.1
    (by
      rw [p3 idxReg hidx.2.2.2.1 bi.2.1 bi.2.2.2.1 bi.2.2.1,
        p2 idxReg hidx.2.2.1 bi.2.1 bi.2.2.2.1 bi.2.2.1]
      rw [Function.update_of_ne hidx.2.1]; exact hidx0) (by omega)
  have c4 := ctx_read c3 m4 (dst := 31) rfl p4
  obtain ⟨s5, e5, m5, hw5, p5⟩ := readNat_pres (arr := 19) (idx := 28) (dst := 32)
    rfl rfl rfl (by omega) c4.1 c4.2.2.2.2.1
    (by
      rw [p4 28 (by omega) (by omega) (by omega) (by omega),
        p3 28 (by omega) (by omega) (by omega) (by omega),
            p2 28 (by omega) (by omega) (by omega) (by omega)]; exact Function.update_self ..)
    (by omega)
  have c5 := ctx_read c4 m5 (dst := 32) rfl p5
  have hpr5 : ∀ s, s ≠ 28 → s ≠ 29 → s ≠ 30 → s ≠ 31 → s ≠ 32 →
      s ≠ 55 → s ≠ 9 → s ≠ 8 → s5 s = st0 s := fun s k2 k3 k4 k5 k6 k7 k8 k9 => by
    rw [p5 s k6 k7 k8 k9, p4 s k5 k7 k8 k9, p3 s k4 k7 k8 k9, p2 s k3 k7 k8 k9]
    exact Function.update_of_ne k2 _ _
  obtain ⟨s6, e6, heq6, _⟩ := inBoxProg_spec 29 30 31 32 25 48 26 49 outReg hout.1
    ⟨hout.2.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2.1, hout.2.2.2.2.2.1,
     hout.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2.2.1⟩ c5.1
    (by
      rw [p5 29 (by omega) (by omega) (by omega) (by omega),
        p4 29 (by omega) (by omega) (by omega) (by omega),
            p3 29 (by omega) (by omega) (by omega) (by omega)]; exact hx2)
    (by
      rw [p5 30 (by omega) (by omega) (by omega) (by omega),
        p4 30 (by omega) (by omega) (by omega) (by omega)]; exact hy3)
    (by rw [p5 31 (by omega) (by omega) (by omega) (by omega)]; exact hz4)
    hw5
    (by
      rw [hpr5 25 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact ha)
    (by
      rw [hpr5 48 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact ha1)
    (by
      rw [hpr5 26 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hb)
    (by
      rw [hpr5 49 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hb1)
  subst heq6
  refine ⟨_, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 e6)))),
    ctx_upd c5 outReg hout.1 hout.2.2.2.2.2.2.2.2.2
      (if rx.getD j 0 ≤ a ∧ a + 1 ≤ rx.getD (n + j) 0 ∧
          ry.getD j 0 ≤ b ∧ b + 1 ≤ ry.getD (n + j) 0 then 1 else 0),
    by rw [Function.update_self]; congr 1; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl),
    fun s k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      (Function.update_of_ne k7 _ _).trans (hpr5 s k2 k3 k4 k5 k6 k8 k9 k10)⟩

def checkSurjProg (arr : ℕ) : Prog :=
  Prog.seq (hasValProg arr 1 33)
  (Prog.seq (.ifLE 2 33 .skip (setQ 22 0))
  (forNat 25 14 (
    Prog.seq (setAdd 26 25 2)
    (ifLt 26 14 (
      Prog.seq (hasValProg arr 26 33)
      (.ifLE 2 33 (
        Prog.seq (hasValProg arr 25 34)
        (.ifLE 2 34 .skip (setQ 22 0))) .skip)) .skip))))

lemma checkSurjProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry rk : List ℕ}
    {arr : ℕ} {ok0 : Bool} {st0 : Stacks}
    (harr : isArr arr = true)
    (hctx0 : Ctx rs k m gs rx ry st0)
    (harr0 : st0 arr = natListCast rk) (hrkl : rk.length = 2 * rs.length + 2 * m)
    (hok0 : st0 22 = [if ok0 then 1 else 0]) :
    ∃ stf, SafeExec (checkSurjProg arr) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 22 = [if ok0 ∧ IsSurjRank rk then 1 else 0] := by
  classical
  set nx := 2 * rs.length + 2 * m
  have banx : arr ≠ 14 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have bao : arr ≠ 22 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have baf1 : arr ≠ 33 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have bap : arr ≠ 27 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have bax : arr ≠ 29 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  obtain ⟨hz0, _⟩ := setZero_mok 33 (by rfl) hctx0.1
  have c_z := ctx_upd hctx0 33 rfl rfl 0
  have hw0 : (Prog.seq (readAt arr 27 29) (ifEq 29 1 (setQ 33 1) .skip)).writes 14 = false := by
    have hr := readAt_wf arr 27 29 14 banx (by omega) (by omega) (by omega) (by omega)
    simp [ifEq, setQ, Prog.writes, hr, opWrites]
  obtain ⟨s1, hf0, _, _, _, hp0⟩ := forNat_mok (idx := 27) (lim := 14) nx
    (fun t st => Ctx rs k m gs rx ry st ∧ st arr = natListCast rk ∧
      st 22 = [if ok0 then 1 else 0] ∧
      st 33 = [if ∃ j < t, rk.getD j 0 = 0 then 1 else 0])
    rfl rfl (by omega) hw0 c_z.1 c_z.2.2.2.2.2.2.2.2.1
    ⟨c_z, by simp [Function.update_of_ne baf1, harr0],
     by simp [hok0], by simp⟩
    (fun _ st u ⟨hc, ha, ho, hf⟩ =>
      ⟨ctx_upd hc 27 rfl rfl u, by simp [Function.update_of_ne bap, ha],
       by simp [ho],
       by simp [hf]⟩)
    (fun t htn st _ hp _ ⟨hc, ha, ho, hf⟩ => by
      obtain ⟨u1, er1, m1, hx1, pr1⟩ := readNat_pres (arr := arr) (idx := 27) (dst := 29)
        harr rfl rfl (by omega) hc.1 ha hp (hrkl.symm ▸ htn)
      have cu1 := ctx_read hc m1 (dst := 29) rfl pr1
      have ha1 : u1 arr = natListCast rk := (pr1 arr bax (isArr_bounds harr).2.1
        (by have b := (isArr_bounds harr).1; omega)
        (by have b := (isArr_bounds harr).1; omega)).trans ha
      have ho1 := (pr1 22 (by omega) (by omega) (by omega) (by omega)).trans ho
      have hf1 := (pr1 33 (by omega) (by omega) (by omega) (by omega)).trans hf
      have hp1 := (pr1 27 (by omega) (by omega) (by omega) (by omega)).trans hp
      obtain ⟨u2, eif, cu2, hp2, ha2, ho2, hf2⟩ :=
        ifEq_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 27 = [(t : ℝ)] ∧
            s' arr = natListCast rk ∧ s' 22 = [if ok0 then 1 else 0] ∧
            s' 33 = [if ∃ j < t + 1, rk.getD j 0 = 0 then 1 else 0])
          29 1 (setQ 33 1) .skip hx1 cu1.1.1.1
          (fun heq => by
            have hn : rk.getD t 0 = 0 := by
              exact_mod_cast heq
            have hex : ∃ j < t + 1, rk.getD j 0 = 0 := ⟨t, Nat.lt_succ_self t, hn⟩
            obtain ⟨es, _⟩ := setOne_mok 33 rfl cu1.1
            exact ⟨_, es, ctx_upd cu1 33 rfl rfl 1, by simp [hp1],
              by simp [Function.update_of_ne baf1, ha1], by simp [ho1],
              by simp only [Function.update_self, if_pos hex]⟩)
          (fun hne => by
            have hn : rk.getD t 0 ≠ 0 := fun e => hne (by rw [e]; simp)
            have hiff : (∃ j < t + 1, rk.getD j 0 = 0) ↔ (∃ j < t, rk.getD j 0 = 0) :=
              ⟨fun ⟨j, hj, ej⟩ => ⟨j, by by_cases h : j = t; exact absurd (h ▸ ej) hn; omega, ej⟩,
               fun ⟨j, hj, ej⟩ => ⟨j, by omega, ej⟩⟩
            exact ⟨u1, safeExec_skip u1, cu1, hp1, ha1, ho1, by simp only [hiff]; exact hf1⟩)
      exact ⟨u2, safeExec_seq er1 eif, cu2.1, hp2, cu2, ha2, ho2, hf2⟩)
  have h0iff : (∃ j < nx, rk.getD j 0 = 0) ↔ HasRankVal rk 0 := by
    constructor
    · rintro ⟨j, hj, ej⟩
      have hj' : j < rk.length := hrkl.symm ▸ hj
      exact ⟨j, hj', by simpa [List.getD, List.getElem?_eq_getElem hj'] using ej⟩
    · rintro ⟨j, hj, ej⟩
      exact ⟨j, hrkl ▸ hj, by simp [List.getD, List.getElem?_eq_getElem hj, ej]⟩
  have hf1_s1 : s1 33 = [if HasRankVal rk 0 then 1 else 0] := by
    simp only [← h0iff]; exact hp0.2.2.2
  obtain ⟨s2, eif0, c2, ha2, ho2⟩ :=
    ifLE_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' arr = natListCast rk ∧
        s' 22 = [if ok0 ∧ HasRankVal rk 0 then 1 else 0])
      2 33 .skip (setQ 22 0) hp0.1.1.1.2.1 hf1_s1
      (fun hle => by
        have hh : HasRankVal rk 0 := by
          by_contra h; rw [if_neg h] at hle; norm_num at hle
        exact ⟨s1, safeExec_skip s1, hp0.1, hp0.2.1, by simpa [hh] using hp0.2.2.1⟩)
      (fun hnle => by
        have hh : ¬ HasRankVal rk 0 := fun h => hnle (by rw [if_pos h])
        obtain ⟨es, _⟩ := setZero_mok 22 rfl hp0.1.1
        exact ⟨_, es, ctx_upd hp0.1 22 rfl rfl 0,
          by simp [Function.update_of_ne bao, hp0.2.1], by simp [hh]⟩)
  have baa : arr ≠ 25 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have bab : arr ≠ 26 := fun e => by have := (isArr_bounds harr).2.2; rw [e] at this; cases this
  have hwl2 : (Prog.seq (setAdd 26 25 2)
  (ifLt 26 14 (Prog.seq (hasValProg arr 26 33)
  (.ifLE 2 33 (Prog.seq (hasValProg arr 25 34) (.ifLE 2 34 .skip (setQ 22 0))) .skip))
      .skip)).writes 14 = false := by
    have hr := readAt_wf arr 27 29 14 banx (by omega) (by omega) (by omega) (by omega)
    simp [setAdd, ifLt, hasValProg, forNat, decReg, incReg, setSub, ifEq, setQ,
      Prog.writes, hr, opWrites]
  obtain ⟨s3, hfor2, _, _, _, hp2⟩ := forNat_mok (idx := 25) (lim := 14) nx
    (fun t st => Ctx rs k m gs rx ry st ∧ st arr = natListCast rk ∧
      st 22 = [if (ok0 ∧ HasRankVal rk 0) ∧
        (∀ a < t, a + 1 < rk.length → HasRankVal rk (a + 1) → HasRankVal rk a) then 1 else 0])
    rfl rfl (by omega) hwl2 c2.1 c2.2.2.2.2.2.2.2.2.1
    ⟨c2, ha2, by simpa using ho2⟩
    (fun _ st u ⟨hc, ha, ho⟩ =>
      ⟨ctx_upd hc 25 rfl rfl u, by simp [Function.update_of_ne baa, ha], by simp [ho]⟩)
    (fun a han st _ ha_reg hnx_reg ⟨hc, ha, ho⟩ => by
      obtain ⟨eb, _⟩ := setAdd_mok 26 25 2 rfl hc.1 ha_reg hc.1.1.2.1
      have hbv : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hbv] at eb
      set w1 := Function.update st 26 [((a + 1 : ℕ) : ℝ)]
      have cw1 := ctx_upd hc 26 rfl rfl ((a + 1 : ℕ) : ℝ)
      have haw1 : w1 arr = natListCast rk := by
        simp [w1, Function.update_of_ne bab, ha]
      have how1 := (show w1 22 = st 22 by simp [w1]).trans ho
      have harw1 : w1 25 = [(a : ℝ)] := by
        simp [w1, ha_reg]
      obtain ⟨w2, eilt, cw2, har2, haw2, how2⟩ :=
        ifLt_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 25 = [(a : ℝ)] ∧
            s' arr = natListCast rk ∧
            s' 22 = [if (ok0 ∧ HasRankVal rk 0) ∧
              (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) → HasRankVal rk x)
              then 1 else 0])
          26 14 _ .skip (by simp [w1] : w1 26 = [((a + 1 : ℕ) : ℝ)])
          cw1.2.2.2.2.2.2.2.2.1
          (fun hlt => by
            have hlt' : a + 1 < rk.length := by
              rw [hrkl]; exact_mod_cast hlt
            obtain ⟨w3, eh1, cw3, haw3, _, hfw3, pr3⟩ := hasValProg_spec (arr := arr) (valReg :=
              26) (outReg := 33) harr
              ⟨rfl, by omega, by omega, by omega, rfl⟩ ⟨rfl, by omega, by omega, rfl⟩
              cw1 haw1 hrkl (Function.update_self ..)
            have how3 := (pr3 22 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans how1
            have har3 := (pr3 25 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans harw1
            obtain ⟨w5, ebr, cw5, har5, haw5, how5⟩ := ifLE_go
              (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 25 = [(a : ℝ)] ∧
                s' arr = natListCast rk ∧
                s' 22 = [if (ok0 ∧ HasRankVal rk 0) ∧
                  (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) → HasRankVal rk x)
                  then 1 else 0])
              2 33 _ .skip cw3.1.1.2.1 hfw3
              (fun hle => by
                have hh1 : HasRankVal rk (a + 1) := by
                  by_contra h; rw [if_neg h] at hle;
                  norm_num at hle
                obtain ⟨w4, eh2, cw4, haw4, har4, hfw4, pr4⟩ := hasValProg_spec (arr :=
                  arr) (valReg := 25) (outReg := 34) harr
                  ⟨rfl, by omega, by omega, by omega, rfl⟩ ⟨rfl, by omega, by omega, rfl⟩
                  cw3 haw3 hrkl har3
                have how4 := (pr4 22 (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega)).trans how3
                obtain ⟨w5, eif2, cw5, har5, haw5, how5⟩ :=
                  ifLE_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 25 = [(a : ℝ)] ∧
                      s' arr = natListCast rk ∧
                      s' 22 = [if (ok0 ∧ HasRankVal rk 0) ∧
                        (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) → HasRankVal rk x)
                        then 1 else 0])
                    2 34 .skip (setQ 22 0) cw4.1.1.2.1 hfw4
                    (fun hle2 => by
                      have hh0 : HasRankVal rk a := by
                        by_contra h; rw [if_neg h] at hle2;
                        norm_num at hle2
                      have hiff : (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) →
                          HasRankVal rk x) ↔
                          (∀ x < a, x + 1 < rk.length → HasRankVal rk (x + 1) →
                            HasRankVal rk x) :=
                        ⟨fun H x hx => H x (by omega),
                         fun H x hx => by
                           rcases eq_or_lt_of_le (show x ≤ a by omega) with rfl | h
                           · exact fun _ _ => hh0
                           · exact H x h⟩
                      exact ⟨w4, safeExec_skip w4, cw4, har4, haw4, by
                        rw [how4]; congr 1
                        exact if_congr (and_congr_right fun _ => hiff.symm) rfl rfl⟩)
                    (fun hnle2 => by
                      have hnh0 : ¬ HasRankVal rk a := fun h => hnle2 (by rw [if_pos h])
                      have hfalse : ¬ (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) →
                          HasRankVal rk x) := fun H => hnh0 (H a (Nat.lt_succ_self a) hlt' hh1)
                      obtain ⟨es, _⟩ := setZero_mok 22 rfl cw4.1
                      exact ⟨_, es, ctx_upd cw4 22 rfl rfl 0, by simp [har4],
                        by simp [Function.update_of_ne bao, haw4], by rw [Function.update_self,
                          if_neg (fun h => hfalse h.2)]⟩)
                exact ⟨w5, safeExec_seq eh2 eif2, cw5, har5, haw5, how5⟩)
              (fun hnle => by
                have hnh1 : ¬ HasRankVal rk (a + 1) := fun h => hnle (by rw [if_pos h])
                have hiff : (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) →
                    HasRankVal rk x) ↔
                    (∀ x < a, x + 1 < rk.length → HasRankVal rk (x + 1) → HasRankVal rk x) :=
                  ⟨fun H x hx => H x (by omega),
                   fun H x hx h1 h2 => by
                     rcases eq_or_lt_of_le (show x ≤ a by omega) with rfl | h
                     · exact absurd h2 hnh1
                     · exact H x h h1 h2⟩
                exact ⟨w3, safeExec_skip w3, cw3, har3, haw3, by
                  rw [how3]; congr 1
                  exact if_congr (and_congr_right fun _ => hiff.symm) rfl rfl⟩)
            exact ⟨w5, safeExec_seq eh1 ebr, cw5, har5, haw5, how5⟩)
          (fun hge => by
            have hnlt : ¬ (a + 1 < rk.length) := by
              rw [hrkl]; intro h; have : ((a + 1 : ℕ) : ℝ) < (nx : ℝ) := by
                exact_mod_cast h
              exact not_lt_of_ge hge this
            have hiff : (∀ x < a + 1, x + 1 < rk.length → HasRankVal rk (x + 1) →
                HasRankVal rk x) ↔
                (∀ x < a, x + 1 < rk.length → HasRankVal rk (x + 1) → HasRankVal rk x) :=
              ⟨fun H x hx => H x (by omega),
               fun H x hx h1 h2 => by
                 rcases eq_or_lt_of_le (show x ≤ a by omega) with rfl | h
                 · exact absurd h1 hnlt
                 · exact H x h h1 h2⟩
            exact ⟨w1, safeExec_skip w1, cw1, harw1, haw1, by simp only [hiff]; exact how1⟩)
      exact ⟨w2, safeExec_seq eb eilt, cw2.1, har2, cw2, haw2, how2⟩)
  have hfin : (∀ a < nx, a + 1 < rk.length → HasRankVal rk (a + 1) → HasRankVal rk a) ↔
      (∀ a, a + 1 < rk.length → HasRankVal rk (a + 1) → HasRankVal rk a) :=
    ⟨fun H a h1 => H a (by omega) h1, fun H a _ => H a⟩
  refine ⟨s3, safeExec_seq (safeExec_seq hz0 hf0) (safeExec_seq eif0 hfor2), hp2.1, ?_⟩
  rw [hp2.2.2]; congr 1; simp only [IsSurjRank, hfin, and_assoc]; congr 1

def checkCellProg : Prog :=
  Prog.seq (setQ 33 0)
  (Prog.seq (forNat 24 11 (Prog.seq (inRectAtProg 24 34) (.ifLE 2 34 (setQ 33 1) .skip)))
  (Prog.seq (setQ 51 0)
  (Prog.seq (forNat 23 13 (Prog.seq (inTileAtProg 23 34) (.ifLE 2 34 (setQ 51 1) .skip)))
  (Prog.seq (ifEq 33 51 .skip (setQ 22 0))
  (forNat 23 13 (
    Prog.seq (inTileAtProg 23 33)
    (.ifLE 2 33 (
      forNat 24 13 (
        Prog.seq (inTileAtProg 24 34)
        (.ifLE 2 34 (
          Prog.seq (readAt 17 23 29)
          (Prog.seq (readAt 17 24 30)
          (ifEq 29 30 .skip (setQ 22 0)))) .skip))
    ) .skip)))))))

lemma checkCellProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {a b : ℕ} {ok0 : Prop} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0)
    (hok0 : st0 22 = [if ok0 then 1 else 0])
    (ha : st0 25 = [(a : ℝ)]) (ha1 : st0 48 = [((a + 1 : ℕ) : ℝ)])
    (hb : st0 26 = [(b : ℝ)]) (hb1 : st0 49 = [((b + 1 : ℕ) : ℝ)]) :
    let cellOK :=
      ((∃ j < rs.length, InRectCell rs.length rx ry j a b) ↔
        (∃ i < m, InTileCell rs.length m rx ry i a b)) ∧
      (∀ i1 < m, ∀ i2 < m, InTileCell rs.length m rx ry i1 a b →
        InTileCell rs.length m rx ry i2 a b → gs.getD i1 0 = gs.getD i2 0)
    ∃ stf, SafeExec checkCellProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 25 = [(a : ℝ)] ∧ stf 48 = [((a + 1 : ℕ) : ℝ)] ∧
      stf 26 = [(b : ℝ)] ∧ stf 49 = [((b + 1 : ℕ) : ℝ)] ∧
      stf 22 = [if ok0 ∧ cellOK then 1 else 0] := by
  classical
  intro cellOK
  set n := rs.length
  let ABD (st : Stacks) : Prop :=
    st 25 = [(a : ℝ)] ∧ st 48 = [((a + 1 : ℕ) : ℝ)] ∧
    st 26 = [(b : ℝ)] ∧ st 49 = [((b + 1 : ℕ) : ℝ)]
  have habd0 : ABD st0 := ⟨ha, ha1, hb, hb1⟩
  obtain ⟨e1, _⟩ := setZero_mok 33 rfl hctx0.1
  have c1 := ctx_upd hctx0 33 rfl rfl 0
  obtain ⟨s2, e2, _, _, _, hp2⟩ := forNat_mok (idx := 24) (lim := 11)
    (body := Prog.seq (inRectAtProg 24 34) (.ifLE 2 34 (setQ 33 1) .skip)) n
    (fun t st => Ctx rs k m gs rx ry st ∧ ABD st ∧ st 22 = [if ok0 then 1 else 0] ∧
      st 33 = [if ∃ j < t, InRectCell n rx ry j a b then 1 else 0])
    rfl rfl (by omega) rfl c1.1 c1.2.2.2.2.2.2.1
    ⟨c1, habd0, by simp [hok0], by simp⟩
    (fun _ _ u ⟨hc, hd, ho, hf⟩ => ⟨ctx_upd hc 24 rfl rfl u,
      ⟨by simp [hd.1], by simp [hd.2.1], by simp [hd.2.2.1], by simp [hd.2.2.2]⟩,
      by simp [ho], by simp [hf]⟩)
    (fun j hjn st _ hj _ ⟨hc, hd, ho, hf⟩ => by
      obtain ⟨u1, er, cu1, hfu1, pr1⟩ := inRectAtProg_spec (idxReg := 24) (outReg := 34)
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
        hc hjn hj hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      have hdu1 : ABD u1 :=
        ⟨(pr1 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)).trans hd.1,
         (pr1 48 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)).trans hd.2.1,
         (pr1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)).trans hd.2.2.1,
         (pr1 49 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)).trans hd.2.2.2⟩
      have hou1 := (pr1 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans ho
      have hf1u1 := (pr1 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans hf
      have hju1 := (pr1 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans hj
      obtain ⟨u2, eif, hju2, cu2, hdu2, hou2, hf1u2⟩ :=
        ifLE_go (Q := fun s' => s' 24 = [(j : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧ ABD s' ∧
            s' 22 = [if ok0 then 1 else 0] ∧
            s' 33 = [if ∃ x < j + 1, InRectCell n rx ry x a b then 1 else 0])
          2 34 (setQ 33 1) .skip cu1.1.1.2.1 hfu1
          (fun hle => by
            have hh : InRectCell n rx ry j a b := by
              by_contra h; rw [if_neg h] at hle;
              norm_num at hle
            have hex : ∃ x < j + 1, InRectCell n rx ry x a b := ⟨j, Nat.lt_succ_self j, hh⟩
            obtain ⟨es, _⟩ := setOne_mok 33 rfl cu1.1
            exact ⟨_, es, by simp [hju1], ctx_upd cu1 33 rfl rfl 1,
              ⟨by simp [hdu1.1], by simp [hdu1.2.1], by simp [hdu1.2.2.1], by simp [hdu1.2.2.2]⟩,
              by simp [hou1], by rw [Function.update_self, if_pos hex]⟩)
          (fun hnle => by
            have hh : ¬ InRectCell n rx ry j a b := fun h => hnle (by rw [if_pos h])
            have hiff : (∃ x < j + 1, InRectCell n rx ry x a b) ↔
                (∃ x < j, InRectCell n rx ry x a b) :=
              ⟨fun ⟨x, hx, ex⟩ => ⟨x, by by_cases e : x = j; exact absurd (e ▸ ex) hh; omega, ex⟩,
               fun ⟨x, hx, ex⟩ => ⟨x, by omega, ex⟩⟩
            exact ⟨u1, safeExec_skip u1, hju1, cu1, hdu1, hou1, by simp only [hiff]; exact hf1u1⟩)
      exact ⟨u2, safeExec_seq er eif, cu2.1, hju2, cu2, hdu2, hou2, hf1u2⟩)
  obtain ⟨e3, _⟩ := setZero_mok 51 rfl hp2.1.1
  have c3 := ctx_upd hp2.1 51 rfl rfl 0
  obtain ⟨s4, e4, _, _, _, hp4⟩ := forNat_mok (idx := 23) (lim := 13) m
    (fun t st => Ctx rs k m gs rx ry st ∧ ABD st ∧ st 22 = [if ok0 then 1 else 0] ∧
      st 33 = [if ∃ j < n, InRectCell n rx ry j a b then 1 else 0] ∧
      st 51 = [if ∃ i < t, InTileCell n m rx ry i a b then 1 else 0])
    rfl rfl (by omega) rfl c3.1 c3.2.2.2.2.2.2.2.1
    ⟨c3, ⟨by simp [hp2.2.1.1], by simp [hp2.2.1.2.1], by simp [hp2.2.1.2.2.1],
      by simp [hp2.2.1.2.2.2]⟩, by simp [hp2.2.2.1], by simp [hp2.2.2.2], by simp⟩
    (fun _ _ u ⟨hc, hd, ho, hf, hl⟩ => ⟨ctx_upd hc 23 rfl rfl u,
      ⟨by simp [hd.1], by simp [hd.2.1], by simp [hd.2.2.1], by simp [hd.2.2.2]⟩,
      by simp [ho], by simp [hf], by simp [hl]⟩)
    (fun i him st _ hi _ ⟨hc, hd, ho, hf, hl⟩ => by
      obtain ⟨u1, et, cu1, hfu1, pr1⟩ := inTileAtProg_spec (idxReg := 23) (outReg := 34)
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
        hc him hi hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      have gp : ∀ s, s ∉ ([27, 28, 29, 30, 31, 32, 34, 55, 9, 8] : List ℕ) →
          u1 s = st s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
        exact pr1 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
      have hdu1 : ABD u1 := ⟨(gp 25 (by simp)).trans hd.1, (gp 48 (by simp)).trans hd.2.1,
        (gp 26 (by simp)).trans hd.2.2.1, (gp 49 (by simp)).trans hd.2.2.2⟩
      have hou1 := (gp 22 (by simp)).trans ho
      have hf1u1 := (gp 33 (by simp)).trans hf
      have hlu1 := (gp 51 (by simp)).trans hl
      have hiu1 := (gp 23 (by simp)).trans hi
      obtain ⟨u2, eif, hiu2, cu2, hdu2, hou2, hf1u2, hlu2⟩ :=
        ifLE_go (Q := fun s' => s' 23 = [(i : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧ ABD s' ∧
            s' 22 = [if ok0 then 1 else 0] ∧ s' 33 = [if ∃ j < n,
              InRectCell n rx ry j a b then 1 else 0] ∧
            s' 51 = [if ∃ x < i + 1, InTileCell n m rx ry x a b then 1 else 0])
          2 34 (setQ 51 1) .skip cu1.1.1.2.1 hfu1
          (fun hle => by
            have hh : InTileCell n m rx ry i a b := by
              by_contra h; rw [if_neg h] at hle;
              norm_num at hle
            have hex : ∃ x < i + 1, InTileCell n m rx ry x a b := ⟨i, Nat.lt_succ_self i, hh⟩
            obtain ⟨es, _⟩ := setOne_mok 51 rfl cu1.1
            exact ⟨_, es, by simp [hiu1], ctx_upd cu1 51 rfl rfl 1,
              ⟨by simp [hdu1.1], by simp [hdu1.2.1], by simp [hdu1.2.2.1], by simp [hdu1.2.2.2]⟩,
              by simp [hou1], by simp [hf1u1], by rw [Function.update_self, if_pos hex]⟩)
          (fun hnle => by
            have hh : ¬ InTileCell n m rx ry i a b := fun h => hnle (by rw [if_pos h])
            have hiff : (∃ x < i + 1, InTileCell n m rx ry x a b) ↔
                (∃ x < i, InTileCell n m rx ry x a b) :=
              ⟨fun ⟨x, hx, ex⟩ => ⟨x, by by_cases e : x = i; exact absurd (e ▸ ex) hh; omega, ex⟩,
               fun ⟨x, hx, ex⟩ => ⟨x, by omega, ex⟩⟩
            exact ⟨u1, safeExec_skip u1, hiu1, cu1, hdu1, hou1, hf1u1, by
              simp only [hiff]; exact hlu1⟩)
      exact ⟨u2, safeExec_seq et eif, cu2.1, hiu2, cu2, hdu2, hou2, hf1u2, hlu2⟩)
  let eqP := (∃ j < n, InRectCell n rx ry j a b) ↔ (∃ i < m, InTileCell n m rx ry i a b)
  obtain ⟨s5, e5, c5, hd5, ho5⟩ :=
    ifEq_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ ABD s' ∧
        s' 22 = [if ok0 ∧ ((∃ j < n, InRectCell n rx ry j a b) ↔
          (∃ i < m, InTileCell n m rx ry i a b)) then 1 else 0])
      33 51 .skip (setQ 22 0) hp4.2.2.2.1 hp4.2.2.2.2
      (fun heq => by
        have hq : eqP := by
          by_cases h1 : ∃ j < n, InRectCell n rx ry j a b <;>
          by_cases h2 : ∃ i < m, InTileCell n m rx ry i a b <;>
            simp [h1, h2] at heq <;> simp [eqP, h1, h2]
        exact ⟨s4, safeExec_skip s4, hp4.1, hp4.2.1, by
          rw [hp4.2.2.1]; congr 1
          exact if_congr (and_iff_left hq).symm rfl rfl⟩)
      (fun hne => by
        have hnq : ¬ eqP := fun h => hne (by
          by_cases h1 : ∃ j < n, InRectCell n rx ry j a b
          · simp [h1, h.mp h1]
          · have h2 : ¬ ∃ i < m, InTileCell n m rx ry i a b := fun x => h1 (h.mpr x)
            simp [h1, h2])
        obtain ⟨es, _⟩ := setZero_mok 22 rfl hp4.1.1
        exact ⟨_, es, ctx_upd hp4.1 22 rfl rfl 0,
          ⟨by simp [hp4.2.1.1], by simp [hp4.2.1.2.1], by simp [hp4.2.1.2.2.1],
           by simp [hp4.2.1.2.2.2]⟩, by rw [Function.update_self, if_neg (fun h => hnq h.2)]⟩)
  obtain ⟨s6, e6, _, _, _, hp6⟩ := forNat_mok (idx := 23) (lim := 13) m
    (fun t st => Ctx rs k m gs rx ry st ∧ ABD st ∧
      st 22 = [if (ok0 ∧ eqP) ∧
        (∀ i1 < t, ∀ i2 < m, InTileCell n m rx ry i1 a b → InTileCell n m rx ry i2 a b →
          gs.getD i1 0 = gs.getD i2 0) then 1 else 0])
    rfl rfl (by omega) rfl c5.1 c5.2.2.2.2.2.2.2.1
    ⟨c5, hd5, by simpa using ho5⟩
    (fun _ _ u ⟨hc, hd, ho⟩ => ⟨ctx_upd hc 23 rfl rfl u,
      ⟨by simp [hd.1], by simp [hd.2.1], by simp [hd.2.2.1], by simp [hd.2.2.2]⟩, by simp [ho]⟩)
    (fun i1 hi1 st _ hi1r _ ⟨hc, hd, ho⟩ => by
      obtain ⟨u1, et1, cu1, hf1, pr1⟩ := inTileAtProg_spec (idxReg := 23) (outReg := 33)
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
        hc hi1 hi1r hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      have gp1 : ∀ s, s ∉ ([27, 28, 29, 30, 31, 32, 33, 55, 9, 8] : List ℕ) →
          u1 s = st s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
        exact pr1 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
      have hdu1 : ABD u1 := ⟨(gp1 25 (by simp)).trans hd.1, (gp1 48 (by simp)).trans hd.2.1,
        (gp1 26 (by simp)).trans hd.2.2.1, (gp1 49 (by simp)).trans hd.2.2.2⟩
      have hou1 := (gp1 22 (by simp)).trans ho
      have hi1u1 := (gp1 23 (by simp)).trans hi1r
      let prevP := (ok0 ∧ eqP) ∧ ∀ x < i1, ∀ i2 < m,
        InTileCell n m rx ry x a b → InTileCell n m rx ry i2 a b → gs.getD x 0 = gs.getD i2 0
      obtain ⟨u2, ebr, hi1u2, cu2, hdu2, hou2⟩ :=
        ifLE_go (Q := fun s' => s' 23 = [(i1 : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧ ABD s' ∧
            s' 22 = [if (ok0 ∧ eqP) ∧ ∀ x < i1 + 1, ∀ y < m,
              InTileCell n m rx ry x a b → InTileCell n m rx ry y a b →
              gs.getD x 0 = gs.getD y 0 then 1 else 0])
          2 33 _ .skip cu1.1.1.2.1 hf1
          (fun hle1 => by
            have hit1 : InTileCell n m rx ry i1 a b := by
              by_contra h; rw [if_neg h] at hle1;
              norm_num at hle1
            obtain ⟨v2, efj, _, _, _, hpj⟩ := forNat_mok (idx := 24) (lim := 13) m
              (fun t2 st2 => Ctx rs k m gs rx ry st2 ∧ ABD st2 ∧ st2 23 = [(i1 : ℝ)] ∧
                st2 22 = [if prevP ∧ (∀ i2 < t2, InTileCell n m rx ry i2 a b →
                  gs.getD i1 0 = gs.getD i2 0) then 1 else 0])
              rfl rfl (by omega) rfl cu1.1 cu1.2.2.2.2.2.2.2.1
              ⟨cu1, hdu1, hi1u1, by simpa [prevP] using hou1⟩
              (fun _ _ u ⟨kc, kd, ki, ko⟩ => ⟨ctx_upd kc 24 rfl rfl u,
                ⟨by simp [kd.1], by simp [kd.2.1], by simp [kd.2.2.1], by simp [kd.2.2.2]⟩,
                by simp [ki], by simp [ko]⟩)
              (fun i2 hi2 st2 _ hi2r _ ⟨kc, kd, ki, ko⟩ => by
                obtain ⟨w1, et2, cw1, hf2, pr2⟩ := inTileAtProg_spec (idxReg := 24) (outReg := 34)
                  ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                   by omega, rfl⟩ kc hi2 hi2r kd.1 kd.2.1 kd.2.2.1 kd.2.2.2
                have gp2 : ∀ s, s ∉ ([27, 28, 29, 30, 31, 32, 34, 55, 9, 8] : List ℕ) →
                    w1 s = st2 s := fun s hs => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
                  exact pr2 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
                    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
                have kdw1 : ABD w1 := ⟨(gp2 25 (by simp)).trans kd.1,
                  (gp2 48 (by simp)).trans kd.2.1, (gp2 26 (by simp)).trans kd.2.2.1,
                  (gp2 49 (by simp)).trans kd.2.2.2⟩
                have kiw1 := (gp2 23 (by simp)).trans ki
                have kjw1 := (gp2 24 (by simp)).trans hi2r
                have kow1 := (gp2 22 (by simp)).trans ko
                obtain ⟨w4, eif2, kjw4, cw4, kdw4, kiw4, kow4⟩ :=
                  ifLE_go (Q := fun s' => s' 24 = [(i2 : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧ ABD s' ∧
                      s' 23 = [(i1 : ℝ)] ∧ s' 22 = [if ((ok0 ∧ eqP) ∧ ∀ x < i1, ∀ y < m,
                        InTileCell n m rx ry x a b → InTileCell n m rx ry y a b →
                        gs.getD x 0 = gs.getD y 0) ∧
                        (∀ y < i2 + 1, InTileCell n m rx ry y a b →
                          gs.getD i1 0 = gs.getD y 0) then 1 else 0])
                    2 34 _ .skip cw1.1.1.2.1 hf2
                    (fun hle2 => by
                      have hit2 : InTileCell n m rx ry i2 a b := by
                        by_contra h; rw [if_neg h] at hle2; norm_num at hle2
                      have hgsl := cw1.2.2.2.2.2.2.2.2.2.2.1
                      obtain ⟨w2, eg1, mw2, hx2, pg1⟩ := readNat_pres (arr := 17) (idx := 23)
                        (dst := 29) rfl rfl rfl (by omega) cw1.1 cw1.2.2.1 kiw1 (hgsl.symm ▸ hi1)
                      have cw2 := ctx_read cw1 mw2 (dst := 29) rfl pg1
                      have kjw2 := (pg1 24 (by omega) (by omega) (by omega) (by omega)).trans kjw1
                      obtain ⟨w3, eg2, mw3, hy3, pg2⟩ := readNat_pres (arr := 17) (idx := 24)
                        (dst := 30) rfl rfl rfl (by omega) cw2.1 cw2.2.2.1 kjw2 (hgsl.symm ▸ hi2)
                      have cw3 := ctx_read cw2 mw3 (dst := 30) rfl pg2
                      have hx3 := (pg2 29 (by omega) (by omega) (by omega) (by omega)).trans hx2
                      have pg12 : ∀ s, s ≠ 29 → s ≠ 30 → s ≠ 55 → s ≠ 9 → s ≠ 8 →
                          w3 s = w1 s := fun s q1 q2 q3 q4 q5 =>
                        (pg2 s q2 q3 q4 q5).trans (pg1 s q1 q3 q4 q5)
                      have kdw3 : ABD w3 :=
                        ⟨(pg12 25 (by omega) (by omega) (by omega) (by omega)
                          (by omega)).trans kdw1.1,
                         (pg12 48 (by omega) (by omega) (by omega) (by omega)
                           (by omega)).trans kdw1.2.1,
                         (pg12 26 (by omega) (by omega) (by omega) (by omega)
                           (by omega)).trans kdw1.2.2.1,
                         (pg12 49 (by omega) (by omega) (by omega) (by omega)
                           (by omega)).trans kdw1.2.2.2⟩
                      have kiw3 :=
                        (pg12 23 (by omega) (by omega) (by omega) (by omega)
                        (by omega)).trans kiw1
                      have kjw3 :=
                        (pg12 24 (by omega) (by omega) (by omega) (by omega)
                        (by omega)).trans kjw1
                      have kow3 :=
                        (pg12 22 (by omega) (by omega) (by omega) (by omega)
                        (by omega)).trans kow1
                      obtain ⟨w4, eeq, kjw4, cw4, kdw4, kiw4, kow4⟩ :=
                        ifEq_go (Q := fun s' => s' 24 = [(i2 : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧
                          ABD s' ∧
                            s' 23 = [(i1 : ℝ)] ∧ s' 22 = [if ((ok0 ∧ eqP) ∧ ∀ x < i1, ∀ y < m,
                              InTileCell n m rx ry x a b → InTileCell n m rx ry y a b →
                              gs.getD x 0 = gs.getD y 0) ∧
                              (∀ y < i2 + 1, InTileCell n m rx ry y a b →
                                gs.getD i1 0 = gs.getD y 0) then 1 else 0])
                          29 30 .skip (setQ 22 0) hx3 hy3
                          (fun heq => by
                            have hge : gs.getD i1 0 = gs.getD i2 0 := Nat.cast_injective heq
                            have hiff : (∀ y < i2 + 1, InTileCell n m rx ry y a b →
                                gs.getD i1 0 = gs.getD y 0) ↔
                                (∀ y < i2, InTileCell n m rx ry y a b →
                                gs.getD i1 0 = gs.getD y 0) :=
                              ⟨fun H y hy => H y (by omega),
                               fun H y hy => by
                                 rcases eq_or_lt_of_le (show y ≤ i2 by omega) with rfl | h
                                 · exact fun _ => hge
                                 · exact H y h⟩
                            exact ⟨w3, safeExec_skip w3, kjw3, cw3, kdw3, kiw3,
                              by rw [kow3]; congr 1; exact if_congr (and_congr_right fun _ =>
                                hiff.symm) rfl rfl⟩)
                          (fun hne => by
                            have hnge : gs.getD i1 0 ≠ gs.getD i2 0 := fun e => hne (by rw [e])
                            have hfalse : ¬ (∀ y < i2 + 1, InTileCell n m rx ry y a b →
                                gs.getD i1 0 = gs.getD y 0) :=
                              fun H => hnge (H i2 (Nat.lt_succ_self i2) hit2)
                            obtain ⟨es, _⟩ := setZero_mok 22 rfl cw3.1
                            exact ⟨_, es, by simp [kjw3], ctx_upd cw3 22 rfl rfl 0,
                              ⟨by simp [kdw3.1], by simp [kdw3.2.1], by simp [kdw3.2.2.1],
                               by simp [kdw3.2.2.2]⟩, by simp [kiw3], by rw [Function.update_self,
                                 if_neg (fun h => hfalse h.2)]⟩)
                      exact ⟨w4, safeExec_seq eg1 (safeExec_seq eg2 eeq),
                        kjw4, cw4, kdw4, kiw4, kow4⟩)
                    (fun hnle2 => by
                      have hnit2 : ¬ InTileCell n m rx ry i2 a b := fun h =>
                        hnle2 (by rw [if_pos h])
                      have hiff : (∀ y < i2 + 1, InTileCell n m rx ry y a b →
                          gs.getD i1 0 = gs.getD y 0) ↔
                          (∀ y < i2, InTileCell n m rx ry y a b →
                          gs.getD i1 0 = gs.getD y 0) :=
                        ⟨fun H y hy => H y (by omega),
                         fun H y hy h => by
                           rcases eq_or_lt_of_le (show y ≤ i2 by omega) with rfl | hlt
                           · exact absurd h hnit2
                           · exact H y hlt h⟩
                      exact ⟨w1, safeExec_skip w1, kjw1, cw1, kdw1, kiw1,
                        by rw [kow1]; congr 1; exact if_congr (and_congr_right fun _ =>
                          hiff.symm) rfl rfl⟩)
                exact ⟨w4, safeExec_seq et2 eif2, cw4.1, kjw4, cw4, kdw4, kiw4, kow4⟩)
            have hiff1 : (prevP ∧ ∀ i2 < m, InTileCell n m rx ry i2 a b →
                gs.getD i1 0 = gs.getD i2 0) ↔
                ((ok0 ∧ eqP) ∧ ∀ x < i1 + 1, ∀ i2 < m, InTileCell n m rx ry x a b →
                  InTileCell n m rx ry i2 a b → gs.getD x 0 = gs.getD i2 0) := by
              simp only [prevP, and_assoc]
              refine and_congr_right fun _ => and_congr_right fun _ =>
                ⟨fun ⟨H1, H2⟩ x hx y hy hx1 hy1 => ?_,
                 fun H => ⟨fun x hx => H x (by omega), fun y hy hy1 =>
                   H i1 (Nat.lt_succ_self i1) y hy hit1 hy1⟩⟩
              rcases eq_or_lt_of_le (show x ≤ i1 by omega) with rfl | hlt
              · exact H2 y hy hy1
              · exact H1 x hlt y hy hx1 hy1
            exact ⟨v2, efj, hpj.2.2.1, hpj.1, hpj.2.1, by
              rw [hpj.2.2.2]; congr 1
              exact ite_congr (propext hiff1) (fun _ => rfl) (fun _ => rfl)⟩)
          (fun hnle1 => by
            have hnit1 : ¬ InTileCell n m rx ry i1 a b := fun h => hnle1 (by rw [if_pos h])
            have hiff1 : (∀ x < i1 + 1, ∀ i2 < m, InTileCell n m rx ry x a b →
                InTileCell n m rx ry i2 a b → gs.getD x 0 = gs.getD i2 0) ↔
                (∀ x < i1, ∀ i2 < m, InTileCell n m rx ry x a b →
                InTileCell n m rx ry i2 a b → gs.getD x 0 = gs.getD i2 0) :=
              ⟨fun H x hx => H x (by omega),
               fun H x hx y hy hx1 hy1 => by
                 rcases eq_or_lt_of_le (show x ≤ i1 by omega) with rfl | hlt
                 · exact absurd hx1 hnit1
                 · exact H x hlt y hy hx1 hy1⟩
            exact ⟨u1, safeExec_skip u1, hi1u1, cu1, hdu1, by
              rw [hou1]; congr 1
              exact if_congr (and_congr_right fun _ => hiff1.symm) rfl rfl⟩)
      exact ⟨u2, safeExec_seq et1 ebr, cu2.1, hi1u2, cu2, hdu2, hou2⟩)
  refine ⟨s6, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 e6)))), hp6.1, hp6.2.1.1, hp6.2.1.2.1, hp6.2.1.2.2.1, hp6.2.1.2.2.2, ?_⟩
  simpa [cellOK, eqP, n, and_assoc] using hp6.2.2

def checkValidProg : Prog :=
  Prog.seq (setQ 22 1)
  (Prog.seq (forNat 23 10 (
    Prog.seq (setQ 33 0)
    (Prog.seq (forNat 24 13 (Prog.seq (readAt 17 24 29) (ifEq 29 23 (setQ 33 1) .skip)))
    (.ifLE 2 33 .skip (setQ 22 0)))))
  (Prog.seq (checkSurjProg 18)
  (Prog.seq (checkSurjProg 19)
  (Prog.seq (forNat 23 13 (
    Prog.seq (setMul 27 5 11)
    (Prog.seq (setAdd 27 27 23)
    (Prog.seq (setAdd 28 27 13)
    (Prog.seq (readAt 18 27 29)
    (Prog.seq (readAt 18 28 30)
    (Prog.seq (ifLt 29 30 .skip (setQ 22 0))
    (Prog.seq (readAt 19 27 29)
    (Prog.seq (readAt 19 28 30)
    (ifLt 29 30 .skip (setQ 22 0)))))))))))
  (forNat 25 14 (
    Prog.seq (setAdd 48 25 2)
    (ifLt 48 14 (
      Prog.seq (hasValProg 18 48 53)
      (.ifLE 2 53 (
        forNat 26 14 (
          Prog.seq (setAdd 49 26 2)
          (ifLt 49 14 (
            Prog.seq (hasValProg 19 49 53)
            (.ifLE 2 53 checkCellProg .skip)) .skip))
      ) .skip)) .skip)))))))

lemma checkValidProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0) :
    ∃ stf, SafeExec checkValidProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 22 = [if ValidConfig rs.length k m gs rx ry then 1 else 0] := by
  classical
  set n := rs.length
  set nx := 2 * n + 2 * m
  have hgsl : gs.length = m := hctx0.2.2.2.2.2.2.2.2.2.2.1
  have hrxl : rx.length = nx := hctx0.2.2.2.2.2.2.2.2.2.2.2.1
  have hryl : ry.length = nx := hctx0.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e0, _⟩ := setOne_mok 22 rfl hctx0.1
  have c0 := ctx_upd hctx0 22 rfl rfl 1
  let P1 := ∀ g < k, ∃ i, ∃ hi : i < gs.length, gs[i] = g
  obtain ⟨s1, e1, _, _, _, hp1⟩ := forNat_mok (idx := 23) (lim := 10) k
    (fun t st => Ctx rs k m gs rx ry st ∧
      st 22 = [if ∀ g < t, ∃ i, ∃ hi : i < gs.length, gs[i] = g then 1 else 0])
    rfl rfl (by omega) rfl c0.1 c0.2.2.2.2.2.1 ⟨c0, by simp⟩
    (fun _ _ u ⟨hc, ho⟩ => ⟨ctx_upd hc 23 rfl rfl u, by simp [ho]⟩)
    (fun g hgk st _ hgr _ ⟨hc, ho⟩ => by
      obtain ⟨ef0, _⟩ := setZero_mok 33 rfl hc.1
      have cf0 := ctx_upd hc 33 rfl rfl 0
      obtain ⟨u1, efj, _, _, _, hpj⟩ := forNat_mok (idx := 24) (lim := 13) m
        (fun t2 st2 => Ctx rs k m gs rx ry st2 ∧ st2 23 = [(g : ℝ)] ∧
          st2 22 = st 22 ∧ st2 33 = [if ∃ i < t2, gs.getD i 0 = g then 1 else 0])
        rfl rfl (by omega) rfl cf0.1 cf0.2.2.2.2.2.2.2.1
        ⟨cf0, by simp [hgr], by simp, by simp⟩
        (fun _ _ u ⟨kc, ki, ko, kf⟩ =>
          ⟨ctx_upd kc 24 rfl rfl u, by simp [ki], by simp [ko], by simp [kf]⟩)
        (fun i him st2 _ hir _ ⟨kc, ki, ko, kf⟩ => by
          obtain ⟨w1, er, mw1, hx1, pr1⟩ := readNat_pres (arr := 17) (idx := 24) (dst := 29)
            rfl rfl rfl (by omega) kc.1 kc.2.2.1 hir (hgsl.symm ▸ him)
          have cw1 := ctx_read kc mw1 (dst := 29) rfl pr1
          have ki1 := (pr1 23 (by omega) (by omega) (by omega) (by omega)).trans ki
          have kj1 := (pr1 24 (by omega) (by omega) (by omega) (by omega)).trans hir
          have ko1 := (pr1 22 (by omega) (by omega) (by omega) (by omega)).trans ko
          have kf1 := (pr1 33 (by omega) (by omega) (by omega) (by omega)).trans kf
          obtain ⟨w2, eeq, kj2, cw2, ki2, ko2, kf2⟩ :=
            ifEq_go (Q := fun s' => s' 24 = [(i : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧
                s' 23 = [(g : ℝ)] ∧ s' 22 = st 22 ∧
                s' 33 = [if ∃ x < i + 1, gs.getD x 0 = g then 1 else 0])
              29 23 (setQ 33 1) .skip hx1 ki1
              (fun heq => by
                have hge : gs.getD i 0 = g := Nat.cast_injective heq
                have hex : ∃ x < i + 1, gs.getD x 0 = g := ⟨i, Nat.lt_succ_self i, hge⟩
                obtain ⟨es, _⟩ := setOne_mok 33 rfl cw1.1
                exact ⟨_, es, by simp [kj1], ctx_upd cw1 33 rfl rfl 1,
                  by simp [ki1], by rw [Function.update_of_ne (by omega)]; exact ko1,
                    by rw [Function.update_self, if_pos hex]⟩)
              (fun hne => by
                have hnge : gs.getD i 0 ≠ g := fun e => hne (by rw [e])
                have hiff : (∃ x < i + 1, gs.getD x 0 = g) ↔ (∃ x < i, gs.getD x 0 = g) :=
                  ⟨fun ⟨x, hx, ex⟩ =>
                    ⟨x, by by_cases e : x = i; exact absurd (e ▸ ex) hnge; omega, ex⟩,
                   fun ⟨x, hx, ex⟩ => ⟨x, by omega, ex⟩⟩
                exact ⟨w1, safeExec_skip w1, kj1, cw1, ki1, ko1, by simp only [hiff]; exact kf1⟩)
          exact ⟨w2, safeExec_seq er eeq, cw2.1, kj2, cw2, ki2, ko2, kf2⟩)
      have hgiff : (∃ i < m, gs.getD i 0 = g) ↔ (∃ i, ∃ hi : i < gs.length, gs[i] = g) :=
        ⟨fun ⟨i, hi, ei⟩ => ⟨i, hgsl.symm ▸ hi,
          by simpa [List.getD, List.getElem?_eq_getElem (hgsl.symm ▸ hi)] using ei⟩,
         fun ⟨i, hi, ei⟩ => ⟨i, hgsl ▸ hi,
          by simp [List.getD, List.getElem?_eq_getElem hi, ei]⟩⟩
      obtain ⟨u2, eif, gi2, cu2, gou2⟩ :=
        ifLE_go (Q := fun s' => s' 23 = [(g : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧
            s' 22 = [if ∀ g' < g + 1, ∃ x, ∃ hx : x < gs.length, gs[x] = g' then 1 else 0])
          2 33 .skip (setQ 22 0) hpj.1.1.1.2.1 (hpj.2.2.2.trans (congrArg List.singleton
            (ite_congr (propext hgiff) (fun _ => rfl) (fun _ => rfl))))
          (fun hle => by
            have hh : ∃ i, ∃ hi : i < gs.length, gs[i] = g := by
              by_contra h; rw [if_neg h] at hle; norm_num at hle
            have hiff : (∀ x < g + 1, ∃ i, ∃ hi : i < gs.length, gs[i] = x) ↔
                (∀ x < g, ∃ i, ∃ hi : i < gs.length, gs[i] = x) :=
              ⟨fun H x hx => H x (by omega),
               fun H x hx => by
                 rcases eq_or_lt_of_le (show x ≤ g by omega) with rfl | h
                 · exact hh
                 · exact H x h⟩
            exact ⟨u1, safeExec_skip u1, hpj.2.1, hpj.1,
              hpj.2.2.1.trans (ho.trans (congrArg List.singleton
                (ite_congr (propext hiff.symm) (fun _ => rfl) (fun _ => rfl))))⟩)
          (fun hnle => by
            have hnh : ¬ (∃ i, ∃ hi : i < gs.length, gs[i] = g) := fun h =>
              hnle (by rw [if_pos h])
            have hf : ¬ (∀ x < g + 1, ∃ i, ∃ hi : i < gs.length, gs[i] = x) :=
              fun H => hnh (H g (Nat.lt_succ_self g))
            obtain ⟨es, _⟩ := setZero_mok 22 rfl hpj.1.1
            exact ⟨_, es, (Function.update_of_ne (by omega) _ _).trans hpj.2.1,
              ctx_upd hpj.1 22 rfl rfl 0, by rw [Function.update_self, if_neg hf]⟩)
      exact ⟨u2, safeExec_seq ef0 (safeExec_seq efj eif), cu2.1, gi2, cu2, gou2⟩)
  let b1 : Bool := if P1 then true else false
  have ho1' : s1 22 = [if b1 then 1 else 0] := by
    simp [b1, P1, hp1.2]
  obtain ⟨s2, e2, c2, ho2⟩ := checkSurjProg_spec (arr := 18) (ok0 := b1) rfl
    hp1.1 hp1.1.2.2.2.1 hrxl ho1'
  let P2 := P1 ∧ IsSurjRank rx
  let b2 : Bool := if P2 then true else false
  have ho2' : s2 22 = [if b2 then 1 else 0] := by
    simp [b2, P2, b1, ho2]
  obtain ⟨s3, e3, c3, ho3⟩ := checkSurjProg_spec (arr := 19) (ok0 := b2) rfl
    c2 c2.2.2.2.2.1 hryl ho2'
  let P3 := P2 ∧ IsSurjRank ry
  have ho3' : s3 22 = [if P3 then 1 else 0] := by
    simp [P3, b2, ho3]
  obtain ⟨s4, e4, _, _, _, hp4⟩ := forNat_mok (idx := 23) (lim := 13) m
    (fun t st => Ctx rs k m gs rx ry st ∧
      st 22 = [if P3 ∧ (∀ i < t, rx.getD (2 * n + i) 0 < rx.getD (2 * n + m + i) 0 ∧
        ry.getD (2 * n + i) 0 < ry.getD (2 * n + m + i) 0) then 1 else 0])
    rfl rfl (by omega) rfl c3.1 c3.2.2.2.2.2.2.2.1 ⟨c3, by simpa using ho3'⟩
    (fun _ _ u ⟨hc, ho⟩ => ⟨ctx_upd hc 23 rfl rfl u, by simp [ho]⟩)
    (fun i him st _ hir _ ⟨hc, ho⟩ => by
      obtain ⟨a1, _⟩ := setMul_mok 27 5 11 rfl hc.1 hc.1.1.2.2.2.2.1 hc.2.2.2.2.2.2.1
      set u1 := Function.update st 27 [2 * (n : ℝ)]
      have cu1 := ctx_upd hc 27 rfl rfl (2 * (n : ℝ))
      obtain ⟨a2, _⟩ := setAdd_mok 27 27 23 rfl cu1.1 (Function.update_self ..)
        ((Function.update_of_ne (by omega) _ _).trans hir)
      have hpv : 2 * (n : ℝ) + (i : ℝ) = ((2 * n + i : ℕ) : ℝ) := by
        push_cast; ring
      rw [hpv] at a2
      set u2 := Function.update u1 27 [((2 * n + i : ℕ) : ℝ)]
      have cu2 := ctx_upd cu1 27 rfl rfl ((2 * n + i : ℕ) : ℝ)
      obtain ⟨a3, _⟩ :=
        setAdd_mok 28 27 13 rfl cu2.1 (Function.update_self ..) cu2.2.2.2.2.2.2.2.1
      have hqv : ((2 * n + i : ℕ) : ℝ) + (m : ℝ) = ((2 * n + m + i : ℕ) : ℝ) := by
        push_cast; ring
      rw [hqv] at a3
      set u3 := Function.update u2 28 [((2 * n + m + i : ℕ) : ℝ)]
      have cu3 := ctx_upd cu2 28 rfl rfl ((2 * n + m + i : ℕ) : ℝ)
      obtain ⟨u4, a4, m4, hx4, p4⟩ := readNat_pres (arr := 18) (idx := 27) (dst := 29)
        rfl rfl rfl (by omega) cu3.1 cu3.2.2.2.1 (by
          rw [Function.update_of_ne (by omega)];
          exact Function.update_self ..) (by omega)
      have cu4 := ctx_read cu3 m4 (dst := 29) rfl p4
      obtain ⟨u5, a5, m5, hy5, p5⟩ := readNat_pres (arr := 18) (idx := 28) (dst := 30)
        rfl rfl rfl (by omega) cu4.1 cu4.2.2.2.1
        ((p4 28 (by omega) (by omega) (by omega) (by omega)).trans (Function.update_self ..))
          (by omega)
      have cu5 := ctx_read cu4 m5 (dst := 30) rfl p5
      have pr5 : ∀ s, s ≠ 27 → s ≠ 28 → s ≠ 29 → s ≠ 30 → s ≠ 55 → s ≠ 9 → s ≠ 8 →
          u5 s = st s := fun s k1 k2 k3 k4 k5 k6 k7 => by
        rw [p5 s k4 k5 k6 k7, p4 s k3 k5 k6 k7, Function.update_of_ne k2,
            Function.update_of_ne k1, Function.update_of_ne k1]
      have hx5 := (p5 29 (by omega) (by omega) (by omega) (by omega)).trans hx4
      have ho5 := (pr5 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans ho
      have hp5 : u5 27 = [((2 * n + i : ℕ) : ℝ)] := by
        rw [p5 27 (by omega) (by omega) (by omega) (by omega),
            p4 27 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega)]
        exact Function.update_self ..
      have hq5 : u5 28 = [((2 * n + m + i : ℕ) : ℝ)] := by
        rw [p5 28 (by omega) (by omega) (by omega) (by omega),
            p4 28 (by omega) (by omega) (by omega) (by omega)]
        exact Function.update_self ..
      have hi5 := (pr5 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans hir
      let cX := rx.getD (2 * n + i) 0 < rx.getD (2 * n + m + i) 0
      let cY := ry.getD (2 * n + i) 0 < ry.getD (2 * n + m + i) 0
      let prev := P3 ∧ ∀ z < i, rx.getD (2 * n + z) 0 < rx.getD (2 * n + m + z) 0 ∧
        ry.getD (2 * n + z) 0 < ry.getD (2 * n + m + z) 0
      obtain ⟨u6, a6, cu6, hp6, hq6, hi6, ho6⟩ :=
        ifLt_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 27 = [((2 * n + i : ℕ) : ℝ)] ∧
            s' 28 = [((2 * n + m + i : ℕ) : ℝ)] ∧ s' 23 = [(i : ℝ)] ∧
            s' 22 = [if prev ∧ cX then 1 else 0]) 29 30 .skip (setQ 22 0) hx5 hy5
          (fun hlt => by
            have hcx : cX := Nat.cast_lt.mp hlt
            exact ⟨u5, safeExec_skip u5, cu5, hp5, hq5, hi5,
              ho5.trans (congrArg List.singleton
                (by
                  by_cases hp : prev
                  · rw [if_pos hp, if_pos ⟨hp, hcx⟩]
                  · rw [if_neg hp, if_neg (fun h => hp h.1)]))⟩)
          (fun hge => by
            have hnc : ¬ cX := fun h => not_lt_of_ge hge (Nat.cast_lt.mpr h)
            obtain ⟨es, _⟩ := setZero_mok 22 rfl cu5.1
            exact ⟨_, es, ctx_upd cu5 22 rfl rfl 0,
              (Function.update_of_ne (by omega) _ _).trans hp5,
              (Function.update_of_ne (by omega) _ _).trans hq5,
              (Function.update_of_ne (by omega) _ _).trans hi5,
              by rw [Function.update_self, if_neg (fun h : prev ∧ cX => hnc h.2)]⟩)
      obtain ⟨u7, a7, m7, hx7, p7⟩ := readNat_pres (arr := 19) (idx := 27) (dst := 29)
        rfl rfl rfl (by omega) cu6.1 cu6.2.2.2.2.1 hp6 (by omega)
      have cu7 := ctx_read cu6 m7 (dst := 29) rfl p7
      obtain ⟨u8, a8, m8, hy8, p8⟩ := readNat_pres (arr := 19) (idx := 28) (dst := 30)
        rfl rfl rfl (by omega) cu7.1 cu7.2.2.2.2.1
        (by rw [p7 28 (by omega) (by omega) (by omega) (by omega)]; exact hq6) (by omega)
      have cu8 := ctx_read cu7 m8 (dst := 30) rfl p8
      have hx8 := (p8 29 (by omega) (by omega) (by omega) (by omega)).trans hx7
      have ho8 : u8 22 = [if prev ∧ cX then 1 else 0] := by
        rw [p8 22 (by omega) (by omega) (by omega) (by omega),
            p7 22 (by omega) (by omega) (by omega) (by omega)]; exact ho6
      have hi8 : u8 23 = [(i : ℝ)] := by
        rw [p8 23 (by omega) (by omega) (by omega) (by omega),
            p7 23 (by omega) (by omega) (by omega) (by omega)]; exact hi6
      obtain ⟨u9, a9, cu9, hi9, ho9⟩ :=
        ifLt_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 23 = [(i : ℝ)] ∧
            s' 22 = [if (prev ∧ cX) ∧ cY then 1 else 0]) 29 30 .skip (setQ 22 0) hx8 hy8
          (fun hlt => by
            have hcy : cY := Nat.cast_lt.mp hlt
            exact ⟨u8, safeExec_skip u8, cu8, hi8,
              ho8.trans (congrArg List.singleton
                (by
                  by_cases hp : prev ∧ cX
                  · rw [if_pos hp, if_pos ⟨hp, hcy⟩]
                  · rw [if_neg hp, if_neg (fun h => hp h.1)]))⟩)
          (fun hge => by
            have hnc : ¬ cY := fun h => not_lt_of_ge hge (Nat.cast_lt.mpr h)
            obtain ⟨es, _⟩ := setZero_mok 22 rfl cu8.1
            exact ⟨_, es, ctx_upd cu8 22 rfl rfl 0,
              (Function.update_of_ne (by omega) _ _).trans hi8,
              by rw [Function.update_self, if_neg (fun h : (prev ∧ cX) ∧ cY => hnc h.2)]⟩)
      have hiff : ((prev ∧ cX) ∧ cY) ↔ (P3 ∧ ∀ z < i + 1,
          rx.getD (2 * n + z) 0 < rx.getD (2 * n + m + z) 0 ∧
          ry.getD (2 * n + z) 0 < ry.getD (2 * n + m + z) 0) := by
        simp only [prev, cX, cY, and_assoc]
        refine and_congr_right fun _ =>
          ⟨fun ⟨H, h1, h2⟩ z hz => ?_,
           fun H => ⟨fun z hz => H z (by omega), H i (Nat.lt_succ_self i)⟩⟩
        rcases eq_or_lt_of_le (show z ≤ i by omega) with rfl | h
        · exact ⟨h1, h2⟩
        · exact H z h
      exact ⟨u9, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
        (safeExec_seq a5 (safeExec_seq a6 (safeExec_seq a7 (safeExec_seq a8 a9))))))),
        cu9.1, hi9, cu9, ho9.trans (congrArg List.singleton (by
          by_cases h_ : (prev ∧ cX) ∧ cY
          · rw [if_pos h_, if_pos (hiff.mp h_)]
          · rw [if_neg h_, if_neg (fun h' => h_ (hiff.mpr h'))]))⟩)
  let P4 := P3 ∧ ∀ i < m, rx.getD (2 * n + i) 0 < rx.getD (2 * n + m + i) 0 ∧
    ry.getD (2 * n + i) 0 < ry.getD (2 * n + m + i) 0
  let Cell (a b : ℕ) : Prop :=
    ((∃ j < n, InRectCell n rx ry j a b) ↔ (∃ i < m, InTileCell n m rx ry i a b)) ∧
    (∀ i1 < m, ∀ i2 < m, InTileCell n m rx ry i1 a b → InTileCell n m rx ry i2 a b →
      gs.getD i1 0 = gs.getD i2 0)
  obtain ⟨s5, e5, _, _, _, hp5⟩ := forNat_mok (idx := 25) (lim := 14)
    (body := Prog.seq (setAdd 48 25 2) (ifLt 48 14
      (Prog.seq (hasValProg 18 48 53) (.ifLE 2 53
        (forNat 26 14 (Prog.seq (setAdd 49 26 2) (ifLt 49 14
          (Prog.seq (hasValProg 19 49 53)
            (.ifLE 2 53 checkCellProg .skip)) .skip))) .skip)) .skip)) nx
    (fun ta st => Ctx rs k m gs rx ry st ∧
      st 22 = [if P4 ∧ (∀ a < ta, a + 1 < nx → HasRankVal rx (a + 1) →
        ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a b) then 1 else 0])
    rfl rfl (by omega) rfl hp4.1.1 hp4.1.2.2.2.2.2.2.2.2.1 ⟨hp4.1,
      hp4.2.trans (congrArg List.singleton (by
        by_cases h_ : P4
        · rw [if_pos h_, if_pos ⟨h_, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩]
        · rw [if_neg h_, if_neg (fun h' => h_ h'.1)]))⟩
    (fun _ _ u ⟨hc, ho⟩ => ⟨ctx_upd hc 25 rfl rfl u, by simp [ho]⟩)
    (fun a han st _ har _ ⟨hc, ho⟩ => by
      obtain ⟨es1, _⟩ := setAdd_mok 48 25 2 rfl hc.1 har hc.1.1.2.1
      have hsv : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hsv] at es1
      set u1 := Function.update st 48 [((a + 1 : ℕ) : ℝ)]
      have cu1 := ctx_upd hc 48 rfl rfl ((a + 1 : ℕ) : ℝ)
      have har1 : u1 25 = [(a : ℝ)] := by
        simp [u1, har]
      have ho1 := (show u1 22 = st 22 by simp [u1]).trans ho
      let prevA := P4 ∧ ∀ a' < a, a' + 1 < nx → HasRankVal rx (a' + 1) →
        ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a' b
      have hskipA : (¬ (a + 1 < nx ∧ HasRankVal rx (a + 1))) →
          (prevA ↔ (P4 ∧ ∀ a' < a + 1, a' + 1 < nx → HasRankVal rx (a' + 1) →
            ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a' b)) := fun hn => by
        simp only [prevA]
        refine and_congr_right fun _ => ⟨fun H a' ha' h1 h2 => ?_, fun H a' ha' =>
          H a' (by omega)⟩
        rcases eq_or_lt_of_le (show a' ≤ a by omega) with rfl | h
        · exact absurd ⟨h1, h2⟩ hn
        · exact H a' h h1 h2
      let QA (s' : Stacks) : Prop := s' 25 = [(a : ℝ)] ∧ Ctx rs k m gs rx ry s' ∧
        s' 22 = [if P4 ∧ (∀ a' < a + 1, a' + 1 < nx → HasRankVal rx (a' + 1) →
          ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a' b) then 1 else 0]
      obtain ⟨u2, ebr, har2, cu2, ho2⟩ :=
        ifLt_go (Q := QA) 48 14 _ .skip (Function.update_self ..)
          cu1.2.2.2.2.2.2.2.2.1
          (fun hlta => by
            have ha1n : a + 1 < nx := by
              exact_mod_cast hlta
            obtain ⟨u3, ehx, cu3, _, hsu3, hfu3, pr3⟩ := hasValProg_spec (arr := 18)
              (valReg := 48) (outReg := 53) rfl ⟨rfl, by omega, by omega, by omega, rfl⟩
              ⟨rfl, by omega, by omega, rfl⟩ cu1 cu1.2.2.2.1 hrxl (Function.update_self ..)
            have har3 := (pr3 25 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans har1
            have ho3 := (pr3 22 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans ho1
            obtain ⟨u4, eifx, har4, cu4, ho4⟩ :=
              ifLE_go (Q := QA) 2 53 _ .skip cu3.1.1.2.1 hfu3
                (fun hlex => by
                  have hhx : HasRankVal rx (a + 1) := by
                    by_contra h; simp [h] at hlex; linarith
                  obtain ⟨v4, efb, _, _, _, hpb⟩ := forNat_mok (idx := 26) (lim := 14)
                    (body := Prog.seq (setAdd 49 26 2) (ifLt 49 14
                      (Prog.seq (hasValProg 19 49 53)
                        (.ifLE 2 53 checkCellProg .skip)) .skip)) nx
                    (fun tb st2 => Ctx rs k m gs rx ry st2 ∧ st2 25 = [(a : ℝ)] ∧
                      st2 48 = [((a + 1 : ℕ) : ℝ)] ∧
                      st2 22 = [if prevA ∧ (∀ b < tb, b + 1 < nx → HasRankVal ry (b + 1) →
                        Cell a b) then 1 else 0])
                    rfl rfl (by omega) rfl cu3.1 cu3.2.2.2.2.2.2.2.2.1
                    ⟨cu3, har3, hsu3, ho3.trans (congrArg List.singleton (by
                      by_cases h_ : prevA
                      · rw [if_pos h_, if_pos ⟨h_, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩]
                      · rw [if_neg h_, if_neg (fun h' => h_ h'.1)]))⟩
                    (fun _ _ u ⟨kc, ka, ks, ko⟩ =>
                      ⟨ctx_upd kc 26 rfl rfl u, by simp [ka], by simp [ks], by simp [ko]⟩)
                    (fun b hbn st2 _ hbr _ ⟨kc, ka, ks, ko⟩ => by
                      obtain ⟨ed1, _⟩ := setAdd_mok 49 26 2 rfl kc.1 hbr kc.1.1.2.1
                      have hdv : (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) := by
                        push_cast; ring
                      rw [hdv] at ed1
                      set w1 := Function.update st2 49 [((b + 1 : ℕ) : ℝ)]
                      have cw1 := ctx_upd kc 49 rfl rfl ((b + 1 : ℕ) : ℝ)
                      have kaw1 : w1 25 = [(a : ℝ)] := by
                        simp [w1, ka]
                      have ksw1 : w1 48 = [((a + 1 : ℕ) : ℝ)] := by
                        simp [w1, ks]
                      have kbw1 : w1 26 = [(b : ℝ)] := by
                        simp [w1, hbr]
                      have kow1 := (show w1 22 = st2 22 by simp [w1]).trans ko
                      let prevB := prevA ∧ ∀ b' < b, b' + 1 < nx → HasRankVal ry (b' + 1) →
                        Cell a b'
                      have hskipB : (¬ (b + 1 < nx ∧ HasRankVal ry (b + 1))) →
                          (prevB ↔ (prevA ∧ ∀ b' < b + 1, b' + 1 < nx → HasRankVal ry (b' + 1) →
                            Cell a b')) := fun hn => by
                        simp only [prevB]
                        refine and_congr_right fun _ =>
                          ⟨fun H b' hb' h1 h2 => ?_, fun H b' hb' => H b' (by omega)⟩
                        rcases eq_or_lt_of_le (show b' ≤ b by omega) with rfl | h
                        · exact absurd ⟨h1, h2⟩ hn
                        · exact H b' h h1 h2
                      let QB (s' : Stacks) : Prop := s' 26 = [(b : ℝ)] ∧
                        Ctx rs k m gs rx ry s' ∧ s' 25 = [(a : ℝ)] ∧
                        s' 48 = [((a + 1 : ℕ) : ℝ)] ∧
                        s' 22 = [if prevA ∧ (∀ b' < b + 1, b' + 1 < nx → HasRankVal ry (b' + 1) →
                          Cell a b') then 1 else 0]
                      obtain ⟨w2, ebrb, kbw2, cw2, kaw2, ksw2, kow2⟩ :=
                        ifLt_go (Q := QB) 49 14 _ .skip (Function.update_self ..)
                          cw1.2.2.2.2.2.2.2.2.1
                          (fun hltb => by
                            have hb1n : b + 1 < nx := by
                              exact_mod_cast hltb
                            obtain ⟨w3, ehy, cw3, _, kdw3, hfw3, pry⟩ :=
                              hasValProg_spec (arr := 19) (valReg := 49) (outReg := 53) rfl
                                ⟨rfl, by omega, by omega, by omega, rfl⟩
                                ⟨rfl, by omega, by omega,
                                  rfl⟩ cw1 cw1.2.2.2.2.1 hryl (Function.update_self ..)
                            have kaw3 := (pry 25 (by omega) (by omega) (by omega) (by omega)
                              (by omega) (by omega)).trans kaw1
                            have ksw3 := (pry 48 (by omega) (by omega) (by omega) (by omega)
                              (by omega) (by omega)).trans ksw1
                            have kbw3 := (pry 26 (by omega) (by omega) (by omega) (by omega)
                              (by omega) (by omega)).trans kbw1
                            have kow3 := (pry 22 (by omega) (by omega) (by omega) (by omega)
                              (by omega) (by omega)).trans kow1
                            obtain ⟨w4, eify, kbw4, cw4, kaw4, ksw4, kow4⟩ :=
                              ifLE_go (Q := QB) 2 53 checkCellProg .skip cw3.1.1.2.1 hfw3
                                (fun hley => by
                                  have hhy : HasRankVal ry (b + 1) := by
                                    by_contra h; simp [h] at hley; linarith
                                  obtain ⟨w4, ecc, cw4, kaw4, ksw4, kbw4, _, kow4⟩ :=
                                    checkCellProg_spec (ok0 := prevB) cw3
                                      (kow3.trans (congrArg List.singleton (by
                                        by_cases h_ : prevB
                                        · rw [if_pos h_, if_pos h_]
                                        · rw [if_neg h_, if_neg h_])))
                                      kaw3 ksw3 kbw3 kdw3
                                  have hiffB : (prevB ∧ Cell a b) ↔ (prevA ∧ ∀ b' < b + 1,
                                      b' + 1 < nx → HasRankVal ry (b' + 1) → Cell a b') := by
                                    simp only [prevB, and_assoc]
                                    refine and_congr_right fun _ =>
                                      ⟨fun ⟨H, hc'⟩ b' hb' h1 h2 => ?_,
                                       fun H => ⟨fun b' hb' => H b' (by omega),
                                         H b (Nat.lt_succ_self b) hb1n hhy⟩⟩
                                    rcases eq_or_lt_of_le (show b' ≤ b by omega) with rfl | h
                                    · exact hc'
                                    · exact H b' h h1 h2
                                  exact ⟨w4, ecc, kbw4, cw4, kaw4, ksw4,
                                    kow4.trans (congrArg List.singleton (by
                                      by_cases h_ : prevB ∧ Cell a b
                                      · rw [if_pos h_, if_pos (hiffB.mp h_)]
                                      · rw [if_neg h_, if_neg (fun h' => h_ (hiffB.mpr h'))]))⟩)
                                (fun hnley => by
                                  have hnhy : ¬ HasRankVal ry (b + 1) :=
                                    fun h => hnley (by simp [h])
                                  exact ⟨w3, safeExec_skip w3, kbw3, cw3, kaw3, ksw3,
                                    kow3.trans (congrArg List.singleton (by
                                      have he := hskipB (fun h => hnhy h.2)
                                      by_cases h_ : prevB
                                      · rw [if_pos h_, if_pos (he.mp h_)]
                                      · rw [if_neg h_, if_neg (fun h' => h_ (he.mpr h'))]))⟩)
                            exact ⟨w4, safeExec_seq ehy eify, kbw4, cw4, kaw4, ksw4, kow4⟩)
                          (fun hgeb => by
                            have hnb1 : ¬ (b + 1 < nx) := fun h => by
                              exact not_lt_of_ge hgeb (Nat.cast_lt.mpr h)
                            exact ⟨w1, safeExec_skip w1, kbw1, cw1, kaw1, ksw1,
                              kow1.trans (congrArg List.singleton (by
                                have he := hskipB (fun h => hnb1 h.1)
                                by_cases h_ : prevB
                                · rw [if_pos h_, if_pos (he.mp h_)]
                                · rw [if_neg h_, if_neg (fun h' => h_ (he.mpr h'))]))⟩)
                      exact ⟨w2, safeExec_seq ed1 ebrb, cw2.1, kbw2, cw2, kaw2, ksw2, kow2⟩)
                  have hiffA : (prevA ∧ ∀ b < nx, b + 1 < nx → HasRankVal ry (b + 1) → Cell a b) ↔
                      (P4 ∧ ∀ a' < a + 1, a' + 1 < nx → HasRankVal rx (a' + 1) →
                        ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a' b) := by
                    simp only [prevA, and_assoc]
                    refine and_congr_right fun _ =>
                      ⟨fun ⟨H, hb'⟩ a' ha' h1 h2 b hb1 hb2 => ?_,
                       fun H => ⟨fun a' ha' => H a' (by omega),
                         fun b _ => H a (Nat.lt_succ_self a) ha1n hhx b⟩⟩
                    rcases eq_or_lt_of_le (show a' ≤ a by omega) with rfl | h
                    · exact hb' b (by omega) hb1 hb2
                    · exact H a' h h1 h2 b hb1 hb2
                  exact ⟨v4, efb, hpb.2.1, hpb.1, hpb.2.2.2.trans (congrArg List.singleton (by
                    by_cases h_ : prevA ∧ ∀ b < nx, b + 1 < nx → HasRankVal ry (b + 1) → Cell a b
                    · rw [if_pos h_, if_pos (hiffA.mp h_)]
                    · rw [if_neg h_, if_neg (fun h' => h_ (hiffA.mpr h'))]))⟩)
                (fun hnlex => by
                  have hnhx : ¬ HasRankVal rx (a + 1) := fun h => hnlex (by simp [h])
                  exact ⟨u3, safeExec_skip u3, har3, cu3,
                    ho3.trans (congrArg List.singleton (by
                      have he := hskipA (fun h => hnhx h.2)
                      by_cases h_ : prevA
                      · rw [if_pos h_, if_pos (he.mp h_)]
                      · rw [if_neg h_, if_neg (fun h' => h_ (he.mpr h'))]))⟩)
            exact ⟨u4, safeExec_seq ehx eifx, har4, cu4, ho4⟩)
          (fun hgea => by
            have hna1 : ¬ (a + 1 < nx) := fun h => by
              exact not_lt_of_ge hgea (Nat.cast_lt.mpr h)
            exact ⟨u1, safeExec_skip u1, har1, cu1,
              ho1.trans (congrArg List.singleton (by
                have he := hskipA (fun h => hna1 h.1)
                by_cases h_ : prevA
                · rw [if_pos h_, if_pos (he.mp h_)]
                · rw [if_neg h_, if_neg (fun h' => h_ (he.mpr h'))]))⟩)
      exact ⟨u2, safeExec_seq es1 ebr, cu2.1, har2, cu2, ho2⟩)
  have hvc_iff : (P4 ∧ ∀ a < nx, a + 1 < nx → HasRankVal rx (a + 1) →
      ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a b) ↔
      ValidConfig n k m gs rx ry := by
    have h1 := hctx0.2.2.2.2.2.2.2.2.2.2
    simp only [ValidConfig, P4, P3, P2, P1, Cell, n, nx,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, true_and, and_assoc]
    exact ⟨fun ⟨p1, p2, p3, p4, p5⟩ => ⟨fun _ _ => trivial, fun _ _ => trivial,
             fun _ _ => trivial, p1, p2, p3, p4, fun a ha => p5 a (by omega) ha⟩,
           fun ⟨_, _, _, p1, p2, p3, p4, p5⟩ => ⟨p1, p2, p3, p4, fun a _ => p5 a⟩⟩
  refine ⟨s5, safeExec_seq e0 (safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3
    (safeExec_seq e4 e5)))), hp5.1, ?_⟩
  exact hp5.2.trans (congrArg List.singleton (by
    by_cases h_ : P4 ∧ ∀ a < nx, a + 1 < nx → HasRankVal rx (a + 1) →
        ∀ b, b + 1 < nx → HasRankVal ry (b + 1) → Cell a b
    · rw [if_pos h_, if_pos (hvc_iff.mp h_)]
    · rw [if_neg h_, if_neg (fun h' => h_ (hvc_iff.mpr h'))]))

def encodeIneq {d : ℕ} (q : Ineq d) : List ℝ :=
  List.ofFn q.coeff ++ [q.const, if q.strict then 1 else 0]

lemma encodeIneq_len {d : ℕ} (q : Ineq d) : (encodeIneq q).length = d + 2 := by
  simp [encodeIneq]

lemma encodeIneq_coeff {d : ℕ} (q : Ineq d) (i : Fin d) :
    (encodeIneq q)[i.1]'(by rw [encodeIneq_len]; omega) = q.coeff i := by
  simp only [encodeIneq]
  rw [List.getElem_append_left (by simp [i.2])]
  simp

lemma encodeIneq_const {d : ℕ} (q : Ineq d) :
    (encodeIneq q)[d]'(by rw [encodeIneq_len]; omega) = q.const := by
  simp [encodeIneq]

lemma encodeIneq_strict {d : ℕ} (q : Ineq d) :
    (encodeIneq q)[d + 1]'(by rw [encodeIneq_len]; omega) = if q.strict then 1 else 0 := by
  simp [encodeIneq]

lemma flatMap_encodeIneq_len {d : ℕ} (sys : List (Ineq d)) :
    (sys.flatMap encodeIneq).length = sys.length * (d + 2) := by
  induction sys with
  | nil => simp
  | cons q qs ih => simp [List.flatMap_cons, encodeIneq_len, ih, Nat.succ_mul, Nat.add_comm]

def zeroIneq (d : ℕ) (strict : Bool) : Ineq d := ⟨fun _ => 0, 0, strict⟩

def addCoeffIneq {d : ℕ} (q : Ineq d) (idx : Fin d) (δ : ℝ) : Ineq d :=
  ⟨Function.update q.coeff idx (q.coeff idx + δ), q.const, q.strict⟩

def addConstIneq {d : ℕ} (q : Ineq d) (δ : ℝ) : Ineq d :=
  ⟨q.coeff, q.const + δ, q.strict⟩

lemma addCoeffIneq_lin {d : ℕ} (q : Ineq d) (idx : Fin d) (δ : ℝ) (v : Fin d → ℝ) :
    (addCoeffIneq q idx δ).lin v = q.lin v + δ * v idx := by
  have hsum : (∑ i : Fin d, Function.update q.coeff idx (q.coeff idx + δ) i * v i) =
      (∑ i : Fin d, q.coeff i * v i) + δ * v idx := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
        ← Finset.add_sum_erase _ (fun i => q.coeff i * v i) (Finset.mem_univ idx)]
    simp only [Function.update_self, add_mul]
    have heq : ∑ x ∈ Finset.univ.erase idx,
        Function.update q.coeff idx (q.coeff idx + δ) x * v x =
        ∑ x ∈ Finset.univ.erase idx, q.coeff x * v x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [heq]; ring
  simp only [Ineq.lin, addCoeffIneq, hsum]; ring

lemma addConstIneq_lin {d : ℕ} (q : Ineq d) (δ : ℝ) (v : Fin d → ℝ) :
    (addConstIneq q δ).lin v = q.lin v + δ := by
  simp only [Ineq.lin, addConstIneq]; ring

lemma encodeIneq_addCoeff {d : ℕ} (q : Ineq d) (idx : Fin d) (δ : ℝ) :
    (encodeIneq q).set idx.1 ((encodeIneq q)[idx.1]'(by rw [encodeIneq_len]; omega) + δ) =
      encodeIneq (addCoeffIneq q idx δ) := by
  apply List.ext_getElem (by simp [encodeIneq_len])
  intro k hk1 hk2
  rw [List.getElem_set]
  by_cases hki : idx.1 = k
  · subst hki
    simp [addCoeffIneq, encodeIneq_coeff]
  · rw [if_neg hki]
    by_cases hkd : k < d
    · have hne : (⟨k, hkd⟩ : Fin d) ≠ idx := fun e => hki (congrArg Fin.val e.symm)
      have h1 := encodeIneq_coeff q ⟨k, hkd⟩
      have h2 := encodeIneq_coeff (addCoeffIneq q idx δ) ⟨k, hkd⟩
      simp only [addCoeffIneq, Function.update_of_ne hne] at h2
      exact h1.trans h2.symm
    · have hk1q : k < (encodeIneq q).length := by
        simpa using hk1
      have h1 : (encodeIneq q)[k]? = some (encodeIneq q)[k] := List.getElem?_eq_getElem hk1q
      have h2 : (encodeIneq (addCoeffIneq q idx δ))[k]? =
          some (encodeIneq (addCoeffIneq q idx δ))[k] := List.getElem?_eq_getElem hk2
      have hsub : k = d ∨ k = d + 1 := by
        have := encodeIneq_len q; omega
      have heq : (encodeIneq q)[k]? = (encodeIneq (addCoeffIneq q idx δ))[k]? := by
        rcases hsub with rfl | rfl <;> [simp [encodeIneq, addCoeffIneq];
          (simp [encodeIneq, addCoeffIneq]; rfl)]
      exact Option.some.inj (h1.symm.trans (heq.trans h2))

lemma encodeIneq_addConst {d : ℕ} (q : Ineq d) (δ : ℝ) :
    (encodeIneq q).set d ((encodeIneq q)[d]'(by rw [encodeIneq_len]; omega) + δ) =
      encodeIneq (addConstIneq q δ) := by
  apply List.ext_getElem (by simp [encodeIneq_len])
  intro k hk1 hk2
  rw [List.getElem_set]
  by_cases hkd : d = k
  · subst hkd; simp [addConstIneq, encodeIneq]
  · rw [if_neg hkd]
    by_cases hlt : k < d
    · exact (encodeIneq_coeff q ⟨k, hlt⟩).trans (encodeIneq_coeff (addConstIneq q δ) ⟨k,
        hlt⟩).symm
    · have hk1q : k < (encodeIneq q).length := by
        simpa using hk1
      have h1 : (encodeIneq q)[k]? = some (encodeIneq q)[k] := List.getElem?_eq_getElem hk1q
      have h2 : (encodeIneq (addConstIneq q δ))[k]? =
          some (encodeIneq (addConstIneq q δ))[k] := List.getElem?_eq_getElem hk2
      have hk1' : k = d + 1 := by
        have := encodeIneq_len q; omega
      have heq : (encodeIneq q)[k]? = (encodeIneq (addConstIneq q δ))[k]? := by
        rcases hk1' with rfl; simp [encodeIneq, addConstIneq]; rfl
      exact Option.some.inj (h1.symm.trans (heq.trans h2))

lemma coords_get (rs : List Rect) {j : ℕ} (hj : j < rs.length) (o : ℕ) (ho : o < 4) :
    let cs := rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])
    ∃ h : 4 * j + o < cs.length,
      cs[4 * j + o] =
        if o = 0 then rs[j].left else if o = 1 then rs[j].bottom
        else if o = 2 then rs[j].right else rs[j].top := by
  induction rs generalizing j with
  | nil => nomatch hj
  | cons r rest ih =>
    cases j with
    | zero =>
      refine ⟨by simp [List.flatMap_cons]; omega, ?_⟩
      rcases (show o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [List.flatMap_cons]
    | succ j' =>
      obtain ⟨h, heq⟩ := ih (Nat.lt_of_succ_lt_succ hj)
      refine ⟨by simp [List.flatMap_cons] at h ⊢; omega, ?_⟩
      have hidx : 4 * (j' + 1) + o = 4 + (4 * j' + o) := by
        omega
      simp only [List.flatMap_cons, hidx]
      rw [List.getElem_append_right (by simp)]
      simpa using heq

def addAtRow (idxReg deltaReg : ℕ) : Prog :=
  Prog.seq (readAt 43 idxReg 32)
  (Prog.seq (setAdd 32 32 deltaReg)
  (writeAt 43 idxReg 32))

lemma addAtRow_coeff_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {idxReg deltaReg : ℕ} {q : Ineq (3 * m)} {idx : Fin (3 * m)} {δ : ℝ} {st0 : Stacks}
    (hidx : isScalar idxReg = true ∧ idxReg ≠ 32)
    (hdel : deltaReg = 2 ∨ deltaReg = 4 ∨ (isScalar deltaReg = true ∧ deltaReg ≠ 32))
    (hctx0 : Ctx rs k m gs rx ry st0) (hrow0 : st0 43 = encodeIneq q)
    (hidx0 : st0 idxReg = [(idx.1 : ℝ)]) (hdel0 : st0 deltaReg = [δ]) :
    ∃ stf, SafeExec (addAtRow idxReg deltaReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 43 = encodeIneq (addCoeffIneq q idx δ) := by
  have hlt : idx.1 < (encodeIneq q).length := by
    rw [encodeIneq_len]; omega
  obtain ⟨s1, e1, m1, hw1, p1⟩ := readAt_pres (arr := 43) (idx := idxReg) (dst := 32)
    rfl hidx.1 rfl hidx.2 hctx0.1 hrow0 hidx0 hlt
  have c1 := ctx_read hctx0 m1 (dst := 32) rfl p1
  have hd1 : s1 deltaReg = [δ] := by
    rcases hdel with rfl | rfl | ⟨hs, hne⟩
    · exact (p1 2 (by omega) (by omega) (by omega) (by omega)).trans hdel0
    · exact (p1 4 (by omega) (by omega) (by omega) (by omega)).trans hdel0
    · have b := isScalar_bounds hs
      exact (p1 deltaReg hne b.2.1 b.2.2.2.1 b.2.2.1).trans hdel0
  obtain ⟨e2, _⟩ := setAdd_mok 32 32 deltaReg rfl c1.1 hw1 hd1
  set s2 := Function.update s1 32 [(encodeIneq q)[idx.1] + δ]
  have c2 := ctx_upd c1 32 rfl rfl ((encodeIneq q)[idx.1] + δ)
  have hrow2 : s2 43 = encodeIneq q :=
    (Function.update_of_ne (by omega : 43 ≠ 32) _ _).trans
      ((p1 43 (by omega) (by omega) (by omega) (by omega)).trans hrow0)
  have hidx2 : s2 idxReg = [(idx.1 : ℝ)] :=
    (Function.update_of_ne hidx.2 _ _).trans
      ((p1 idxReg hidx.2 (isScalar_bounds hidx.1).2.1 (isScalar_bounds hidx.1).2.2.2.1
        (isScalar_bounds hidx.1).2.2.1).trans hidx0)
  obtain ⟨s3, e3, m3, hrow3⟩ := writeAt_mok (arr := 43) (idx := idxReg) (val := 32)
    rfl hidx.1 (Or.inr rfl) c2.1 hrow2 hidx2 (Function.update_self ..) hlt
  rw [encodeIneq_addCoeff] at hrow3
  have c3 := ctx_transfer c2 m3 fun s hs => e3.2 s (writeAt_wf 43 idxReg 32 s
    (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs)
    (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs))
  exact ⟨s3, safeExec_seq e1 (safeExec_seq e2 e3), c3, hrow3⟩

lemma addAtRow_const_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {deltaReg : ℕ} {q : Ineq (3 * m)} {δ : ℝ} {st0 : Stacks}
    (hdel : isScalar deltaReg = true ∧ deltaReg ≠ 32)
    (hctx0 : Ctx rs k m gs rx ry st0) (hrow0 : st0 43 = encodeIneq q)
    (hdel0 : st0 deltaReg = [δ]) :
    ∃ stf, SafeExec (addAtRow 15 deltaReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 43 = encodeIneq (addConstIneq q δ) := by
  have hlt : 3 * m < (encodeIneq q).length := by
    rw [encodeIneq_len]; omega
  obtain ⟨s1, e1, m1, hw1, p1⟩ := readAt_pres (arr := 43) (idx := 15) (dst := 32)
    rfl rfl rfl (by omega) hctx0.1 hrow0 hctx0.2.2.2.2.2.2.2.2.2.1 hlt
  have c1 := ctx_read hctx0 m1 (dst := 32) rfl p1
  have b := isScalar_bounds hdel.1
  have hd1 : s1 deltaReg = [δ] := (p1 deltaReg hdel.2 b.2.1 b.2.2.2.1 b.2.2.1).trans hdel0
  obtain ⟨e2, _⟩ := setAdd_mok 32 32 deltaReg rfl c1.1 hw1 hd1
  set s2 := Function.update s1 32 [(encodeIneq q)[3 * m] + δ]
  have c2 := ctx_upd c1 32 rfl rfl ((encodeIneq q)[3 * m] + δ)
  have hrow2 : s2 43 = encodeIneq q :=
    (Function.update_of_ne (by omega : 43 ≠ 32) _ _).trans
      ((p1 43 (by omega) (by omega) (by omega) (by omega)).trans hrow0)
  obtain ⟨s3, e3, m3, hrow3⟩ := writeAt_mok (arr := 43) (idx := 15) (val := 32)
    rfl rfl (Or.inr rfl) c2.1 hrow2 c2.2.2.2.2.2.2.2.2.2.1 (Function.update_self ..) hlt
  rw [encodeIneq_addConst] at hrow3
  have c3 := ctx_transfer c2 m3 fun s hs => e3.2 s (writeAt_wf 43 15 32 s
    (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs)
    (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs))
  exact ⟨s3, safeExec_seq e1 (safeExec_seq e2 e3), c3, hrow3⟩

def addTermProg (isY : Bool) (tReg signReg : ℕ) : Prog :=
  let o1 := if isY then 2 else 1
  let o2 := if isY then 6 else 5
  ifLt tReg 11 (
    Prog.seq (setMul 28 7 tReg)
    (Prog.seq (setAdd 28 28 o1)
    (Prog.seq (readAt 12 28 34)
    (Prog.seq (setMul 34 34 signReg)
    (addAtRow 15 34))))) (
    Prog.seq (setMul 27 5 11)
    (ifLt tReg 27 (
      Prog.seq (setSub 26 tReg 11)
      (Prog.seq (setMul 28 7 26)
      (Prog.seq (setAdd 28 28 o2)
      (Prog.seq (readAt 12 28 34)
      (Prog.seq (setMul 34 34 signReg)
      (addAtRow 15 34)))))) (
      Prog.seq (setAdd 27 27 13)
      (ifLt tReg 27 (
        Prog.seq (setMul 26 5 11)
        (Prog.seq (setSub 26 tReg 26)
        (Prog.seq (setMul 28 6 26)
        (Prog.seq (setAdd 28 28 o1)
        (addAtRow 28 signReg))))) (
        Prog.seq (setSub 26 tReg 27)
        (Prog.seq (setMul 28 6 26)
        (Prog.seq (setAdd 31 28 o1)
        (Prog.seq (addAtRow 31 signReg)
        (Prog.seq (setAdd 31 28 5)
        (addAtRow 31 signReg))))))))))

lemma addTermProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    (isY : Bool) {tReg signReg t : ℕ} {sgn : ℝ} {q : Ineq (3 * m)} {st0 : Stacks}
    (htr : isScalar tReg = true ∧ tReg ≠ 27 ∧ tReg ≠ 28 ∧ tReg ≠ 26 ∧ tReg ≠ 31 ∧
      tReg ≠ 34 ∧ tReg ≠ 32)
    (hsgn : (signReg = 2 ∧ sgn = 1) ∨ (signReg = 4 ∧ sgn = -1))
    (hctx0 : Ctx rs k m gs rx ry st0) (hrow0 : st0 43 = encodeIneq q)
    (ht0 : st0 tReg = [(t : ℝ)]) (htlt : t < 2 * rs.length + 2 * m) :
    ∃ stf, SafeExec (addTermProg isY tReg signReg) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      ∃ q' : Ineq (3 * m), stf 43 = encodeIneq q' ∧ q'.strict = q.strict ∧
        ∀ v, q'.lin v = q.lin v + sgn * termVal rs m v isY t := by
  set n := rs.length
  have hsgn_val : ∀ {st : Stacks}, MOK st → st signReg = [sgn] := fun hm => by
    rcases hsgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm.1.2.1
    · exact hm.1.2.2.2.1
  have hsgn_or : signReg = 2 ∨ signReg = 4 ∨ (isScalar signReg = true ∧ signReg ≠ 32) := by
    rcases hsgn with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  let o1v : ℕ := if isY then 1 else 0
  let o2v : ℕ := if isY then 3 else 2
  have ho1_val : ∀ {st : Stacks}, MOK st → st (if isY then 2 else 1) = [(o1v : ℝ)] :=
    fun hm => by cases isY <;> simp [o1v, hm.1.1, hm.1.2.1]
  have ho2_val : ∀ {st : Stacks}, MOK st → st (if isY then 6 else 5) = [(o2v : ℝ)] :=
    fun hm => by cases isY <;> simp [o2v, hm.1.2.2.2.2.1, hm.1.2.2.2.2.2.1]
  exact ifLt_go tReg 11 _ _ ht0 hctx0.2.2.2.2.2.2.1
    (fun hlt1 => by
      have htn : t < n := by
        exact_mod_cast hlt1
      obtain ⟨e1, _⟩ := setMul_mok 28 7 tReg rfl hctx0.1 hctx0.1.1.2.2.2.2.2.2.1 ht0
      have c1 := ctx_upd hctx0 28 rfl rfl (4 * (t : ℝ))
      obtain ⟨e2, _⟩ := setAdd_mok 28 28 (if isY then 2 else 1) rfl c1.1
        (by simp; rfl) (ho1_val c1.1)
      have hqv : 4 * (t : ℝ) + (o1v : ℝ) = ((4 * t + o1v : ℕ) : ℝ) := by
        push_cast; ring
      rw [hqv] at e2
      have c2 := ctx_upd c1 28 rfl rfl ((4 * t + o1v : ℕ) : ℝ)
      obtain ⟨hclt, hceq⟩ := coords_get rs htn o1v (by cases isY <;> simp [o1v])
      obtain ⟨s3, e3, m3, hf3, p3⟩ := readAt_pres (arr := 12) (idx := 28) (dst := 34)
        rfl rfl rfl (by omega) c2.1 c2.2.1 (Function.update_self ..) hclt
      have c3 := ctx_read c2 m3 (dst := 34) rfl p3
      have hval : (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]))[4 * t + o1v] =
          termVal rs m (fun _ => 0) isY t := by
        rw [hceq, termVal_first rs m _ isY htn]; cases isY <;> simp [o1v]
      obtain ⟨e4, _⟩ := setMul_mok 34 34 signReg rfl c3.1 hf3 (hsgn_val c3.1)
      have c4 := ctx_upd c3 34 rfl rfl ((rs.flatMap (fun r => [r.left, r.bottom, r.right,
        r.top]))[4 * t + o1v] * sgn)
      have hrow4 : Function.update s3 34
          [((rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]))[4 * t + o1v] * sgn)] 43 =
          encodeIneq q :=
        (Function.update_of_ne (by omega) _ _).trans
          ((p3 43 (by omega) (by omega) (by omega) (by omega)).trans (by
            rw [Function.update_of_ne
              (by omega), Function.update_of_ne (by omega)]; exact hrow0))
      obtain ⟨s5, e5, c5, hrow5⟩ := addAtRow_const_spec (deltaReg := 34) ⟨rfl,
        by omega⟩ c4 hrow4 (Function.update_self ..)
      refine ⟨s5, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4 e5))),
        c5, _, hrow5, rfl, fun v => ?_⟩
      rw [addConstIneq_lin, hceq, termVal_first rs m v isY htn]
      cases isY <;> simp [o1v, mul_comm])
    (fun hge1 => by
      have hnt : n ≤ t := not_lt.mp fun h => not_lt_of_ge hge1 (by exact_mod_cast h)
      obtain ⟨ep1, _⟩ := setMul_mok 27 5 11 rfl hctx0.1 hctx0.1.1.2.2.2.2.1
        hctx0.2.2.2.2.2.2.1
      have h2n : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by
        push_cast; ring
      rw [h2n] at ep1
      set u1 := Function.update st0 27 [((2 * n : ℕ) : ℝ)]
      have cu1 := ctx_upd hctx0 27 rfl rfl ((2 * n : ℕ) : ℝ)
      have htu1 : u1 tReg = [(t : ℝ)] := by
        simp [u1, Function.update_of_ne htr.2.1, ht0]
      have hru1 : u1 43 = encodeIneq q := by
        simp [u1, hrow0]
      obtain ⟨sf, ebr, cf, qf⟩ := ifLt_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧
        ∃ q' : Ineq (3 * m),
          s' 43 = encodeIneq q' ∧ q'.strict = q.strict ∧
          ∀ v, q'.lin v =
            q.lin v + sgn * termVal rs m v isY t) tReg 27 _ _ htu1 (Function.update_self ..)
        (fun hlt2 => by
          have ht2n : t < 2 * n := by
            exact_mod_cast hlt2
          set j := t - n
          have hjn : j < n := by
            omega
          have htj : t = n + j := by
            omega
          obtain ⟨e1, _⟩ := setSub_mok 26 tReg 11 rfl cu1.1 htu1 cu1.2.2.2.2.2.2.1
          have hbv : (t : ℝ) - (n : ℝ) = (j : ℝ) := by
            rw [htj]; push_cast; ring
          rw [hbv] at e1
          have c1 := ctx_upd cu1 26 rfl rfl (j : ℝ)
          obtain ⟨e2, _⟩ :=
            setMul_mok 28 7 26 rfl c1.1 c1.1.1.2.2.2.2.2.2.1 (Function.update_self ..)
          have c2 := ctx_upd c1 28 rfl rfl (4 * (j : ℝ))
          obtain ⟨e3, _⟩ := setAdd_mok 28 28 (if isY then 6 else 5) rfl c2.1
            (Function.update_self ..) (ho2_val c2.1)
          have hqv : 4 * (j : ℝ) + (o2v : ℝ) = ((4 * j + o2v : ℕ) : ℝ) := by
            push_cast; ring
          rw [hqv] at e3
          have c3 := ctx_upd c2 28 rfl rfl ((4 * j + o2v : ℕ) : ℝ)
          obtain ⟨hclt, hceq⟩ := coords_get rs hjn o2v (by cases isY <;> simp [o2v])
          obtain ⟨s4, e4, m4, hf4, p4⟩ := readAt_pres (arr := 12) (idx := 28) (dst := 34)
            rfl rfl rfl (by omega) c3.1 c3.2.1 (Function.update_self ..) hclt
          have c4 := ctx_read c3 m4 (dst := 34) rfl p4
          obtain ⟨e5, _⟩ := setMul_mok 34 34 signReg rfl c4.1 hf4 (hsgn_val c4.1)
          have c5 := ctx_upd c4 34 rfl rfl ((rs.flatMap (fun r => [r.left, r.bottom, r.right,
            r.top]))[4 * j + o2v] * sgn)
          have hrow5 : Function.update s4 34
              [((rs.flatMap (fun r => [r.left, r.bottom, r.right,
                r.top]))[4 * j + o2v] * sgn)] 43 =
              encodeIneq q :=
            (Function.update_of_ne (by omega) _ _).trans
              ((p4 43 (by omega) (by omega) (by omega) (by omega)).trans (by
                rw
                  [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact hru1))
          obtain ⟨s6, e6, c6, hrow6⟩ := addAtRow_const_spec (deltaReg := 34) ⟨rfl,
            by omega⟩ c5 hrow5 (Function.update_self ..)
          refine ⟨s6, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
            (safeExec_seq e5 e6)))), c6, _, hrow6, rfl, fun v => ?_⟩
          rw [addConstIneq_lin, hceq, htj, termVal_second rs m v isY hjn]
          cases isY <;> simp [o2v, mul_comm])
        (fun hge2 => by
          have h2nt : 2 * n ≤ t := not_lt.mp fun h => not_lt_of_ge hge2 (by exact_mod_cast h)
          obtain ⟨ep2, _⟩ :=
            setAdd_mok 27 27 13 rfl cu1.1 (Function.update_self ..) cu1.2.2.2.2.2.2.2.1
          have h2nm : ((2 * n : ℕ) : ℝ) + (m : ℝ) = ((2 * n + m : ℕ) : ℝ) := by
            push_cast; ring
          rw [h2nm] at ep2
          set u2 := Function.update u1 27 [((2 * n + m : ℕ) : ℝ)]
          have cu2 := ctx_upd cu1 27 rfl rfl ((2 * n + m : ℕ) : ℝ)
          have htu2 : u2 tReg = [(t : ℝ)] := by
            simp [u2, Function.update_of_ne htr.2.1, htu1]
          have hru2 : u2 43 = encodeIneq q := by
            simp [u2, hru1]
          obtain ⟨sf, ebr2, cf, qf⟩ := ifLt_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧
            ∃ q' : Ineq (3 * m),
          s' 43 = encodeIneq q' ∧ q'.strict = q.strict ∧
          ∀ v, q'.lin v =
            q.lin v + sgn * termVal rs m v isY t) tReg 27 _ _ htu2 (Function.update_self ..)
            (fun hlt3 => by
              have ht3 : t < 2 * n + m := by
                exact_mod_cast hlt3
              set i := t - 2 * n
              have him : i < m := by
                omega
              have hti : t = 2 * n + i := by
                omega
              obtain ⟨e1, _⟩ := setMul_mok 26 5 11 rfl cu2.1 cu2.1.1.2.2.2.2.1
                cu2.2.2.2.2.2.2.1
              have c1 := ctx_upd cu2 26 rfl rfl (2 * (n : ℝ))
              obtain ⟨e2, _⟩ := setSub_mok 26 tReg 26 rfl c1.1
                (by rw [Function.update_of_ne htr.2.2.2.1]; exact htu2) (Function.update_self ..)
              have hbv : (t : ℝ) - 2 * (n : ℝ) = (i : ℝ) := by
                rw [hti]; push_cast; ring
              rw [hbv] at e2
              have c2 := ctx_upd c1 26 rfl rfl (i : ℝ)
              obtain ⟨e3, _⟩ :=
                setMul_mok 28 6 26 rfl c2.1 c2.1.1.2.2.2.2.2.1 (Function.update_self ..)
              have c3 := ctx_upd c2 28 rfl rfl (3 * (i : ℝ))
              obtain ⟨e4, _⟩ := setAdd_mok 28 28 (if isY then 2 else 1) rfl c3.1
                (Function.update_self ..) (ho1_val c3.1)
              let idx : Fin (3 * m) := ⟨3 * i + o1v, by cases isY <;> simp [o1v] <;> omega⟩
              have hqv : 3 * (i : ℝ) + (o1v : ℝ) = (idx.1 : ℝ) := by
                simp only [idx]; push_cast; ring
              rw [hqv] at e4
              have c4 := ctx_upd c3 28 rfl rfl (idx.1 : ℝ)
              obtain ⟨s5, e5, c5, hrow5⟩ := addAtRow_coeff_spec (idxReg := 28) (deltaReg :=
                signReg) (idx := idx)
                ⟨rfl, by omega⟩ hsgn_or c4 (by
                  (repeat rw [Function.update_of_ne (by omega)]);
                  exact hru2) (Function.update_self ..) (hsgn_val c4.1)
              refine ⟨s5, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3
                (safeExec_seq e4 e5))), c5, _, hrow5, rfl, fun v => ?_⟩
              rw [addCoeffIneq_lin, hti, termVal_third rs m v isY him]
              cases isY <;> simp [idx, o1v])
            (fun hge3 => by
              have h3t : 2 * n + m ≤ t := by
                by_contra h
                have : (t : ℝ) < ((2 * n + m : ℕ) : ℝ) := by
                  exact_mod_cast lt_of_not_ge h
                linarith
              set i := t - (2 * n + m)
              have him : i < m := by
                omega
              have hti : t = 2 * n + m + i := by
                omega
              obtain ⟨e1, _⟩ := setSub_mok 26 tReg 27 rfl cu2.1 htu2
                        (Function.update_self ..)
              have hbv : (t : ℝ) - ((2 * n + m : ℕ) : ℝ) = (i : ℝ) := by
                rw [hti]; push_cast; ring
              rw [hbv] at e1
              have c1 := ctx_upd cu2 26 rfl rfl (i : ℝ)
              obtain ⟨e2, _⟩ :=
                setMul_mok 28 6 26 rfl c1.1 c1.1.1.2.2.2.2.2.1 (Function.update_self ..)
              set w2 := Function.update (Function.update u2 26 [(i : ℝ)]) 28 [3 * (i : ℝ)]
              have c2 := ctx_upd c1 28 rfl rfl (3 * (i : ℝ))
              obtain ⟨e3, _⟩ := setAdd_mok 31 28 (if isY then 2 else 1) rfl c2.1
                (by first | exact w2 | exact Function.update_self ..) (ho1_val c2.1)
              let idx1 : Fin (3 * m) := ⟨3 * i + o1v, by cases isY <;> simp [o1v] <;> omega⟩
              let idx2 : Fin (3 * m) := ⟨3 * i + 2, by omega⟩
              have hz1 : 3 * (i : ℝ) + (o1v : ℝ) = (idx1.1 : ℝ) := by
                simp only [idx1]; push_cast; ring
              rw [hz1] at e3
              have c3 := ctx_upd c2 31 rfl rfl (idx1.1 : ℝ)
              obtain ⟨s4, e4, c4, hrow4⟩ := addAtRow_coeff_spec (idxReg := 31) (deltaReg :=
                signReg) (idx := idx1)
                ⟨rfl, by omega⟩ hsgn_or c3 (by
                  (repeat rw [Function.update_of_ne (by omega)]);
                  exact hru2) (Function.update_self ..) (hsgn_val c3.1)
              have hq4 : s4 28 = [3 * (i : ℝ)] := by
                refine (e4.2 28 ?_).trans (by
                  rw [Function.update_of_ne (by omega)];
                  exact Function.update_self ..)
                have hr := readAt_wf 43 31 32 28 (by omega) (by omega) (by omega)
                  (by omega) (by omega)
                have hw := writeAt_wf 43 31 32 28 (by omega) (by omega) (by omega) (by omega)
                simp only [addAtRow, setAdd, Prog.writes, hr, hw, opWrites]; rfl
              obtain ⟨e5, _⟩ := setAdd_mok 31 28 5 rfl c4.1 hq4 c4.1.1.2.2.2.2.1
              have hz2 : 3 * (i : ℝ) + 2 = (idx2.1 : ℝ) := by
                simp only [idx2]; push_cast; ring
              rw [hz2] at e5
              have c5 := ctx_upd c4 31 rfl rfl (idx2.1 : ℝ)
              obtain ⟨s6, e6, c6, hrow6⟩ := addAtRow_coeff_spec (idxReg := 31) (deltaReg :=
                signReg) (idx := idx2)
                ⟨rfl, by omega⟩ hsgn_or c5 (by
                  rw [Function.update_of_ne (by omega)];
                  exact hrow4) (Function.update_self ..) (hsgn_val c5.1)
              refine ⟨s6, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
                (safeExec_seq e5 e6)))), c6, _, hrow6, rfl, fun v => ?_⟩
              rw [addCoeffIneq_lin, addCoeffIneq_lin, hti, termVal_fourth rs m v isY him]
              cases isY <;> simp [idx1, idx2, o1v] <;> ring)
          exact ⟨sf, safeExec_seq ep2 ebr2, cf, qf⟩)
      exact ⟨sf, safeExec_seq ep1 ebr, cf, qf⟩)

def emitOrdProg (isY : Bool) (arr : ℕ) : Prog :=
  Prog.seq (readAt arr 23 29)
  (Prog.seq (readAt arr 24 30)
  (.ifLE 29 30 (
    Prog.seq (setAdd 50 15 5)
    (Prog.seq (pushZeros 43 50)
    (Prog.seq (ifLt 29 30 (Prog.seq (setAdd 28 15 2) (Prog.seq (setQ 32 1) (writeAt 43 28 32)))
      .skip)
    (Prog.seq (addTermProg isY 23 2)
    (Prog.seq (addTermProg isY 24 4)
    (Prog.seq (moveKeep 43 35 50)
    (incReg 36))))))) .skip))

lemma emitOrdProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry rk : List ℕ}
    (isY : Bool) {arr t1 t2 : ℕ} {sys : List (Ineq (3 * m))} {st0 : Stacks}
    (harr : (arr = 18 ∧ rk = rx) ∨ (arr = 19 ∧ rk = ry))
    (hctx0 : Ctx rs k m gs rx ry st0)
    (hi0 : st0 23 = [(t1 : ℝ)]) (hj0 : st0 24 = [(t2 : ℝ)])
    (ht1 : t1 < 2 * rs.length + 2 * m) (ht2 : t2 < 2 * rs.length + 2 * m)
    (hrow0 : st0 43 = [])
    (hsys0 : st0 35 = sys.flatMap encodeIneq) (hcnt0 : st0 36 = [(sys.length : ℝ)]) :
    ∃ stf, SafeExec (emitOrdProg isY arr) st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 23 = [(t1 : ℝ)] ∧ stf 24 = [(t2 : ℝ)] ∧ stf 43 = [] ∧
      ∃ sys' : List (Ineq (3 * m)),
        stf 35 = sys'.flatMap encodeIneq ∧ stf 36 = [(sys'.length : ℝ)] ∧
        (∀ v, (∀ q ∈ sys', q.holds v) ↔ (∀ q ∈ sys, q.holds v) ∧
          (rk.getD t1 0 ≤ rk.getD t2 0 →
            termVal rs m v isY t1 - termVal rs m v isY t2 ≤ 0) ∧
          (rk.getD t1 0 < rk.getD t2 0 →
            termVal rs m v isY t1 - termVal rs m v isY t2 < 0)) := by
  have harr_ok : isArr arr = true := by
    rcases harr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have harr_st : ∀ {st : Stacks}, Ctx rs k m gs rx ry st → st arr = natListCast rk := fun hc
        => by
    rcases harr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.2.2.2.1
    · exact hc.2.2.2.2.1
  have hrkl : rk.length = 2 * rs.length + 2 * m := by
    rcases harr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hctx0.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hctx0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf_at : ∀ b tr sr s, s ∈ ([23, 24, 50, 35, 36] : List ℕ) →
      (addTermProg b tr sr).writes s = false := by
    intro b tr sr s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    cases b <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s1, e1, m1, hx1, p1⟩ := readNat_pres (arr := arr) (idx := 23) (dst := 29)
    harr_ok rfl rfl (by omega) hctx0.1 (harr_st hctx0) hi0 (hrkl.symm ▸ ht1)
  have c1 := ctx_read hctx0 m1 (dst := 29) rfl p1
  have hj1 := (p1 24 (by omega) (by omega) (by omega) (by omega)).trans hj0
  obtain ⟨s2, e2, m2, hy2, p2⟩ := readNat_pres (arr := arr) (idx := 24) (dst := 30)
    harr_ok rfl rfl (by omega) c1.1 (harr_st c1) hj1 (hrkl.symm ▸ ht2)
  have c2 := ctx_read c1 m2 (dst := 30) rfl p2
  have p12 : ∀ s, s ≠ 29 → s ≠ 30 → s ≠ 55 → s ≠ 9 → s ≠ 8 → s2 s = st0 s :=
    fun s k1 k2 k3 k4 k5 => (p2 s k2 k3 k4 k5).trans (p1 s k1 k3 k4 k5)
  have hx2 := (p2 29 (by omega) (by omega) (by omega) (by omega)).trans hx1
  have hi2 := (p12 23 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hi0
  have hj2 := (p12 24 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hj0
  have hr2 := (p12 43 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hrow0
  have hs2 := (p12 35 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hsys0
  have hsc2 := (p12 36 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hcnt0
  obtain ⟨sf, ebr, cf, hif, hjf, hrf, qf⟩ := ifLE_go
    (Q := fun s' => Ctx rs k m gs rx ry s' ∧ s' 23 = [(t1 : ℝ)] ∧ s' 24 = [(t2 : ℝ)] ∧
      s' 43 = [] ∧ ∃ sys' : List (Ineq (3 * m)), s' 35 = sys'.flatMap encodeIneq ∧
      s' 36 = [(sys'.length : ℝ)] ∧
      ∀ v, (∀ q ∈ sys', q.holds v) ↔ (∀ q ∈ sys, q.holds v) ∧
        (rk.getD t1 0 ≤ rk.getD t2 0 → termVal rs m v isY t1 ≤ termVal rs m v isY t2) ∧
        (rk.getD t1 0 < rk.getD t2 0 → termVal rs m v isY t1 < termVal rs m v isY t2))
    29 30 _ .skip hx2 hy2
    (fun hle => by
      have hlen : rk.getD t1 0 ≤ rk.getD t2 0 := Nat.cast_le.mp hle
      obtain ⟨ew, _⟩ := setAdd_mok 50 15 5 rfl c2.1
        c2.2.2.2.2.2.2.2.2.2.1 c2.1.1.2.2.2.2.1
      have hwv : ((3 * m : ℕ) : ℝ) + 2 = ((3 * m + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hwv] at ew
      set s3 := Function.update s2 50 [((3 * m + 2 : ℕ) : ℝ)]
      have c3 := ctx_upd c2 50 rfl rfl ((3 * m + 2 : ℕ) : ℝ)
      obtain ⟨s4, epz, m4, hrow4⟩ := pushZeros_mok (3 * m + 2) (dst := 43) (cnt := 50)
        rfl rfl c3.1 (Function.update_self ..)
      have hpz_p : ∀ s, s ≠ 43 → s ≠ 9 → s ≠ 8 → s4 s = s3 s := fun s k1 k2 k3 =>
        epz.2 s (by
          simp [pushZeros, forNat, setQ, decReg, incReg, setSub, setAdd, Prog.writes,
            opWrites, k1.symm, k2.symm, k3.symm]; try rfl)
      have c4 := ctx_transfer c3 m4 fun s hs => hpz_p s
        (fun e => by rw [e] at hs; cases hs) (fun e => by rw [e] at hs; cases hs)
        (fun e => by rw [e] at hs; cases hs)
      have hzero_enc : List.replicate (3 * m + 2) (0 : ℝ) = encodeIneq (zeroIneq (3 * m) false) :=
        by
        simp [encodeIneq, zeroIneq, List.replicate_add]
      have hr4 : s4 43 = encodeIneq (zeroIneq (3 * m) false) := by
        have h3r : Function.update s2 50 [((3 * m + 2 : ℕ) : ℝ)] 43 = [] :=
          (Function.update_of_ne (by omega) _ _).trans hr2
        rw [hrow4, h3r, List.append_nil, hzero_enc]
      have hx4 : s4 29 = [((rk.getD t1 0 : ℕ) : ℝ)] :=
        (hpz_p 29 (by omega) (by omega) (by omega)).trans ((Function.update_of_ne (by omega)
        _ _).trans hx2)
      have hy4 : s4 30 = [((rk.getD t2 0 : ℕ) : ℝ)] :=
        (hpz_p 30 (by omega) (by omega) (by omega)).trans ((Function.update_of_ne (by omega)
        _ _).trans hy2)
      let str : Bool := if rk.getD t1 0 < rk.getD t2 0 then true else false
      obtain ⟨s5, estr, c5, hr5, p5⟩ :=
        ifLt_go (Q := fun u => Ctx rs k m gs rx ry u ∧ u 43 = encodeIneq (zeroIneq (3 * m) str) ∧
          ∀ s ∈ ([23, 24, 50, 35, 36] : List ℕ), u s = s4 s) 29 30 _ .skip hx4 hy4
          (fun hlt => by
            have hltn : rk.getD t1 0 < rk.getD t2 0 := by
              exact_mod_cast hlt
            obtain ⟨eq1, _⟩ := setAdd_mok 28 15 2 rfl c4.1
              c4.2.2.2.2.2.2.2.2.2.1 c4.1.1.2.1
            have hqv : ((3 * m : ℕ) : ℝ) + 1 = ((3 * m + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hqv] at eq1
            have cq1 := ctx_upd c4 28 rfl rfl ((3 * m + 1 : ℕ) : ℝ)
            obtain ⟨ew1, _⟩ := setOne_mok 32 rfl cq1.1
            have cw1 := ctx_upd cq1 32 rfl rfl 1
            obtain ⟨u3, ewr, mu3, hru3⟩ := writeAt_mok (arr := 43) (idx := 28) (val := 32)
              rfl rfl (Or.inr rfl) cw1.1 (by simpa using hr4) (by
                rw [Function.update_of_ne
                  (by omega)]; exact Function.update_self ..) (Function.update_self ..)
              (by rw [encodeIneq_len]; omega)
            have hset : (encodeIneq (zeroIneq (3 * m) false)).set (3 * m + 1) 1 =
                encodeIneq (zeroIneq (3 * m) true) := by
              apply List.ext_getElem (by simp [encodeIneq_len])
              intro idx h1 h2
              rw [List.getElem_set]
              by_cases he : 3 * m + 1 = idx
              · subst he; simp [encodeIneq, zeroIneq]
              · rw [if_neg he]
                by_cases hlt' : idx < 3 * m
                · exact (encodeIneq_coeff (zeroIneq (3 * m) false) ⟨idx, hlt'⟩).trans
                    (encodeIneq_coeff (zeroIneq (3 * m) true) ⟨idx, hlt'⟩).symm
                · have h1q : idx < (encodeIneq (zeroIneq (3 * m) false)).length :=
                    by simpa using h1
                  have e1' := List.getElem?_eq_getElem h1q
                  have e2' := List.getElem?_eq_getElem h2
                  have hidx : idx = 3 * m := by
                    have := encodeIneq_len (zeroIneq (3 * m) false);
                    omega
                  have eq' : (encodeIneq (zeroIneq (3 * m) false))[idx]? =
                      (encodeIneq (zeroIneq (3 * m) true))[idx]? := by
                    rcases hidx with rfl; simp [encodeIneq, zeroIneq]
                  exact Option.some.inj (e1'.symm.trans (eq'.trans e2'))
            rw [hset] at hru3
            have hstreq : str = true := if_pos hltn
            have hex := safeExec_seq eq1 (safeExec_seq ew1 ewr)
            have cu3 := ctx_transfer cw1 mu3 fun s hs => ewr.2 s (writeAt_wf 43 28 32 s
              (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs)
              (fun e => by rw [← e] at hs; cases hs) (fun e => by rw [← e] at hs; cases hs))
            refine ⟨u3, hex, cu3, hstreq ▸ hru3, fun s hs => hex.2 s ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl)
          (fun hge => by
            have hnltn : ¬ (rk.getD t1 0 < rk.getD t2 0) := fun h => by
              have : ((rk.getD t1 0 : ℕ) : ℝ) < ((rk.getD t2 0 : ℕ) : ℝ) := by
                exact_mod_cast h
              exact not_lt_of_ge hge this
            have hstreq : str = false := if_neg hnltn
            exact ⟨s4, safeExec_skip s4, c4, hstreq ▸ hr4, fun _ _ => rfl⟩)
      have gp5 : ∀ s ∈ ([23, 24, 50, 35, 36] : List ℕ), s5 s = s3 s := fun s hs =>
        (p5 s hs).trans (hpz_p s
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega)
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega)
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega))
      have hi5 : s5 23 = [(t1 : ℝ)] :=
        (gp5 23 (by simp)).trans ((Function.update_of_ne (by omega) _ _).trans hi2)
      obtain ⟨s6, eat1, c6, q1, hr6, hq1s, hq1l⟩ := addTermProg_spec isY
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (Or.inl ⟨rfl, rfl⟩) c5 hr5 hi5 ht1
      have hj6 : s6 24 = [(t2 : ℝ)] := (eat1.2 24 (hwf_at isY 23 2 24 (by simp))).trans
        ((gp5 24 (by simp)).trans ((Function.update_of_ne (by omega) _ _).trans hj2))
      obtain ⟨s7, eat2, c7, q2, hr7, hq2s, hq2l⟩ := addTermProg_spec isY
        ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (Or.inr ⟨rfl, rfl⟩) c6 hr6 hj6 ht2
      have gp7 : ∀ s ∈ ([23, 24, 50, 35, 36] : List ℕ), s7 s = s3 s := fun s hs =>
        (eat2.2 s (hwf_at isY 24 4 s hs)).trans
          ((eat1.2 s (hwf_at isY 23 2 s hs)).trans (gp5 s hs))
      have hw7 : s7 50 = [((encodeIneq q2).length : ℝ)] := by
        rw [encodeIneq_len]; exact (gp7 50 (by simp)).trans (Function.update_self ..)
      have hsys7 : s7 35 = sys.flatMap encodeIneq :=
        (gp7 35 (by simp)).trans ((Function.update_of_ne (by omega) _ _).trans hs2)
      obtain ⟨s8, emk, m8, hr8, hsys8⟩ := moveKeep_mok (src := 43) (dst := 35) (cnt := 50)
        (pre := encodeIneq q2) (rest := []) rfl rfl rfl (by omega) c7.1 (by
          rw [hr7,
            List.append_nil]) hsys7 hw7
      have c8 := ctx_transfer c7 m8 fun s hs => emk.2 s (by
        simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl)
      have hsc8 : s8 36 = [(sys.length : ℝ)] :=
        (emk.2 36 rfl).trans ((gp7 36 (by simp)).trans ((Function.update_of_ne (by omega)
          _ _).trans hsc2))
      have einc := safeExec_incReg (r := 36) c8.1.1 hsc8 (by omega)
      have c9 := ctx_upd c8 36 rfl rfl ((sys.length : ℝ) + 1)
      have hi9 : Function.update s8 36 [(sys.length : ℝ) + 1] 23 = [(t1 : ℝ)] :=
        (Function.update_of_ne (by omega) _ _).trans
          ((emk.2 23 rfl).trans ((gp7 23 (by simp)).trans ((Function.update_of_ne (by omega)
            _ _).trans hi2)))
      have hj9 : Function.update s8 36 [(sys.length : ℝ) + 1] 24 = [(t2 : ℝ)] :=
        (Function.update_of_ne (by omega) _ _).trans
          ((emk.2 24 rfl).trans ((gp7 24 (by simp)).trans ((Function.update_of_ne (by omega)
            _ _).trans hj2)))
      refine ⟨_, safeExec_seq ew (safeExec_seq epz (safeExec_seq estr (safeExec_seq eat1
        (safeExec_seq eat2 (safeExec_seq emk einc))))), c9, hi9, hj9, by simp [hr8],
        q2 :: sys, by simp [List.flatMap_cons, hsys8],
        by simp [Nat.cast_add, Nat.cast_one], fun v => ?_⟩
      have hqlin : q2.lin v = termVal rs m v isY t1 - termVal rs m v isY t2 := by
        rw [hq2l v, hq1l v]; simp [zeroIneq, Ineq.lin]; ring
      have hqstr : q2.strict = str := hq2s.trans hq1s
      simp only [List.forall_mem_cons, Ineq.holds, hqlin, hqstr]
      by_cases hlt : rk.getD t1 0 < rk.getD t2 0
      · simp only [str, hlt, if_true, hlen, forall_true_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, (sub_lt_zero.mp h1).le, sub_lt_zero.mp h1⟩,
          fun ⟨h2, _, h1⟩ => ⟨sub_lt_zero.mpr h1, h2⟩⟩
      · simp only [str, hlt, Bool.false_eq_true, if_false, hlen, forall_true_left,
          IsEmpty.forall_iff,
          and_true]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, sub_nonpos.mp h1⟩,
          fun ⟨h2, h1⟩ => ⟨sub_nonpos.mpr h1, h2⟩⟩)
    (fun hnle => by
      have hnlen : ¬ (rk.getD t1 0 ≤ rk.getD t2 0) := fun h => hnle (Nat.cast_le.mpr h)
      have hnltn : ¬ (rk.getD t1 0 < rk.getD t2 0) := fun h => hnlen h.le
      refine ⟨s2, safeExec_skip s2, c2, hi2, hj2, hr2, sys, hs2, hsc2, fun v => ?_⟩
      simp only [hnlen, hnltn, IsEmpty.forall_iff, and_self, and_true])
  exact ⟨sf, safeExec_seq e1 (safeExec_seq e2 ebr), cf, hif, hjf, hrf, by simpa using qf⟩

def buildSysProg : Prog :=
  Prog.seq (setQ 36 0)
  (forNat 23 14 (forNat 24 14 (Prog.seq (emitOrdProg false 18) (emitOrdProg true 19))))

lemma buildSysProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0) (hrow0 : st0 43 = []) (hsys0 : st0 35 = []) :
    ∃ stf, SafeExec buildSysProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧ stf 43 = [] ∧
      ∃ sys : List (Ineq (3 * m)),
        stf 35 = sys.flatMap encodeIneq ∧ stf 36 = [(sys.length : ℝ)] ∧
        (∀ v, (∀ q ∈ sys, q.holds v) ↔ Realizes rs m rx ry v) := by
  set nx := 2 * rs.length + 2 * m
  let PairOK (v : Fin (3 * m) → ℝ) (t1 t2 : ℕ) : Prop :=
    ((rx.getD t1 0 ≤ rx.getD t2 0 → termVal rs m v false t1 - termVal rs m v false t2 ≤ 0) ∧
     (rx.getD t1 0 < rx.getD t2 0 → termVal rs m v false t1 - termVal rs m v false t2 < 0)) ∧
    ((ry.getD t1 0 ≤ ry.getD t2 0 → termVal rs m v true t1 - termVal rs m v true t2 ≤ 0) ∧
     (ry.getD t1 0 < ry.getD t2 0 → termVal rs m v true t1 - termVal rs m v true t2 < 0))
  obtain ⟨e0, _⟩ := setZero_mok 36 rfl hctx0.1
  have c0 := ctx_upd hctx0 36 rfl rfl 0
  obtain ⟨stf, ef, _, _, _, hpf⟩ := forNat_mok (idx := 23) (lim := 14) nx
    (fun ti st => Ctx rs k m gs rx ry st ∧ st 43 = [] ∧
      ∃ sys : List (Ineq (3 * m)), st 35 = sys.flatMap encodeIneq ∧
        st 36 = [(sys.length : ℝ)] ∧
        (∀ v, (∀ q ∈ sys, q.holds v) ↔ ∀ t1 < ti, ∀ t2 < nx, PairOK v t1 t2))
    rfl rfl (by omega) rfl c0.1 c0.2.2.2.2.2.2.2.2.1
    ⟨c0, by simp [hrow0], [], by simp [hsys0], by simp, fun _ => by simp⟩
    (fun _ _ u ⟨hc, hr, sys, hs, hsc, hiff⟩ =>
      ⟨ctx_upd hc 23 rfl rfl u, by simp [hr], sys, by simp [hs], by simp [hsc], hiff⟩)
    (fun t1 ht1 st _ hi _ ⟨hc, hr, sys0, hs0, hsc0, hiff0⟩ => by
      obtain ⟨s1, efj, _, _, _, hpj⟩ := forNat_mok (idx := 24) (lim := 14) nx
        (fun tj st2 => Ctx rs k m gs rx ry st2 ∧ st2 23 = [(t1 : ℝ)] ∧ st2 43 = [] ∧
          ∃ sys : List (Ineq (3 * m)), st2 35 = sys.flatMap encodeIneq ∧
            st2 36 = [(sys.length : ℝ)] ∧
            (∀ v, (∀ q ∈ sys, q.holds v) ↔
              (∀ a < t1, ∀ b < nx, PairOK v a b) ∧ (∀ b < tj, PairOK v t1 b)))
        rfl rfl (by omega) rfl hc.1 hc.2.2.2.2.2.2.2.2.1
        ⟨hc, hi, hr, sys0, hs0, hsc0, fun v => by simp [hiff0 v]⟩
        (fun _ _ u ⟨kc, ki, kr, sy, ks, ksc, kiff⟩ =>
          ⟨ctx_upd kc 24 rfl rfl u, by simp [ki], by simp [kr], sy, by simp [ks],
           by simp [ksc], kiff⟩)
        (fun t2 ht2 st2 _ hj _ ⟨kc, ki, kr, sy, ks, ksc, kiff⟩ => by
          obtain ⟨u1, ex1, cu1, ki1, kj1, kr1, sy1, ks1, ksc1, kiff1⟩ :=
            emitOrdProg_spec false (Or.inl ⟨rfl, rfl⟩) kc ki hj ht1 ht2 kr ks ksc
          obtain ⟨u2, ex2, cu2, ki2, kj2, kr2, sy2, ks2, ksc2, kiff2⟩ :=
            emitOrdProg_spec true (Or.inr ⟨rfl, rfl⟩) cu1 ki1 kj1 ht1 ht2 kr1 ks1 ksc1
          refine ⟨u2, safeExec_seq ex1 ex2, cu2.1, kj2, cu2, ki2, kr2, sy2, ks2, ksc2,
            fun v => ?_⟩
          rw [kiff2 v, kiff1 v, kiff v]
          constructor
          · rintro ⟨⟨⟨hprev, hcur⟩, hx⟩, hy⟩
            refine ⟨hprev, fun b hb => ?_⟩
            rcases eq_or_lt_of_le (show b ≤ t2 by omega) with rfl | h
            · exact ⟨hx, hy⟩
            · exact hcur b h
          · rintro ⟨hprev, hcur⟩
            exact ⟨⟨⟨hprev, fun b hb => hcur b (by omega)⟩, (hcur t2 (Nat.lt_succ_self t2)).1⟩,
              (hcur t2 (Nat.lt_succ_self t2)).2⟩)
      rcases hpj with ⟨c1, hi1, hr1, sy1, hs1, hsc1, hiff1⟩
      refine ⟨s1, efj, c1.1, hi1, c1, hr1, sy1, hs1, hsc1, fun v => ?_⟩
      rw [hiff1 v]
      exact ⟨fun ⟨h1, h2⟩ a ha b hb => by
               rcases eq_or_lt_of_le (show a ≤ t1 by omega) with rfl | h
               · exact h2 b hb
               · exact h1 a h b hb,
             fun H => ⟨fun a ha => H a (by omega), H t1 (Nat.lt_succ_self t1)⟩⟩)
  rcases hpf with ⟨cf, hrf, sys, hsf, hscf, hiff⟩
  refine ⟨stf, safeExec_seq e0 ef, cf, hrf, sys, hsf, hscf, fun v => ?_⟩
  rw [hiff v]
  exact ⟨fun H => ⟨fun a ha b hb => (H a ha b hb).1, fun a ha b hb => (H a ha b hb).2⟩,
         fun ⟨H1, H2⟩ a ha b hb => ⟨H1 a ha b hb, H2 a ha b hb⟩⟩

inductive HistChain : (d : ℕ) → List (Ineq d) → List ℝ → List ℝ → List ℝ →
    (D : ℕ) → List (Ineq D) → Prop where
  | refl {D : ℕ} (sys : List (Ineq D)) : HistChain D sys [] [] [] D sys
  | step {d D : ℕ} {sys : List (Ineq (d + 1))} {ls us nxt : List (Ineq d)}
      {h hl hu : List ℝ} {sysD : List (Ineq D)}
      (hprev : HistChain (d + 1) sys h hl hu D sysD)
      (hiff : ∀ (v : Fin d → ℝ) (z : ℝ), (∀ q ∈ sys, q.holds (Fin.snoc v z)) ↔
        (∀ q ∈ nxt, q.holds v) ∧
        (∀ l ∈ ls, if l.strict then l.lin v < z else l.lin v ≤ z) ∧
        (∀ u ∈ us, if u.strict then z < -u.lin v else z ≤ -u.lin v))
      (hpair : ∀ l ∈ ls, ∀ u ∈ us, pairIneq l u ∈ nxt) :
      HistChain d nxt (us.flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ h))
        ((ls.length : ℝ) :: hl) ((us.length : ℝ) :: hu) D sysD

lemma histChain_sat {d D : ℕ} {sysd : List (Ineq d)} {h hl hu : List ℝ} {sysD : List (Ineq D)}
    (hc : HistChain d sysd h hl hu D sysD) (hsat : ∃ v, ∀ q ∈ sysD, q.holds v) :
    ∃ v, ∀ q ∈ sysd, q.holds v := by
  induction hc with
  | refl => exact hsat
  | @step d' _ _ _ _ _ _ _ _ _ _ hiff _ ih =>
    obtain ⟨w, hw⟩ := ih hsat
    have heq : Fin.snoc (Fin.init w) (w (Fin.last d')) = w := Fin.snoc_init_self w
    exact ⟨Fin.init w, ((hiff (Fin.init w) (w (Fin.last d'))).mp (heq.symm ▸ hw)).1⟩

lemma histChain_eq {D : ℕ} {sys1 sys2 : List (Ineq D)} {h hl hu : List ℝ}
    (hc : HistChain D sys1 h hl hu D sys2) :
    sys1 = sys2 ∧ h = [] ∧ hl = [] ∧ hu = [] := by
  have hle : ∀ {d D' : ℕ} {s1 : List (Ineq d)} {h' hl' hu' : List ℝ} {s2 : List (Ineq D')},
      HistChain d s1 h' hl' hu' D' s2 → d ≤ D' := by
    intro d D' s1 h' hl' hu' s2 H
    induction H with
    | refl => exact le_rfl
    | step _ _ _ ih => omega
  cases hc with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | step hprev => exact absurd (hle hprev) (by omega)

lemma histChain_unstep {d D : ℕ} {nxt : List (Ineq d)} {h hl hu : List ℝ} {sysD : List (Ineq D)}
    (hlt : d < D) (hc : HistChain d nxt h hl hu D sysD) :
    ∃ (sys : List (Ineq (d + 1))) (ls us : List (Ineq d)) (h' hl' hu' : List ℝ),
      h = us.flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ h') ∧
      hl = (ls.length : ℝ) :: hl' ∧ hu = (us.length : ℝ) :: hu' ∧
      HistChain (d + 1) sys h' hl' hu' D sysD ∧
      (∀ (v : Fin d → ℝ) (z : ℝ), (∀ q ∈ sys, q.holds (Fin.snoc v z)) ↔
        (∀ q ∈ nxt, q.holds v) ∧
        (∀ l ∈ ls, if l.strict then l.lin v < z else l.lin v ≤ z) ∧
        (∀ u ∈ us, if u.strict then z < -u.lin v else z ≤ -u.lin v)) ∧
      (∀ l ∈ ls, ∀ u ∈ us, pairIneq l u ∈ nxt) := by
  cases hc with
  | refl => omega
  | step hprev hiff hpair => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, hprev, hiff, hpair⟩

def pushDivRow (dst divReg : ℕ) : Prog :=
  Prog.seq (.raw (.copy 30 dst))
  (Prog.seq (setDiv 31 29 divReg)
  (Prog.seq (.raw (.copy 31 dst))
  (forNat 24 49 (
    Prog.seq (setSub 27 49 2)
    (Prog.seq (setSub 27 27 24)
    (Prog.seq (readAt 43 27 31)
    (Prog.seq (setDiv 31 31 divReg)
    (.raw (.copy 31 dst)))))))))

lemma pushDivRow_spec {d : ℕ} {q : Ineq (d + 1)} {dst divReg : ℕ} {a : ℝ} {tail : List ℝ}
    {st0 : Stacks}
    (hdst : isArr dst = true ∧ dst ≠ 43)
    (hdiv : divReg = 2 ∨
      (isScalar divReg = true ∧ divReg ≠ 31 ∧ divReg ≠ 24 ∧ divReg ≠ 27 ∧ divReg ≠ 49))
    (ha : a ≠ 0) (hm0 : MOK st0)
    (hrow0 : st0 43 = encodeIneq q) (hd0 : st0 49 = [(d : ℝ)])
    (hdiv0 : st0 divReg = [a]) (hx0 : st0 29 = [q.const])
    (hy0 : st0 30 = [if q.strict then 1 else 0]) (hdst0 : st0 dst = tail) :
    let q' : Ineq d := ⟨fun i => q.coeff i.castSucc / a, q.const / a, q.strict⟩
    ∃ stf, SafeExec (pushDivRow dst divReg) st0 stf ∧ MOK stf ∧
      stf dst = encodeIneq q' ++ tail ∧ stf 43 = encodeIneq q := by
  intro q'
  have bd := isArr_bounds hdst.1
  have hd_ne : ∀ r, isScalar r = true → r ≠ dst := fun r hr e => by
    rw [e, bd.2.2] at hr; cases hr
  have hdiv_dst : divReg ≠ dst := by
    rcases hdiv with rfl | h
    · rcases bd.1 with rfl | h <;> omega
    · exact hd_ne divReg h.1
  have hdiv_ne : divReg ≠ 31 ∧ divReg ≠ 24 ∧ divReg ≠ 27 ∧ divReg ≠ 49 ∧
      divReg ≠ 55 ∧ divReg ≠ 9 ∧ divReg ≠ 8 := by
    rcases hdiv with rfl | h
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have bdv := isScalar_bounds h.1
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, bdv.2.1, bdv.2.2.2.1, bdv.2.2.1⟩
  have e1 := safeExec_copy (a := 30) (d := dst) (st := st0) (by rw [hy0]; rfl)
  set s1 := put st0 dst (if q.strict then 1 else 0)
  have m1 : MOK s1 := mok_upd_arr hm0 hdst.1 _
  obtain ⟨e2, m2⟩ := setDiv_mok 31 29 divReg rfl m1
    (by simp only [s1, put]; rw [Function.update_of_ne (hd_ne 29 rfl)]; exact hx0)
    (by simp only [s1, put]; rw [Function.update_of_ne hdiv_dst]; exact hdiv0) ha
  set s2 := Function.update s1 31 [q.const / a]
  have e3 := safeExec_copy (a := 31) (d := dst) (st := s2) (x := q.const / a) (by
    simp only [s2,
      Function.update_self]; rfl)
  set s3 := put s2 dst (q.const / a)
  have m3 : MOK s3 := mok_upd_arr m2 hdst.1 _
  have hwl : (Prog.seq (setSub 27 49 2)
  (Prog.seq (setSub 27 27 24)
  (Prog.seq (readAt 43 27 31)
  (Prog.seq (setDiv 31 31 divReg)
  (.raw (.copy 31 dst)))))).writes 49 = false := by
    have hr := readAt_wf 43 27 31 49 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [setSub, setDiv, Prog.writes, hr, opWrites, (hd_ne 49 rfl).symm]
  let cs : List ℝ := List.ofFn q'.coeff
  have hcsl : cs.length = d := List.length_ofFn
  obtain ⟨sf, ef, mf, _, _, hpf⟩ := forNat_mok (idx := 24) (lim := 49) d
    (fun t st => st 43 = encodeIneq q ∧ st divReg = [a] ∧
      st dst = cs.drop (d - t) ++ ([q.const / a, if q.strict then 1 else 0] ++ tail))
    rfl rfl (by omega) hwl m3
    (by simp [s3, s2, s1, put, Function.update_of_ne (hd_ne 49 rfl), hd0]; try rfl)
    ⟨by simp [s3, s2, s1, put, Function.update_of_ne hdst.2.symm, hrow0],
     by simp [s3, s2, s1, put, Function.update_of_ne hdiv_dst,
       Function.update_of_ne hdiv_ne.1, hdiv0],
     by rw [Nat.sub_zero, List.drop_of_length_le hcsl.le]; simp [s3, s2, s1, put,
       Function.update_of_ne (hd_ne 31 rfl).symm, hdst0]⟩
    (fun _ _ _ ⟨hr, hv, hd⟩ =>
      ⟨by simp [hr], by simp [Function.update_of_ne hdiv_ne.2.1, hv],
       by simp [Function.update_of_ne (hd_ne 24 rfl).symm, hd]⟩)
    (fun j hjd st hm hj hd_r ⟨hr, hv, hd⟩ => by
      obtain ⟨a1, ma1⟩ := setSub_mok 27 49 2 rfl hm hd_r hm.1.2.1
      obtain ⟨a2, ma2⟩ := setSub_mok 27 27 24 rfl ma1 (Function.update_self ..)
        (by rw [Function.update_of_ne (by omega : 24 ≠ 27)]; exact hj)
      have hpv : (d : ℝ) - 1 - (j : ℝ) = ((d - 1 - j : ℕ) : ℝ) := by
        have : d = (d - 1 - j) + j + 1 := by
          omega
        (conv_lhs => rw [this]); push_cast; ring
      rw [hpv] at a2 ma2
      have hidx : d - 1 - j < d := by
        omega
      obtain ⟨u3, a3, mu3, hz3, p3⟩ := readAt_pres (arr := 43) (idx := 27) (dst := 31) (l :=
        encodeIneq q) (i := d - 1 - j)
        rfl rfl rfl (by omega) ma2 (by
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hr) (Function.update_self ..)
        (by rw [encodeIneq_len]; omega)
      have hzc : (encodeIneq q)[d - 1 - j]'(by rw [encodeIneq_len]; omega) =
          q.coeff ⟨d - 1 - j, by omega⟩ := encodeIneq_coeff q ⟨d - 1 - j, by omega⟩
      rw [hzc] at hz3
      have hv3 :=
        (p3 divReg hdiv_ne.1 hdiv_ne.2.2.2.2.1 hdiv_ne.2.2.2.2.2.1 hdiv_ne.2.2.2.2.2.2).trans
        (by simp [Function.update_of_ne hdiv_ne.2.2.1, hv]; try rfl)
      obtain ⟨a4, ma4⟩ := setDiv_mok 31 31 divReg rfl mu3 hz3 hv3 ha
      have a5 := safeExec_copy (st := Function.update u3 31 [q.coeff ⟨d - 1 - j,
        by omega⟩ / a]) (a := 31) (d := dst) (by rw [Function.update_self]; rfl)
      have m5 := mok_upd_arr (a := dst) ma4 hdst.1 (q.coeff ⟨d - 1 - j,
        by omega⟩ / a :: Function.update u3 31 [q.coeff ⟨d - 1 - j, by omega⟩ / a] dst)
      have hj5 : put (Function.update u3 31 [q.coeff ⟨d - 1 - j,
        by omega⟩ / a]) dst (q.coeff ⟨d - 1 - j, by omega⟩ / a) 24 = [(j : ℝ)] := by
        simp only [put, Function.update_of_ne (hd_ne 24 rfl),
          Function.update_of_ne (by omega : 24 ≠ 31)]
        exact (p3 24 (by omega) (by omega) (by omega) (by omega)).trans (by
          rw
            [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hj)
      have hr5 : put (Function.update u3 31 [q.coeff ⟨d - 1 - j,
        by omega⟩ / a]) dst (q.coeff ⟨d - 1 - j, by omega⟩ / a) 43 = encodeIneq q := by
        simp only [put, Function.update_of_ne hdst.2.symm,
          Function.update_of_ne (by omega : 43 ≠ 31)]
        exact (p3 43 (by omega) (by omega) (by omega) (by omega)).trans (by
          rw
            [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hr)
      have hv5 : put (Function.update u3 31 [q.coeff ⟨d - 1 - j,
        by omega⟩ / a]) dst (q.coeff ⟨d - 1 - j, by omega⟩ / a) divReg = [a] := by
        simp [put, Function.update_of_ne hdiv_dst,
          Function.update_of_ne hdiv_ne.1, hv3]
      have hd3 := (p3 dst (hd_ne 31 rfl).symm bd.2.1
        (by rcases bd.1 with rfl | h <;> omega) (by rcases bd.1 with rfl | h <;> omega)).trans
        (by simp [Function.update_of_ne (hd_ne 27 rfl).symm, hd]; try rfl)
      have hsub : d - (j + 1) + 1 = d - j := by
        omega
      have hsub2 : d - (j + 1) = d - 1 - j := by
        omega
      have hdrop : cs.drop (d - (j + 1)) =
          (q.coeff ⟨d - 1 - j, by omega⟩ / a) :: cs.drop (d - j) := by
        rw [List.drop_eq_getElem_cons (by rw [hcsl]; omega), hsub]
        exact congrArg (· :: cs.drop (d - j)) (by simp [cs, q', hsub2])
      refine ⟨_, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4 a5))),
        m5, hj5, hr5, hv5, ?_⟩
      simp [put, Function.update_of_ne (hd_ne 31 rfl).symm, hd3, hdrop])
  refine ⟨sf, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 ef)), mf, ?_, hpf.1⟩
  simpa [encodeIneq, cs, q', List.append_assoc] using hpf.2.2

def splitRowProg : Prog :=
  Prog.seq (readAt 43 49 25)
  (Prog.seq (setAdd 27 49 2)
  (Prog.seq (readAt 43 27 29)
  (Prog.seq (setAdd 27 49 5)
  (Prog.seq (readAt 43 27 30)
  (ifLt 1 25 (Prog.seq (pushDivRow 41 25) (incReg 42)) (
    ifLt 25 1 (Prog.seq (setSub 26 1 25) (Prog.seq (pushDivRow 39 26) (incReg 40))) (
      Prog.seq (pushDivRow 37 2)
      (incReg 38))
  ))))))

def pairOneProg : Prog :=
  Prog.seq (setMul 27 23 33)
  (Prog.seq (setMul 28 24 33)
  (Prog.seq (setAdd 26 27 49)
  (Prog.seq (setAdd 26 26 2)
  (Prog.seq (readAt 39 26 29)
  (Prog.seq (setAdd 26 28 49)
  (Prog.seq (setAdd 26 26 2)
  (Prog.seq (readAt 41 26 30)
  (Prog.seq (.ifLE 2 29 (setQ 32 1) (setCopy 32 30))
  (Prog.seq (.raw (.copy 32 37))
  (Prog.seq (setAdd 26 27 49)
  (Prog.seq (readAt 39 26 29)
  (Prog.seq (setAdd 26 28 49)
  (Prog.seq (readAt 41 26 30)
  (Prog.seq (setAdd 32 29 30)
  (Prog.seq (.raw (.copy 32 37))
  (forNat 25 49 (
    Prog.seq (setSub 31 49 2)
    (Prog.seq (setSub 31 31 25)
    (Prog.seq (setAdd 26 27 31)
    (Prog.seq (readAt 39 26 29)
    (Prog.seq (setAdd 26 28 31)
    (Prog.seq (readAt 41 26 30)
    (Prog.seq (setAdd 32 29 30)
    (.raw (.copy 32 37)))))))))))))))))))))))))

lemma flatMap_encodeIneq_get {d : ℕ} (ls : List (Ineq d)) {i : ℕ} (hi : i < ls.length)
    {k : ℕ} (hk : k < d + 2) :
    ∃ h : i * (d + 2) + k < (ls.flatMap encodeIneq).length,
      (ls.flatMap encodeIneq)[i * (d + 2) + k] =
        (encodeIneq ls[i])[k]'(by rw [encodeIneq_len]; exact hk) := by
  induction ls generalizing i with
  | nil => nomatch hi
  | cons q qs ih =>
    cases i with
    | zero =>
      refine ⟨by rw [flatMap_encodeIneq_len]; simp [Nat.succ_mul]; omega, ?_⟩
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [encodeIneq_len]; exact hk)
    | succ i' =>
      obtain ⟨h, heq⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      refine ⟨by rw [flatMap_encodeIneq_len] at h ⊢; simp [Nat.succ_mul]; omega, ?_⟩
      have hidx : (i' + 1) * (d + 2) + k = (d + 2) + (i' * (d + 2) + k) := by
        ring
      simp only [List.flatMap_cons, hidx, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [encodeIneq_len]; omega)]
      simpa [encodeIneq_len] using heq

lemma pairOneProg_spec {d i j : ℕ} {ls us nxt : List (Ineq d)} {st0 : Stacks}
    (hm0 : MOK st0) (hi : i < ls.length) (hj : j < us.length)
    (hi0 : st0 23 = [(i : ℝ)]) (hj0 : st0 24 = [(j : ℝ)])
    (hd0 : st0 49 = [(d : ℝ)]) (hf10 : st0 33 = [((d + 2 : ℕ) : ℝ)])
    (hlow0 : st0 39 = ls.flatMap encodeIneq) (hupp0 : st0 41 = us.flatMap encodeIneq)
    (hnxt0 : st0 37 = nxt.flatMap encodeIneq) :
    ∃ stf, SafeExec pairOneProg st0 stf ∧ MOK stf ∧
      stf 39 = ls.flatMap encodeIneq ∧ stf 41 = us.flatMap encodeIneq ∧
      stf 37 = (pairIneq ls[i] us[j] :: nxt).flatMap encodeIneq := by
  set l := ls[i]; set u := us[j]
  have readLU : ∀ {arr : ℕ} {xs : List (Ineq d)} {idx baseReg off : ℕ} {dst : ℕ} {st : Stacks},
      isArr arr = true → (dst = 29 ∨ dst = 30) → (baseReg = 27 ∨ baseReg = 28) →
      MOK st → st arr = xs.flatMap encodeIneq → (hix : idx < xs.length) → (hoff : off < d + 2) →
      st baseReg = [((idx * (d + 2) : ℕ) : ℝ)] → st 26 = [((idx * (d + 2) + off : ℕ) : ℝ)] →
      ∃ s', SafeExec (readAt arr 26 dst) st s' ∧ MOK s' ∧
        s' dst = [(encodeIneq xs[idx])[off]'(by rw [encodeIneq_len]; exact hoff)] ∧
        (∀ s, s ≠ dst → s ≠ 55 → s ≠ 9 → s ≠ 8 → s' s = st s) := by
    intro arr xs idx baseReg off dst st ha hdst _ hm harr hix hoff _ hrb
    obtain ⟨hlt, heq⟩ := flatMap_encodeIneq_get xs hix hoff
    have hds : isScalar dst = true := by
      rcases hdst with rfl | rfl <;> rfl
    have hne : 26 ≠ dst := by
      rcases hdst with rfl | rfl <;> omega
    obtain ⟨s', e', m', hd', p'⟩ := readAt_pres ha rfl hds hne hm harr hrb hlt
    exact ⟨s', e', m', heq ▸ hd', p'⟩
  obtain ⟨e1, m1⟩ := setMul_mok 27 23 33 rfl hm0 hi0 hf10
  have hpv : (i : ℝ) * ((d + 2 : ℕ) : ℝ) = ((i * (d + 2) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpv] at e1 m1
  obtain ⟨e2, m2⟩ := setMul_mok 28 24 33 rfl m1
    (by rw [Function.update_of_ne (by omega : 24 ≠ 27)]; exact hj0)
    (by rw [Function.update_of_ne (by omega : 33 ≠ 27)]; exact hf10)
  have hqv : (j : ℝ) * ((d + 2 : ℕ) : ℝ) = ((j * (d + 2) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hqv] at e2 m2
  obtain ⟨e3, m3⟩ := setAdd_mok 26 27 49 rfl m2
    (by
      rw [Function.update_of_ne (by omega : 27 ≠ 28)];
      exact Function.update_self ..) (by
        rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact hd0)
  obtain ⟨e4, m4⟩ := setAdd_mok 26 26 2 rfl m3 (Function.update_self ..) m3.1.2.1
  have hb1 : ((i * (d + 2) : ℕ) : ℝ) + (d : ℝ) + 1 = ((i * (d + 2) + (d + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hb1] at e4 m4
  obtain ⟨s5, e5, m5, hx5, p5⟩ := readLU (arr := 39) (xs := ls) (idx := i) (baseReg := 27)
    (off := d + 1) (dst := 29)
    rfl (Or.inl rfl) (Or.inl rfl) m4 (by
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)];
      exact hlow0) hi (by omega) (by
        rw [Function.update_of_ne (by omega : 27 ≠ 26),
          Function.update_of_ne (by omega : 27 ≠ 26), Function.update_of_ne (by omega : 27 ≠ 28)];
        exact Function.update_self ..) (Function.update_self ..)
  rw [encodeIneq_strict] at hx5
  have g5 : ∀ s, s ≠ 29 → s ≠ 55 → s ≠ 9 → s ≠ 8 → s5 s = _ := p5
  obtain ⟨e6, m6⟩ := setAdd_mok 26 28 49 rfl m5
    (by
      rw [g5 28 (by omega) (by omega) (by omega) (by omega)];
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self])
    (by
      rw [g5 49 (by omega) (by omega) (by omega) (by omega)];
      (repeat rw [Function.update_of_ne (by omega)]); exact hd0)
  obtain ⟨e7, m7⟩ := setAdd_mok 26 26 2 rfl m6 (Function.update_self ..) m6.1.2.1
  have hb2 : ((j * (d + 2) : ℕ) : ℝ) + (d : ℝ) + 1 = ((j * (d + 2) + (d + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hb2] at e7 m7
  obtain ⟨s8, e8, m8, hy8, p8⟩ := readLU (arr := 41) (xs := us) (idx := j) (baseReg := 28) (off :=
    d + 1) (dst := 30)
    rfl (Or.inr rfl) (Or.inr rfl) m7
    (by simp; rw [g5 41 (by omega) (by omega) (by omega) (by omega)]; simp [hupp0])
    hj (by omega)
    (by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        g5 28 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]) (Function.update_self ..)
  rw [encodeIneq_strict] at hy8
  have hx8 : s8 29 = [if l.strict then 1 else 0] :=
    (p8 29 (by omega) (by omega) (by omega) (by omega)).trans (by
      rw [Function.update_of_ne
        (by omega), Function.update_of_ne (by omega)]; exact hx5)
  have g8 : ∀ s ∈ ([27, 28, 49, 39, 41, 37] : List ℕ),
      s8 s = Function.update (Function.update st0 27 [((i * (d + 2) : ℕ) : ℝ)])
        28 [((j * (d + 2) : ℕ) : ℝ)] s := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [p8 _ (by omega) (by omega) (by omega) (by omega)]; simp;
       rw [g5 _ (by omega) (by omega) (by omega) (by omega)]; simp)
  obtain ⟨s9, e9, m9, hw9, p9⟩ :=
    ifLE_go (Q := fun st => MOK st ∧ st 32 = [if (pairIneq l u).strict then 1 else 0] ∧
      ∀ s, s ≠ 32 → s ≠ 8 → st s = s8 s)
      2 29 (setQ 32 1) (setCopy 32 30) m8.1.2.1 hx8
      (fun hle => by
        have hls : l.strict = true := by
          cases h : l.strict; simp [h] at hle; linarith; rfl
        obtain ⟨es, ms⟩ := setOne_mok 32 rfl m8
        exact ⟨_, es, ms, by simp [pairIneq, hls], fun s k1 _ => Function.update_of_ne k1 _ _⟩)
      (fun hnle => by
        have hls : l.strict = false := by
          cases h : l.strict; rfl; simp [h] at hnle
        obtain ⟨es, ms⟩ := setCopy_mok 32 30 rfl m8 (by rw [hy8]; rfl)
        exact ⟨_, es, ms, by simp [pairIneq, hls, u], fun s k1 _ => Function.update_of_ne k1 _ _⟩)
  have e10 := safeExec_copy (st := s9) (a := 32) (d := 37) (by rw [hw9]; rfl)
  set s10 := put s9 37 (if (pairIneq l u).strict then 1 else 0)
  have m10 : MOK s10 := mok_upd_arr m9 rfl _
  have g10 : ∀ s ∈ ([27, 28, 49, 39, 41] : List ℕ),
      s10 s = Function.update (Function.update st0 27 [((i * (d + 2) : ℕ) : ℝ)])
        28 [((j * (d + 2) : ℕ) : ℝ)] s := fun s hs => by
    have hne : s ≠ 37 ∧ s ≠ 32 ∧ s ≠ 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [s10, put, Function.update_of_ne hne.1]
    exact (p9 s hne.2.1 hne.2.2).trans (g8 s (by simp at hs ⊢; tauto))
  have hn10 : s10 37 = (if (pairIneq l u).strict then 1 else 0) :: nxt.flatMap encodeIneq := by
    simp only [s10, put, Function.update_self]
    rw [p9 37 (by omega) (by omega), g8 37 (by simp)]; simp [hnxt0]
  obtain ⟨e11, m11⟩ := setAdd_mok 26 27 49 rfl m10
    (by
      rw [g10 27 (by simp), Function.update_of_ne (by omega)];
      exact Function.update_self ..) (by
        rw [g10 49 (by simp), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact hd0)
  have hbc1 : ((i * (d + 2) : ℕ) : ℝ) + (d : ℝ) = ((i * (d + 2) + d : ℕ) : ℝ) := by
    push_cast; ring
  rw [hbc1] at e11 m11
  obtain ⟨s12, e12, m12, hx12, p12⟩ := readLU (arr := 39) (xs := ls) (idx := i) (baseReg :=
    27) (off := d) (dst := 29)
    rfl (Or.inl rfl) (Or.inl rfl) m11
    (by simp; rw [g10 39 (by simp)]; simp [hlow0]) hi (by omega)
    (by
      rw [Function.update_of_ne (by omega), g10 27 (by simp), Function.update_of_ne (by omega)];
      exact Function.update_self ..) (Function.update_self ..)
  rw [encodeIneq_const] at hx12
  obtain ⟨e13, m13⟩ := setAdd_mok 26 28 49 rfl m12
    (by
      rw [p12 28 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
        g10 28 (by simp)]; exact Function.update_self ..)
    (by
      rw [p12 49 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
        g10 49 (by simp), Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
      exact hd0)
  have hbc2 : ((j * (d + 2) : ℕ) : ℝ) + (d : ℝ) = ((j * (d + 2) + d : ℕ) : ℝ) := by
    push_cast; ring
  rw [hbc2] at e13 m13
  obtain ⟨s14, e14, m14, hy14, p14⟩ := readLU (arr := 41) (xs := us) (idx := j) (baseReg :=
    28) (off := d) (dst := 30)
    rfl (Or.inr rfl) (Or.inr rfl) m13
    (by
      simp; rw [p12 41 (by omega) (by omega) (by omega) (by omega)]; simp;
      rw [g10 41 (by simp)]; simp [hupp0]) hj (by omega)
    (by
      rw [Function.update_of_ne (by omega), p12 28 (by omega) (by omega) (by omega) (by omega),
        Function.update_of_ne (by omega), g10 28 (by simp)];
      exact Function.update_self ..) (Function.update_self ..)
  rw [encodeIneq_const] at hy14
  have hx14 : s14 29 = [l.const] :=
    (p14 29 (by omega) (by omega) (by omega) (by omega)).trans ((Function.update_of_ne (by omega)
    _ _).trans hx12)
  obtain ⟨e15, m15⟩ := setAdd_mok 32 29 30 rfl m14 hx14 hy14
  have e16 := safeExec_copy (st := Function.update s14 32 [l.const + u.const]) (a := 32) (d :=
    37) (by rw [Function.update_self]; rfl)
  set s16 := put (Function.update s14 32 [l.const + u.const]) 37 (l.const + u.const)
  have m16 : MOK s16 := mok_upd_arr m15 rfl _
  have g16 : ∀ s ∈ ([27, 28, 49, 39, 41] : List ℕ), s16 s = s10 s := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [s16, put]; rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), p14 _ (by omega) (by omega) (by omega) (by omega)];
       simp; rw [p12 _ (by omega) (by omega) (by omega) (by omega)]; simp)
  have hn16 : s16 37 = [(pairIneq l u).const, if (pairIneq l u).strict then 1 else 0] ++
      nxt.flatMap encodeIneq := by
    simp only [s16, put, Function.update_self, pairIneq, List.cons_append, List.nil_append]
    rw [Function.update_of_ne (by omega), p14 37 (by omega) (by omega) (by omega) (by omega)]
    rw [Function.update_of_ne (by omega), p12 37 (by omega) (by omega) (by omega) (by omega),
        Function.update_of_ne (by omega)]; exact congrArg ((l.const + u.const) :: ·) hn10
  let cs : List ℝ := List.ofFn (pairIneq l u).coeff
  have hcsl : cs.length = d := List.length_ofFn
  obtain ⟨sf, ef, mf, _, _, hpf⟩ := forNat_mok (idx := 25) (lim := 49)
    (body := Prog.seq (setSub 31 49 2)
  (Prog.seq (setSub 31 31 25)
  (Prog.seq (setAdd 26 27 31)
  (Prog.seq (readAt 39 26 29)
  (Prog.seq (setAdd 26 28 31)
  (Prog.seq (readAt 41 26 30)
  (Prog.seq (setAdd 32 29 30)
  (.raw (.copy 32 37))))))))) d
    (fun t st => st 27 = [((i * (d + 2) : ℕ) : ℝ)] ∧ st 28 = [((j * (d + 2) : ℕ) : ℝ)] ∧
      st 39 = ls.flatMap encodeIneq ∧ st 41 = us.flatMap encodeIneq ∧
      st 37 = cs.drop (d - t) ++
        ([(pairIneq l u).const, if (pairIneq l u).strict then 1 else 0] ++
          nxt.flatMap encodeIneq))
    rfl rfl (by omega) rfl m16
    (by
      rw [g16 49 (by simp), g10 49 (by simp), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; exact hd0)
    ⟨by rw [g16 27 (by simp), g10 27 (by simp), Function.update_of_ne (by omega)]
        exact Function.update_self ..,
     by rw [g16 28 (by simp), g10 28 (by simp)]; exact Function.update_self ..,
     by rw [g16 39 (by simp), g10 39 (by simp), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hlow0,
     by rw [g16 41 (by simp), g10 41 (by simp), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hupp0,
     by rw [Nat.sub_zero, List.drop_of_length_le hcsl.le, List.nil_append]; exact hn16⟩
    (fun _ _ _ ⟨hp, hq, hl, hu, hn⟩ =>
      ⟨by simp [hp], by simp [hq], by simp [hl], by simp [hu], by simp [hn]⟩)
    (fun a had st hm ha_r hd_r ⟨hp, hq, hl, hu, hn⟩ => by
      obtain ⟨a1, ma1⟩ := setSub_mok 31 49 2 rfl hm hd_r hm.1.2.1
      obtain ⟨a2, ma2⟩ :=
        setSub_mok 31 31 25 rfl ma1 (Function.update_self ..) (by
          rw [Function.update_of_ne
            (by omega)]; exact ha_r)
      have hzv : (d : ℝ) - 1 - (a : ℝ) = ((d - 1 - a : ℕ) : ℝ) := by
        have : d = (d - 1 - a) + a + 1 := by
          omega
        (conv_lhs => rw [this]); push_cast; ring
      rw [hzv] at a2 ma2
      set idx := d - 1 - a
      have hidx : idx < d := by
        omega
      obtain ⟨a3, ma3⟩ := setAdd_mok 26 27 31 rfl ma2 (by
            rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact hp) (Function.update_self ..)
      have hbL : ((i * (d + 2) : ℕ) : ℝ) + (idx : ℝ) = ((i * (d + 2) + idx : ℕ) : ℝ) := by
        push_cast; ring
      rw [hbL] at a3 ma3
      obtain ⟨u4, a4, mu4, hx4, pu4⟩ := readLU (arr := 39) (xs := ls) (idx := i) (baseReg :=
        27) (off := idx) (dst := 29)
        rfl (Or.inl rfl) (Or.inl rfl) ma3 (by
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
          exact hl) hi (by omega) (by
            rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
            exact hp) (Function.update_self ..)
      rw [encodeIneq_coeff ls[i] ⟨idx, hidx⟩] at hx4
      obtain ⟨a5, ma5⟩ := setAdd_mok 26 28 31 rfl mu4
        (by
          rw [pu4 28 (by omega) (by omega) (by omega) (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact hq)
        (by
          rw [pu4 31 (by omega) (by omega) (by omega) (by omega),
            Function.update_of_ne (by omega)]; exact Function.update_self ..)
      have hbU : ((j * (d + 2) : ℕ) : ℝ) + (idx : ℝ) = ((j * (d + 2) + idx : ℕ) : ℝ) := by
        push_cast; ring
      rw [hbU] at a5 ma5
      obtain ⟨u6, a6, mu6, hy6, pu6⟩ := readLU (arr := 41) (xs := us) (idx := j) (baseReg :=
        28) (off := idx) (dst := 30)
        rfl (Or.inr rfl) (Or.inr rfl) ma5
        (by simp; rw [pu4 41 (by omega) (by omega) (by omega) (by omega)]; simp [hu])
        hj (by omega)
        (by
          rw [Function.update_of_ne (by omega),
            pu4 28 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact hq) (Function.update_self ..)
      rw [encodeIneq_coeff us[j] ⟨idx, hidx⟩] at hy6
      have hx6 : u6 29 = [ls[i].coeff ⟨idx, hidx⟩] :=
        (pu6 29 (by omega) (by omega) (by omega) (by omega)).trans
          ((Function.update_of_ne (by omega) _ _).trans hx4)
      obtain ⟨a7, ma7⟩ := setAdd_mok 32 29 30 rfl mu6 hx6 hy6
      let wval : ℝ := ls[i].coeff ⟨idx, hidx⟩ + us[j].coeff ⟨idx, hidx⟩
      have a8 := safeExec_copy (st := Function.update u6 32 [wval]) (a := 32) (d := 37)
        (x := wval) (by rw [Function.update_self]; rfl)
      have m8 := mok_upd_arr (a := 37) ma7 rfl (wval :: u6 37)
      have gu : ∀ s ∈ ([25, 27, 28, 39, 41] : List ℕ),
          put (Function.update u6 32 [wval]) 37 wval s = st s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [put]; rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),
            pu6 _ (by omega) (by omega) (by omega) (by omega)]; simp;
           rw [pu4 _ (by omega) (by omega) (by omega) (by omega)]; simp)
      have hn6 : u6 37 = st 37 := by
        rw [pu6 37 (by omega) (by omega) (by omega) (by omega)]; simp
        rw [pu4 37 (by omega) (by omega) (by omega) (by omega)]; simp
      have hdrop : cs.drop (d - (a + 1)) =
          (l.coeff ⟨idx, hidx⟩ + u.coeff ⟨idx, hidx⟩) :: cs.drop (d - a) := by
        have hs1 : d - (a + 1) + 1 = d - a := by
          omega
        have hs2 : d - (a + 1) = idx := by
          omega
        rw [List.drop_eq_getElem_cons (by rw [hcsl]; omega), hs1]
        exact congrArg (· :: cs.drop (d - a)) (by simp [cs, pairIneq, hs2, l, u])
      refine ⟨_, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
        (safeExec_seq a5 (safeExec_seq a6 (safeExec_seq a7 a8)))))), m8,
        (gu 25 (by simp)).trans ha_r, (gu 27 (by simp)).trans hp, (gu 28 (by simp)).trans hq,
        (gu 39 (by simp)).trans hl, (gu 41 (by simp)).trans hu, ?_⟩
      simp [put, hn6, hn, hdrop, wval, l, u])
  refine ⟨sf, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 (safeExec_seq e6 (safeExec_seq e7 (safeExec_seq e8 (safeExec_seq e9
    (safeExec_seq e10 (safeExec_seq e11 (safeExec_seq e12 (safeExec_seq e13 (safeExec_seq e14
    (safeExec_seq e15 (safeExec_seq e16 ef))))))))))))))), mf, hpf.2.2.1, hpf.2.2.2.1, ?_⟩
  simpa [List.flatMap_cons, encodeIneq, cs, l, u, List.append_assoc] using hpf.2.2.2.2

def elimStepProg : Prog :=
  Prog.seq (setAdd 50 49 6)
  (Prog.seq (setAdd 33 49 5)
  (Prog.seq (setQ 38 0)
  (Prog.seq (setQ 40 0)
  (Prog.seq (setQ 42 0)
  (Prog.seq (forNat 23 36 (Prog.seq (moveKeep 35 43 50) (Prog.seq splitRowProg (clearN 43 50))))
  (Prog.seq (forNat 23 40 (forNat 24 42 (Prog.seq pairOneProg (incReg 38))))
  (Prog.seq (setMul 32 40 33)
  (Prog.seq (moveKeep 39 44 32)
  (Prog.seq (setMul 32 42 33)
  (Prog.seq (moveKeep 41 44 32)
  (Prog.seq (.raw (.copy 40 45))
  (Prog.seq (.raw (.copy 42 46))
  (Prog.seq (setMul 32 38 33)
  (Prog.seq (moveKeep 37 35 32)
  (setCopy 36 38)))))))))))))))

lemma splitRowProg_spec {d : ℕ} {q : Ineq (d + 1)} {xs : List (Ineq (d + 1))}
    {zs ls us : List (Ineq d)} {u1 : Stacks}
    (hm1 : MOK u1) (kr1 : u1 43 = encodeIneq q) (kd1 : u1 49 = [(d : ℝ)])
    (hn1 : u1 37 = zs.flatMap encodeIneq) (hnc1 : u1 38 = [(zs.length : ℝ)])
    (hl1 : u1 39 = ls.flatMap encodeIneq) (hlc1 : u1 40 = [(ls.length : ℝ)])
    (hu1 : u1 41 = us.flatMap encodeIneq) (huc1 : u1 42 = [(us.length : ℝ)])
    (hmz : ∀ w, w ∈ zs ↔ w ∈ (splitStep xs).1)
    (hml : ∀ w, w ∈ ls ↔ w ∈ (splitStep xs).2.1)
    (hmu : ∀ w, w ∈ us ↔ w ∈ (splitStep xs).2.2) :
    ∃ u5, SafeExec splitRowProg u1 u5 ∧ MOK u5 ∧
      (∀ s ∈ ([23, 49, 50, 33, 43, 35, 44, 45, 46] : List ℕ),
        u5 s = u1 s) ∧
      ∃ zs' ls' us' : List (Ineq d),
        u5 37 = zs'.flatMap encodeIneq ∧ u5 38 = [(zs'.length : ℝ)] ∧
        u5 39 = ls'.flatMap encodeIneq ∧ u5 40 = [(ls'.length : ℝ)] ∧
        u5 41 = us'.flatMap encodeIneq ∧ u5 42 = [(us'.length : ℝ)] ∧
        (∀ x, x ∈ zs' ↔ x ∈ (splitStep (xs ++ [q])).1) ∧
        (∀ x, x ∈ ls' ↔ x ∈ (splitStep (xs ++ [q])).2.1) ∧
        (∀ x, x ∈ us' ↔ x ∈ (splitStep (xs ++ [q])).2.2) := by
  have hsnoc : ∀ ys : List (Ineq (d + 1)),
      (∀ w, w ∈ (splitStep (ys ++ [q])).1 ↔
        w ∈ (splitStep ys).1 ∨ w ∈ (splitStep [q]).1) ∧
      (∀ w, w ∈ (splitStep (ys ++ [q])).2.1 ↔
        w ∈ (splitStep ys).2.1 ∨ w ∈ (splitStep [q]).2.1) ∧
      (∀ w, w ∈ (splitStep (ys ++ [q])).2.2 ↔
        w ∈ (splitStep ys).2.2 ∨ w ∈ (splitStep [q]).2.2) := by
    intro ys; induction ys with
    | nil => simp [splitStep]
    | cons y yr ih =>
      simp only [List.cons_append, splitStep]
      rcases h1 : splitStep (yr ++ [q]) with ⟨z1, l1, u1'⟩
      rcases h2 : splitStep yr with ⟨z2, l2, u2'⟩
      simp only [h1, h2] at ih ⊢
      by_cases c1 : 0 < y.coeff (Fin.last d)
      · simp only [if_pos c1, List.mem_cons, ih.1, ih.2.1, ih.2.2]
        exact ⟨fun _ => by tauto, fun _ => by tauto, fun _ => by tauto⟩
      · by_cases c2 : y.coeff (Fin.last d) < 0
        · simp only [if_neg c1, if_pos c2, List.mem_cons, ih.1, ih.2.1, ih.2.2]
          exact ⟨fun _ => by tauto, fun _ => by tauto, fun _ => by tauto⟩
        · simp only [if_neg c1, if_neg c2, List.mem_cons, ih.1, ih.2.1, ih.2.2]
          exact ⟨fun _ => by tauto, fun _ => by tauto, fun _ => by tauto⟩
  obtain ⟨s_z, s_l, s_u⟩ := hsnoc xs
  obtain ⟨u2, ra, mu2, ha2, pa⟩ := readAt_pres (arr := 43) (idx := 49) (dst := 25)
    rfl rfl rfl (by omega) hm1 kr1 kd1 (by rw [encodeIneq_len]; omega)
  have ha2c := encodeIneq_coeff q (Fin.last d); simp only [Fin.val_last] at ha2c; rw [ha2c] at ha2
  obtain ⟨ep1, mp1⟩ := setAdd_mok 27 49 2 rfl mu2
    ((pa 49 (by omega) (by omega) (by omega) (by omega)).trans kd1) mu2.1.2.1
  have hp1v : (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hp1v] at ep1 mp1
  obtain ⟨u3, rx1, mu3, hx3, px⟩ := readAt_pres (arr := 43) (idx := 27) (dst := 29)
    rfl rfl rfl (by omega) mp1
    ((Function.update_of_ne (by omega) _ _).trans
      ((pa 43 (by omega) (by omega) (by omega) (by omega)).trans kr1))
    (Function.update_self ..) (by rw [encodeIneq_len]; omega)
  rw [encodeIneq_const q] at hx3
  obtain ⟨ep2, mp2⟩ := setAdd_mok 27 49 5 rfl mu3
    ((px 49 (by omega) (by omega) (by omega) (by omega)).trans
      ((Function.update_of_ne (by omega) _ _).trans
        ((pa 49 (by omega) (by omega) (by omega) (by omega)).trans kd1)))
    mu3.1.2.2.2.2.1
  have hp2v : (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hp2v] at ep2 mp2
  obtain ⟨u4, ry1, mu4, hy4, py⟩ := readAt_pres (arr := 43) (idx := 27) (dst := 30)
    rfl rfl rfl (by omega) mp2
    ((Function.update_of_ne (by omega) _ _).trans
      ((px 43 (by omega) (by omega) (by omega) (by omega)).trans
        ((Function.update_of_ne (by omega) _ _).trans
          ((pa 43 (by omega) (by omega) (by omega) (by omega)).trans kr1))))
    (Function.update_self ..) (by rw [encodeIneq_len]; omega)
  rw [encodeIneq_strict q] at hy4
  have g4 : ∀ s, s ≠ 25 → s ≠ 27 → s ≠ 29 → s ≠ 30 → s ≠ 55 → s ≠ 9 → s ≠ 8 →
      u4 s = u1 s := fun s k1 k2 k3 k4 k5 k6 k7 => by
    rw [py s k4 k5 k6 k7, Function.update_of_ne k2, px s k3 k5 k6 k7, Function.update_of_ne k2]
    exact pa s k1 k5 k6 k7
  have ha4 : u4 25 = [q.coeff (Fin.last d)] := by
    rw [py 25 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
        px 25 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega)]
    exact ha2
  have hx4 : u4 29 = [q.const] := by
    rw [py 29 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega)]
    exact hx3
  have kr4 : u4 43 = encodeIneq q :=
    (g4 43 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans kr1
  have kd4 : u4 49 = [(d : ℝ)] :=
    (g4 49 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans kd1
  have hn4 : u4 37 = zs.flatMap encodeIneq :=
    (g4 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hn1
  have hnc4 : u4 38 = [(zs.length : ℝ)] :=
    (g4 38 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hnc1
  have hl4 : u4 39 = ls.flatMap encodeIneq :=
    (g4 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hl1
  have hlc4 : u4 40 = [(ls.length : ℝ)] :=
    (g4 40 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hlc1
  have hu4 : u4 41 = us.flatMap encodeIneq :=
    (g4 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hu1
  have huc4 : u4 42 = [(us.length : ℝ)] :=
    (g4 42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans huc1
  let keepL : List ℕ := [23, 49, 50, 33, 43, 35, 44, 45, 46]
  let BrQ (w : Stacks) : Prop :=
    MOK w ∧ (∀ s ∈ keepL, w s = u4 s) ∧
    ∃ zs' ls' us' : List (Ineq d),
      w 37 = zs'.flatMap encodeIneq ∧ w 38 = [(zs'.length : ℝ)] ∧
      w 39 = ls'.flatMap encodeIneq ∧ w 40 = [(ls'.length : ℝ)] ∧
      w 41 = us'.flatMap encodeIneq ∧ w 42 = [(us'.length : ℝ)] ∧
      (∀ x, x ∈ zs' ↔ x ∈ (splitStep (xs ++ [q])).1) ∧
      (∀ x, x ∈ ls' ↔ x ∈ (splitStep (xs ++ [q])).2.1) ∧
      (∀ x, x ∈ us' ↔ x ∈ (splitStep (xs ++ [q])).2.2)
  obtain ⟨u5, ebr, mu5, gp5, r5⟩ :=
    ifLt_go (Q := BrQ) 1 25 _ _ mu4.1.1 ha4
      (fun hpos => by
        obtain ⟨v1, pd, mv1, huv1, hrv1⟩ := pushDivRow_spec (q := q) (a := q.coeff (Fin.last d))
          (tail := us.flatMap encodeIneq) (dst := 41) (divReg := 25)
          ⟨rfl, by omega⟩ (Or.inr ⟨rfl, by omega, by omega, by omega, by omega⟩) hpos.ne'
          mu4 kr4 kd4 ha4 hx4 hy4 hu4
        have einc := safeExec_incReg (r := 42) mv1.1
          ((pd.2 42 rfl).trans huc4) (by omega)
        have hex := safeExec_seq pd einc
        refine ⟨_, hex, mok_upd_reg (r := 42) mv1 rfl ((us.length : ℝ) + 1), fun s hs => by
          simp only [keepL, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl
          · exact (Function.update_of_ne (by omega) _ _).trans (hrv1.trans kr4.symm)
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl
          · exact hex.2 _ rfl,
          zs, ls, _ :: us, (hex.2 37 rfl).trans hn4, (hex.2 38 rfl).trans hnc4,
          (hex.2 39 rfl).trans hl4, (hex.2 40 rfl).trans hlc4,
          by rw [Function.update_of_ne (by omega), List.flatMap_cons]; exact huv1,
          by rw [Function.update_self, List.length_cons]; push_cast; rfl,
          by simp [s_z, s_l, s_u, hmz, hml, hmu, splitStep, hpos, or_comm]⟩)
      (fun hle0 => ifLt_go (Q := BrQ) 25 1 _ _ ha4 mu4.1.1
        (fun hneg => by
          obtain ⟨eb, mb⟩ := setSub_mok 26 1 25 rfl mu4 mu4.1.1 ha4
          rw [zero_sub (q.coeff (Fin.last d))] at eb mb
          obtain ⟨v1, pd, mv1, hlv1, hrv1⟩ := pushDivRow_spec (q := q)
            (a := -q.coeff (Fin.last d)) (tail := ls.flatMap encodeIneq) (dst := 39) (divReg :=
              26)
            ⟨rfl, by omega⟩ (Or.inr ⟨rfl, by omega, by omega, by omega, by omega⟩)
            (neg_pos.mpr hneg).ne' mb ((Function.update_of_ne (by omega) _ _).trans kr4)
            ((Function.update_of_ne (by omega) _ _).trans kd4) (Function.update_self ..)
            ((Function.update_of_ne (by omega) _ _).trans hx4)
            ((Function.update_of_ne (by omega) _ _).trans hy4)
            ((Function.update_of_ne (by omega) _ _).trans hl4)
          have einc := safeExec_incReg (r := 40) mv1.1
            ((pd.2 40 rfl).trans ((Function.update_of_ne (by omega) _ _).trans hlc4))
            (by omega)
          have hex := safeExec_seq eb (safeExec_seq pd einc)
          have hnp : ¬ (0 < q.coeff (Fin.last d)) := by
            linarith
          refine ⟨_, hex, mok_upd_reg (r := 40) mv1 rfl ((ls.length : ℝ) + 1), fun s hs => by
            simp only [keepL, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact (Function.update_of_ne (by omega) _ _).trans (hrv1.trans kr4.symm)
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl,
            zs, _ :: ls, us, (hex.2 37 rfl).trans hn4, (hex.2 38 rfl).trans hnc4,
            by rw [Function.update_of_ne (by omega), List.flatMap_cons]; exact hlv1,
            by rw [Function.update_self, List.length_cons]; push_cast; rfl,
            (hex.2 41 rfl).trans hu4, (hex.2 42 rfl).trans huc4,
            by simp [s_z, s_l, s_u, hmz, hml, hmu, splitStep, hnp, hneg, or_comm]⟩)
        (fun hge0 => by
          have ha0 : q.coeff (Fin.last d) = 0 := le_antisymm hle0 hge0
          obtain ⟨v1, pd, mv1, hnv1, hrv1⟩ := pushDivRow_spec (q := q) (a := 1)
            (tail := zs.flatMap encodeIneq) (dst := 37) (divReg := 2)
            ⟨rfl, by omega⟩ (Or.inl rfl) one_ne_zero mu4 kr4 kd4 mu4.1.2.1 hx4 hy4 hn4
          have hdiv1 : (Ineq.mk (fun i : Fin d =>
            q.coeff i.castSucc / 1) (q.const / 1) q.strict) =
              Ineq.mk (fun i => q.coeff i.castSucc) q.const q.strict := by
                simp
          rw [hdiv1] at hnv1
          have einc := safeExec_incReg (r := 38) mv1.1
            ((pd.2 38 rfl).trans hnc4) (by omega)
          have hex := safeExec_seq pd einc
          refine ⟨_, hex, mok_upd_reg (r := 38) mv1 rfl ((zs.length : ℝ) + 1), fun s hs => by
            simp only [keepL, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact (Function.update_of_ne (by omega) _ _).trans (hrv1.trans kr4.symm)
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl
            · exact hex.2 _ rfl,
            _ :: zs, ls, us,
            by rw [Function.update_of_ne (by omega), List.flatMap_cons]; exact hnv1,
            by rw [Function.update_self, List.length_cons]; push_cast; rfl,
            (hex.2 39 rfl).trans hl4, (hex.2 40 rfl).trans hlc4,
            (hex.2 41 rfl).trans hu4, (hex.2 42 rfl).trans huc4,
            by simp [s_z, s_l, s_u, hmz, hml, hmu, splitStep, ha0, or_comm]⟩))
  refine ⟨u5, safeExec_seq ra (safeExec_seq ep1 (safeExec_seq rx1 (safeExec_seq ep2
    (safeExec_seq ry1 ebr)))), mu5, fun s hs => (gp5 s hs).trans ?_, r5⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact g4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

lemma elimStepProg_spec {rs : List Rect} {k m d : ℕ} {gs rx ry : List ℕ}
    {sys : List (Ineq (d + 1))} {sysInit : List (Ineq (3 * m))} {h hl hu : List ℝ} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0) (hd0 : st0 49 = [(d : ℝ)])
    (hsys0 : st0 35 = sys.flatMap encodeIneq) (hcnt0 : st0 36 = [(sys.length : ℝ)])
    (hempty : st0 37 = [] ∧ st0 39 = [] ∧ st0 41 = [] ∧ st0 43 = [])
    (hh0 : st0 44 = h ∧ st0 45 = hl ∧ st0 46 = hu)
    (hchain : HistChain (d + 1) sys h hl hu (3 * m) sysInit) :
    ∃ stf, SafeExec elimStepProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      stf 37 = [] ∧ stf 39 = [] ∧ stf 41 = [] ∧ stf 43 = [] ∧
      ∃ (nxt : List (Ineq d)) (h' hl' hu' : List ℝ),
        stf 35 = nxt.flatMap encodeIneq ∧ stf 36 = [(nxt.length : ℝ)] ∧
        stf 44 = h' ∧ stf 45 = hl' ∧ stf 46 = hu' ∧
        HistChain d nxt h' hl' hu' (3 * m) sysInit := by
  have c_tr : ∀ {p : Prog} {a b : Stacks}, (∀ s, isCtxStack s = true → p.writes s = false) →
      Ctx rs k m gs rx ry a → SafeExec p a b → MOK b → Ctx rs k m gs rx ry b :=
    fun hw ca hex mb => ctx_transfer ca mb fun s hs => hex.2 s (hw s hs)
  have nctx : ∀ {p : Prog}, (p = splitRowProg ∨ p = pairOneProg) →
      ∀ s, isCtxStack s = true → p.writes s = false := by
    rintro p (rfl | rfl) s hs <;>
      (simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
       rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl)
  obtain ⟨e1, m1⟩ := setAdd_mok 50 49 6 rfl hctx0.1 hd0 hctx0.1.1.2.2.2.2.2.1
  have hw1 : (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hw1] at e1 m1
  obtain ⟨e2, m2⟩ := setAdd_mok 33 49 5 rfl m1 (by
    rw [Function.update_of_ne (by omega)];
    exact hd0) m1.1.2.2.2.2.1
  have hw2 : (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hw2] at e2 m2
  obtain ⟨e3, m3⟩ := setZero_mok 38 rfl m2
  obtain ⟨e4, m4⟩ := setZero_mok 40 rfl m3
  obtain ⟨e5, m5⟩ := setZero_mok 42 rfl m4
  have c5 : Ctx rs k m gs rx ry _ :=
    ctx_upd (ctx_upd (ctx_upd (ctx_upd (ctx_upd hctx0 50 rfl rfl ((d + 3 : ℕ) : ℝ))
      33 rfl rfl ((d + 2 : ℕ) : ℝ))
      38 rfl rfl 0) 40 rfl rfl 0) 42 rfl rfl 0
  rcases hsp_all : splitStep sys with ⟨zsA, lsA, usA⟩
  obtain ⟨s6, e6, _, _, _, hp6⟩ := forNat_mok (idx := 23) (lim := 36)
    (body := Prog.seq (moveKeep 35 43 50) (Prog.seq splitRowProg (clearN 43 50))) sys.length
    (fun t st => Ctx rs k m gs rx ry st ∧ st 49 = [(d : ℝ)] ∧
      st 50 = [((d + 3 : ℕ) : ℝ)] ∧ st 33 = [((d + 2 : ℕ) : ℝ)] ∧ st 43 = [] ∧
      st 44 = h ∧ st 45 = hl ∧ st 46 = hu ∧
      st 35 = (sys.drop t).flatMap encodeIneq ∧
      ∃ zs ls us : List (Ineq d),
        st 37 = zs.flatMap encodeIneq ∧ st 38 = [(zs.length : ℝ)] ∧
        st 39 = ls.flatMap encodeIneq ∧ st 40 = [(ls.length : ℝ)] ∧
        st 41 = us.flatMap encodeIneq ∧ st 42 = [(us.length : ℝ)] ∧
        (∀ q, q ∈ zs ↔ q ∈ (splitStep (sys.take t)).1) ∧
        (∀ l, l ∈ ls ↔ l ∈ (splitStep (sys.take t)).2.1) ∧
        (∀ u, u ∈ us ↔ u ∈ (splitStep (sys.take t)).2.2))
    rfl rfl (by omega) rfl c5.1 (by
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hcnt0)
    ⟨c5, by simp [hd0], by simp, by simp, by simp [hempty.2.2.2],
     by simp [hh0.1], by simp [hh0.2.1], by simp [hh0.2.2], by simp [hsys0],
     [], [], [], by simp [hempty.1], by simp, by simp [hempty.2.1], by simp,
     by simp [hempty.2.2.1], by simp, by simp [splitStep], by simp [splitStep],
     by simp [splitStep]⟩
    (fun _ _ v ⟨kc, kd, kw, kf, kr, kh, khl, khu, ks, zs, ls, us, rest⟩ =>
      ⟨ctx_upd kc 23 rfl rfl v, by simp [kd], by simp [kw], by simp [kf], by simp [kr],
       by simp [kh], by simp [khl], by simp [khu], by simp [ks], zs, ls, us,
       by simp [rest.1], by simp [rest.2.1], by simp [rest.2.2.1], by simp [rest.2.2.2.1],
       by simp [rest.2.2.2.2.1], by simp [rest.2.2.2.2.2.1], rest.2.2.2.2.2.2⟩)
    (fun t hts st _ hi _ ⟨kc, kd, kw, kf, kr, kh, khl, khu, ks, zs, ls, us,
        hn, hnc, hlo, hlc, hup, huc, hmz, hml, hmu⟩ => by
      set q := sys[t]
      have hds : (sys.drop t).flatMap encodeIneq =
          encodeIneq q ++ (sys.drop (t + 1)).flatMap encodeIneq := by
        rw [List.drop_eq_getElem_cons hts, List.flatMap_cons]
      obtain ⟨u1, emk, mu1, ks1, kr1⟩ := moveKeep_mok (src := 35) (dst := 43) (cnt := 50)
        rfl rfl rfl (by omega) kc.1 (hds ▸ ks) kr (by rw [encodeIneq_len]; exact kw)
      rw [List.append_nil] at kr1
      have cu1 := c_tr (fun s hs => by
        simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl) kc emk mu1
      have kd1 : u1 49 = [(d : ℝ)] := (emk.2 49 rfl).trans kd
      have htk : sys.take (t + 1) = sys.take t ++ [q] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hts, Option.toList_some]
      obtain ⟨u5, esplit, mu5, gu5, zs', ls', us', r5⟩ :=
        splitRowProg_spec cu1.1 kr1 kd1
          ((emk.2 37 rfl).trans hn) ((emk.2 38 rfl).trans hnc)
          ((emk.2 39 rfl).trans hlo) ((emk.2 40 rfl).trans hlc)
          ((emk.2 41 rfl).trans hup) ((emk.2 42 rfl).trans huc) hmz hml hmu
      rw [← htk] at r5
      have cu5 := c_tr (nctx (Or.inl rfl)) cu1 esplit mu5
      obtain ⟨u6, ecl, mu6, kr6⟩ := clearN_mok (src := 43) (cnt := 50)
        (pre := encodeIneq q) (rest := []) rfl rfl (st0 := u5) mu5
        (by rw [(gu5 43 (by simp)).trans kr1, List.append_nil])
        (by rw [encodeIneq_len]; exact ((gu5 50 (by simp)).trans ((emk.2 50 rfl).trans kw)))
      have cu6 := c_tr (fun s hs => by
        simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl) cu5 ecl mu6
      exact ⟨u6, safeExec_seq emk (safeExec_seq esplit ecl), mu6,
        (ecl.2 23 rfl).trans ((gu5 23 (by simp)).trans ((emk.2 23 rfl).trans hi)),
        cu6,
        (ecl.2 49 rfl).trans ((gu5 49 (by simp)).trans kd1),
        (ecl.2 50 rfl).trans ((gu5 50 (by simp)).trans ((emk.2 50 rfl).trans kw)),
        (ecl.2 33 rfl).trans ((gu5 33 (by simp)).trans ((emk.2 33 rfl).trans kf)),
        kr6,
        (ecl.2 44 rfl).trans ((gu5 44 (by simp)).trans ((emk.2 44 rfl).trans kh)),
        (ecl.2 45 rfl).trans ((gu5 45 (by simp)).trans ((emk.2 45 rfl).trans khl)),
        (ecl.2 46 rfl).trans ((gu5 46 (by simp)).trans ((emk.2 46 rfl).trans khu)),
        (ecl.2 35 rfl).trans ((gu5 35 (by simp)).trans ks1),
        zs', ls', us',
        (ecl.2 37 rfl).trans r5.1, (ecl.2 38 rfl).trans r5.2.1,
        (ecl.2 39 rfl).trans r5.2.2.1, (ecl.2 40 rfl).trans r5.2.2.2.1,
        (ecl.2 41 rfl).trans r5.2.2.2.2.1, (ecl.2 42 rfl).trans r5.2.2.2.2.2.1,
        r5.2.2.2.2.2.2⟩)
  rcases hp6 with ⟨c6, kd6, _, kf6, kr6, kh6, khl6, khu6, ks6, zs, ls, us,
    hn6, hnc6, hlo6, hlc6, hup6, huc6, hmz, hml, hmu⟩
  simp only [List.drop_length, List.flatMap_nil] at ks6
  simp only [List.take_length, hsp_all] at hmz hml hmu
  obtain ⟨s7, e7, _, _, _, hp7⟩ := forNat_mok (idx := 23) (lim := 40) (body :=
    forNat 24 42 (Prog.seq pairOneProg (incReg 38))) ls.length
    (fun ti st => Ctx rs k m gs rx ry st ∧ st 49 = [(d : ℝ)] ∧ st 33 = [((d + 2 : ℕ) : ℝ)] ∧
      st 39 = ls.flatMap encodeIneq ∧ st 41 = us.flatMap encodeIneq ∧
      st 42 = [(us.length : ℝ)] ∧ st 43 = [] ∧ st 35 = [] ∧
      st 44 = h ∧ st 45 = hl ∧ st 46 = hu ∧
      ∃ nxt : List (Ineq d), st 37 = nxt.flatMap encodeIneq ∧
        st 38 = [(nxt.length : ℝ)] ∧
        (∀ q, q ∈ nxt ↔ q ∈ zs ∨ ∃ a, ∃ ha : a < ls.length, a < ti ∧ ∃ u ∈ us, q =
          pairIneq ls[a] u))
    rfl rfl (by omega) rfl c6.1 hlc6
    ⟨c6, kd6, kf6, hlo6, hup6, huc6, kr6, ks6, kh6, khl6, khu6, zs, hn6, hnc6, by simp⟩
    (fun _ _ v ⟨kc, kd, kf, kl, ku, kuc, kr, ks, kh, khl, khu, nxt, r⟩ =>
      ⟨ctx_upd kc 23 rfl rfl v, by simp [kd], by simp [kf], by simp [kl], by simp [ku],
       by simp [kuc], by simp [kr], by simp [ks], by simp [kh], by simp [khl], by simp [khu],
       nxt, by simp [r.1], by simp [r.2.1], r.2.2⟩)
    (fun i hil st _ hi _ ⟨kc, kd, kf, kl, ku, kuc, kr, ks, kh, khl, khu, nxt0, hn0, hnc0, hm0'⟩ =>
      by
      obtain ⟨u1, efj, _, _, _, hpj⟩ := forNat_mok (idx := 24) (lim := 42) us.length
        (fun tj st2 => Ctx rs k m gs rx ry st2 ∧ st2 23 = [(i : ℝ)] ∧ st2 49 = [(d : ℝ)] ∧
          st2 33 = [((d + 2 : ℕ) : ℝ)] ∧ st2 39 = ls.flatMap encodeIneq ∧
          st2 41 = us.flatMap encodeIneq ∧ st2 43 = [] ∧ st2 35 = [] ∧
          st2 44 = h ∧ st2 45 = hl ∧ st2 46 = hu ∧
          ∃ nxt : List (Ineq d), st2 37 = nxt.flatMap encodeIneq ∧
            st2 38 = [(nxt.length : ℝ)] ∧
            (∀ q, q ∈ nxt ↔ q ∈ nxt0 ∨ ∃ b, ∃ hb : b < us.length, b < tj ∧
              q = pairIneq ls[i] us[b]))
        rfl rfl (by omega) rfl kc.1 kuc
        ⟨kc, hi, kd, kf, kl, ku, kr, ks, kh, khl, khu, nxt0, hn0, hnc0, by simp⟩
        (fun _ _ v ⟨cc, ci, cd, cf, cl, cu, cr, cs, ch, chl, chu, nx, r⟩ =>
          ⟨ctx_upd cc 24 rfl rfl v, by simp [ci], by simp [cd], by simp [cf], by simp [cl],
           by simp [cu], by simp [cr], by simp [cs], by simp [ch], by simp [chl], by simp [chu],
           nx, by simp [r.1], by simp [r.2.1], r.2.2⟩)
        (fun j hju st2 _ hj _ ⟨cc, ci, cd, cf, cl, cu, cr, cs, ch, chl, chu, nx, kn, knc, km⟩ =>
          by
          obtain ⟨w1, ep, mw1, kl1, ku1, kn1⟩ :=
            pairOneProg_spec cc.1 hil hju ci hj cd cf cl cu kn
          have cw1 := c_tr (nctx (Or.inr rfl)) cc ep mw1
          have einc := safeExec_incReg mw1.1 ((ep.2 38 rfl).trans knc) (by omega)
          have hex := safeExec_seq ep einc
          refine ⟨_, hex, mok_upd_reg (r := 38) mw1 rfl ((nx.length : ℝ) + 1),
            (hex.2 24 rfl).trans hj,
            ctx_upd cw1 38 rfl rfl ((nx.length : ℝ) + 1), (hex.2 23 rfl).trans ci,
              (hex.2 49 rfl).trans cd,
            (hex.2 33 rfl).trans cf, by simp [kl1], by simp [ku1], (hex.2 43 rfl).trans cr,
            (hex.2 35 rfl).trans cs, (hex.2 44 rfl).trans ch, (hex.2 45 rfl).trans chl,
            (hex.2 46 rfl).trans chu, pairIneq ls[i] us[j] :: nx, by simp [kn1],
            by simp [Nat.cast_add, Nat.cast_one], fun q => ?_⟩
          simp only [List.mem_cons, km]
          constructor
          · rintro (rfl | h1 | ⟨b, hb, hbt, rfl⟩)
            · exact Or.inr ⟨j, hju, Nat.lt_succ_self j, rfl⟩
            · exact Or.inl h1
            · exact Or.inr ⟨b, hb, by omega, rfl⟩
          · rintro (h1 | ⟨b, hb, hbt, rfl⟩)
            · exact Or.inr (Or.inl h1)
            · rcases eq_or_lt_of_le (show b ≤ j by omega) with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨b, hb, hlt, rfl⟩))
      rcases hpj with ⟨cc, ci, cd, cf, cl, cu, cr, cs, ch, chl, chu, nx, kn, knc, km⟩
      refine ⟨u1, efj, cc.1, ci, cc, cd, cf, cl, cu, (efj.2 42 rfl).trans kuc,
        cr, cs, ch, chl, chu, nx, kn, knc, fun q => ?_⟩
      simp only [km, hm0']
      constructor
      · rintro ((hz | ⟨a, ha, hat, u, hu', rfl⟩) | ⟨b, hb, _, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨a, ha, by omega, u, hu', rfl⟩
        · exact Or.inr ⟨i, hil, Nat.lt_succ_self i, us[b], List.getElem_mem hb, rfl⟩
      · rintro (hz | ⟨a, ha, hat, u, hu', rfl⟩)
        · exact Or.inl (Or.inl hz)
        · rcases eq_or_lt_of_le (show a ≤ i by omega) with rfl | hlt
          · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hu'
            exact Or.inr ⟨b, hb, hb, rfl⟩
          · exact Or.inl (Or.inr ⟨a, ha, hlt, u, hu', rfl⟩))
  rcases hp7 with ⟨c7, _, kf7, kl7, ku7, kuc7, kr7, ks7, kh7, khl7, khu7, nxt, hn7, hnc7, hmnxt⟩
  have klc7 : s7 40 = [(ls.length : ℝ)] := (e7.2 40 rfl).trans hlc6
  have mlen : ∀ xs : List (Ineq d), (xs.length : ℝ) * ((d + 2 : ℕ) : ℝ) =
      (((xs.flatMap encodeIneq).length : ℕ) : ℝ) := fun xs => by
    rw [flatMap_encodeIneq_len]; push_cast; ring
  obtain ⟨e8, m8⟩ := setMul_mok 32 40 33 rfl c7.1 klc7 kf7
  rw [mlen ls] at e8 m8
  obtain ⟨s9, e9, m9, kl9, kh9⟩ := moveKeep_mok (src := 39) (dst := 44) (cnt := 32)
    (pre := ls.flatMap encodeIneq) (rest := []) rfl rfl rfl (by omega) m8
    (by rw [Function.update_of_ne (by omega), kl7, List.append_nil])
    ((Function.update_of_ne (by omega) _ _).trans kh7) (Function.update_self ..)
  obtain ⟨e10, m10⟩ := setMul_mok 32 42 33 rfl m9
    ((e9.2 42 rfl).trans (by
      rw [Function.update_of_ne (by omega)];
      exact kuc7)) ((e9.2 33 rfl).trans (by rw [Function.update_of_ne (by omega)]; exact kf7))
  rw [mlen us] at e10 m10
  obtain ⟨s11, e11, m11, ku11, kh11⟩ := moveKeep_mok (src := 41) (dst := 44) (cnt := 32)
    (pre := us.flatMap encodeIneq) (rest := []) rfl rfl rfl (by omega) m10
    (by
      rw [Function.update_of_ne (by omega), (e9.2 41 rfl).trans
        ((Function.update_of_ne (by omega) _ _).trans ku7), List.append_nil])
    ((Function.update_of_ne (by omega) _ _).trans kh9) (Function.update_self ..)
  have klc11 : s11 40 = [(ls.length : ℝ)] :=
    (e11.2 40 rfl).trans (by
      simp;
      exact (e9.2 40 rfl).trans (by rw [Function.update_of_ne (by omega)]; exact klc7))
  have kuc11 : s11 42 = [(us.length : ℝ)] :=
    (e11.2 42 rfl).trans (by
      simp;
      exact (e9.2 42 rfl).trans (by rw [Function.update_of_ne (by omega)]; exact kuc7))
  have e12 := safeExec_copy (st := s11) (a := 40) (d := 45)
    (x := (ls.length : ℝ)) (by rw [klc11]; rfl)
  have m12 := mok_upd_arr (a := 45) m11 rfl ((ls.length : ℝ) :: s11 45)
  have e13 := safeExec_copy (st := put s11 45 (ls.length : ℝ)) (a := 42)
    (d := 46) (x := (us.length : ℝ))
    (by simp only [put, Function.update_of_ne (by omega : 42 ≠ 45)]; rw [kuc11]; rfl)
  have m13 := mok_upd_arr (a := 46) m12 rfl
    ((us.length : ℝ) :: put s11 45 (ls.length : ℝ) 46)
  have tail_p : ∀ s ∈ ([33, 37, 38, 43, 35] : List ℕ),
      put (put s11 45 (ls.length : ℝ)) 46 (us.length : ℝ) s = s7 s := fun s hs => by
    have h1 : s ≠ 46 ∧ s ≠ 45 ∧ s ≠ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega
    simp only [put, Function.update_of_ne h1.1, Function.update_of_ne h1.2.1]
    have w11 : (moveKeep 41 44 32).writes s = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> rfl
    have w9 : (moveKeep 39 44 32).writes s = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [e11.2 s w11, Function.update_of_ne h1.2.2, e9.2 s w9, Function.update_of_ne h1.2.2]
  obtain ⟨e14, m14⟩ := setMul_mok 32 38 33 rfl m13
    ((tail_p 38 (by simp)).trans hnc7) ((tail_p 33 (by simp)).trans kf7)
  rw [mlen nxt] at e14 m14
  obtain ⟨s15, e15, m15, kn15, ks15⟩ := moveKeep_mok (src := 37) (dst := 35) (cnt := 32)
    (pre := nxt.flatMap encodeIneq) (rest := []) rfl rfl rfl (by omega) m14
    ((Function.update_of_ne (by omega) _ _).trans
      ((tail_p 37 (by simp)).trans (by rw [hn7, List.append_nil])))
    ((Function.update_of_ne (by omega) _ _).trans ((tail_p 35 (by simp)).trans ks7))
    (Function.update_self ..)
  simp only [List.append_nil] at ks15
  have knc15 : s15 38 = [(nxt.length : ℝ)] :=
    (e15.2 38 rfl).trans
      ((Function.update_of_ne (by omega) _ _).trans ((tail_p 38 (by simp)).trans hnc7))
  obtain ⟨e16, m16⟩ := setCopy_mok 36 38 rfl m15 (by rw [knc15]; rfl)
  have etail := safeExec_seq e8 (safeExec_seq e9 (safeExec_seq e10 (safeExec_seq e11
    (safeExec_seq e12 (safeExec_seq e13 (safeExec_seq e14 (safeExec_seq e15 e16)))))))
  have c16 := c_tr (fun s hs => by
    simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl) c7 etail m16
  have hpair_mem : ∀ l ∈ ls, ∀ u ∈ us, pairIneq l u ∈ nxt := fun l hl' u hu' => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hl'
    exact (hmnxt _).mpr (Or.inr ⟨a, ha, ha, u, hu', rfl⟩)
  have hiff_step : ∀ (v : Fin d → ℝ) (z : ℝ), (∀ q ∈ sys, q.holds (Fin.snoc v z)) ↔
      (∀ q ∈ nxt, q.holds v) ∧
      (∀ l ∈ ls, if l.strict then l.lin v < z else l.lin v ≤ z) ∧
      (∀ u ∈ us, if u.strict then z < -u.lin v else z ≤ -u.lin v) := fun v z => by
    have hsp := splitStep_iff sys v z
    simp only [hsp_all] at hsp
    rw [hsp]
    constructor
    · rintro ⟨hz, hl', hu'⟩
      refine ⟨fun q hq => ?_, fun l h => hl' l ((hml l).mp h), fun u h => hu' u ((hmu u).mp h)⟩
      rcases (hmnxt q).mp hq with hzq | ⟨a, ha, _, u, hu'', rfl⟩
      · exact hz q ((hmz q).mp hzq)
      · exact pairIneq_of_exists v z ls[a] u
          (hl' _ ((hml _).mp (List.getElem_mem ha))) (hu' u ((hmu u).mp hu''))
    · rintro ⟨hn', hl', hu'⟩
      exact ⟨fun q hq => hn' q ((hmnxt q).mpr (Or.inl ((hmz q).mpr hq))),
        fun l h => hl' l ((hml l).mpr h), fun u h => hu' u ((hmu u).mpr h)⟩
  refine ⟨_, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 (safeExec_seq e6 (safeExec_seq e7 etail)))))), c16,
    by simp [kn15],
    by simp; rw [e15.2 39 rfl]; simp [put]; rw [e11.2 39 rfl]; simp [kl9],
    by simp; rw [e15.2 41 rfl]; simp [put, ku11],
    (Function.update_of_ne (by omega) _ _).trans ((e15.2 43 rfl).trans
      ((Function.update_of_ne (by omega) _ _).trans ((tail_p 43 (by simp)).trans kr7))),
    nxt, _, _, _, by simp [ks15], by simp,
    by simp; rw [e15.2 44 rfl]; simp [put, kh11],
    by simp; rw [e15.2 45 rfl]; simp [put]; rw [e11.2 45 rfl]; simp
       rw [e9.2 45 rfl]; simp [khl7],
    by simp; rw [e15.2 46 rfl]; simp [put]; rw [e11.2 46 rfl]; simp
       rw [e9.2 46 rfl]; simp [khu7],
    HistChain.step hchain hiff_step hpair_mem⟩

def evalRowLinProg : Prog :=
  Prog.seq (setQ 29 0)
  (Prog.seq (forNat 24 49 (
    Prog.seq (readAt 43 24 30)
    (Prog.seq (readAt 47 24 31)
    (Prog.seq (setMul 30 30 31)
    (setAdd 29 29 30)))))
  (Prog.seq (readAt 43 49 30)
  (setAdd 29 29 30)))

lemma evalRowLinProg_spec {d : ℕ} {q : Ineq d} {v : Fin d → ℝ} {st0 : Stacks}
    (hm0 : MOK st0) (hd0 : st0 49 = [(d : ℝ)])
    (hrow0 : st0 43 = encodeIneq q) (hsol0 : st0 47 = List.ofFn v) :
    ∃ stf, SafeExec evalRowLinProg st0 stf ∧ MOK stf ∧
      stf 29 = [q.lin v] ∧ stf 43 = encodeIneq q ∧ stf 47 = List.ofFn v := by
  obtain ⟨e0, m0⟩ := setZero_mok 29 rfl hm0
  have hpart : ∀ t (ht : t ≤ d),
      ∑ i : Fin t, q.coeff ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩ =
        if h0 : t = 0 then 0
        else (∑ i : Fin (t - 1), q.coeff ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩) +
          q.coeff ⟨t - 1, by omega⟩ * v ⟨t - 1, by omega⟩ := by
    intro t ht; cases t with
    | zero => simp
    | succ s => simp [Fin.sum_univ_castSucc]
  obtain ⟨s1, e1, m1, _, _, hp1⟩ := forNat_mok (idx := 24) (lim := 49) d
    (fun t st => ∃ ht : t ≤ d, st 43 = encodeIneq q ∧ st 47 = List.ofFn v ∧
      st 29 = [∑ i : Fin t, q.coeff ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩])
    rfl rfl (by omega) rfl m0 (by simp [hd0])
    ⟨Nat.zero_le d, by simp [hrow0], by simp [hsol0], by simp⟩
    (fun _ _ _ ⟨ht, hr, hs, hx⟩ => ⟨ht, by simp [hr], by simp [hs], by simp [hx]⟩)
    (fun j hjd st hm hj _ ⟨_, hr, hs, hx⟩ => by
      obtain ⟨u1, a1, mu1, hy1, p1⟩ := readAt_pres (arr := 43) (idx := 24) (dst := 30)
        rfl rfl rfl (by omega) hm hr hj (by rw [encodeIneq_len]; omega)
      rw [encodeIneq_coeff q ⟨j, hjd⟩] at hy1
      obtain ⟨u2, a2, mu2, hz2, p2⟩ := readAt_pres (arr := 47) (idx := 24) (dst := 31)
        rfl rfl rfl (by omega) mu1
        ((p1 47 (by omega) (by omega) (by omega) (by omega)).trans hs)
        ((p1 24 (by omega) (by omega) (by omega) (by omega)).trans hj) (by
          rw [List.length_ofFn];
          exact hjd)
      simp only [List.getElem_ofFn] at hz2
      obtain ⟨a3, ma3⟩ := setMul_mok 30 30 31 rfl mu2
        ((p2 30 (by omega) (by omega) (by omega) (by omega)).trans hy1) hz2
      have hx2 := (p2 29 (by omega) (by omega) (by omega) (by omega)).trans
        ((p1 29 (by omega) (by omega) (by omega) (by omega)).trans hx)
      obtain ⟨a4, ma4⟩ := setAdd_mok 29 29 30 rfl ma3 (by
        rw [Function.update_of_ne (by omega)];
        exact hx2) (Function.update_self ..)
      have hsum := hpart (j + 1) (Nat.succ_le_of_lt hjd)
      simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel] at hsum
      refine ⟨_, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 a4)), ma4,
        by simp [(p2 24 (by omega) (by omega) (by omega) (by omega)).trans
             ((p1 24 (by omega) (by omega) (by omega) (by omega)).trans hj)],
        Nat.succ_le_of_lt hjd,
        by simp [(p2 43 (by omega) (by omega) (by omega) (by omega)).trans
             ((p1 43 (by omega) (by omega) (by omega) (by omega)).trans hr)],
        by simp [(p2 47 (by omega) (by omega) (by omega) (by omega)).trans
             ((p1 47 (by omega) (by omega) (by omega) (by omega)).trans hs)],
        by simp [hsum]⟩)
  rcases hp1 with ⟨_, hr1, hs1, hx1⟩
  have hd1 : s1 49 = [(d : ℝ)] := (e1.2 49 rfl).trans (by
    rw [Function.update_of_ne (by omega)];
    exact hd0)
  obtain ⟨s2, e2, m2, hy2, p2⟩ := readAt_pres (arr := 43) (idx := 49) (dst := 30)
    rfl rfl rfl (by omega) m1 hr1 hd1 (by rw [encodeIneq_len]; omega)
  rw [encodeIneq_const q] at hy2
  obtain ⟨e3, m3⟩ := setAdd_mok 29 29 30 rfl m2
    ((p2 29 (by omega) (by omega) (by omega) (by omega)).trans hx1) hy2
  exact ⟨_, safeExec_seq e0 (safeExec_seq e1 (safeExec_seq e2 e3)), m3,
    by simp [Ineq.lin],
    by simp [(p2 43 (by omega) (by omega) (by omega) (by omega)).trans hr1],
    by simp [(p2 47 (by omega) (by omega) (by omega) (by omega)).trans hs1]⟩

def backStepProg : Prog :=
  Prog.seq (setAdd 50 49 5)
  (Prog.seq (setCopy 42 46)
  (Prog.seq (.raw (.pop 46))
  (Prog.seq (setCopy 40 45)
  (Prog.seq (.raw (.pop 45))
  (Prog.seq (setQ 53 0)
  (Prog.seq (setQ 54 0)
  (Prog.seq (forNat 23 42 (
    Prog.seq (moveKeep 44 43 50)
    (Prog.seq evalRowLinProg
    (Prog.seq (setSub 29 1 29)
    (Prog.seq (clearN 43 50)
    (.ifLE 2 53 (ifLt 29 54 (setCopy 54 29) .skip) (Prog.seq (setQ 53 1) (setCopy 54 29))))))))
  (Prog.seq (setQ 51 0)
  (Prog.seq (setQ 52 0)
  (Prog.seq (forNat 23 40 (
    Prog.seq (moveKeep 44 43 50)
    (Prog.seq evalRowLinProg
    (Prog.seq (clearN 43 50)
    (.ifLE 2 51 (ifLt 52 29 (setCopy 52 29) .skip) (Prog.seq (setQ 51 1) (setCopy 52 29)))))))
  (Prog.seq (.ifLE 2 51 (
    .ifLE 2 53 (Prog.seq (setAdd 31 52 54) (setMul 31 31 3)) (setAdd 31 52 2)
  ) (
    .ifLE 2 53 (setSub 31 54 2) (setQ 31 0)
  ))
  (Prog.seq (revMove 47 55 49)
  (Prog.seq (.raw (.copy 31 47))
  (revMove 55 47 49))))))))))))))

lemma backStepProg_spec {d : ℕ} {ls us : List (Ineq d)} {v : Fin d → ℝ}
    {htail hltail hutail : List ℝ} {st0 : Stacks}
    (hm0 : MOK st0) (hd0 : st0 49 = [(d : ℝ)]) (hrow0 : st0 43 = [])
    (hsol0 : st0 47 = List.ofFn v)
    (hh0 : st0 44 = us.flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ htail))
    (hhl0 : st0 45 = (ls.length : ℝ) :: hltail)
    (hhu0 : st0 46 = (us.length : ℝ) :: hutail) :
    ∃ stf, SafeExec backStepProg st0 stf ∧ MOK stf ∧
      stf 49 = [(d : ℝ)] ∧ stf 43 = [] ∧
      stf 47 = List.ofFn (Fin.snoc v (pickWitness v ls us)) ∧
      stf 44 = htail ∧ stf 45 = hltail ∧ stf 46 = hutail := by
  obtain ⟨e1, m1⟩ := setAdd_mok 50 49 5 rfl hm0 hd0 hm0.1.2.2.2.2.1
  have hwv : (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hwv] at e1 m1
  obtain ⟨e2, m2⟩ := setCopy_mok 42 46 rfl m1
    (by rw [Function.update_of_ne (by omega), hhu0]; rfl)
  have e3 := safeExec_pop (st := Function.update (Function.update st0 50 [((d + 2 : ℕ) : ℝ)])
      42 [(us.length : ℝ)]) (d := 46) (x := (us.length : ℝ)) (xs := hutail)
    (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hhu0)
  have m3 := mok_upd_arr (a := 46) m2 rfl hutail
  obtain ⟨e4, m4⟩ := setCopy_mok 40 45 rfl m3
    (by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hhl0]; rfl)
  have e5 := safeExec_pop (st := Function.update (Function.update (Function.update
      (Function.update st0 50 [((d + 2 : ℕ) : ℝ)]) 42 [(us.length : ℝ)]) 46 hutail)
      40 [(ls.length : ℝ)]) (d := 45) (x := (ls.length : ℝ)) (xs := hltail)
    (by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hhl0)
  have m5 := mok_upd_arr (a := 45) m4 rfl hltail
  obtain ⟨e6, m6⟩ := setZero_mok 53 rfl m5
  obtain ⟨e7, m7⟩ := setZero_mok 54 rfl m6
  let optMin : List ℝ → Option ℝ
    | [] => none
    | x :: xs => some (xs.foldl min x)
  let optMax : List ℝ → Option ℝ
    | [] => none
    | x :: xs => some (xs.foldl max x)
  have optMin_snoc : ∀ (xs : List ℝ) (x : ℝ),
      optMin (xs ++ [x]) = match optMin xs with | none => some x | some m => some (min m x) := by
    intro xs x; cases xs with
    | nil => rfl
    | cons y ys => simp [optMin, List.foldl_append]
  have optMax_snoc : ∀ (xs : List ℝ) (x : ℝ),
      optMax (xs ++ [x]) = match optMax xs with | none => some x | some m => some (max m x) := by
    intro xs x; cases xs with
    | nil => rfl
    | cons y ys => simp [optMax, List.foldl_append]
  let OptState (hR vR : ℕ) (o : Option ℝ) (st : Stacks) : Prop :=
    match o with
    | none => st hR = [0]
    | some val => st hR = [1] ∧ st vR = [val]
  have opt_tr : ∀ {hR vR : ℕ} {o : Option ℝ} {a b : Stacks},
      b hR = a hR → b vR = a vR → OptState hR vR o a → OptState hR vR o b := by
    rintro hR vR (_ | m) a b e1 e2 h
    · exact e1.trans h
    · exact ⟨e1.trans h.1, e2.trans h.2⟩
  obtain ⟨s8, e8, m8, _, _, hp8⟩ := forNat_mok (idx := 23) (lim := 42) us.length
    (fun t st => st 49 = [(d : ℝ)] ∧ st 50 = [((d + 2 : ℕ) : ℝ)] ∧
      st 40 = [(ls.length : ℝ)] ∧ st 43 = [] ∧ st 47 = List.ofFn v ∧
      st 44 = (us.drop t).flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ htail) ∧
      st 45 = hltail ∧ st 46 = hutail ∧
      OptState 53 54 (optMin ((us.take t).map fun u => -u.lin v)) st)
    rfl rfl (by omega) rfl m7 (by
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
      exact Function.update_self ..)
    ⟨by simp [hd0], by simp, by simp, by simp [hrow0], by simp [hsol0], by simp [hh0],
     by simp, by simp, by simp [OptState, optMin]⟩
    (fun _ _ _ ⟨kd, kw, klc, kr, ks, kh, khl, khu, ko⟩ =>
      ⟨by simp [kd], by simp [kw], by simp [klc], by simp [kr], by simp [ks], by simp [kh],
       by simp [khl], by simp [khu], opt_tr (by simp) (by simp) ko⟩)
    (fun i hiu st hm hi _ ⟨kd, kw, klc, kr, ks, kh, khl, khu, ko⟩ => by
      have hds : (us.drop i).flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ htail) =
          encodeIneq us[i] ++
            ((us.drop (i + 1)).flatMap encodeIneq ++ (ls.flatMap encodeIneq ++ htail)) := by
        rw [List.drop_eq_getElem_cons hiu, List.flatMap_cons, List.append_assoc]
      obtain ⟨u1, a1, mu1, kh1, kr1⟩ := moveKeep_mok (src := 44) (dst := 43) (cnt := 50)
        rfl rfl rfl (by omega) hm (hds ▸ kh) kr (by rw [encodeIneq_len]; exact kw)
      rw [List.append_nil] at kr1
      obtain ⟨u2, a2, mu2, hx2, kr2, ks2⟩ := evalRowLinProg_spec mu1
        ((a1.2 49 rfl).trans kd) kr1 ((a1.2 47 rfl).trans ks)
      obtain ⟨a3, ma3⟩ := setSub_mok 29 1 29 rfl mu2 mu2.1.1 hx2
      rw [zero_sub] at a3 ma3
      obtain ⟨u4, a4, mu4, kr4⟩ := clearN_mok (src := 43) (cnt := 50)
        (pre := encodeIneq us[i]) (rest :=
          []) rfl rfl ma3 (by rw [Function.update_of_ne (by omega), kr2, List.append_nil])
        (by rw [encodeIneq_len]; simp [(a2.2 50 rfl).trans ((a1.2 50 rfl).trans kw)])
      have g4 : ∀ s ∈ ([23, 49, 50, 40, 45, 46, 53, 54] : List ℕ),
          u4 s = st s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rw [a4.2 _ rfl, Function.update_of_ne (by omega), a2.2 _ rfl, a1.2 _ rfl])
      have hx4 : u4 29 = [-us[i].lin v] := (a4.2 29 rfl).trans (Function.update_self ..)
      have htk : (us.take (i + 1)).map (fun u => -u.lin v) =
          (us.take i).map (fun u => -u.lin v) ++ [-us[i].lin v] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hiu, Option.toList_some, List.map_append,
          List.map_singleton]
      obtain ⟨u5, a5, mu5, ko5, p5⟩ := (show ∃ u5, SafeExec
          (.ifLE 2 53 (ifLt 29 54 (setCopy 54 29) .skip)
            (Prog.seq (setQ 53 1) (setCopy 54 29))) u4 u5 ∧ MOK u5 ∧
          OptState 53 54 (optMin ((us.take (i + 1)).map fun u => -u.lin v)) u5 ∧
          (∀ s, s ≠ 53 → s ≠ 54 → s ≠ 8 → u5 s = u4 s) from by
        rw [htk, optMin_snoc]
        rcases ho : optMin ((us.take i).map fun u => -u.lin v) with _ | mval
        · simp only [OptState, ho] at ko ⊢
          have kh4 := (g4 53 (by simp)).trans ko
          obtain ⟨b1, mb1⟩ := setOne_mok 53 rfl mu4
          obtain ⟨b2, mb2⟩ := setCopy_mok 54 29 rfl mb1 (by
            rw [Function.update_of_ne (by omega),
              hx4]; rfl)
          exact ⟨_, safeExec_ifLE_false (by rw [mu4.1.2.1]; rfl) (by rw [kh4]; rfl) (by norm_num)
            (safeExec_seq b1 b2), mb2, ⟨(by
              rw [Function.update_of_ne (by omega)]
              exact Function.update_self ..), Function.update_self ..⟩,
            fun s k1 k2 _ => by rw [Function.update_of_ne k2, Function.update_of_ne k1]⟩
        · simp only [OptState, ho] at ko ⊢
          have kh4 := (g4 53 (by simp)).trans ko.1
          have kv4 := (g4 54 (by simp)).trans ko.2
          obtain ⟨u5, b1, mb1, ko', p'⟩ := ifLt_go (Q := fun s' => MOK s' ∧
            OptState 53 54 (some (min mval (-us[i].lin v))) s' ∧ ∀ s, s ≠ 53 → s ≠ 54 → s ≠ 8 →
            s' s = u4 s) 29 54 (setCopy 54 29) .skip hx4 kv4
            (fun hlt => by
              obtain ⟨es, ms⟩ := setCopy_mok 54 29 rfl mu4 (by rw [hx4]; rfl)
              exact ⟨_, es, ms, ⟨by simp [kh4], by simp [min_eq_right hlt.le]⟩,
                fun s _ k2 _ => Function.update_of_ne k2 _ _⟩)
            (fun hge => ⟨u4, safeExec_skip u4, mu4, ⟨kh4, by simp [kv4, min_eq_left hge]⟩,
              fun _ _ _ _ => rfl⟩)
          exact ⟨u5, safeExec_ifLE_true (by rw [mu4.1.2.1]; rfl) (by rw [kh4]; rfl) le_rfl b1,
            mb1, ko', p'⟩)
      have gp : ∀ s ∈ ([23, 49, 50, 40, 45, 46] : List ℕ), u5 s = st s :=
        fun s hs => (p5 s (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)).trans
          (g4 s (by simp at hs ⊢; tauto))
      exact ⟨u5, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4 a5))),
        mu5, (gp 23 (by simp)).trans hi, (gp 49 (by simp)).trans kd,
        (gp 50 (by simp)).trans kw, (gp 40 (by simp)).trans klc,
        (p5 43 (by omega) (by omega) (by omega)).trans kr4,
        (p5 47 (by omega) (by omega) (by omega)).trans ((a4.2 47 rfl).trans (by
          rw
            [Function.update_of_ne (by omega)]; exact ks2)),
        (p5 44 (by omega) (by omega) (by omega)).trans
          ((a4.2 44 rfl).trans (by simp [(a2.2 44 rfl).trans kh1]; try rfl)),
        (gp 45 (by simp)).trans khl, (gp 46 (by simp)).trans khu, ko5⟩)
  rcases hp8 with ⟨kd8, kw8, klc8, kr8, ks8, kh8, khl8, khu8, kou8⟩
  simp only [List.drop_length, List.flatMap_nil, List.nil_append] at kh8
  simp only [List.take_length] at kou8
  obtain ⟨e9, m9⟩ := setZero_mok 51 rfl m8
  obtain ⟨e10, m10⟩ := setZero_mok 52 rfl m9
  obtain ⟨s11, e11, m11, _, _, hp11⟩ := forNat_mok (idx := 23) (lim := 40) ls.length
    (fun t st => st 49 = [(d : ℝ)] ∧ st 50 = [((d + 2 : ℕ) : ℝ)] ∧
      st 43 = [] ∧ st 47 = List.ofFn v ∧
      st 44 = (ls.drop t).flatMap encodeIneq ++ htail ∧
      st 45 = hltail ∧ st 46 = hutail ∧
      OptState 53 54 (optMin (us.map fun u => -u.lin v)) st ∧
      OptState 51 52 (optMax ((ls.take t).map fun l => l.lin v)) st)
    rfl rfl (by omega) rfl m10 (by
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; exact klc8)
    ⟨by simp [kd8], by simp [kw8], by simp [kr8], by simp [ks8], by simp [kh8],
     by simp [khl8], by simp [khu8],
     opt_tr (by simp) (by simp) kou8, by simp [OptState, optMax]⟩
    (fun _ _ _ ⟨kd, kw, kr, ks, kh, khl, khu, kou, kol⟩ =>
      ⟨by simp [kd], by simp [kw], by simp [kr], by simp [ks], by simp [kh],
       by simp [khl], by simp [khu], opt_tr (by simp) (by simp) kou,
       opt_tr (by simp) (by simp) kol⟩)
    (fun i hil st hm hi _ ⟨kd, kw, kr, ks, kh, khl, khu, kou, kol⟩ => by
      have hds : (ls.drop i).flatMap encodeIneq ++ htail =
          encodeIneq ls[i] ++ ((ls.drop (i + 1)).flatMap encodeIneq ++ htail) := by
        rw [List.drop_eq_getElem_cons hil, List.flatMap_cons, List.append_assoc]
      obtain ⟨u1, a1, mu1, kh1, kr1⟩ := moveKeep_mok (src := 44) (dst := 43) (cnt := 50)
        rfl rfl rfl (by omega) hm (hds ▸ kh) kr (by rw [encodeIneq_len]; exact kw)
      rw [List.append_nil] at kr1
      obtain ⟨u2, a2, mu2, hx2, kr2, ks2⟩ := evalRowLinProg_spec mu1
        ((a1.2 49 rfl).trans kd) kr1 ((a1.2 47 rfl).trans ks)
      obtain ⟨u4, a4, mu4, kr4⟩ := clearN_mok (src := 43) (cnt := 50)
        (pre := encodeIneq ls[i]) (rest := []) rfl rfl mu2 (by rw [kr2, List.append_nil])
        (by rw [encodeIneq_len]; exact (a2.2 50 rfl).trans ((a1.2 50 rfl).trans kw))
      have g4 : ∀ s ∈ ([23, 49, 50, 45, 46, 53, 54, 51, 52] : List ℕ),
          u4 s = st s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rw [a4.2 _ rfl, a2.2 _ rfl, a1.2 _ rfl])
      have hx4 : u4 29 = [ls[i].lin v] := (a4.2 29 rfl).trans hx2
      have htk : (ls.take (i + 1)).map (fun l => l.lin v) =
          (ls.take i).map (fun l => l.lin v) ++ [ls[i].lin v] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some, List.map_append,
          List.map_singleton]
      obtain ⟨u5, a5, mu5, kol5, p5⟩ := (show ∃ u5, SafeExec
          (.ifLE 2 51 (ifLt 52 29 (setCopy 52 29) .skip)
            (Prog.seq (setQ 51 1) (setCopy 52 29))) u4 u5 ∧ MOK u5 ∧
          OptState 51 52 (optMax ((ls.take (i + 1)).map fun l => l.lin v)) u5 ∧
          (∀ s, s ≠ 51 → s ≠ 52 → s ≠ 8 → u5 s = u4 s) from by
        rw [htk, optMax_snoc]
        rcases ho : optMax ((ls.take i).map fun l => l.lin v) with _ | mval
        · simp only [OptState, ho] at kol ⊢
          have kh4 := (g4 51 (by simp)).trans kol
          obtain ⟨b1, mb1⟩ := setOne_mok 51 rfl mu4
          obtain ⟨b2, mb2⟩ := setCopy_mok 52 29 rfl mb1 (by
            rw [Function.update_of_ne (by omega),
              hx4]; rfl)
          exact ⟨_, safeExec_ifLE_false (by rw [mu4.1.2.1]; rfl) (by rw [kh4]; rfl) (by norm_num)
            (safeExec_seq b1 b2), mb2, ⟨(by
              rw [Function.update_of_ne (by omega)]
              exact Function.update_self ..), Function.update_self ..⟩,
            fun s k1 k2 _ => by rw [Function.update_of_ne k2, Function.update_of_ne k1]⟩
        · simp only [OptState, ho] at kol ⊢
          have kh4 := (g4 51 (by simp)).trans kol.1
          have kv4 := (g4 52 (by simp)).trans kol.2
          obtain ⟨u5, b1, mb1, ko', p'⟩ := ifLt_go (Q := fun s' => MOK s' ∧
            OptState 51 52 (some (max mval (ls[i].lin v))) s' ∧ ∀ s, s ≠ 51 → s ≠ 52 → s ≠ 8 →
            s' s = u4 s) 52 29 (setCopy 52 29) .skip kv4 hx4
            (fun hlt => by
              obtain ⟨es, ms⟩ := setCopy_mok 52 29 rfl mu4 (by rw [hx4]; rfl)
              exact ⟨_, es, ms, ⟨by simp [kh4], by simp [max_eq_right hlt.le]⟩,
                fun s _ k2 _ => Function.update_of_ne k2 _ _⟩)
            (fun hge => ⟨u4, safeExec_skip u4, mu4, ⟨kh4, by simp [kv4, max_eq_left hge]⟩,
              fun _ _ _ _ => rfl⟩)
          exact ⟨u5, safeExec_ifLE_true (by rw [mu4.1.2.1]; rfl) (by rw [kh4]; rfl) le_rfl b1,
            mb1, ko', p'⟩)
      have gp : ∀ s ∈ ([23, 49, 50, 45, 46, 53, 54] : List ℕ), u5 s = st s :=
        fun s hs => (p5 s (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          (by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)).trans
          (g4 s (by simp at hs ⊢; tauto))
      have kou5 : OptState 53 54 (optMin (us.map fun u => -u.lin v)) u5 := by
        exact opt_tr (gp 53 (by simp)) (gp 54 (by simp)) kou
      exact ⟨u5, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a4 a5)), mu5,
        (gp 23 (by simp)).trans hi, (gp 49 (by simp)).trans kd, (gp 50 (by simp)).trans kw,
        (p5 43 (by omega) (by omega) (by omega)).trans kr4,
        (p5 47 (by omega) (by omega) (by omega)).trans ((a4.2 47 rfl).trans ks2),
        (p5 44 (by omega) (by omega) (by omega)).trans
          ((a4.2 44 rfl).trans ((a2.2 44 rfl).trans kh1)),
        (gp 45 (by simp)).trans khl, (gp 46 (by simp)).trans khu, kou5, kol5⟩)
  rcases hp11 with ⟨kd11, _, kr11, ks11, kh11, khl11, khu11, kou11, kol11⟩
  simp only [List.drop_length, List.flatMap_nil, List.nil_append] at kh11
  simp only [List.take_length] at kol11
  set z := pickWitness v ls us
  obtain ⟨s12, e12, m12, hz12, p12⟩ := (show ∃ s12, SafeExec
      (.ifLE 2 51
        (.ifLE 2 53 (Prog.seq (setAdd 31 52 54) (setMul 31 31 3)) (setAdd 31 52 2))
        (.ifLE 2 53 (setSub 31 54 2) (setQ 31 0))) s11 s12 ∧
      MOK s12 ∧ s12 31 = [z] ∧ (∀ s, s ≠ 31 → s ≠ 8 → s12 s = s11 s) from by
    rcases hls : ls.map (fun l => l.lin v) with _ | ⟨l0, lr⟩ <;>
    rcases hus : us.map (fun u => -u.lin v) with _ | ⟨u0, ur⟩
    · simp only [hls, hus, optMax, optMin, OptState] at kol11 kou11
      obtain ⟨b, mb⟩ := setZero_mok 31 rfl m11
      exact ⟨_, safeExec_ifLE_false (by rw [m11.1.2.1]; rfl) (by rw [kol11]; rfl) (by norm_num)
        (safeExec_ifLE_false (by rw [m11.1.2.1]; rfl) (by rw [kou11]; rfl) (by norm_num) b),
        mb, by simp [z, pickWitness, hls, hus], fun s k1 _ => Function.update_of_ne k1 _ _⟩
    · simp only [hls, hus, optMax, optMin, OptState] at kol11 kou11
      obtain ⟨b, mb⟩ := setSub_mok 31 54 2 rfl m11 kou11.2 m11.1.2.1
      exact ⟨_, safeExec_ifLE_false (by rw [m11.1.2.1]; rfl) (by rw [kol11]; rfl) (by norm_num)
        (safeExec_ifLE_true (by rw [m11.1.2.1]; rfl) (by rw [kou11.1]; rfl) le_rfl b),
        mb, by simp [z, pickWitness, hls, hus], fun s k1 _ => Function.update_of_ne k1 _ _⟩
    · simp only [hls, hus, optMax, optMin, OptState] at kol11 kou11
      obtain ⟨b, mb⟩ := setAdd_mok 31 52 2 rfl m11 kol11.2 m11.1.2.1
      exact ⟨_, safeExec_ifLE_true (by rw [m11.1.2.1]; rfl) (by rw [kol11.1]; rfl) le_rfl
        (safeExec_ifLE_false (by rw [m11.1.2.1]; rfl) (by rw [kou11]; rfl) (by norm_num) b),
        mb, by simp [z, pickWitness, hls, hus], fun s k1 _ => Function.update_of_ne k1 _ _⟩
    · simp only [hls, hus, optMax, optMin, OptState] at kol11 kou11
      obtain ⟨b1, mb1⟩ := setAdd_mok 31 52 54 rfl m11 kol11.2 kou11.2
      obtain ⟨b2, mb2⟩ := setMul_mok 31 31 3 rfl mb1 (Function.update_self ..) mb1.1.2.2.1
      have hdiv2 : (lr.foldl max l0 + ur.foldl min u0) * (1 / 2) =
          (lr.foldl max l0 + ur.foldl min u0) / 2 := by
          ring
      rw [hdiv2] at b2 mb2
      exact ⟨_, safeExec_ifLE_true (by rw [m11.1.2.1]; rfl) (by rw [kol11.1]; rfl) le_rfl
        (safeExec_ifLE_true (by rw [m11.1.2.1]; rfl) (by rw [kou11.1]; rfl) le_rfl
          (safeExec_seq b1 b2)),
        mb2, by simp [z, pickWitness, hls, hus], fun s k1 _ => by simp [k1]⟩)
  have ks12 : s12 47 = List.ofFn v ++ [] := by
    rw [p12 47 (by omega) (by omega), ks11, List.append_nil]
  have kd12 : s12 49 = [((List.ofFn v).length : ℝ)] := by
    rw [List.length_ofFn, p12 49 (by omega) (by omega), kd11]
  obtain ⟨s13, e13, hc13, ks13, kr13⟩ := safeExec_revMove (src := 47) (dst := 55) (cnt := 49)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    m12.1 ks12 m12.2.1 kd12
  rw [List.append_nil] at kr13
  have hz13 : s13 31 = [z] := (e13.2 31 rfl).trans hz12
  have e14 := safeExec_copy (st := s13) (a := 31) (d := 47) (by rw [hz13]; rfl)
  set s14 := put s13 47 z
  have hc14 : ConstOK s14 := constOK_update hc13 (Or.inr (by omega))
  have kr14 : s14 55 = (List.ofFn v).reverse ++ [] := by
    simp [s14, put, kr13]
  have ks14 : s14 47 = [z] := by
    simp [s14, put, ks13]
  have kd14 : s14 49 = [((List.ofFn v).reverse.length : ℝ)] := by
    simp only [s14, put, List.length_reverse]
    exact (e13.2 49 rfl).trans kd12
  obtain ⟨s15, e15, hc15, kr15, ks15⟩ := safeExec_revMove (src := 55) (dst := 47) (cnt := 49)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    hc14 kr14 ks14 kd14
  rw [List.reverse_reverse] at ks15
  have hsnoc_ofFn : List.ofFn v ++ [z] = List.ofFn (Fin.snoc v z) := by
    apply List.ext_getElem (by simp [List.length_ofFn])
    intro k hk1 hk2
    simp only [List.getElem_ofFn]
    by_cases hlt : k < d
    · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      exact (Fin.snoc_castSucc (α := fun _ => ℝ) z v ⟨k, hlt⟩).symm
    · have hke : k = d := by
        rw [List.length_ofFn] at hk2; omega
      have hfl : (⟨k, by rw [List.length_ofFn] at hk2; exact hk2⟩ : Fin (d + 1)) = Fin.last d :=
        Fin.ext hke
      rw [hfl, Fin.snoc_last (α := fun _ => ℝ) z v,
        List.getElem_append_right (by rw [List.length_ofFn]; omega)]
      simp [List.length_ofFn, hke]
  rw [hsnoc_ofFn] at ks15
  have esnoc := safeExec_seq e13 (safeExec_seq e14 e15)
  have m15 := mok_of_revMove esnoc hc15 kr15 m12 fun r hr => by
    have br := isScalar_bounds hr
    have hsr : 47 ≠ r := fun e => by rw [← e] at hr; cases hr
    have w1 := revMove_writes_false (cnt := 49) hsr br.2.1.symm br.2.2.2.1.symm br.2.2.1.symm
    have w2 := revMove_writes_false (cnt := 49) br.2.1.symm hsr br.2.2.2.1.symm br.2.2.1.symm
    simp [Prog.writes, w1, w2, opWrites, hsr]
  exact ⟨s15, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4
    (safeExec_seq e5 (safeExec_seq e6 (safeExec_seq e7 (safeExec_seq e8 (safeExec_seq e9
    (safeExec_seq e10 (safeExec_seq e11 (safeExec_seq e12 esnoc))))))))))), m15,
    (esnoc.2 49 rfl).trans ((p12 49 (by omega) (by omega)).trans kd11),
    (esnoc.2 43 rfl).trans ((p12 43 (by omega) (by omega)).trans kr11),
    ks15,
    (esnoc.2 44 rfl).trans ((p12 44 (by omega) (by omega)).trans kh11),
    (esnoc.2 45 rfl).trans ((p12 45 (by omega) (by omega)).trans khl11),
    (esnoc.2 46 rfl).trans ((p12 46 (by omega) (by omega)).trans khu11)⟩

def emitTilesProg : Prog :=
  forNat 23 13 (
    Prog.seq (setSub 24 13 2)
    (Prog.seq (setSub 24 24 23)
    (Prog.seq (setMul 27 24 6)
    (Prog.seq (setAdd 28 27 5)
    (Prog.seq (readAt 47 28 29)
    (Prog.seq (.raw (.copy 29 0))
    (Prog.seq (setAdd 28 27 2)
    (Prog.seq (readAt 47 28 29)
    (Prog.seq (.raw (.copy 29 0))
    (Prog.seq (readAt 47 27 29)
    (Prog.seq (.raw (.copy 29 0))
    (Prog.seq (readAt 17 24 29)
    (.raw (.copy 29 0))))))))))))))

def cleanupHistProg : Prog :=
  forNat 49 15 (
    Prog.seq (setAdd 50 49 5)
    (Prog.seq (setCopy 42 46)
    (Prog.seq (.raw (.pop 46))
    (Prog.seq (setCopy 40 45)
    (Prog.seq (.raw (.pop 45))
    (Prog.seq (setAdd 32 42 40)
    (Prog.seq (setMul 32 32 50)
    (clearN 44 32))))))))

def fmSolveProg : Prog :=
  Prog.seq (forNat 48 15 (
    Prog.seq (setSub 49 15 2)
    (Prog.seq (setSub 49 49 48)
    elimStepProg)))
  (Prog.seq (setQ 22 1)
  (Prog.seq (setQ 50 2)
  (Prog.seq (forNat 23 36 (
    Prog.seq (moveKeep 35 43 50)
    (Prog.seq (setQ 27 0)
    (Prog.seq (readAt 43 27 29)
    (Prog.seq (setQ 27 1)
    (Prog.seq (readAt 43 27 30)
    (Prog.seq (.ifLE 2 30 (ifLt 29 1 .skip (setQ 22 0)) (.ifLE 29 1 .skip (setQ 22 0)))
    (clearN 43 50))))))))
  (.ifLE 2 22 (
    Prog.seq (forNat 49 15 backStepProg)
    (Prog.seq emitTilesProg
    (Prog.seq (clearN 47 15)
    (setQ 16 1)))) cleanupHistProg))))

def WorkEmpty (st : Stacks) : Prop :=
  st 0 = [] ∧ st 35 = [] ∧ st 37 = [] ∧ st 39 = [] ∧ st 41 = [] ∧
  st 43 = [] ∧ st 44 = [] ∧ st 45 = [] ∧ st 46 = [] ∧ st 47 = []

lemma fmSolveProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ}
    {sysInit : List (Ineq (3 * m))} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0) (hd0 : st0 16 = [0])
    (hsys0 : st0 35 = sysInit.flatMap encodeIneq)
    (hcnt0 : st0 36 = [(sysInit.length : ℝ)])
    (hrest0 : st0 0 = [] ∧ st0 37 = [] ∧ st0 39 = [] ∧ st0 41 = [] ∧ st0 43 = [] ∧
      st0 44 = [] ∧ st0 45 = [] ∧ st0 46 = [] ∧ st0 47 = []) :
    ∃ stf, SafeExec fmSolveProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      ((stf 16 = [0] ∧ WorkEmpty stf ∧ ¬ ∃ v, ∀ q ∈ sysInit, q.holds v) ∨
       (stf 16 = [1] ∧ ∃ v, (∀ q ∈ sysInit, q.holds v) ∧
         stf 0 = output (buildTiles m gs v))) := by
  let D := 3 * m
  obtain ⟨s1, e1, _, _, _, hp1⟩ := forNat_mok (idx := 48) (lim := 15) D
    (fun t st => Ctx rs k m gs rx ry st ∧
      st 37 = [] ∧ st 39 = [] ∧ st 41 = [] ∧ st 43 = [] ∧
      ∃ (sys : List (Ineq (D - t))) (h hl hu : List ℝ),
        st 35 = sys.flatMap encodeIneq ∧ st 36 = [(sys.length : ℝ)] ∧
        st 44 = h ∧ st 45 = hl ∧ st 46 = hu ∧
        HistChain (D - t) sys h hl hu D sysInit)
    rfl rfl (by omega) rfl hctx0.1 hctx0.2.2.2.2.2.2.2.2.2.1
    ⟨hctx0, hrest0.2.1, hrest0.2.2.1, hrest0.2.2.2.1, hrest0.2.2.2.2.1,
     sysInit, [], [], [], hsys0, hcnt0, hrest0.2.2.2.2.2.1, hrest0.2.2.2.2.2.2.1,
     hrest0.2.2.2.2.2.2.2.1, HistChain.refl sysInit⟩
    (fun _ _ u ⟨kc, kn, kl, ku, kr, sy, h, hl, hu, r⟩ =>
      ⟨ctx_upd kc 48 rfl rfl u, by simp [kn], by simp [kl], by simp [ku], by simp [kr],
       sy, h, hl, hu, by simp [r.1], by simp [r.2.1], by simp [r.2.2.1],
       by simp [r.2.2.2.1], by simp [r.2.2.2.2.1], r.2.2.2.2.2⟩)
    (fun t htD st _ htr hm3r ⟨kc, kn, kl, ku, kr, sy, h, hl, hu, ks, ksc, kh, khl, khu, kch⟩ => by
      set d := D - (t + 1)
      have hdeq : D - t = d + 1 := by
        omega
      obtain ⟨a1, ma1⟩ := setSub_mok 49 15 2 rfl kc.1 hm3r kc.1.1.2.1
      obtain ⟨a2, ma2⟩ :=
        setSub_mok 49 49 48 rfl ma1 (Function.update_self ..) (by
          rw [Function.update_of_ne
            (by omega)]; exact htr)
      have hdv : ((D : ℕ) : ℝ) - 1 - (t : ℝ) = (d : ℝ) := by
        have : D = d + t + 1 := by
          omega
        (conv_lhs => rw [this]); push_cast; ring
      rw [hdv] at a2 ma2
      have ca2 := ctx_upd (ctx_upd kc 49 rfl rfl (((D : ℕ) : ℝ) - 1)) 49 rfl rfl (d : ℝ)
      have hcast : ∃ sy' : List (Ineq (d + 1)),
          st 35 = sy'.flatMap encodeIneq ∧ st 36 = [(sy'.length : ℝ)] ∧
          HistChain (d + 1) sy' h hl hu D sysInit := by
        clear a1 ma1 a2 ma2 hdv ca2; revert sy ks ksc kch; rw [hdeq]
        intro sy ks ksc kch; exact ⟨sy, ks, ksc, kch⟩
      obtain ⟨sy', ks', ksc', kch'⟩ := hcast
      obtain ⟨u3, a3, cu3, kn3, kl3, ku3, kr3, nxt, h', hl', hu', r3⟩ :=
        elimStepProg_spec ca2 (Function.update_self ..) (by
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ks') (by
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact ksc')
          ⟨by simp [kn], by simp [kl], by simp [ku], by simp [kr]⟩
          ⟨by simp [kh], by simp [khl], by simp [khu]⟩ kch'
      exact ⟨u3, safeExec_seq a1 (safeExec_seq a2 a3), cu3.1,
        (a3.2 48 rfl).trans (by
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact htr), cu3, kn3, kl3, ku3, kr3,
        nxt, h', hl', hu', r3⟩)
  rcases hp1 with ⟨c1, kn1, kl1, ku1, kr1, sys0', h1, hl1, hu1, ks1, ksc1, kh1, khl1, khu1, kch1⟩
  have hsub0 : D - D = 0 := Nat.sub_self D
  have h0cast : ∃ sys0 : List (Ineq 0),
      s1 35 = sys0.flatMap encodeIneq ∧ s1 36 = [(sys0.length : ℝ)] ∧
      HistChain 0 sys0 h1 hl1 hu1 D sysInit := by
    revert sys0' ks1 ksc1 kch1; rw [hsub0]; intro s a b c; exact ⟨s, a, b, c⟩
  obtain ⟨sys0, ks0, ksc0, kch0⟩ := h0cast
  obtain ⟨e2, m2⟩ := setOne_mok 22 rfl c1.1
  obtain ⟨e3, m3⟩ := setTwo_mok 50 rfl m2
  have c3 := ctx_upd (ctx_upd c1 22 rfl rfl 1) 50 rfl rfl 2
  obtain ⟨s4, e4, _, _, _, hp4⟩ := forNat_mok (idx := 23) (lim := 36) sys0.length
    (fun t st => Ctx rs k m gs rx ry st ∧ st 50 = [2] ∧ st 43 = [] ∧
      st 35 = (sys0.drop t).flatMap encodeIneq ∧
      st 22 = [if ∀ q ∈ sys0.take t, q.holds Fin.elim0 then 1 else 0])
    rfl rfl (by omega) rfl c3.1 (by
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; exact ksc0)
    ⟨c3, by simp, by simp [kr1], by simp [ks0], by simp⟩
    (fun _ _ u ⟨kc, kw, kr, ks, ko⟩ =>
      ⟨ctx_upd kc 23 rfl rfl u, by simp [kw], by simp [kr], by simp [ks], by simp [ko]⟩)
    (fun i his st _ hi _ ⟨kc, kw, kr, ks, ko⟩ => by
      have hds : (sys0.drop i).flatMap encodeIneq =
          encodeIneq sys0[i] ++ (sys0.drop (i + 1)).flatMap encodeIneq := by
        rw [List.drop_eq_getElem_cons his, List.flatMap_cons]
      obtain ⟨u1, a1, mu1, ks1', kr1'⟩ := moveKeep_mok (src := 35) (dst := 43) (cnt := 50)
        rfl rfl rfl (by omega) kc.1 (hds ▸ ks) kr (by rw [encodeIneq_len]; exact kw)
      rw [List.append_nil] at kr1'
      obtain ⟨a2, ma2⟩ := setZero_mok 27 rfl mu1
      obtain ⟨u3, a3, mu3, hx3, p3⟩ := readAt_pres (arr := 43) (idx := 27) (dst := 29) (l :=
        encodeIneq sys0[i]) (i := 0)
        rfl rfl rfl (by omega) ma2 (by
          rw [Function.update_of_ne (by omega)];
          exact kr1') (by simp) (by rw [encodeIneq_len]; omega)
      rw [encodeIneq_const sys0[i]] at hx3
      obtain ⟨a4, ma4⟩ := setOne_mok 27 rfl mu3
      obtain ⟨u5, a5, mu5, hy5, p5⟩ := readAt_pres (arr := 43) (idx := 27) (dst := 30) (l :=
        encodeIneq sys0[i]) (i := 1)
        rfl rfl rfl (by omega) ma4
        (by
          rw [Function.update_of_ne (by omega)];
          exact ((p3 43 (by omega) (by omega) (by omega) (by omega)).trans
          (by rw [Function.update_of_ne (by omega)]; exact kr1')))
        (by simp) (by rw [encodeIneq_len]; omega)
      rw [encodeIneq_strict sys0[i]] at hy5
      have hx5 : u5 29 = [sys0[i].const] :=
        (p5 29 (by omega) (by omega) (by omega) (by omega)).trans ((Function.update_of_ne
        (by omega) _ _).trans hx3)
      have g5 : ∀ s ∈ ([23, 50, 43, 35, 22] : List ℕ), u5 s = u1 s := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl <;>
          (rw [p5 _ (by omega) (by omega) (by omega) (by omega)]; simp;
           rw [p3 _ (by omega) (by omega) (by omega) (by omega)]; simp)
      have ko5 := (g5 22 (by simp)).trans ((a1.2 22 rfl).trans ko)
      have htk : sys0.take (i + 1) = sys0.take i ++ [sys0[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem his, Option.toList_some]
      obtain ⟨u6, a6, mu6, ko6, p6⟩ := (show ∃ u6, SafeExec
          (.ifLE 2 30 (ifLt 29 1 .skip (setQ 22 0))
            (.ifLE 29 1 .skip (setQ 22 0))) u5 u6 ∧ MOK u6 ∧
          u6 22 = [if ∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0 then 1 else 0] ∧
          (∀ s, s ≠ 22 → s ≠ 8 → u6 s = u5 s) from by
        have hqh := holds_zero_iff sys0[i] Fin.elim0
        cases hs : sys0[i].strict
        · simp only [hs, Bool.false_eq_true, if_false] at hy5 hqh
          obtain ⟨u6, b, mb, ko', p'⟩ := ifLE_go (Q := fun s' => MOK s' ∧ s' 22 =
            [if ∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0 then 1 else 0] ∧ ∀ s, s ≠ 22 → s ≠ 8 →
            s' s = u5 s) 29 1 .skip (setQ 22 0) hx5 mu5.1.1
            (fun hle => ⟨u5, safeExec_skip u5, mu5, (by
              have hiff_q : (∀ q ∈ sys0.take i, q.holds Fin.elim0) ↔
                  (∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0) :=
                ⟨fun H q hq => by
                  rw [htk, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq | rfl
                  · exact H q hq
                  · exact hqh.mpr hle,
                 fun H q hq => H q (by rw [htk]; exact List.mem_append_left _ hq)⟩
              exact ko5.trans (congrArg List.singleton
                (by
                  by_cases hq' : ∀ q ∈ sys0.take i, q.holds Fin.elim0
                  · rw [if_pos hq', if_pos (hiff_q.mp hq')]
                  · rw [if_neg hq', if_neg (fun h => hq' (hiff_q.mpr h))]))),
              fun _ _ _ => rfl⟩)
            (fun hnle => by
              obtain ⟨es, ms⟩ := setZero_mok 22 rfl mu5
              have hnh : ¬ sys0[i].holds Fin.elim0 := fun h => hnle (hqh.mp h)
              exact ⟨_, es, ms, (by
                have hnf : ¬ ∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0 :=
                  fun H => hnh (H _ (by
                    rw [htk];
                    exact List.mem_append_right _ (List.mem_singleton_self _)))
                rw [Function.update_self, if_neg hnf]),
                fun s k1 _ => Function.update_of_ne k1 _ _⟩)
          exact ⟨u6, safeExec_ifLE_false (by rw [mu5.1.2.1]; rfl) (by rw [hy5]; rfl) (by norm_num)
            b, mb, ko', p'⟩
        · simp only [hs, if_true] at hy5 hqh
          obtain ⟨u6, b, mb, ko', p'⟩ := ifLt_go (Q := fun s' => MOK s' ∧ s' 22 =
            [if ∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0 then 1 else 0] ∧ ∀ s, s ≠ 22 → s ≠ 8 →
            s' s = u5 s) 29 1 .skip (setQ 22 0) hx5 mu5.1.1
            (fun hlt => ⟨u5, safeExec_skip u5, mu5, (by
              have hiff_q : (∀ q ∈ sys0.take i, q.holds Fin.elim0) ↔
                  (∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0) :=
                ⟨fun H q hq => by
                  rw [htk, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq | rfl
                  · exact H q hq
                  · exact hqh.mpr hlt,
                 fun H q hq => H q (by rw [htk]; exact List.mem_append_left _ hq)⟩
              exact ko5.trans (congrArg List.singleton
                (by
                  by_cases hq' : ∀ q ∈ sys0.take i, q.holds Fin.elim0
                  · rw [if_pos hq', if_pos (hiff_q.mp hq')]
                  · rw [if_neg hq', if_neg (fun h => hq' (hiff_q.mpr h))]))),
              fun _ _ _ => rfl⟩)
            (fun hge => by
              obtain ⟨es, ms⟩ := setZero_mok 22 rfl mu5
              have hnh : ¬ sys0[i].holds Fin.elim0 := fun h => not_lt.mpr hge (hqh.mp h)
              exact ⟨_, es, ms, (by
                have hnf : ¬ ∀ q ∈ sys0.take (i + 1), q.holds Fin.elim0 :=
                  fun H => hnh (H _ (by
                    rw [htk];
                    exact List.mem_append_right _ (List.mem_singleton_self _)))
                rw [Function.update_self, if_neg hnf]),
                fun s k1 _ => Function.update_of_ne k1 _ _⟩)
          exact ⟨u6, safeExec_ifLE_true (by rw [mu5.1.2.1]; rfl) (by rw [hy5]; rfl) le_rfl b,
            mb, ko', p'⟩)
      obtain ⟨u7, a7, mu7, kr7⟩ := clearN_mok (src := 43) (cnt := 50)
        (pre := encodeIneq sys0[i]) (rest := []) rfl rfl mu6
        (by
          rw [(p6 43 (by omega) (by omega)).trans ((g5 43 (by simp)).trans kr1'),
            List.append_nil])
        (by
          rw [encodeIneq_len]; exact ((p6 50 (by omega) (by omega)).trans
            ((g5 50 (by simp)).trans ((a1.2 50 rfl).trans kw))))
      have hex := safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
        (safeExec_seq a5 (safeExec_seq a6 a7)))))
      have cu7 := ctx_transfer kc mu7 fun s hs => hex.2 s (by
        simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl)
      exact ⟨u7, hex, mu7,
        (a7.2 23 rfl).trans ((p6 23 (by omega) (by omega)).trans
          ((g5 23 (by simp)).trans ((a1.2 23 rfl).trans hi))),
        cu7,
        (a7.2 50 rfl).trans ((p6 50 (by omega) (by omega)).trans
          ((g5 50 (by simp)).trans ((a1.2 50 rfl).trans kw))),
        kr7,
        (a7.2 35 rfl).trans ((p6 35 (by omega) (by omega)).trans
          ((g5 35 (by simp)).trans ks1')),
        (a7.2 22 rfl).trans (ko6.trans (congrArg List.singleton
          (ite_congr rfl (fun _ => rfl) (fun _ => rfl))))⟩)
  rcases hp4 with ⟨c4, _, kr4, ks4, ko4⟩
  simp only [List.drop_length, List.flatMap_nil] at ks4
  simp only [List.take_length] at ko4
  have g4_pre : ∀ s ∈ ([0, 37, 39, 41, 44, 45, 46, 47, 16] : List ℕ),
      s4 s = s1 s := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [e4.2 _ rfl]; simp)
  have ksol4 : s4 47 = [] :=
    (g4_pre 47 (by simp)).trans ((e1.2 47 rfl).trans hrest0.2.2.2.2.2.2.2.2)
  have kio4 : s4 0 = [] := (g4_pre 0 (by simp)).trans ((e1.2 0 rfl).trans hrest0.1)
  have kh4 : s4 44 = h1 := (g4_pre 44 (by simp)).trans kh1
  have khl4 : s4 45 = hl1 := (g4_pre 45 (by simp)).trans khl1
  have khu4 : s4 46 = hu1 := (g4_pre 46 (by simp)).trans khu1
  obtain ⟨sf, ebr, cf, hres⟩ := ifLE_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧
      ((s' 16 = [0] ∧ WorkEmpty s' ∧ ¬ ∃ v, ∀ q ∈ sysInit, q.holds v) ∨
       (s' 16 = [1] ∧ ∃ v, (∀ q ∈ sysInit, q.holds v) ∧
         s' 0 = output (buildTiles m gs v))))
    2 22 _ cleanupHistProg c4.1.1.2.1
    (ko4.trans (congrArg List.singleton (ite_congr rfl (fun _ => rfl) (fun _ => rfl))))
    (fun hle => by
      have hfeas : ∀ q ∈ sys0, q.holds Fin.elim0 := by
        by_contra h; rw [if_neg h] at hle;
        norm_num at hle
      obtain ⟨s5, e5, _, _, _, hp5⟩ := forNat_mok (idx := 49) (lim := 15) D
        (fun d st => Ctx rs k m gs rx ry st ∧ st 43 = [] ∧
          ∃ (v : Fin d → ℝ) (sysd : List (Ineq d)) (h hl hu : List ℝ),
            st 47 = List.ofFn v ∧ (∀ q ∈ sysd, q.holds v) ∧
            st 44 = h ∧ st 45 = hl ∧ st 46 = hu ∧
            HistChain d sysd h hl hu D sysInit)
        rfl rfl (by omega) rfl c4.1 c4.2.2.2.2.2.2.2.2.2.1
        ⟨c4, kr4, Fin.elim0, sys0, h1, hl1, hu1, by simp [ksol4], hfeas,
         kh4, khl4, khu4, kch0⟩
        (fun _ _ u ⟨kc, kr, v, sy, h, hl, hu, r⟩ =>
          ⟨ctx_upd kc 49 rfl rfl u, by simp [kr], v, sy, h, hl, hu,
           by simp [r.1], r.2.1, by simp [r.2.2.1], by simp [r.2.2.2.1],
           by simp [r.2.2.2.2.1], r.2.2.2.2.2⟩)
        (fun d hdD st _ hdr _ ⟨kc, kr, v, syd, h, hl, hu, kso, khv, kh, khl, khu, kch⟩ => by
          obtain ⟨sys', ls, us, h', hl', hu', rfl, rfl, rfl, kch', hiff, hpair⟩ :=
            histChain_unstep hdD kch
          obtain ⟨u1, eb, mu1, hdr1, kr1, kso1, kh1', khl1', khu1'⟩ :=
            backStepProg_spec kc.1 hdr kr kso kh khl khu
          have cu1 := ctx_transfer kc mu1 fun s hs => eb.2 s (by
            simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
            rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl)
          have hwit := pickWitness_spec v ls us fun l hl' u hu' => khv _ (hpair l hl' u hu')
          have khv' : ∀ q ∈ sys', q.holds (Fin.snoc v (pickWitness v ls us)) :=
            (hiff v _).mpr ⟨khv, hwit.1, hwit.2⟩
          exact ⟨u1, eb, mu1, hdr1, cu1, kr1, Fin.snoc v (pickWitness v ls us),
            sys', h', hl', hu', kso1, khv', kh1', khl1', khu1', kch'⟩)
      rcases hp5 with ⟨c5, _, v, sysD, _, _, _, kso5, khv5, _, _, _, kch5⟩
      obtain ⟨rfl, _, _, _⟩ := histChain_eq kch5
      have kio5 : s5 0 = [] := (e5.2 0 rfl).trans kio4
      have hgsl := c5.2.2.2.2.2.2.2.2.2.2.1
      let tiles := buildTiles m gs v
      have htl : tiles.length = m := buildTiles_length m gs v
      obtain ⟨s6, e6, _, _, _, hp6⟩ := forNat_mok (idx := 23) (lim := 13) (body :=
        Prog.seq (setSub 24 13 2)
  (Prog.seq (setSub 24 24 23)
  (Prog.seq (setMul 27 24 6)
  (Prog.seq (setAdd 28 27 5)
  (Prog.seq (readAt 47 28 29)
  (Prog.seq (.raw (.copy 29 0))
  (Prog.seq (setAdd 28 27 2)
  (Prog.seq (readAt 47 28 29)
  (Prog.seq (.raw (.copy 29 0))
  (Prog.seq (readAt 47 27 29)
  (Prog.seq (.raw (.copy 29 0))
  (Prog.seq (readAt 17 24 29)
  (.raw (.copy 29 0)))))))))))))) m
        (fun t st => Ctx rs k m gs rx ry st ∧ st 47 = List.ofFn v ∧
          st 0 = output (tiles.drop (m - t)))
        rfl rfl (by omega) rfl c5.1 c5.2.2.2.2.2.2.2.1
        ⟨c5, kso5, by rw [Nat.sub_zero, List.drop_of_length_le htl.le]; simp [kio5, output]⟩
        (fun _ _ u ⟨kc, ks, kio⟩ => ⟨ctx_upd kc 23 rfl rfl u, by simp [ks], by simp [kio]⟩)
        (fun i him st _ hir hmr ⟨kc, ks, kio⟩ => by
          set j := m - 1 - i
          have hjm : j < m := by
            omega
          obtain ⟨a1, ma1⟩ := setSub_mok 24 13 2 rfl kc.1 hmr kc.1.1.2.1
          obtain ⟨a2, ma2⟩ :=
            setSub_mok 24 24 23 rfl ma1 (Function.update_self ..) (by
              rw [Function.update_of_ne
                (by omega)]; exact hir)
          have hjv : (m : ℝ) - 1 - (i : ℝ) = (j : ℝ) := by
            have : m = j + i + 1 := by
              omega
            (conv_lhs => rw [this]); push_cast; ring
          rw [hjv] at a2 ma2
          obtain ⟨a3, ma3⟩ :=
            setMul_mok 27 24 6 rfl ma2 (Function.update_self ..) ma2.1.2.2.2.2.2.1
          have hpv : (j : ℝ) * 3 = ((3 * j : ℕ) : ℝ) := by
            push_cast; ring
          rw [hpv] at a3 ma3
          obtain ⟨a4, ma4⟩ := setAdd_mok 28 27 5 rfl ma3 (Function.update_self ..) ma3.1.2.2.2.2.1
          have hq2 : ((3 * j : ℕ) : ℝ) + 2 = ((3 * j + 2 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hq2] at a4 ma4
          obtain ⟨u5, a5, mu5, hx5, p5⟩ := readAt_pres (arr := 47) (idx := 28) (dst := 29)
            rfl rfl rfl (by omega) (l := List.ofFn v) (i :=
              3 * j + 2) ma4 (by
                rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)];
                exact ks) (Function.update_self ..) (by rw [List.length_ofFn]; omega)
          simp only [List.getElem_ofFn] at hx5
          have a6 := safeExec_copy (st := u5) (a := 29) (d := 0) (by rw [hx5]; rfl)
          have mu6 := mok_upd_arr (a := 0) mu5 rfl (v ⟨3 * j + 2, by omega⟩ :: u5 0)
          obtain ⟨a7, ma7⟩ := setAdd_mok 28 27 2 rfl mu6
            ((Function.update_of_ne (by omega) _ _).trans
              ((p5 27 (by omega) (by omega) (by omega) (by omega)).trans
                ((Function.update_of_ne (by omega) _ _).trans (Function.update_self ..))))
            mu6.1.2.1
          have hq1 : ((3 * j : ℕ) : ℝ) + 1 = ((3 * j + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hq1] at a7 ma7
          obtain ⟨u8, a8, mu8, hx8, p8⟩ := readAt_pres (arr := 47) (idx := 28) (dst := 29)
            (l := List.ofFn v) (i := 3 * j + 1) rfl rfl rfl (by omega) ma7
            ((Function.update_of_ne (by omega) _ _).trans
              ((Function.update_of_ne (by omega) _ _).trans
                ((p5 47 (by omega) (by omega) (by omega) (by omega)).trans
                  (by
                    simp only [Function.update_of_ne (by omega : 47 ≠ 28),
                      Function.update_of_ne (by omega : 47 ≠ 27),
                        Function.update_of_ne (by omega : 47 ≠ 24)]; exact ks))))
            (Function.update_self ..) (by rw [List.length_ofFn]; omega)
          simp only [List.getElem_ofFn] at hx8
          have a9 := safeExec_copy (st := u8) (a := 29) (d := 0) (by rw [hx8]; rfl)
          have mu9 := mok_upd_arr (a := 0) mu8 rfl (v ⟨3 * j + 1, by omega⟩ :: u8 0)
          obtain ⟨u10, a10, mu10, hx10, p10⟩ := readAt_pres (arr := 47) (idx := 27) (dst := 29)
            (l := List.ofFn v) (i := 3 * j) rfl rfl rfl (by omega) mu9
            (by
              rw [Function.update_of_ne (by omega),
                p8 47 (by omega) (by omega) (by omega) (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    p5 47 (by omega) (by omega) (by omega) (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact ks)
            (by
              rw [Function.update_of_ne (by omega),
                p8 27 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                p5 27 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega)]
              exact Function.update_self ..)
            (by rw [List.length_ofFn]; omega)
          simp only [List.getElem_ofFn] at hx10
          have a11 := safeExec_copy (st := u10) (a := 29) (d := 0) (by rw [hx10]; rfl)
          have mu11 := mok_upd_arr (a := 0) mu10 rfl (v ⟨3 * j, by omega⟩ :: u10 0)
          obtain ⟨u12, a12, mu12, hx12, p12⟩ := readNat_pres (arr := 17) (idx := 24) (dst := 29)
            (l := gs) (i := j) rfl rfl rfl (by omega) mu11
            (by
              rw [Function.update_of_ne (by omega),
                p10 17 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega),
                p8 17 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                p5 17 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact kc.2.2.1)
            (by
              rw [Function.update_of_ne (by omega),
                p10 24 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega),
                p8 24 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                p5 24 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact Function.update_self ..)
            (hgsl.symm ▸ hjm)
          have a13 := safeExec_copy (st := u12) (a := 29) (d := 0) (by rw [hx12]; rfl)
          have mu13 := mok_upd_arr (a := 0) mu12 rfl (((gs.getD j 0 : ℕ) : ℝ) :: u12 0)
          have hex := safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
            (safeExec_seq a5 (safeExec_seq a6 (safeExec_seq a7 (safeExec_seq a8
            (safeExec_seq a9 (safeExec_seq a10 (safeExec_seq a11 (safeExec_seq a12 a13)))))))))))
          have gs_eq : ∀ s ∈ ([23, 47, 12, 17, 18, 19, 10, 11, 13, 14, 15] : List ℕ),
              put u12 0 ((gs.getD j 0 : ℕ) : ℝ) s = st s := fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              (dsimp only [put]
               rw [Function.update_of_ne (by omega),
                   p12 _ (by omega) (by omega) (by omega) (by omega),
                   Function.update_of_ne (by omega),
                   p10 _ (by omega) (by omega) (by omega) (by omega),
                   Function.update_of_ne (by omega),
                   p8 _ (by omega) (by omega) (by omega) (by omega),
                   Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                   p5 _ (by omega) (by omega) (by omega) (by omega),
                   Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                   Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
          have cu13 := ctx_transfer kc mu13 fun s hs => gs_eq s (by
            simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
            rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp)
          have hio13 : put u12 0 ((gs.getD j 0 : ℕ) : ℝ) 0 =
              output (tiles.drop (m - (i + 1))) := by
            have hs1 : m - i = (m - (i + 1)) + 1 := by
              omega
            have hs2 : m - (i + 1) = j := by
              omega
            have hdrop : tiles.drop (m - (i + 1)) =
                Tile.mk (gs.getD j 0) (v ⟨3 * j, by omega⟩) (v ⟨3 * j + 1, by omega⟩)
                  (v ⟨3 * j + 2, by omega⟩) :: tiles.drop (m - i) := by
              rw [List.drop_eq_getElem_cons (by rw [htl]; omega), ← hs1]
              exact congrArg (· :: tiles.drop (m - i)) (by simp [tiles, buildTiles, hs2])
            rw [hdrop]; simp only [output, List.flatMap_cons, List.cons_append, List.nil_append,
              put, Function.update_self]
            rw [p12 0 (by omega) (by omega) (by omega) (by omega), Function.update_self,
                p10 0 (by omega) (by omega) (by omega) (by omega), Function.update_self,
                p8 0 (by omega) (by omega) (by omega) (by omega),
                Function.update_of_ne (by omega), Function.update_self]
            rw [p5 0 (by omega) (by omega) (by omega) (by omega)]; simpa [output] using kio
          exact ⟨_, hex, mu13, (gs_eq 23 (by simp)).trans hir, cu13,
            (gs_eq 47 (by simp)).trans ks, hio13⟩)
      rcases hp6 with ⟨c6, kso6, kio6⟩
      rw [Nat.sub_self, List.drop_zero] at kio6
      obtain ⟨s7, e7, m7, _⟩ := clearN_mok (src := 47) (cnt := 15) (pre := List.ofFn v)
        (rest := []) rfl rfl c6.1 (by rw [kso6, List.append_nil])
        (by rw [List.length_ofFn]; exact c6.2.2.2.2.2.2.2.2.2.1)
      obtain ⟨e8, m8⟩ := setOne_mok 16 rfl m7
      have c8 := ctx_upd (ctx_transfer c6 m7 fun s hs => e7.2 s (by
        simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl))
        16 rfl rfl 1
      exact ⟨_, safeExec_seq e5 (safeExec_seq e6 (safeExec_seq e7 e8)), c8,
        Or.inr ⟨Function.update_self .., v, khv5,
          (Function.update_of_ne (by omega) _ _).trans ((e7.2 0 rfl).trans kio6)⟩⟩)
    (fun hnle => by
      have hinfeas : ¬ ∀ q ∈ sys0, q.holds Fin.elim0 := fun h => hnle (by rw [if_pos h])
      have hnosat : ¬ ∃ v, ∀ q ∈ sysInit, q.holds v := fun hs => by
        obtain ⟨v0, hv0⟩ := histChain_sat kch0 hs
        exact hinfeas fun q hq => by
          have : v0 = Fin.elim0 := funext fun i => nomatch i
          exact this ▸ hv0 q hq
      obtain ⟨s5, e5, _, _, _, hp5⟩ := forNat_mok (idx := 49) (lim := 15) D
        (fun d st => Ctx rs k m gs rx ry st ∧
          ∃ (sysd : List (Ineq d)) (h hl hu : List ℝ),
            st 44 = h ∧ st 45 = hl ∧ st 46 = hu ∧
            HistChain d sysd h hl hu D sysInit)
        rfl rfl (by omega) rfl c4.1 c4.2.2.2.2.2.2.2.2.2.1
        ⟨c4, sys0, h1, hl1, hu1, kh4, khl4, khu4, kch0⟩
        (fun _ _ u ⟨kc, sy, h, hl, hu, r⟩ =>
          ⟨ctx_upd kc 49 rfl rfl u, sy, h, hl, hu,
           by simp [r.1], by simp [r.2.1], by simp [r.2.2.1], r.2.2.2⟩)
        (fun d hdD st _ hdr _ ⟨kc, syd, h, hl, hu, kh, khl, khu, kch⟩ => by
          obtain ⟨sys', ls, us, h', hl', hu', rfl, rfl, rfl, kch', _, _⟩ :=
            histChain_unstep hdD kch
          obtain ⟨a1, ma1⟩ := setAdd_mok 50 49 5 rfl kc.1 hdr kc.1.1.2.2.2.2.1
          obtain ⟨a2, ma2⟩ := setCopy_mok 42 46 rfl ma1 (by
            rw [Function.update_of_ne (by omega),
              khu]; rfl)
          have a3 := safeExec_pop (st :=
            Function.update (Function.update st 50 [(d : ℝ) + 2]) 42 [(us.length : ℝ)]) (d :=
            46) (by
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
              exact khu)
          have ma3 := mok_upd_arr (a := 46) ma2 rfl hu'
          obtain ⟨a4, ma4⟩ := setCopy_mok 40 45 rfl ma3 (by
            rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), khl]; rfl)
          have a5 := safeExec_pop (st :=
            Function.update (Function.update (Function.update (Function.update st 50 [(d : ℝ)
            + 2]) 42 [(us.length : ℝ)]) 46 hu') 40 [(ls.length : ℝ)]) (d :=
            45) (by
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact khl)
          have ma5 := mok_upd_arr (a := 45) ma4 rfl hl'
          obtain ⟨a6, ma6⟩ :=
            setAdd_mok 32 42 40 rfl ma5 (by
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
              exact Function.update_self ..) (by
              rw [Function.update_of_ne (by omega)];
              exact Function.update_self ..)
          obtain ⟨a7, ma7⟩ :=
            setMul_mok 32 32 50 rfl ma6 (Function.update_self ..) (by
              rw [Function.update_of_ne
                (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
              exact Function.update_self ..)
          have hpre_l : ((us.length : ℝ) + (ls.length : ℝ)) * ((d : ℝ) + 2) =
              (((us.flatMap encodeIneq ++ ls.flatMap encodeIneq).length : ℕ) : ℝ) := by
            rw [List.length_append, flatMap_encodeIneq_len, flatMap_encodeIneq_len]
            push_cast; ring
          rw [hpre_l] at a7 ma7
          obtain ⟨u8, a8, mu8, kh8⟩ := clearN_mok (src := 44) (cnt := 32)
            (pre := us.flatMap encodeIneq ++ ls.flatMap encodeIneq) (rest := h')
            rfl rfl ma7 (by simp [kh, List.append_assoc]) (Function.update_self ..)
          have hex := safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
            (safeExec_seq a5 (safeExec_seq a6 (safeExec_seq a7 a8))))))
          have cu8 := ctx_transfer kc mu8 fun s hs => hex.2 s (by
            simp only [isCtxStack, Bool.or_eq_true, beq_iff_eq] at hs
            rcases hs with ((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> rfl)
          exact ⟨u8, hex, mu8, (hex.2 49 rfl).trans hdr, cu8, sys', h', hl', hu',
            kh8, (a8.2 45 rfl).trans (by
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact Function.update_self ..),
              (a8.2 46 rfl).trans (by
                rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact Function.update_self ..), kch'⟩)
      rcases hp5 with ⟨c5, _, h5, hl5, hu5, kh5, khl5, khu5, kch5⟩
      obtain ⟨_, rfl, rfl, rfl⟩ := histChain_eq kch5
      have we : WorkEmpty s5 :=
        ⟨(e5.2 0 rfl).trans kio4, (e5.2 35 rfl).trans ks4,
         (e5.2 37 rfl).trans ((g4_pre 37 (by simp)).trans kn1),
         (e5.2 39 rfl).trans ((g4_pre 39 (by simp)).trans kl1),
         (e5.2 41 rfl).trans ((g4_pre 41 (by simp)).trans ku1),
         (e5.2 43 rfl).trans kr4, kh5, khl5, khu5, (e5.2 47 rfl).trans ksol4⟩
      have hd5 : s5 16 = [0] :=
        (e5.2 16 rfl).trans ((g4_pre 16 (by simp)).trans ((e1.2 16 rfl).trans hd0))
      exact ⟨s5, e5, c5, Or.inl ⟨hd5, we, hnosat⟩⟩)
  exact ⟨sf, safeExec_seq e1 (safeExec_seq e2 (safeExec_seq e3 (safeExec_seq e4 ebr))), cf, hres⟩

def testConfigProg : Prog :=
  Prog.seq checkValidProg
  (.ifLE 2 22 (Prog.seq buildSysProg fmSolveProg) .skip)

lemma testConfigProg_spec {rs : List Rect} {k m : ℕ} {gs rx ry : List ℕ} {st0 : Stacks}
    (hctx0 : Ctx rs k m gs rx ry st0) (hd0 : st0 16 = [0]) (hwe0 : WorkEmpty st0) :
    ∃ stf, SafeExec testConfigProg st0 stf ∧ Ctx rs k m gs rx ry stf ∧
      ((stf 16 = [0] ∧ WorkEmpty stf ∧
        ¬ (ValidConfig rs.length k m gs rx ry ∧ ∃ v, Realizes rs m rx ry v)) ∨
       (stf 16 = [1] ∧ ValidConfig rs.length k m gs rx ry ∧
        ∃ v, Realizes rs m rx ry v ∧ stf 0 = output (buildTiles m gs v))) := by
  obtain ⟨s1, e1, c1, ho1⟩ := checkValidProg_spec hctx0
  have hd1 : s1 16 = [0] := (e1.2 16 rfl).trans hd0
  have hwe1 : WorkEmpty s1 :=
    ⟨(e1.2 0 rfl).trans hwe0.1, (e1.2 35 rfl).trans hwe0.2.1,
     (e1.2 37 rfl).trans hwe0.2.2.1, (e1.2 39 rfl).trans hwe0.2.2.2.1,
     (e1.2 41 rfl).trans hwe0.2.2.2.2.1, (e1.2 43 rfl).trans hwe0.2.2.2.2.2.1,
     (e1.2 44 rfl).trans hwe0.2.2.2.2.2.2.1, (e1.2 45 rfl).trans hwe0.2.2.2.2.2.2.2.1,
     (e1.2 46 rfl).trans hwe0.2.2.2.2.2.2.2.2.1,
     (e1.2 47 rfl).trans hwe0.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨sf, ebr, cf, hres⟩ := ifLE_go (Q := fun s' => Ctx rs k m gs rx ry s' ∧
      ((s' 16 = [0] ∧ WorkEmpty s' ∧
        ¬ (ValidConfig rs.length k m gs rx ry ∧ ∃ v, Realizes rs m rx ry v)) ∨
       (s' 16 = [1] ∧ ValidConfig rs.length k m gs rx ry ∧
        ∃ v, Realizes rs m rx ry v ∧ s' 0 = output (buildTiles m gs v))))
    2 22 _ .skip c1.1.1.2.1 ho1
    (fun hle => by
      have hvc : ValidConfig rs.length k m gs rx ry := by
        by_contra h; rw [if_neg h] at hle;
        norm_num at hle
      obtain ⟨s2, e2, c2, hr2, sys, hs2, hsc2, hiff⟩ :=
        buildSysProg_spec c1 hwe1.2.2.2.2.2.1 hwe1.2.1
      obtain ⟨s3, e3, c3, hr3⟩ := fmSolveProg_spec c2 ((e2.2 16 rfl).trans hd1) hs2 hsc2
        ⟨(e2.2 0 rfl).trans hwe1.1, (e2.2 37 rfl).trans hwe1.2.2.1,
         (e2.2 39 rfl).trans hwe1.2.2.2.1, (e2.2 41 rfl).trans hwe1.2.2.2.2.1, hr2,
         (e2.2 44 rfl).trans hwe1.2.2.2.2.2.2.1,
         (e2.2 45 rfl).trans hwe1.2.2.2.2.2.2.2.1,
         (e2.2 46 rfl).trans hwe1.2.2.2.2.2.2.2.2.1,
         (e2.2 47 rfl).trans hwe1.2.2.2.2.2.2.2.2.2⟩
      refine ⟨s3, safeExec_seq e2 e3, c3, ?_⟩
      rcases hr3 with ⟨hd3, hwe3, hns⟩ | ⟨hd3, v, hv, hio3⟩
      · exact Or.inl ⟨hd3, hwe3, fun ⟨_, v, hrv⟩ => hns ⟨v, (hiff v).mpr hrv⟩⟩
      · exact Or.inr ⟨hd3, hvc, v, (hiff v).mp hv, hio3⟩)
    (fun hnle => by
      have hnvc : ¬ ValidConfig rs.length k m gs rx ry := fun h => hnle (by rw [if_pos h])
      exact ⟨s1, safeExec_skip s1, c1, Or.inl ⟨hd1, hwe1, fun h => hnvc h.1⟩⟩)
  exact ⟨sf, safeExec_seq e1 ebr, cf, hres⟩

def initScalars : List ℕ → Prog
  | [] => .skip
  | r :: rs => Prog.seq (.raw (.push r 0)) (initScalars rs)

def scalarRegs : List ℕ := ((List.range 55).filter isScalar)

def initProg : Prog :=
  Prog.seq (.raw (.push 1 0))
  (Prog.seq (.raw (.push 2 1))
  (Prog.seq (.raw (.push 3 (1 / 2)))
  (Prog.seq (.raw (.push 4 (-1)))
  (Prog.seq (.raw (.push 5 2))
  (Prog.seq (.raw (.push 6 3))
  (Prog.seq (.raw (.push 7 4))
  (Prog.seq (.raw (.push 9 0))
  (Prog.seq (initScalars scalarRegs)
  (Prog.seq (setCopy 10 0)
  (Prog.seq (.raw (.pop 0))
  (Prog.seq (setCopy 11 0)
  (Prog.seq (.raw (.pop 0))
  (Prog.seq (setMul 32 7 11)
  (Prog.seq (moveKeep 0 12 32)
  (Prog.seq (setQ 13 1)
  (setQ 16 0))))))))))))))))

def searchBodyProg : Prog :=
  Prog.seq (setMul 27 5 11)
  (Prog.seq (setMul 28 5 13)
  (Prog.seq (setAdd 14 27 28)
  (Prog.seq (setMul 15 6 13)
  (Prog.seq (iterTuples 17 13 10 (
    iterTuples 18 14 14 (
      iterTuples 19 14 14 testConfigProg
    )
  ))
  (.ifLE 16 1 (incReg 13) .skip)))))

def mainProg : Prog :=
  Prog.seq initProg
  (.whileLE 16 1 searchBodyProg)

def fullProg : List Op := mainProg.compile 0 ++ [.halt]

lemma initScalars_spec (l : List ℕ) (st0 : Stacks) (hl : l.Nodup)
    (hempty : ∀ r ∈ l, st0 r = []) :
    ∃ stf, SafeExec (initScalars l) st0 stf ∧
      (∀ r ∈ l, stf r = [0]) ∧ (∀ s, s ∉ l → stf s = st0 s) := by
  induction l generalizing st0 with
  | nil => exact ⟨st0, safeExec_skip st0, fun _ h => False.elim (List.not_mem_nil h), fun _ _ =>
      rfl⟩
  | cons r rs ih =>
    rw [List.nodup_cons] at hl
    have e1 := safeExec_push r 0 st0
    set s1 := put st0 r ((0 : ℚ) : ℝ)
    obtain ⟨sf, ef, h1, h2⟩ := ih s1 hl.2 fun x hx => by
      simp only [s1, put, Function.update_of_ne (fun e : x = r => hl.1 (e ▸ hx))]
      exact hempty x (List.mem_cons_of_mem _ hx)
    refine ⟨sf, safeExec_seq e1 ef, fun x hx => ?_, fun s hs => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [h2 x hl.1]; simp [s1, put, hempty x List.mem_cons_self]
      · exact h1 x hx
    · rw [h2 s (fun h => hs (List.mem_cons_of_mem _ h))]
      simp only [s1, put, Function.update_of_ne (fun e : s = r => hs (e ▸ List.mem_cons_self))]

lemma mainProg_spec (rs : List Rect) (k : ℕ) (hpoly : Polygon rs) (hk : 0 < k) :
    ∃ (ts : List Tile) (fuel : ℕ),
      run fullProg fuel 0 (Function.update (fun _ => []) 0 (input rs k)) = some (output ts) ∧
      Covers rs k ts ∧
      IsLeast {len : ℕ | ∃ us : List Tile, Covers rs k us ∧ us.length = len} ts.length := by
  set st0 : Stacks := Function.update (fun _ => []) 0 (input rs k)
  set stc : Stacks := put (put (put (put (put (put (put (put st0 1 ((0 : ℚ) : ℝ))
    2 ((1 : ℚ) : ℝ)) 3 ((1 / 2 : ℚ) : ℝ)) 4 ((-1 : ℚ) : ℝ))
    5 ((2 : ℚ) : ℝ)) 6 ((3 : ℚ) : ℝ)) 7 ((4 : ℚ) : ℝ)) 9 ((0 : ℚ) : ℝ)
  have ec : SafeExec _ st0 stc := safeExec_seq (safeExec_push 1 0 st0)
    (safeExec_seq (safeExec_push 2 1 _)
    (safeExec_seq (safeExec_push 3 (1 / 2) _)
    (safeExec_seq (safeExec_push 4 (-1) _)
    (safeExec_seq (safeExec_push 5 2 _)
    (safeExec_seq (safeExec_push 6 3 _)
    (safeExec_seq (safeExec_push 7 4 _)
      (safeExec_push 9 0 _)))))))
  have hnd : scalarRegs.Nodup := List.nodup_range.filter _
  have hmem_sc : ∀ r, r ∈ scalarRegs ↔ isScalar r = true := fun r => by
    simp only [scalarRegs, List.mem_filter, List.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hge
    have hf : isScalar r = false := by
      simp [isScalar]; omega
    rw [h] at hf; cases hf
  obtain ⟨sti, eis, his1, his2⟩ := initScalars_spec scalarRegs stc hnd fun r hr => by
    have b := isScalar_bounds ((hmem_sc r).mp hr)
    have : r > 9 := b.1
    simp [stc, put, st0, Function.update_of_ne (by omega : r ≠ 9),
      Function.update_of_ne (by omega : r ≠ 7), Function.update_of_ne (by omega : r ≠ 6),
      Function.update_of_ne (by omega : r ≠ 5), Function.update_of_ne (by omega : r ≠ 4),
      Function.update_of_ne (by omega : r ≠ 3), Function.update_of_ne (by omega : r ≠ 2),
      Function.update_of_ne (by omega : r ≠ 1), Function.update_of_ne (by omega : r ≠ 0)]
  have hnot_sc : ∀ s, isScalar s = false → s ∉ scalarRegs := fun s hs h => by
    rw [(hmem_sc s).mp h] at hs; cases hs
  have hmi : MOK sti := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun r hr => ?_⟩
    · rw [his2 1 (hnot_sc 1 rfl)]; simp [stc, put, st0]
    · rw [his2 2 (hnot_sc 2 rfl)]; simp [stc, put, st0]
    · rw [his2 3 (hnot_sc 3 rfl)]; norm_num [stc, put, st0]
    · rw [his2 4 (hnot_sc 4 rfl)]; simp [stc, put, st0]
    · rw [his2 5 (hnot_sc 5 rfl)]; norm_num [stc, put, st0]
    · rw [his2 6 (hnot_sc 6 rfl)]; norm_num [stc, put, st0]
    · rw [his2 7 (hnot_sc 7 rfl)]; norm_num [stc, put, st0]
    · rw [his2 8 (hnot_sc 8 rfl)]; simp [stc, put, st0]
    · unfold IsReg; rw [his2 9 (hnot_sc 9 rfl)]; simp [stc, put, st0]
    · rw [his2 55 (hnot_sc 55 rfl)]; simp [stc, put, st0]
    · unfold IsReg; rw [his1 r ((hmem_sc r).mpr hr)]; rfl
  have hio_i : sti 0 = input rs k := by
    rw [his2 0 (hnot_sc 0 rfl)]; simp [stc, put, st0]
  have harr_empty : ∀ a, isArr a = true → a ≠ 0 → sti a = [] := fun a ha hne => by
    have ba := isArr_bounds ha
    rw [his2 a (hnot_sc a ba.2.2)]
    have ha9 : 9 < a := by
      rcases ba.1 with rfl | h; exact absurd rfl hne; exact h
    simp [stc, put, st0, Function.update_of_ne (by omega : a ≠ 9),
      Function.update_of_ne (by omega : a ≠ 7), Function.update_of_ne (by omega : a ≠ 6),
      Function.update_of_ne (by omega : a ≠ 5), Function.update_of_ne (by omega : a ≠ 4),
      Function.update_of_ne (by omega : a ≠ 3), Function.update_of_ne (by omega : a ≠ 2),
      Function.update_of_ne (by omega : a ≠ 1), Function.update_of_ne hne]
  set cs := rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])
  have hcsl : cs.length = 4 * rs.length := by
    dsimp only [cs]; clear *-
    induction rs with
    | nil => simp
    | cons r rest ih => simp [List.flatMap_cons, ih]; omega
  obtain ⟨u1, mu1⟩ := setCopy_mok 10 0 rfl hmi (by simp [hio_i, input]; try rfl)
  have u2 := safeExec_pop (st := Function.update sti 10 [(k : ℝ)]) (d := 0) (x := (k : ℝ)) (xs :=
    (rs.length : ℝ) :: cs) (by rw [Function.update_of_ne (by omega)]; exact hio_i)
  have mu2 := mok_upd_arr (a := 0) mu1 rfl ((rs.length : ℝ) :: cs)
  obtain ⟨u3, mu3⟩ := setCopy_mok 11 0 rfl mu2 (by rw [Function.update_self]; rfl)
  have u4 := safeExec_pop (st :=
    Function.update (Function.update (Function.update sti 10 [(k : ℝ)]) 0 ((rs.length : ℝ) :: cs))
    11 [(rs.length : ℝ)]) (d := 0) (x := (rs.length : ℝ)) (xs :=
    cs) (by rw [Function.update_of_ne (by omega), Function.update_self])
  have mu4 := mok_upd_arr (a := 0) mu3 rfl cs
  obtain ⟨u5, mu5⟩ :=
    setMul_mok 32 7 11 rfl mu4 mu4.1.2.2.2.2.2.2.1 (by
      rw [Function.update_of_ne (by omega)];
      exact Function.update_self ..)
  have hwcs : 4 * (rs.length : ℝ) = (cs.length : ℝ) := by
    rw [hcsl]; push_cast; ring
  rw [hwcs] at u5 mu5
  obtain ⟨stm0, u6, mm0, hio0, hcs0⟩ := moveKeep_mok (src := 0) (dst := 12) (cnt := 32)
    (pre := cs) (rest := []) (dst0 := []) rfl rfl rfl (by omega) mu5
    (by rw [Function.update_of_ne (by omega), Function.update_self, List.append_nil])
    (by
      (repeat rw [Function.update_of_ne (by omega)]);
      exact harr_empty 12 rfl (by omega)) (Function.update_self ..)
  rw [List.append_nil] at hcs0
  obtain ⟨u7, mm1⟩ := setOne_mok 13 rfl mm0
  obtain ⟨u8, mm2⟩ := setZero_mok 16 rfl mm1
  have etail := safeExec_seq eis (safeExec_seq u1 (safeExec_seq u2 (safeExec_seq u3
    (safeExec_seq u4 (safeExec_seq u5 (safeExec_seq u6 (safeExec_seq u7 u8)))))))
  have _ := ec
  have einit : SafeExec initProg st0 _ :=
    safeExec_seq (safeExec_push 1 0 st0)
      (safeExec_seq (safeExec_push 2 1 _)
      (safeExec_seq (safeExec_push 3 (1 / 2) _)
      (safeExec_seq (safeExec_push 4 (-1) _)
      (safeExec_seq (safeExec_push 5 2 _)
      (safeExec_seq (safeExec_push 6 3 _)
      (safeExec_seq (safeExec_push 7 4 _)
        (safeExec_seq (safeExec_push 9 0 _) etail)))))))
  let S : Set ℕ := {len : ℕ | ∃ us : List Tile, Covers rs k us ∧ us.length = len}
  have hSne : S.Nonempty := by
    obtain ⟨ts, hts⟩ := exists_covers rs k hpoly hk
    exact ⟨ts.length, ts, hts, rfl⟩
  let mstar : ℕ := Nat.find hSne
  have hmstar_spec : ∃ us : List Tile, Covers rs k us ∧ us.length = mstar := Nat.find_spec hSne
  have hmstar_min : ∀ len < mstar, ¬ ∃ us : List Tile, Covers rs k us ∧ us.length = len :=
    fun len hlt => Nat.find_min hSne hlt
  have hmstar_pos : 0 < mstar := by
    rcases hmstar_spec with ⟨us, hcov, husl⟩; rw [← husl]
    obtain ⟨s, hs, _⟩ := hcov.2.1 0 hk
    exact List.length_pos_of_mem hs
  let LoopInv (m : ℕ) (st : Stacks) : Prop :=
    MOK st ∧ st 12 = cs ∧ st 10 = [(k : ℝ)] ∧ st 11 = [(rs.length : ℝ)] ∧
    st 13 = [(m : ℝ)] ∧ st 16 = [0] ∧
    st 17 = [] ∧ st 18 = [] ∧ st 19 = [] ∧ WorkEmpty st
  let Win (st : Stacks) : Prop :=
    ∃ ts : List Tile, Covers rs k ts ∧ ts.length = mstar ∧ st 0 = output ts
  have hstep_m : ∀ m, 1 ≤ m → m ≤ mstar → ∀ st, LoopInv m st →
      ∃ st', SafeExec searchBodyProg st st' ∧
        ((m < mstar ∧ LoopInv (m + 1) st') ∨
          (m = mstar ∧ MOK st' ∧ st' 16 = [1] ∧ Win st')) := by
    intro m hm1 hmle st ⟨hm, hcs, hk_r, hn_r, hm_r, hd_r, hgs0, hrx0, hry0, hwe⟩
    set n := rs.length
    set nx := 2 * n + 2 * m
    have hnx_pos : 0 < nx := by
      omega
    obtain ⟨a1, ma1⟩ := setMul_mok 27 5 11 rfl hm hm.1.2.2.2.2.1 hn_r
    obtain ⟨a2, ma2⟩ :=
      setMul_mok 28 5 13 rfl ma1 ma1.1.2.2.2.2.1 (by
        rw [Function.update_of_ne (by omega)];
        exact hm_r)
    obtain ⟨a3, ma3⟩ := setAdd_mok 14 27 28 rfl ma2 (by
      rw [Function.update_of_ne (by omega)];
      exact Function.update_self ..) (Function.update_self ..)
    have hnxv : 2 * (n : ℝ) + 2 * (m : ℝ) = (nx : ℝ) := by
      simp only [nx]; push_cast; ring
    rw [hnxv] at a3 ma3
    obtain ⟨a4, ma4⟩ :=
      setMul_mok 15 6 13 rfl ma3 ma3.1.2.2.2.2.2.1 (by
        rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm_r)
    have hm3v : 3 * (m : ℝ) = ((3 * m : ℕ) : ℝ) := by
      push_cast; ring
    rw [hm3v] at a4 ma4
    let Base (s : Stacks) : Prop :=
      s 12 = cs ∧ s 10 = [(k : ℝ)] ∧ s 11 = [(n : ℝ)] ∧ s 13 = [(m : ℝ)] ∧
      s 14 = [(nx : ℝ)] ∧ s 15 = [((3 * m : ℕ) : ℝ)] ∧ WorkEmpty s
    let WinM (s : Stacks) : Prop :=
      ∃ ts : List Tile, Covers rs k ts ∧ ts.length = m ∧ s 0 = output ts
    have hwinM_ign : ∀ {arr : ℕ}, arr ≠ 0 → ∀ {s1 s2 : Stacks},
        (∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 → s ≠ 55 →
          s2 s = s1 s) → WinM s1 → WinM s2 := by
            intro arr hne s1 s2 hp ⟨ts, h1, h2, h3⟩; exact
              ⟨ts, h1, h2, (hp 0 hne.symm (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans h3⟩
    have hbase_ign : ∀ {arr : ℕ}, arr ∈ ([17, 18, 19] : List ℕ) → ∀ {s1 s2 : Stacks},
        (∀ s, s ≠ arr → s ≠ 20 → s ≠ 21 → s ≠ 32 → s ≠ 8 → s ≠ 9 → s ≠ 55 →
          s2 s = s1 s) → Base s1 → Base s2 := by
      intro arr ha s1 s2 hp b
      have g : ∀ s ∈ ([12, 10, 11, 13, 14, 15, 0, 35, 37, 39, 41, 43,
          44, 45, 46, 47] : List ℕ), s2 s = s1 s := fun s hs =>
        hp s (by
          simp at ha hs; rcases ha with rfl|rfl|rfl <;>
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
               omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
          (by
            simp at hs;
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega)
      exact ⟨(g 12 (by simp)).trans b.1, (g 10 (by simp)).trans b.2.1,
        (g 11 (by simp)).trans b.2.2.1, (g 13 (by simp)).trans b.2.2.2.1,
        (g 14 (by simp)).trans b.2.2.2.2.1, (g 15 (by simp)).trans b.2.2.2.2.2.1,
        (g 0 (by simp)).trans b.2.2.2.2.2.2.1,
        (g 35 (by simp)).trans b.2.2.2.2.2.2.2.1,
        (g 37 (by simp)).trans b.2.2.2.2.2.2.2.2.1,
        (g 39 (by simp)).trans b.2.2.2.2.2.2.2.2.2.1,
        (g 41 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.1,
        (g 43 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.2.1,
        (g 44 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (g 45 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (g 46 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (g 47 (by simp)).trans b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    let Good (gs rx ry : List ℕ) : Prop :=
      ValidConfig n k m gs rx ry ∧ ∃ v, Realizes rs m rx ry v
    obtain ⟨s5, e5, m5, hgs5, hr5⟩ := iterTuples_spec (arr := 17) (lenReg := 13) (baseReg := 10)
      m k (by omega) hk
      (fun gs => ∃ rx ry, rx.length = nx ∧ (∀ i (hi : i < rx.length), rx[i] < nx) ∧
        ry.length = nx ∧ (∀ i (hi : i < ry.length), ry[i] < nx) ∧ Good gs rx ry)
      (fun s => Base s ∧ s 18 = [] ∧ s 19 = []) WinM
      rfl ⟨rfl, by omega, by omega, by omega, by omega⟩
      ⟨rfl, by omega, by omega, by omega, by omega⟩
      (fun hp ⟨hb, hx, hy⟩ => ⟨hbase_ign (by simp) hp hb,
        (hp 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans hx,
        (hp 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans hy⟩)
      (hwinM_ign (by omega)) rfl rfl ma4
      (by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
        exact hgs0) (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
          exact hd_r) (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)];
          exact hm_r) (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hk_r)
      ⟨⟨by simp [hcs], by simp [hk_r], by simp [hn_r], by simp [hm_r], by simp, by simp,
        by simp [WorkEmpty, hwe.1, hwe.2.1, hwe.2.2.1, hwe.2.2.2.1, hwe.2.2.2.2.1,
          hwe.2.2.2.2.2.1, hwe.2.2.2.2.2.2.1, hwe.2.2.2.2.2.2.2.1, hwe.2.2.2.2.2.2.2.2.1,
          hwe.2.2.2.2.2.2.2.2.2]⟩, by simp [hrx0], by simp [hry0]⟩
      (fun gs hgsl hgsb st1 hm1' hgs1 hd1 _ _ ⟨hb1, hrx1, hry1⟩ => by
        obtain ⟨sX, eX, mX, hrxX, hrX⟩ := iterTuples_spec (arr := 18) (lenReg := 14)
          (baseReg := 14) nx nx hnx_pos hnx_pos
          (fun rx => ∃ ry, ry.length = nx ∧ (∀ i (hi : i < ry.length), ry[i] < nx) ∧
            Good gs rx ry)
          (fun s => Base s ∧ s 17 = natListCast gs ∧ s 19 = [])
          (fun s => WinM s ∧ s 17 = natListCast gs)
          rfl ⟨rfl, by omega, by omega, by omega, by omega⟩
          ⟨rfl, by omega, by omega, by omega, by omega⟩
          (fun hp ⟨hb, hg, hy⟩ => ⟨hbase_ign (by simp) hp hb,
            (hp 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans hg,
            (hp 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans hy⟩)
          (fun hp ⟨hw, hg⟩ => ⟨hwinM_ign (by omega) hp hw,
            (hp 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans hg⟩)
          rfl rfl hm1' hrx1 hd1 hb1.2.2.2.2.1 hb1.2.2.2.2.1 ⟨hb1, hgs1, hry1⟩
          (fun rx hrxl hrxb st2 hm2' hrx2 hd2 _ _ ⟨hb2, hgs2, hry2⟩ => by
            obtain ⟨sY, eY, mY, hryY, hrY⟩ := iterTuples_spec (arr := 19) (lenReg := 14)
              (baseReg := 14) nx nx hnx_pos hnx_pos (fun ry => Good gs rx ry)
              (fun s => Base s ∧ s 17 = natListCast gs ∧ s 18 = natListCast rx)
              (fun s => WinM s ∧ s 17 = natListCast gs ∧ s 18 = natListCast rx)
              rfl ⟨rfl, by omega, by omega, by omega, by omega⟩
              ⟨rfl, by omega, by omega, by omega, by omega⟩
              (fun hp ⟨hb, hg, hx⟩ => ⟨hbase_ign (by simp) hp hb,
                (hp 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega)).trans hg,
                (hp 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega)).trans hx⟩)
              (fun hp ⟨hw, hg, hx⟩ => ⟨hwinM_ign (by omega) hp hw,
                (hp 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega)).trans hg,
                (hp 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega)).trans hx⟩)
              rfl rfl hm2' hry2 hd2 hb2.2.2.2.2.1 hb2.2.2.2.2.1 ⟨hb2, hgs2, hrx2⟩
              (fun ry hryl hryb st3 hm3' hry3 hd3 _ _ ⟨hb3, hgs3, hrx3⟩ => by
                have hctx3 : Ctx rs k m gs rx ry st3 :=
                  ⟨hm3', hb3.1, hgs3, hrx3, hry3, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1,
                   hb3.2.2.2.2.1, hb3.2.2.2.2.2.1, hgsl, hrxl, hryl, hgsb, hrxb, hryb⟩
                obtain ⟨sT, eT, cT, hrT⟩ := testConfigProg_spec hctx3 hd3 hb3.2.2.2.2.2.2
                refine ⟨sT, eT, cT.1, cT.2.2.2.2.1, ?_⟩
                rcases hrT with ⟨hdT, hweT, hng⟩ | ⟨hdT, hvc, v, hrv, hioT⟩
                · exact Or.inl ⟨hdT, ⟨⟨cT.2.1, cT.2.2.2.2.2.1, cT.2.2.2.2.2.2.1,
                    cT.2.2.2.2.2.2.2.1, cT.2.2.2.2.2.2.2.2.1, cT.2.2.2.2.2.2.2.2.2.1, hweT⟩,
                    cT.2.2.1, cT.2.2.2.1⟩, hng⟩
                · exact Or.inr ⟨hdT, ⟨buildTiles m gs v,
                    covers_of_valid_realizes rs k m hpoly.1 gs rx ry v hvc hrv,
                    buildTiles_length m gs v, hioT⟩, cT.2.2.1, cT.2.2.2.1⟩)
            rcases hrY with ⟨hdY, ⟨hbY, hgsY, hrxY⟩, hallY⟩ | ⟨hdY, hwY, hgsY, hrxY⟩
            · exact ⟨sY, eY, mY, hrxY, Or.inl ⟨hdY, ⟨hbY, hgsY, hryY⟩,
                fun ⟨ry, l1, l2, hg⟩ => hallY ry l1 l2 hg⟩⟩
            · exact ⟨sY, eY, mY, hrxY, Or.inr ⟨hdY, hwY, hgsY⟩⟩)
        rcases hrX with ⟨hdX, ⟨hbX, hgsX, hryX⟩, hallX⟩ | ⟨hdX, hwX, hgsX⟩
        · exact ⟨sX, eX, mX, hgsX, Or.inl ⟨hdX, ⟨hbX, hrxX, hryX⟩,
            fun ⟨rx, ry, l1, l2, l3, l4, hg⟩ => hallX rx l1 l2 ⟨ry, l3, l4, hg⟩⟩⟩
        · exact ⟨sX, eX, mX, hgsX, Or.inr ⟨hdX, hwX⟩⟩)
    rcases hr5 with ⟨hd5, ⟨hb5, hrx5, hry5⟩, hall5⟩ | ⟨hd5, ts, hcov, htlen, hio5⟩
    · have hmlt : m < mstar := by
        rcases eq_or_lt_of_le hmle with rfl | hlt
        · exfalso
          rcases hmstar_spec with ⟨us, hcov, husl⟩
          have hex' : ∃ (gs rx ry : List ℕ) (v : Fin (3 * mstar) → ℝ),
              ValidConfig n k mstar gs rx ry ∧ Realizes rs mstar rx ry v := by
            rw [← husl]; exact exists_valid_realizes_of_covers rs k us hk hcov
          obtain ⟨gs, rx, ry, v, hvc, hrv⟩ := hex'
          exact hall5 gs hvc.1 hvc.2.2.2.1
            ⟨rx, ry, hvc.2.1, hvc.2.2.2.2.1, hvc.2.2.1, hvc.2.2.2.2.2.1, hvc, v, hrv⟩
        · exact hlt
      have einc := safeExec_incReg m5.1 hb5.2.2.2.1 (by omega)
      have hm1v : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hm1v] at einc
      have eif := safeExec_ifLE_true (e := .skip) (by rw [hd5]; rfl) (by rw [m5.1.1]; rfl)
        le_rfl einc
      refine ⟨_, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
        (safeExec_seq e5 eif)))), Or.inl ⟨hmlt, mok_upd_reg (r := 13) m5 rfl ((m + 1 : ℕ) : ℝ),
          (Function.update_of_ne (by omega) _ _).trans hb5.1,
          (Function.update_of_ne (by omega) _ _).trans hb5.2.1,
          (Function.update_of_ne (by omega) _ _).trans hb5.2.2.1, Function.update_self ..,
          by simp [hd5], by simp [hgs5], by simp [hrx5], by simp [hry5],
          by have w := hb5.2.2.2.2.2.2
             exact ⟨by simp [w.1], by simp [w.2.1], by simp [w.2.2.1], by simp [w.2.2.2.1],
               by simp [w.2.2.2.2.1], by simp [w.2.2.2.2.2.1], by simp [w.2.2.2.2.2.2.1],
               by simp [w.2.2.2.2.2.2.2.1], by simp [w.2.2.2.2.2.2.2.2.1],
               by simp [w.2.2.2.2.2.2.2.2.2]⟩⟩⟩
    · have hmeq : m = mstar := by
        by_contra hne
        exact hmstar_min m (lt_of_le_of_ne hmle hne) ⟨ts, hcov, htlen⟩
      subst hmeq
      have eif := safeExec_ifLE_false (t := incReg 13) (by rw [hd5]; rfl) (by rw [m5.1.1]; rfl)
        (by norm_num) (safeExec_skip s5)
      exact ⟨s5, safeExec_seq a1 (safeExec_seq a2 (safeExec_seq a3 (safeExec_seq a4
        (safeExec_seq e5 eif)))), Or.inr ⟨rfl, m5, hd5, ts, hcov, htlen, hio5⟩⟩
  have hwhile : ∀ rem, rem < mstar → ∀ st, LoopInv (mstar - rem) st →
      ∃ stf, SafeExec (.whileLE 16 1 searchBodyProg) st stf ∧ Win stf := by
    intro rem; induction rem with
    | zero =>
      intro _ st hinv
      simp only [Nat.sub_zero] at hinv
      obtain ⟨st', eb, hres⟩ := hstep_m mstar hmstar_pos le_rfl st hinv
      rcases hres with ⟨hlt, _⟩ | ⟨_, hm', hd', hwin⟩
      · omega
      · exact ⟨st', safeExec_whileLE_step (by rw [hinv.2.2.2.2.2.1]; rfl)
          (by rw [hinv.1.1.1]; rfl) le_rfl eb
          (safeExec_whileLE_false (by rw [hd']; rfl) (by rw [hm'.1.1]; rfl)
            (by norm_num)), hwin⟩
    | succ rem ih =>
      intro hrem st hinv
      obtain ⟨st', eb, hres⟩ := hstep_m (mstar - (rem + 1)) (by omega) (by omega) st hinv
      rcases hres with ⟨_, hinv'⟩ | ⟨heq, _⟩
      · have hnxt : mstar - (rem + 1) + 1 = mstar - rem := by
          omega
        rw [hnxt] at hinv'
        obtain ⟨stf, ew, hwin⟩ := ih (by omega) st' hinv'
        exact ⟨stf, safeExec_whileLE_step (by rw [hinv.2.2.2.2.2.1]; rfl)
          (by rw [hinv.1.1.1]; rfl) le_rfl eb ew, hwin⟩
      · omega
  have hinv_init : LoopInv (mstar - (mstar - 1))
      (Function.update (Function.update stm0 13 [1]) 16 [0]) := by
    have heq1 : mstar - (mstar - 1) = 1 := by
      omega
    rw [heq1]
    have emp : ∀ a, isArr a = true → a ≠ 0 → a ≠ 12 → stm0 a = [] := fun a ha h1 h2 =>
      (u6.2 a (by
        have w1 := revMove_writes_false (src := 0) (dst := 55) (cnt := 32) h1.symm
          (isArr_bounds ha).2.1.symm (by have b := (isArr_bounds ha).1; omega)
          (by have b := (isArr_bounds ha).1; omega)
        have w2 := revMove_writes_false (src := 55) (dst := 12) (cnt := 32)
          (isArr_bounds ha).2.1.symm h2.symm (by have b := (isArr_bounds ha).1; omega)
          (by have b := (isArr_bounds ha).1; omega)
        simp [moveKeep, Prog.writes, w1, w2])).trans
        (by
          have hns : ∀ r, isScalar r = true → a ≠ r := fun r hr e => by
            rw [← e, (isArr_bounds ha).2.2] at hr; cases hr
          rw [Function.update_of_ne (hns 32 rfl), Function.update_of_ne h1,
              Function.update_of_ne (hns 11 rfl), Function.update_of_ne h1,
              Function.update_of_ne (hns 10 rfl)]
          exact harr_empty a ha h1)
    refine ⟨mm2, by simp [hcs0],
      (Function.update_of_ne (by omega) _ _).trans ((Function.update_of_ne (by omega) _ _).trans
        ((u6.2 10 rfl).trans (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact Function.update_self ..))),
      (Function.update_of_ne (by omega) _ _).trans ((Function.update_of_ne (by omega) _ _).trans
        ((u6.2 11 rfl).trans (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact Function.update_self ..))),
      by simp, by simp,
      by simp [emp 17 rfl (by omega) (by omega)],
      by simp [emp 18 rfl (by omega) (by omega)],
      by simp [emp 19 rfl (by omega) (by omega)],
      by simp [hio0],
      by simp [emp 35 rfl (by omega) (by omega)],
      by simp [emp 37 rfl (by omega) (by omega)],
      by simp [emp 39 rfl (by omega) (by omega)],
      by simp [emp 41 rfl (by omega) (by omega)],
      by simp [emp 43 rfl (by omega) (by omega)],
      by simp [emp 44 rfl (by omega) (by omega)],
      by simp [emp 45 rfl (by omega) (by omega)],
      by simp [emp 46 rfl (by omega) (by omega)],
      by simp [emp 47 rfl (by omega) (by omega)]⟩
  obtain ⟨stf, ew, ts, hcov, htlen, hiof⟩ := hwhile (mstar - 1) (by omega) _ hinv_init
  have emain : SafeExec mainProg st0 stf := safeExec_seq einit ew
  have hsl : SliceAt fullProg 0 (mainProg.compile 0) := fun i hi => by
    rw [Nat.zero_add, fullProg, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hhalt : run fullProg 1 (0 + (mainProg.compile 0).length) stf = some (output ts) := by
    have hpc : fullProg[(mainProg.compile 0).length]? = some .halt := by
      simp [fullProg]
    simp [run, hpc, hiof]
  obtain ⟨fuel, hfuel⟩ := emain.1 fullProg 0 hsl (output ts) ⟨1, hhalt⟩
  refine ⟨ts, fuel, hfuel, hcov, ⟨ts, hcov, rfl⟩, ?_⟩
  intro len hlen
  rw [htlen]
  by_contra hlt
  exact hmstar_min len (lt_of_not_ge hlt) hlen

end MachineVerify

end OMASol138136

theorem OMA.solution : type_of% @OMA.S_mo_138136.main :=
  ⟨OMASol138136.fullProg, OMASol138136.mainProg_spec⟩
