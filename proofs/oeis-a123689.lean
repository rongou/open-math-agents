import OMAStatements.S_oeis_a123689

open OMA.S_oeis_a123689

namespace A123689Proof

abbrev Point := ℤ × ℤ

def disk (n : ℕ) (c : ℝ × ℝ) : Set Point :=
  {p | ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ ((n : ℝ) / 2) ^ 2}

def axisInt (k : ℤ) (flip : Bool) (z : ℤ) : ℤ :=
  if flip then k - z else z - k

def axisReal (k : ℤ) (flip : Bool) (x : ℝ) : ℝ :=
  if flip then (k : ℝ) - x else x - (k : ℝ)

def axisInv (k : ℤ) (flip : Bool) (z : ℤ) : ℤ :=
  if flip then k - z else z + k

lemma axis_square (k : ℤ) (flip : Bool) (z : ℤ) (x : ℝ) :
    ((axisInt k flip z : ℝ) - axisReal k flip x) ^ 2 = ((z : ℝ) - x) ^ 2 := by
  cases flip <;> simp [axisInt, axisReal, Int.cast_sub] <;> ring

lemma axis_injective (k : ℤ) (flip : Bool) : Function.Injective (axisInt k flip) := by
  intro p q h
  cases flip <;> simp [axisInt] at h <;> omega

lemma axis_inverse (k : ℤ) (flip : Bool) (z : ℤ) :
    axisInt k flip (axisInv k flip z) = z := by
  cases flip <;> simp [axisInt, axisInv] <;> omega

lemma normalize_axis (x : ℝ) :
    ∃ (k : ℤ) (flip : Bool), 0 ≤ axisReal k flip x ∧ axisReal k flip x ≤ 1 / 2 := by
  let k : ℤ := Int.floor (x + 1 / 2)
  have hlo : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hhi : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : (k : ℝ) ≤ x
  · refine ⟨k, false, ?_, ?_⟩
    · simpa [axisReal] using sub_nonneg.mpr h
    · simpa [axisReal] using (show x - (k : ℝ) ≤ 1 / 2 by linarith only [hhi])
  · refine ⟨k, true, ?_, ?_⟩
    · simpa [axisReal] using sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
    · simpa [axisReal] using (show (k : ℝ) - x ≤ 1 / 2 by linarith only [hlo])

lemma change_center (n : ℕ) (c : ℝ × ℝ) (kx ky : ℤ) (fx fy : Bool) :
    coveredCount n c = coveredCount n (axisReal kx fx c.1, axisReal ky fy c.2) := by
  let d : ℝ × ℝ := (axisReal kx fx c.1, axisReal ky fy c.2)
  let f : Point → Point := fun p => (axisInt kx fx p.1, axisInt ky fy p.2)
  have hm (p : Point) : f p ∈ disk n d ↔ p ∈ disk n c := by
    simp only [disk, Set.mem_setOf_eq, f, d, axis_square]
  change (disk n c).ncard = (disk n d).ncard
  refine Set.ncard_congr (fun p _ => f p) (fun p hp => (hm p).mpr hp) ?_ ?_
  · intro p q _ _ h
    exact Prod.ext (axis_injective kx fx (congrArg Prod.fst h))
      (axis_injective ky fy (congrArg Prod.snd h))
  · intro q hq
    let p : Point := (axisInv kx fx q.1, axisInv ky fy q.2)
    have he : f p = q :=
      Prod.ext (axis_inverse kx fx q.1) (axis_inverse ky fy q.2)
    have hp : f p ∈ disk n d := by simpa only [he] using hq
    exact ⟨p, (hm p).mp hp, he⟩

def axisPoints : List ℤ :=
  (List.range 42).map (fun (j : ℕ) => (j : ℤ) - 20)

def grid : List Point :=
  axisPoints.product axisPoints

lemma grid_nodup : grid.Nodup := by
  have h : axisPoints.Nodup := by
    unfold axisPoints
    apply List.Nodup.map
    · intro i j hij
      change (i : ℤ) - 20 = (j : ℤ) - 20 at hij
      omega
    · exact List.nodup_range
  exact List.Nodup.product h h

lemma mem_axisPoints {z : ℤ} (hlo : -20 ≤ z) (hhi : z ≤ 21) : z ∈ axisPoints := by
  let i : ℕ := (z + 20).toNat
  have hi : (i : ℤ) = z + 20 := Int.toNat_of_nonneg (by omega)
  unfold axisPoints
  refine List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, ?_⟩
  · omega
  · change (i : ℤ) - 20 = z
    omega

lemma square_bounds {d r : ℝ} (hr : 0 ≤ r) (h : d ^ 2 ≤ r ^ 2) :
    -r ≤ d ∧ d ≤ r := by
  constructor
  · by_contra! hd
    have hm := mul_pos (show 0 < -r - d by linarith only [hd])
      (show 0 < r - d by linarith only [hr, hd])
    nlinarith only [hm, h]
  · by_contra! hd
    have hm := mul_pos (show 0 < d - r by linarith only [hd])
      (show 0 < d + r by linarith only [hr, hd])
    nlinarith only [hm, h]

lemma disk_mem_grid {n : ℕ} {x y : ℝ} (hn : n ≤ 40)
    (hx : 0 ≤ x) (hX : x ≤ 1 / 2) (hy : 0 ≤ y) (hY : y ≤ 1 / 2)
    {p : Point} (hp : p ∈ disk n (x, y)) : p ∈ grid := by
  change ((p.1 : ℝ) - x) ^ 2 + ((p.2 : ℝ) - y) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 at hp
  have hn' : (n : ℝ) ≤ 40 := by exact_mod_cast hn
  have hr : 0 ≤ (n : ℝ) / 2 := by positivity
  have h₁ : ((p.1 : ℝ) - x) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
    nlinarith only [hp, sq_nonneg ((p.2 : ℝ) - y)]
  have h₂ : ((p.2 : ℝ) - y) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
    nlinarith only [hp, sq_nonneg ((p.1 : ℝ) - x)]
  obtain ⟨h₁l, h₁u⟩ := square_bounds hr h₁
  obtain ⟨h₂l, h₂u⟩ := square_bounds hr h₂
  have hxl : (-20 : ℝ) ≤ (p.1 : ℝ) := by linarith only [hx, h₁l, hn']
  have hxu : (p.1 : ℝ) ≤ 21 := by linarith only [hX, h₁u, hn']
  have hyl : (-20 : ℝ) ≤ (p.2 : ℝ) := by linarith only [hy, h₂l, hn']
  have hyu : (p.2 : ℝ) ≤ 21 := by linarith only [hY, h₂u, hn']
  change (p.1, p.2) ∈ axisPoints.product axisPoints
  exact List.mem_product.mpr
    ⟨mem_axisPoints (by exact_mod_cast hxl) (by exact_mod_cast hxu),
      mem_axisPoints (by exact_mod_cast hyl) (by exact_mod_cast hyu)⟩

structure Box where
  xl : ℕ
  xu : ℕ
  yl : ℕ
  yu : ℕ

def Box.Mem (b : Box) (x y : ℝ) : Prop :=
  (b.xl : ℝ) ≤ x ∧ x ≤ (b.xu : ℝ) ∧ (b.yl : ℝ) ≤ y ∧ y ≤ (b.yu : ℝ)

def whole : Box := ⟨0, 2048, 0, 2048⟩
def origin : Box := ⟨0, 0, 0, 0⟩
def outerX : Box := ⟨64, 2048, 0, 2048⟩
def outerY : Box := ⟨0, 64, 64, 2048⟩
def sideX : Box := ⟨64, 64, 0, 64⟩
def sideY : Box := ⟨0, 64, 64, 64⟩

lemma whole_coords {x y : ℝ} (h : whole.Mem x y) :
    0 ≤ x ∧ x ≤ 2048 ∧ 0 ≤ y ∧ y ≤ 2048 := by
  simpa [Box.Mem, whole] using h

def hits (n : ℕ) (x y : ℝ) (p : Point) : Prop :=
  (4096 * (p.1 : ℝ) - x) ^ 2 + (4096 * (p.2 : ℝ) - y) ^ 2 ≤ (2048 * (n : ℝ)) ^ 2

lemma hits_iff (n : ℕ) (x y : ℝ) (p : Point) :
    hits n x y p ↔ p ∈ disk n (x / 4096, y / 4096) := by
  simp only [hits, disk, Set.mem_setOf_eq]
  constructor <;> intro h <;> nlinarith only [h]

def far (z : ℤ) (l u : ℕ) : ℤ :=
  max ((4096 * z - (l : ℤ)) ^ 2) ((4096 * z - (u : ℤ)) ^ 2)

def inside (n : ℕ) (b : Box) (p : Point) : Bool :=
  decide (far p.1 b.xl b.xu + far p.2 b.yl b.yu ≤ (2048 * (n : ℤ)) ^ 2)

lemma far_bound (z : ℤ) (l u : ℕ) (x : ℝ) (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    (4096 * (z : ℝ) - x) ^ 2 ≤ (far z l u : ℝ) := by
  have hli : (4096 * z - (l : ℤ)) ^ 2 ≤ far z l u := by
    unfold far
    exact le_max_left _ _
  have hui : (4096 * z - (u : ℤ)) ^ 2 ≤ far z l u := by
    unfold far
    exact le_max_right _ _
  have hL : (4096 * (z : ℝ) - (l : ℝ)) ^ 2 ≤ (far z l u : ℝ) := by
    exact_mod_cast hli
  have hU : (4096 * (z : ℝ) - (u : ℝ)) ^ 2 ≤ (far z l u : ℝ) := by
    exact_mod_cast hui
  by_cases h : x ≤ 4096 * (z : ℝ)
  · have hm := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 8192 * (z : ℝ) - x - (l : ℝ) by linarith only [hl, h])
    apply le_trans _ hL
    nlinarith only [hm]
  · have h' : 4096 * (z : ℝ) < x := lt_of_not_ge h
    have hm := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (u : ℝ) + x - 8192 * (z : ℝ) by linarith only [hu, h'])
    apply le_trans _ hU
    nlinarith only [hm]

lemma inside_sound {n : ℕ} {b : Box} {p : Point} {x y : ℝ}
    (h : inside n b p = true) (hb : b.Mem x y) : hits n x y p := by
  obtain ⟨hxl, hxu, hyl, hyu⟩ := hb
  have hi : far p.1 b.xl b.xu + far p.2 b.yl b.yu ≤ (2048 * (n : ℤ)) ^ 2 :=
    of_decide_eq_true h
  have hr : (far p.1 b.xl b.xu : ℝ) + (far p.2 b.yl b.yu : ℝ) ≤
      (2048 * (n : ℝ)) ^ 2 := by
    exact_mod_cast hi
  exact (add_le_add (far_bound p.1 b.xl b.xu x hxl hxu)
    (far_bound p.2 b.yl b.yu y hyl hyu)).trans hr

lemma inside_point_iff (n u v : ℕ) (p : Point) :
    inside n ⟨u, u, v, v⟩ p = true ↔ hits n (u : ℝ) (v : ℝ) p := by
  simp only [inside, far, max_self, decide_eq_true_eq, hits]
  constructor <;> intro h <;> exact_mod_cast h

def core (n : ℕ) : List Point :=
  grid.filter (inside n whole)

def nearAxis (z : ℤ) : ℤ :=
  max (max (-(4096 * z)) (4096 * z - 2048)) 0

def candidates (n : ℕ) : List Point :=
  grid.filter (fun p => !(inside n whole p) &&
    decide (nearAxis p.1 ^ 2 + nearAxis p.2 ^ 2 ≤ (2048 * (n : ℤ)) ^ 2))

def enough (n k : ℕ) (ps : List Point) (b : Box) : Bool :=
  decide (k ≤ (ps.filter (inside n b)).length)

def Box.mx (b : Box) : ℕ := (b.xl + b.xu) / 2
def Box.my (b : Box) : ℕ := (b.yl + b.yu) / 2

def search (n k : ℕ) (ps : List Point) : ℕ → Box → Bool
  | 0, b => enough n k ps b
  | fuel + 1, b =>
      enough n k ps b ||
        (if b.yu - b.yl ≤ b.xu - b.xl then
          search n k ps fuel { b with xu := b.mx } &&
            search n k ps fuel { b with xl := b.mx }
        else
          search n k ps fuel { b with yu := b.my } &&
            search n k ps fuel { b with yl := b.my })

def HasPoints (n k : ℕ) (ps : List Point) (x y : ℝ) : Prop :=
  ∃ l : List Point, k ≤ l.length ∧ l.Sublist ps ∧ ∀ p ∈ l, hits n x y p

lemma enough_sound {n k : ℕ} {ps : List Point} {b : Box} {x y : ℝ}
    (h : enough n k ps b = true) (hb : b.Mem x y) : HasPoints n k ps x y := by
  refine ⟨ps.filter (inside n b), of_decide_eq_true h, List.filter_sublist, ?_⟩
  intro p hp
  exact inside_sound (List.mem_filter.mp hp).2 hb

lemma search_sound (n k : ℕ) (ps : List Point) (fuel : ℕ) (b : Box) {x y : ℝ}
    (h : search n k ps fuel b = true) (hb : b.Mem x y) : HasPoints n k ps x y := by
  induction fuel generalizing b with
  | zero =>
      exact enough_sound (by simpa only [search] using h) hb
  | succ fuel ih =>
      simp only [search, Bool.or_eq_true] at h
      rcases h with h | h
      · exact enough_sound h hb
      · obtain ⟨hxl, hxu, hyl, hyu⟩ := hb
        by_cases hs : b.yu - b.yl ≤ b.xu - b.xl
        · simp only [hs, if_true, Bool.and_eq_true] at h
          rcases le_total x (b.mx : ℝ) with hxm | hmx
          · exact ih _ h.1 ⟨hxl, hxm, hyl, hyu⟩
          · exact ih _ h.2 ⟨hmx, hxu, hyl, hyu⟩
        · simp only [hs, if_false, Bool.and_eq_true] at h
          rcases le_total y (b.my : ℝ) with hym | hmy
          · exact ih _ h.1 ⟨hxl, hxu, hyl, hym⟩
          · exact ih _ h.2 ⟨hxl, hxu, hmy, hyu⟩

lemma hits_scale {n : ℕ} {p : Point} {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : hits n 0 0 p) (h1 : hits n x y p) : hits n (t * x) (t * y) p := by
  unfold hits at h0 h1 ⊢
  have hm := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h0))
    (mul_nonneg ht0 (sub_nonneg.mpr h1))
  have hv := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
    (add_nonneg (sq_nonneg x) (sq_nonneg y))
  nlinarith only [hm, hv]

lemma points_scale {n k : ℕ} {ps : List Point} {x y t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : HasPoints n k (ps.filter (inside n origin)) x y) :
    HasPoints n k ps (t * x) (t * y) := by
  obtain ⟨l, hl, hs, hp⟩ := h
  refine ⟨l, hl, hs.trans List.filter_sublist, ?_⟩
  intro p hpl
  have hzero : origin.Mem 0 0 := by norm_num [Box.Mem, origin]
  have h0 := inside_sound (List.mem_filter.mp (hs.subset hpl)).2 hzero
  exact hits_scale ht0 ht1 h0 (hp p hpl)

lemma scale_to_side {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 64) :
    ∃ t v : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ v ∧ v ≤ 64 ∧ x = t * 64 ∧ y = t * v := by
  by_cases hz : x = 0
  · have hyz : y = 0 := by linarith only [hy, hyx, hz]
    exact ⟨0, 0, le_rfl, by norm_num, le_rfl, by norm_num,
      by simpa using hz, by simpa using hyz⟩
  · have hp : 0 < x := lt_of_le_of_ne (hy.trans hyx) (Ne.symm hz)
    let t : ℝ := x / 64
    have ht0 : 0 < t := by
      dsimp [t]
      positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      linarith only [hx]
    have ht : t * 64 = x := by
      dsimp [t]
      ring
    refine ⟨t, y / t, ht0.le, ht1, div_nonneg hy ht0.le, ?_, ht.symm, ?_⟩
    · apply (div_le_iff₀ ht0).2
      simpa only [mul_comm (64 : ℝ) t, ht] using hyx
    · rw [mul_comm t, div_mul_cancel₀ _ (ne_of_gt ht0)]

def lowerCheck (n k : ℕ) (ps : List Point) : Bool :=
  let atOrigin := ps.filter (inside n origin)
  search n k ps 22 outerX &&
    (search n k ps 22 outerY &&
      (search n k atOrigin 22 sideX && search n k atOrigin 22 sideY))

lemma lowerCheck_sound {n k : ℕ} {ps : List Point} {x y : ℝ}
    (h : lowerCheck n k ps = true) (hb : whole.Mem x y) : HasPoints n k ps x y := by
  simp only [lowerCheck, Bool.and_eq_true] at h
  obtain ⟨hX, hY, hSX, hSY⟩ := h
  obtain ⟨hx0, hx1, hy0, hy1⟩ := whole_coords hb
  by_cases hx : 64 ≤ x
  · apply search_sound n k ps 22 outerX hX
    norm_num [Box.Mem, outerX] <;> exact ⟨hx, hx1, hy0, hy1⟩
  · by_cases hy : 64 ≤ y
    · apply search_sound n k ps 22 outerY hY
      norm_num [Box.Mem, outerY] <;> exact ⟨hx0, (lt_of_not_ge hx).le, hy, hy1⟩
    · rcases le_total y x with hxy | hyx
      · obtain ⟨t, v, ht0, ht1, hv0, hv1, hxt, hyt⟩ :=
          scale_to_side hy0 hxy (lt_of_not_ge hx).le
        have hs : sideX.Mem 64 v := by simp [Box.Mem, sideX, hv0, hv1]
        have hg := search_sound n k (ps.filter (inside n origin)) 22 sideX hSX hs
        rw [hxt, hyt]
        exact points_scale ht0 ht1 hg
      · obtain ⟨t, v, ht0, ht1, hv0, hv1, hyt, hxt⟩ :=
          scale_to_side hx0 hyx (lt_of_not_ge hy).le
        have hs : sideY.Mem v 64 := by simp [Box.Mem, sideY, hv0, hv1]
        have hg := search_sound n k (ps.filter (inside n origin)) 22 sideY hSY hs
        rw [hxt, hyt]
        exact points_scale ht0 ht1 hg

lemma scaled_lower {n m base : ℕ} (hn : n ≤ 40) (hbase : (core n).length = base)
    (hcheck : lowerCheck n (m - base) (candidates n) = true)
    {x y : ℝ} (hb : whole.Mem x y) :
    m ≤ coveredCount n (x / 4096, y / 4096) := by
  obtain ⟨l, hl, hs, hp⟩ := lowerCheck_sound hcheck hb
  have hcore : (core n).Nodup := List.Nodup.filter _ grid_nodup
  have hcand : (candidates n).Nodup := List.Nodup.filter _ grid_nodup
  have hnd : (core n ++ l).Nodup := by
    refine List.nodup_append.mpr ⟨hcore, hs.nodup hcand, ?_⟩
    intro p hp' q hq he
    subst q
    have ha : inside n whole p = true := (List.mem_filter.mp hp').2
    have hh : (!(inside n whole p) &&
        decide (nearAxis p.1 ^ 2 + nearAxis p.2 ^ 2 ≤ (2048 * (n : ℤ)) ^ 2)) = true :=
      (List.mem_filter.mp (hs.subset hq)).2
    simp [ha] at hh
  obtain ⟨hx, hX, hy, hY⟩ := whole_coords hb
  have hfinite : (disk n (x / 4096, y / 4096)).Finite := by
    apply grid.toFinset.finite_toSet.subset
    intro p h
    change p ∈ grid.toFinset
    exact List.mem_toFinset.mpr (disk_mem_grid hn
      (by linarith only [hx]) (by linarith only [hX])
      (by linarith only [hy]) (by linarith only [hY]) h)
  have hsub : (↑(core n ++ l).toFinset : Set Point) ⊆ disk n (x / 4096, y / 4096) := by
    intro p h
    change p ∈ (core n ++ l).toFinset at h
    apply (hits_iff n x y p).mp
    rcases List.mem_append.mp (List.mem_toFinset.mp h) with hc | hc
    · exact inside_sound (List.mem_filter.mp hc).2 hb
    · exact hp p hc
  have hle := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_append, hbase] at hle
  change m ≤ (disk n (x / 4096, y / 4096)).ncard
  omega

lemma global_lower {n m base : ℕ} (hn : n ≤ 40) (hbase : (core n).length = base)
    (hcheck : lowerCheck n (m - base) (candidates n) = true) (c : ℝ × ℝ) :
    m ≤ coveredCount n c := by
  obtain ⟨kx, fx, hx0, hx1⟩ := normalize_axis c.1
  obtain ⟨ky, fy, hy0, hy1⟩ := normalize_axis c.2
  let x := axisReal kx fx c.1
  let y := axisReal ky fy c.2
  change 0 ≤ x at hx0
  change x ≤ 1 / 2 at hx1
  change 0 ≤ y at hy0
  change y ≤ 1 / 2 at hy1
  have hb : whole.Mem (4096 * x) (4096 * y) := by
    norm_num [Box.Mem, whole] <;> exact
      ⟨by linarith only [hx0], by linarith only [hx1],
        by linarith only [hy0], by linarith only [hy1]⟩
  have ex : 4096 * x / 4096 = x := by ring
  have ey : 4096 * y / 4096 = y := by ring
  calc
    m ≤ coveredCount n (x, y) := by
      simpa only [ex, ey] using scaled_lower hn hbase hcheck hb
    _ = coveredCount n c := (change_center n c kx ky fx fy).symm

def pointCount (n u v : ℕ) : ℕ :=
  (grid.filter (inside n ⟨u, u, v, v⟩)).length

lemma pointCount_eq {n u v : ℕ} (hn : n ≤ 40) (hu : u ≤ 2048) (hv : v ≤ 2048) :
    coveredCount n ((u : ℝ) / 4096, (v : ℝ) / 4096) = pointCount n u v := by
  have hu' : (u : ℝ) ≤ 2048 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 2048 := by exact_mod_cast hv
  let l := grid.filter (inside n ⟨u, u, v, v⟩)
  have hnd : l.Nodup := List.Nodup.filter _ grid_nodup
  have he : disk n ((u : ℝ) / 4096, (v : ℝ) / 4096) = (↑l.toFinset : Set Point) := by
    apply Set.ext
    intro p
    change p ∈ disk n ((u : ℝ) / 4096, (v : ℝ) / 4096) ↔ p ∈ l.toFinset
    rw [List.mem_toFinset]
    change p ∈ disk n ((u : ℝ) / 4096, (v : ℝ) / 4096) ↔
      p ∈ grid.filter (inside n ⟨u, u, v, v⟩)
    rw [List.mem_filter]
    have hp := (inside_point_iff n u v p).trans (hits_iff n (u : ℝ) (v : ℝ) p)
    exact ⟨fun h => ⟨disk_mem_grid hn (by positivity) (by linarith only [hu'])
      (by positivity) (by linarith only [hv']) h, hp.mpr h⟩, fun h => hp.mp h.2⟩
  change (disk n ((u : ℝ) / 4096, (v : ℝ) / 4096)).ncard = l.length
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

structure Row where
  value : ℕ
  base : ℕ
  x : ℕ
  y : ℕ

def row : ℕ → Row
  | 0 => ⟨332, 322, 2016, 2012⟩
  | 1 => ⟨374, 357, 4, 0⟩
  | 2 => ⟨408, 390, 2020, 2016⟩
  | 3 => ⟨438, 424, 4, 0⟩
  | 4 => ⟨484, 465, 2012, 2012⟩
  | 5 => ⟨522, 504, 4, 0⟩
  | 6 => ⟨560, 545, 2024, 2020⟩
  | 7 => ⟨608, 585, 512, 0⟩
  | 8 => ⟨648, 628, 2016, 2016⟩
  | 9 => ⟨698, 675, 1982, 0⟩
  | 10 => ⟨740, 719, 2024, 2024⟩
  | 11 => ⟨794, 770, 4, 0⟩
  | 12 => ⟨846, 819, 2048, 512⟩
  | 13 => ⟨894, 872, 4, 0⟩
  | 14 => ⟨952, 928, 2024, 2024⟩
  | 15 => ⟨1006, 977, 4, 0⟩
  | 16 => ⟨1060, 1036, 2032, 2028⟩
  | 17 => ⟨1124, 1090, 340, 0⟩
  | 18 => ⟨1184, 1155, 2024, 2024⟩
  | 19 => ⟨1248, 1216, 1496, 0⟩
  | _ => ⟨0, 0, 0, 0⟩

def Verified (n : ℕ) (r : Row) : Prop :=
  r.x ≤ 2048 ∧ r.y ≤ 2048 ∧ (core n).length = r.base ∧
    lowerCheck n (r.value - r.base) (candidates n) = true ∧
    pointCount n r.x r.y = r.value

lemma verified_value {n : ℕ} {r : Row} (hn : n ≤ 40) (h : Verified n r) :
    a n = r.value := by
  obtain ⟨hx, hy, hb, hl, hu⟩ := h
  apply le_antisymm
  · change sInf (Set.range (coveredCount n)) ≤ r.value
    apply Nat.sInf_le
    exact ⟨((r.x : ℝ) / 4096, (r.y : ℝ) / 4096), (pointCount_eq hn hx hy).trans hu⟩
  · have hne : (Set.range (coveredCount n)).Nonempty :=
      ⟨coveredCount n (0, 0), ⟨(0, 0), rfl⟩⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    change coveredCount n c = a n at hc
    rw [← hc]
    exact global_lower hn hb hl c

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma checked_rows (i : Fin 20) : Verified (21 + i.val) (row i.val) := by
  fin_cases i <;> unfold Verified <;> decide +kernel

lemma value_at (i : Fin 20) : a (21 + i.val) = (row i.val).value := by
  have hi : i.val < 20 := i.isLt
  exact verified_value (by omega) (checked_rows i)

end A123689Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a123689.main := by
  calc
    (List.range 20).map (fun i => a (21 + i)) =
        (List.range 20).map (fun i => (A123689Proof.row i).value) := by
      apply List.map_congr_left
      intro i hi
      exact A123689Proof.value_at ⟨i, List.mem_range.mp hi⟩
    _ = [332, 374, 408, 438, 484, 522, 560, 608, 648, 698,
        740, 794, 846, 894, 952, 1006, 1060, 1124, 1184, 1248] := by decide
