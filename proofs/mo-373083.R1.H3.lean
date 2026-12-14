import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H3: hypothesis H3 of reduction mo-373083.R1
-- Credit: @dr-jun
-- H3 := ∀ (m : ℕ), 3 ≤ m → ∀ (x y : PolygonFace m), x < y →     let r := polyRank y - polyRank x     let κ := eulerKernel (@polyRank m)     (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),         κ x z * barInv polyRank κ z y) = -κ x y - barInv polyRank κ x y ∧     κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =       X ^ r - 1 + (if r = 3 then C ((m : ℤ) - 3) * (X ^ 2 - X) else 0)

section Helpers

open Polynomial OMA.S_mo_373083
open scoped BigOperators Classical

private lemma revPoly_sub_one_one : revPoly 1 (X - 1 : Polynomial ℤ) = 1 - X := by
  have hx : (X - 1 : Polynomial ℤ) = X - C 1 := by simp
  rw [hx, revPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X, coeff_one]
  ring

private lemma revPoly_sub_one_two : revPoly 2 ((X - 1 : Polynomial ℤ) ^ 2) = (1 - X) ^ 2 := by
  have hx : (X - 1 : Polynomial ℤ) ^ 2 = X ^ 2 - C 2 * X + C 1 := by simp; ring
  rw [hx, revPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X_pow, coeff_X, coeff_one]
  ring

private lemma revPoly_sub_one_three : revPoly 3 ((X - 1 : Polynomial ℤ) ^ 3) = (1 - X) ^ 3 := by
  have hx : (X - 1 : Polynomial ℤ) ^ 3 = X ^ 3 - C 3 * X ^ 2 + C 3 * X - C 1 := by simp; ring
  rw [hx, revPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [coeff_X_pow, coeff_X, coeff_one]
  ring

private lemma c_sub_three (m : ℕ) :
    (C ((m : ℤ) - 3) : Polynomial ℤ) = (m : Polynomial ℤ) - 3 := by
  rw [map_sub, map_natCast]
  simp

private lemma polyRank_lt {m : ℕ} {x y : PolygonFace m} (h : x < y) :
    polyRank x < polyRank y := by
  have hle : polyLE x y := h.le
  have hne : x ≠ y := h.ne
  cases x <;> cases y <;> simp_all [polyLE, polyRank]

private lemma filter_empty_of_rank {m : ℕ} {x y : PolygonFace m}
    (h : polyRank y ≤ polyRank x + 1) :
    Finset.univ.filter (fun z => x < z ∧ z < y) = ∅ := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro hx hy
  have h1 := polyRank_lt hx
  have h2 := polyRank_lt hy
  omega

private lemma prev_mod_succ {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    ((i + m - 1) % m + 1) % m = i := by
  by_cases h0 : i = 0
  · subst h0
    have h1 : (0 + m - 1) % m = m - 1 := by
      rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : (i + m - 1) % m = i - 1 := by
      rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

private lemma prev_mod_ne {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    (i + m - 1) % m ≠ i := by
  by_cases h0 : i = 0
  · subst h0
    rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

private lemma succ_mod_ne {m j : ℕ} (hm : 2 ≤ m) (hj : j < m) :
    (j + 1) % m ≠ j := by
  by_cases hj1 : j + 1 < m
  · rw [Nat.mod_eq_of_lt hj1]; omega
  · rw [show j + 1 = m by omega, Nat.mod_self]; omega

private lemma eq_prev_mod {m k i : ℕ} (hm : 2 ≤ m) (hk : k < m)
    (h : (k + 1) % m = i) : k = (i + m - 1) % m := by
  by_cases hk1 : k + 1 < m
  · rw [Nat.mod_eq_of_lt hk1] at h
    subst h
    rw [show k + 1 + m - 1 = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · rw [show k + 1 = m by omega, Nat.mod_self] at h
    subst h
    rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma vert_ne_succ {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    PolygonFace.vert j ≠ PolygonFace.vert ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  intro h
  injection h with hf
  exact succ_mod_ne (by omega) j.isLt (congrArg Fin.val hf).symm

private lemma filter_bot_edge {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    Finset.univ.filter (fun z => PolygonFace.bot < z ∧ z < .edge j) =
      {.vert j, .vert ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hle : polyLE z (.edge j) := hz2.le
    cases z with
    | bot => exact absurd rfl hz1.ne
    | edge k =>
      simp only [polyLE] at hle
      subst hle
      exact absurd rfl hz2.ne
    | top => simp [polyLE] at hle
    | vert k =>
      simp only [polyLE] at hle
      rcases hle with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (congrArg PolygonFace.vert (Fin.ext hk))
  · rintro (rfl | rfl)
    · exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
        lt_of_le_of_ne (show polyLE (.vert j) (.edge j) from Or.inl rfl) (by intro h; cases h)⟩
    · exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
        lt_of_le_of_ne (show polyLE (.vert ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
          (.edge j) from Or.inr rfl) (by intro h; cases h)⟩

private lemma edge_ne_prev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    PolygonFace.edge i ≠ PolygonFace.edge ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  intro h
  injection h with hf
  exact prev_mod_ne (by omega) i.isLt (congrArg Fin.val hf).symm

private lemma filter_vert_top {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    Finset.univ.filter (fun z => PolygonFace.vert i < z ∧ z < .top) =
      {.edge i, .edge ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
  have hm2 : 2 ≤ m := by omega
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hle : polyLE (.vert i) z := hz1.le
    cases z with
    | bot => simp [polyLE] at hle
    | vert k =>
      simp only [polyLE] at hle
      subst hle
      exact absurd rfl hz1.ne
    | top => exact absurd rfl hz2.ne
    | edge k =>
      simp only [polyLE] at hle
      rcases hle with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (congrArg PolygonFace.edge (Fin.ext (eq_prev_mod hm2 k.isLt hk.symm)))
  · rintro (rfl | rfl)
    · exact ⟨lt_of_le_of_ne (show polyLE (.vert i) (.edge i) from Or.inl rfl) (by intro h; cases h),
        lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩
    · exact ⟨lt_of_le_of_ne
        (show polyLE (.vert i) (.edge ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
          from Or.inr (prev_mod_succ hm2 i.isLt).symm)
        (by intro h; cases h),
        lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩

private lemma sum_bot_top {m : ℕ} (g : PolygonFace m → Polynomial ℤ) (v e : Polynomial ℤ)
    (hv : ∀ i, g (.vert i) = v) (he : ∀ j, g (.edge j) = e) :
    (∑ z ∈ Finset.univ.filter (fun z => PolygonFace.bot < z ∧ z < .top), g z) =
      (m : Polynomial ℤ) * v + (m : Polynomial ℤ) * e := by
  let Sv : Finset (PolygonFace m) := Finset.univ.image PolygonFace.vert
  let Se : Finset (PolygonFace m) := Finset.univ.image PolygonFace.edge
  have hfilter : Finset.univ.filter (fun z : PolygonFace m => PolygonFace.bot < z ∧ z < .top) =
      Sv ∪ Se := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sv, Se,
      Finset.mem_image]
    cases z with
    | bot =>
      constructor
      · intro h; exact absurd h.1 (lt_irrefl _)
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
    | top =>
      constructor
      · intro h; exact absurd h.2 (lt_irrefl _)
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
    | vert i =>
      constructor
      · intro _; exact Or.inl ⟨i, rfl⟩
      · intro _
        exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
          lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩
    | edge j =>
      constructor
      · intro _; exact Or.inr ⟨j, rfl⟩
      · intro _
        exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
          lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩
  have hdisj : Disjoint Sv Se := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Sv, Se, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
    rcases hz1 with ⟨i, hi⟩
    rcases hz2 with ⟨j, hj⟩
    rw [← hi] at hj
    cases hj
  have hinjv : Function.Injective (PolygonFace.vert : Fin m → PolygonFace m) := by
    intro a b h; cases h; rfl
  have hinje : Function.Injective (PolygonFace.edge : Fin m → PolygonFace m) := by
    intro a b h; cases h; rfl
  rw [hfilter, Finset.sum_union hdisj]
  have hsv : (∑ z ∈ Sv, g z) = (m : Polynomial ℤ) * v := by
    rw [Finset.sum_image (fun a _ b _ h => hinjv h)]
    simp [hv, nsmul_eq_mul]
  have hse : (∑ z ∈ Se, g z) = (m : Polynomial ℤ) * e := by
    rw [Finset.sum_image (fun a _ b _ h => hinje h)]
    simp [he, nsmul_eq_mul]
  rw [hsv, hse]

end Helpers

section Solution

open Polynomial OMA.S_mo_373083
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_mo_373083_R1.H3 := by
  intro m hm x y hxy
  dsimp only
  have hle : polyLE x y := hxy.le
  have hne : x ≠ y := hxy.ne
  cases x with
  | bot =>
    cases y with
    | bot => exact absurd rfl hne
    | vert i =>
      rw [filter_empty_of_rank (by simp [polyRank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (polyRank (PolygonFace.vert i) - polyRank PolygonFace.bot = 3) by
        simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.sub_zero, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
    | edge j =>
      rw [filter_bot_edge hm j, Finset.sum_pair (vert_ne_succ hm j),
        Finset.sum_pair (vert_ne_succ hm j)]
      rw [if_neg (show ¬ (polyRank (PolygonFace.edge j) - polyRank PolygonFace.bot = 3) by
        simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.sub_zero, Nat.reduceSub, pow_one,
        revPoly_sub_one_one, revPoly_sub_one_two, add_zero]
      constructor <;> ring
    | top =>
      have hs1 := sum_bot_top (m := m)
        (fun z => eulerKernel polyRank .bot z * barInv polyRank (eulerKernel polyRank) z .top)
        ((X - 1) * (1 - X) ^ 2) ((X - 1) ^ 2 * (1 - X))
        (fun i => by simp [eulerKernel, barInv, polyRank, revPoly_sub_one_two])
        (fun j => by simp [eulerKernel, barInv, polyRank, revPoly_sub_one_one])
      have hs2 := sum_bot_top (m := m) (fun z => eulerKernel polyRank .bot z)
        (X - 1) ((X - 1) ^ 2)
        (fun i => by simp [eulerKernel, polyRank])
        (fun j => by simp [eulerKernel, polyRank])
      rw [hs1, hs2]
      rw [if_pos (show polyRank (PolygonFace.top : PolygonFace m) - polyRank PolygonFace.bot = 3 by
        simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.sub_zero, revPoly_sub_one_three, c_sub_three]
      constructor <;> ring
  | vert i =>
    cases y with
    | bot => simp [polyLE] at hle
    | vert k =>
      simp only [polyLE] at hle
      subst hle
      exact absurd rfl hne
    | edge j =>
      rw [filter_empty_of_rank (by simp [polyRank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (polyRank (PolygonFace.edge j) - polyRank (PolygonFace.vert i) = 3) by
        simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.reduceSub, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
    | top =>
      rw [filter_vert_top hm i, Finset.sum_pair (edge_ne_prev hm i),
        Finset.sum_pair (edge_ne_prev hm i)]
      rw [if_neg (show ¬ (polyRank (PolygonFace.top : PolygonFace m) -
        polyRank (PolygonFace.vert i) = 3) by simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.reduceSub, pow_one,
        revPoly_sub_one_one, revPoly_sub_one_two, add_zero]
      constructor <;> ring
  | edge j =>
    cases y with
    | bot => simp [polyLE] at hle
    | vert i => simp [polyLE] at hle
    | edge k =>
      simp only [polyLE] at hle
      subst hle
      exact absurd rfl hne
    | top =>
      rw [filter_empty_of_rank (by simp [polyRank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (polyRank (PolygonFace.top : PolygonFace m) -
        polyRank (PolygonFace.edge j) = 3) by simp [polyRank])]
      simp only [eulerKernel, barInv, polyRank, Nat.reduceSub, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
  | top =>
    cases y with
    | bot => simp [polyLE] at hle
    | vert i => simp [polyLE] at hle
    | edge j => simp [polyLE] at hle
    | top => exact absurd rfl hne

end Solution
