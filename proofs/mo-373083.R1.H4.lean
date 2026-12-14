import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H4: hypothesis H4 of reduction mo-373083.R1
-- Credit: @dr-jun
-- H4 := ∀ (m : ℕ), 3 ≤ m → ∀ (x y : UniformMatroid3 m), x < y →     let r := u3Rank y - u3Rank x     let κ := charKernelU3 m     (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),         κ x z * barInv u3Rank κ z y) = -κ x y - barInv u3Rank κ x y ∧     κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =       X ^ r - 1 + (if r = 3 then C (((m.choose 2 : ℕ) : ℤ) - m) * (X ^ 2 - X) else 0)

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

private lemma revPoly_atom_top (m : ℕ) :
    revPoly 2 ((X - 1 : Polynomial ℤ) * (X - C ((m : ℤ) - 2))) =
      1 - ((m : Polynomial ℤ) - 1) * X + ((m : Polynomial ℤ) - 2) * X ^ 2 := by
  have hx : (X - 1 : Polynomial ℤ) * (X - C ((m : ℤ) - 2)) =
      X ^ 2 - C ((m : ℤ) - 1) * X + C ((m : ℤ) - 2) := by
    simp only [map_sub, map_natCast, map_one, map_ofNat]
    ring
  rw [hx, revPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X_pow, coeff_X, coeff_one]
  ring

private lemma revPoly_bot_top (m : ℕ) :
    revPoly 3 (X ^ 3 - C (m : ℤ) * X ^ 2 + C ((m.choose 2 : ℕ) : ℤ) * X -
        C (((m.choose 2 : ℕ) : ℤ) - (m : ℤ) + 1)) =
      1 - (m : Polynomial ℤ) * X + (m.choose 2 : Polynomial ℤ) * X ^ 2 -
        ((m.choose 2 : Polynomial ℤ) - (m : Polynomial ℤ) + 1) * X ^ 3 := by
  rw [revPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [coeff_X_pow, coeff_X, coeff_one]
  ring

private lemma c_sub_two (m : ℕ) :
    (C ((m : ℤ) - 2) : Polynomial ℤ) = (m : Polynomial ℤ) - 2 := by
  simp only [map_sub, map_natCast, map_ofNat]

private lemma c_bot_top_const (m : ℕ) :
    (C (((m.choose 2 : ℕ) : ℤ) - (m : ℤ) + 1) : Polynomial ℤ) =
      (m.choose 2 : Polynomial ℤ) - (m : Polynomial ℤ) + 1 := by
  simp only [map_add, map_sub, map_natCast, map_one]

private lemma c_choose_sub_m (m : ℕ) :
    (C (((m.choose 2 : ℕ) : ℤ) - m) : Polynomial ℤ) =
      (m.choose 2 : Polynomial ℤ) - (m : Polynomial ℤ) := by
  simp only [map_sub, map_natCast]

private lemma c_nat (k : ℕ) : (C (k : ℤ) : Polynomial ℤ) = (k : Polynomial ℤ) :=
  map_natCast C k

private lemma m_sq_eq (m : ℕ) (hm : 1 ≤ m) :
    (m : Polynomial ℤ) ^ 2 = 2 * (m.choose 2 : Polynomial ℤ) + (m : Polynomial ℤ) := by
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (m - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨m * k, ?_⟩
      rw [show m - 1 = 2 * k by omega]
      ring
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel hdvd]
  have hc := congrArg (Nat.cast : ℕ → Polynomial ℤ) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] at hc
  calc
    (m : Polynomial ℤ) ^ 2 = (m : Polynomial ℤ) * ((m : Polynomial ℤ) - 1) + (m : Polynomial ℤ) := by
      ring
    _ = 2 * (m.choose 2 : Polynomial ℤ) + (m : Polynomial ℤ) := by rw [← hc]

private lemma u3Rank_lt {m : ℕ} {x y : UniformMatroid3 m} (h : x < y) :
    u3Rank x < u3Rank y := by
  have hle : u3LE x y := h.le
  have hne : x ≠ y := h.ne
  cases x <;> cases y <;> simp_all [u3LE, u3Rank]

private lemma filter_empty_of_rank {m : ℕ} {x y : UniformMatroid3 m}
    (h : u3Rank y ≤ u3Rank x + 1) :
    Finset.univ.filter (fun z => x < z ∧ z < y) = ∅ := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro hx hy
  have h1 := u3Rank_lt hx
  have h2 := u3Rank_lt hy
  omega

private lemma atom_ne_of_lt {m : ℕ} (p : { p : Fin m × Fin m // p.1 < p.2 }) :
    UniformMatroid3.atom p.val.1 ≠ UniformMatroid3.atom p.val.2 := by
  intro h
  injection h with hf
  exact p.property.ne hf

private lemma filter_bot_line {m : ℕ} (p : { p : Fin m × Fin m // p.1 < p.2 }) :
    Finset.univ.filter (fun z => UniformMatroid3.bot < z ∧ z < .line p) =
      {.atom p.val.1, .atom p.val.2} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hle : u3LE z (.line p) := hz2.le
    cases z with
    | bot => exact absurd rfl hz1.ne
    | line q =>
      simp only [u3LE] at hle
      subst hle
      exact absurd rfl hz2.ne
    | top => simp [u3LE] at hle
    | atom k =>
      simp only [u3LE] at hle
      rcases hle with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
        lt_of_le_of_ne (show u3LE (.atom p.val.1) (.line p) from Or.inl rfl)
          (by intro h; cases h)⟩
    · exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
        lt_of_le_of_ne (show u3LE (.atom p.val.2) (.line p) from Or.inr rfl)
          (by intro h; cases h)⟩

private def atomLine {m : ℕ} (i : Fin m) (j : { k : Fin m // k ≠ i }) : UniformMatroid3 m :=
  if h : i < j.val then UniformMatroid3.line ⟨(i, j.val), h⟩
  else UniformMatroid3.line ⟨(j.val, i), lt_of_le_of_ne (le_of_not_gt h) j.property⟩

private lemma atomLine_inj {m : ℕ} (i : Fin m) : Function.Injective (atomLine i) := by
  intro a b hab
  simp only [atomLine] at hab
  by_cases ha : i < a.val <;> by_cases hb : i < b.val
  · simp only [dif_pos ha, dif_pos hb] at hab
    injection hab with hp
    exact Subtype.ext (congrArg (fun x => x.val.2) hp)
  · simp only [dif_pos ha, dif_neg hb] at hab
    injection hab with hp
    exact absurd (congrArg (fun x => x.val.1) hp) b.property.symm
  · simp only [dif_neg ha, dif_pos hb] at hab
    injection hab with hp
    exact absurd (congrArg (fun x => x.val.1) hp) a.property
  · simp only [dif_neg ha, dif_neg hb] at hab
    injection hab with hp
    exact Subtype.ext (congrArg (fun x => x.val.1) hp)

private lemma filter_atom_top_eq {m : ℕ} (i : Fin m) :
    Finset.univ.filter (fun z : UniformMatroid3 m => UniformMatroid3.atom i < z ∧ z < .top) =
      Finset.univ.image (atomLine i) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hle : u3LE (.atom i) z := hz1.le
    cases z with
    | bot => simp [u3LE] at hle
    | atom k =>
      simp only [u3LE] at hle
      subst hle
      exact absurd rfl hz1.ne
    | top => exact absurd rfl hz2.ne
    | line p =>
      simp only [u3LE] at hle
      rcases hle with h1 | h2
      · have hne : p.val.2 ≠ i := by rw [h1]; exact p.property.ne.symm
        refine ⟨⟨p.val.2, hne⟩, ?_⟩
        have hlt : i < p.val.2 := by rw [h1]; exact p.property
        simp only [atomLine, dif_pos hlt]
        apply congrArg UniformMatroid3.line
        exact Subtype.ext (Prod.ext h1 rfl)
      · have hne : p.val.1 ≠ i := by rw [h2]; exact p.property.ne
        refine ⟨⟨p.val.1, hne⟩, ?_⟩
        have hlt : ¬ i < p.val.1 := by rw [h2]; exact not_lt_of_gt p.property
        simp only [atomLine, dif_neg hlt]
        apply congrArg UniformMatroid3.line
        exact Subtype.ext (Prod.ext rfl h2)
  · rintro ⟨j, rfl⟩
    by_cases h : i < j.val
    · simp only [atomLine, dif_pos h]
      exact ⟨lt_of_le_of_ne (show u3LE (.atom i) (.line ⟨(i, j.val), h⟩) from Or.inl rfl)
        (by intro e; cases e), lt_of_le_of_ne (by trivial) (by intro e; cases e)⟩
    · simp only [atomLine, dif_neg h]
      exact ⟨lt_of_le_of_ne
        (show u3LE (.atom i)
          (.line ⟨(j.val, i), lt_of_le_of_ne (le_of_not_gt h) j.property⟩) from Or.inr rfl)
        (by intro e; cases e), lt_of_le_of_ne (by trivial) (by intro e; cases e)⟩

private lemma sum_atom_top {m : ℕ} (hm : 3 ≤ m) (i : Fin m)
    (g : UniformMatroid3 m → Polynomial ℤ) (v : Polynomial ℤ)
    (hv : ∀ p, g (.line p) = v) :
    (∑ z ∈ Finset.univ.filter (fun z => UniformMatroid3.atom i < z ∧ z < .top), g z) =
      ((m : Polynomial ℤ) - 1) * v := by
  rw [filter_atom_top_eq i, Finset.sum_image (fun a _ b _ h => atomLine_inj i h)]
  have hval : ∀ j : { k : Fin m // k ≠ i }, g (atomLine i j) = v := by
    intro j
    by_cases h : i < j.val
    · simp only [atomLine, dif_pos h, hv]
    · simp only [atomLine, dif_neg h, hv]
  have hcard1 : Fintype.card { k : Fin m // k = i } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun y => Subtype.ext y.property⟩
  have hcard : Fintype.card { k : Fin m // k ≠ i } = m - 1 := by
    change Fintype.card { k : Fin m // ¬ (k = i) } = m - 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard1]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

private lemma sum_bot_top {m : ℕ} (g : UniformMatroid3 m → Polynomial ℤ) (a l : Polynomial ℤ)
    (ha : ∀ i, g (.atom i) = a) (hl : ∀ p, g (.line p) = l) :
    (∑ z ∈ Finset.univ.filter (fun z => UniformMatroid3.bot < z ∧ z < .top), g z) =
      (m : Polynomial ℤ) * a + (m.choose 2 : Polynomial ℤ) * l := by
  let Sa : Finset (UniformMatroid3 m) := Finset.univ.image UniformMatroid3.atom
  let Sl : Finset (UniformMatroid3 m) := Finset.univ.image UniformMatroid3.line
  have hfilter : Finset.univ.filter (fun z : UniformMatroid3 m => UniformMatroid3.bot < z ∧ z < .top) =
      Sa ∪ Sl := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sa, Sl,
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
    | atom i =>
      constructor
      · intro _; exact Or.inl ⟨i, rfl⟩
      · intro _
        exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
          lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩
    | line p =>
      constructor
      · intro _; exact Or.inr ⟨p, rfl⟩
      · intro _
        exact ⟨lt_of_le_of_ne (by trivial) (by intro h; cases h),
          lt_of_le_of_ne (by trivial) (by intro h; cases h)⟩
  have hdisj : Disjoint Sa Sl := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Sa, Sl, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
    rcases hz1 with ⟨i, hi⟩
    rcases hz2 with ⟨p, hp⟩
    rw [← hi] at hp
    cases hp
  have hinja : Function.Injective (UniformMatroid3.atom : Fin m → UniformMatroid3 m) := by
    intro u v h; cases h; rfl
  have hinjl : Function.Injective
      (UniformMatroid3.line : { p : Fin m × Fin m // p.1 < p.2 } → UniformMatroid3 m) := by
    intro u v h; cases h; rfl
  have hcardl : Fintype.card { p : Fin m × Fin m // p.1 < p.2 } = m.choose 2 := by
    rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_product_filter_lt,
      Finset.card_univ, Fintype.card_fin]
  rw [hfilter, Finset.sum_union hdisj]
  have hsa : (∑ z ∈ Sa, g z) = (m : Polynomial ℤ) * a := by
    rw [Finset.sum_image (fun u _ v _ h => hinja h)]
    simp [ha, nsmul_eq_mul]
  have hsl : (∑ z ∈ Sl, g z) = (m.choose 2 : Polynomial ℤ) * l := by
    rw [Finset.sum_image (fun u _ v _ h => hinjl h)]
    simp [hl, nsmul_eq_mul, hcardl]
  rw [hsa, hsl]

end Helpers

section Solution

open Polynomial OMA.S_mo_373083
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_mo_373083_R1.H4 := by
  intro m hm x y hxy
  dsimp only
  have hle : u3LE x y := hxy.le
  have hne : x ≠ y := hxy.ne
  cases x with
  | bot =>
    cases y with
    | bot => exact absurd rfl hne
    | atom i =>
      rw [filter_empty_of_rank (by simp [u3Rank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (u3Rank (UniformMatroid3.atom i) - u3Rank UniformMatroid3.bot = 3) by
        simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.sub_zero, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
    | line p =>
      rw [filter_bot_line p, Finset.sum_pair (atom_ne_of_lt p),
        Finset.sum_pair (atom_ne_of_lt p)]
      rw [if_neg (show ¬ (u3Rank (UniformMatroid3.line p) - u3Rank UniformMatroid3.bot = 3) by
        simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.sub_zero, Nat.reduceSub,
        revPoly_sub_one_one, revPoly_sub_one_two, add_zero]
      constructor <;> ring
    | top =>
      have hs1 := sum_bot_top (m := m)
        (fun z => charKernelU3 m .bot z * barInv u3Rank (charKernelU3 m) z .top)
        ((X - 1) * (1 - ((m : Polynomial ℤ) - 1) * X + ((m : Polynomial ℤ) - 2) * X ^ 2))
        ((X - 1) ^ 2 * (1 - X))
        (fun i => by
          simp only [charKernelU3, barInv, u3Rank, Nat.reduceSub]
          rw [revPoly_atom_top])
        (fun p => by
          simp only [charKernelU3, barInv, u3Rank, Nat.reduceSub]
          rw [revPoly_sub_one_one])
      have hs2 := sum_bot_top (m := m) (fun z => charKernelU3 m .bot z)
        (X - 1) ((X - 1) ^ 2)
        (fun i => by simp [charKernelU3])
        (fun p => by simp [charKernelU3])
      rw [hs1, hs2]
      rw [if_pos (show u3Rank (UniformMatroid3.top : UniformMatroid3 m) -
        u3Rank UniformMatroid3.bot = 3 by simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.sub_zero]
      rw [revPoly_bot_top]
      simp only [c_nat, c_bot_top_const, c_choose_sub_m]
      constructor
      · have hsq := m_sq_eq m (by omega)
        calc
          (m : Polynomial ℤ) *
              ((X - 1) * (1 - ((m : Polynomial ℤ) - 1) * X + ((m : Polynomial ℤ) - 2) * X ^ 2)) +
            (m.choose 2 : Polynomial ℤ) * ((X - 1) ^ 2 * (1 - X))
              = (m : Polynomial ℤ) ^ 2 * (X ^ 3 - 2 * X ^ 2 + X) +
                  ((m : Polynomial ℤ) * (-2 * X ^ 3 + 3 * X ^ 2 - 1) +
                    (m.choose 2 : Polynomial ℤ) * (-X ^ 3 + 3 * X ^ 2 - 3 * X + 1)) := by ring
          _ = (2 * (m.choose 2 : Polynomial ℤ) + (m : Polynomial ℤ)) * (X ^ 3 - 2 * X ^ 2 + X) +
                  ((m : Polynomial ℤ) * (-2 * X ^ 3 + 3 * X ^ 2 - 1) +
                    (m.choose 2 : Polynomial ℤ) * (-X ^ 3 + 3 * X ^ 2 - 3 * X + 1)) := by
              rw [hsq]
          _ = -(X ^ 3 - (m : Polynomial ℤ) * X ^ 2 + (m.choose 2 : Polynomial ℤ) * X -
                  ((m.choose 2 : Polynomial ℤ) - (m : Polynomial ℤ) + 1)) -
                (1 - (m : Polynomial ℤ) * X + (m.choose 2 : Polynomial ℤ) * X ^ 2 -
                  ((m.choose 2 : Polynomial ℤ) - (m : Polynomial ℤ) + 1) * X ^ 3) := by ring
      · ring
  | atom i =>
    cases y with
    | bot => simp [u3LE] at hle
    | atom k =>
      simp only [u3LE] at hle
      subst hle
      exact absurd rfl hne
    | line p =>
      rw [filter_empty_of_rank (by simp [u3Rank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (u3Rank (UniformMatroid3.line p) - u3Rank (UniformMatroid3.atom i) = 3) by
        simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.reduceSub, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
    | top =>
      have hs1 := sum_atom_top hm i
        (fun z => charKernelU3 m (.atom i) z * barInv u3Rank (charKernelU3 m) z .top)
        ((X - 1) * (1 - X))
        (fun p => by simp [charKernelU3, barInv, u3Rank, revPoly_sub_one_one])
      have hs2 := sum_atom_top hm i (fun z => charKernelU3 m (.atom i) z) (X - 1)
        (fun p => by simp [charKernelU3])
      rw [hs1, hs2]
      rw [if_neg (show ¬ (u3Rank (UniformMatroid3.top : UniformMatroid3 m) -
        u3Rank (UniformMatroid3.atom i) = 3) by simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.reduceSub, add_zero]
      rw [revPoly_atom_top]
      simp only [c_sub_two]
      constructor <;> ring
  | line p =>
    cases y with
    | bot => simp [u3LE] at hle
    | atom i => simp [u3LE] at hle
    | line q =>
      simp only [u3LE] at hle
      subst hle
      exact absurd rfl hne
    | top =>
      rw [filter_empty_of_rank (by simp [u3Rank]), Finset.sum_empty, Finset.sum_empty]
      rw [if_neg (show ¬ (u3Rank (UniformMatroid3.top : UniformMatroid3 m) -
        u3Rank (UniformMatroid3.line p) = 3) by simp [u3Rank])]
      simp only [charKernelU3, barInv, u3Rank, Nat.reduceSub, revPoly_sub_one_one, pow_one,
        add_zero]
      exact ⟨by ring, trivial⟩
  | top =>
    cases y with
    | bot => simp [u3LE] at hle
    | atom i => simp [u3LE] at hle
    | line p => simp [u3LE] at hle
    | top => exact absurd rfl hne

end Solution
