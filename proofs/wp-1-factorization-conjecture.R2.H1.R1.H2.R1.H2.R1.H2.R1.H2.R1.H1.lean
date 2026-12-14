import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step H1 of wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1: matching defects in two groups of alternating cycles (odd n).
-- Credit: @PandaWill
-- Proof: index both halves by A through the cross matching f; on each half enumerate the defect pairs of the two groups
-- and label the half by ZMod n so that every defect pair of a group has as midpoint the label of the vertex of that
-- group's matching edge (packing consecutive pairs of the sequence 0, 1, -1, 2, -2, ..., j, -j, whose pairs have
-- midpoints 0 and j + 1 alternately; a touched midpoint vertex is put at the end of a pair of the other group). Colour
-- each half by the rotational colouring (a, b) ↦ (a + b)/2, give the cross edge a–f a the colour a and every other
-- cross edge the colour of its group's matching edge. The defect pairs are exactly the internal edges whose colour
-- would clash with a group colour.

namespace OneFactorization.MatchingDefects

private def pathIndex (j i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 2 = 0 then 2*j+1-i/2 else (i+1)/2

private theorem pathIndex_lt (j i : ℕ) (hi : i ≤ 2*j) :
    pathIndex j i < 2*j+1 := by
  unfold pathIndex
  split
  · omega
  · split <;> omega

private theorem pathIndex_inj (j i k : ℕ) (hi : i ≤ 2*j) (hk : k ≤ 2*j)
    (h : pathIndex j i = pathIndex j k) : i = k := by
  unfold pathIndex at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

private def pathLabel (j : ℕ) (i : Fin (2*j+1)) : ZMod (2*j+1) :=
  (pathIndex j i : ℕ)

private theorem pathLabel_inj (j : ℕ) : Function.Injective (pathLabel j) := by
  intro i k h
  apply Fin.ext
  apply pathIndex_inj j i k (by omega) (by omega)
  have hv := congrArg ZMod.val h
  simpa only [pathLabel, ZMod.val_natCast_of_lt
    (pathIndex_lt j i (by omega)), ZMod.val_natCast_of_lt
    (pathIndex_lt j k (by omega))] using hv

private theorem path_odds (j k : ℕ) (h : k < j) :
    pathLabel j ⟨2*k+1, by omega⟩ + pathLabel j ⟨2*k+2, by omega⟩ = 0 := by
  have he : pathIndex j (2*k+1) + pathIndex j (2*k+2) = 2*j+1 := by
    unfold pathIndex
    split <;> split <;> (try split) <;> (try split) <;> omega
  simp only [pathLabel, ← Nat.cast_add, he, ZMod.natCast_self]

private theorem path_evens (j k : ℕ) (h : k < j) :
    pathLabel j ⟨2*k, by omega⟩ + pathLabel j ⟨2*k+1, by omega⟩ = 1 := by
  by_cases hk : k = 0
  · subst k
    norm_num [pathLabel, pathIndex]
  have he : pathIndex j (2*k) + pathIndex j (2*k+1) = (2*j+1)+1 := by
    unfold pathIndex
    split <;> split <;> (try split) <;> (try split) <;> omega
  simp only [pathLabel, ← Nat.cast_add, he]
  rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Pack two groups of disjoint edges in an odd cyclic group. The first group
has midpoint zero. The second midpoint is an endpoint of an edge in the first
group. Set omitZero to reserve the zero label, or clear it to put zero
on the first edge of the second group when that group is nonempty. -/
theorem twoColourPacking (j r s : ℕ) (omitZero : Bool) (hr : 0 < r)
    (hrs : r+s+(if omitZero then 1 else 0) ≤ j) :
    ∃ e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ ZMod (2*j+1),
      (omitZero = true → ∀ u, e u ≠ 0) ∧
      (omitZero = false → ∀ hs : 0 < s, e (.inr (⟨0, hs⟩, false)) = 0) ∧
      (∀ i, e (.inl (i, false)) + e (.inl (i, true)) = 0) ∧
      (∀ i, e (.inr (i, false)) + e (.inr (i, true)) = 1) ∧
      e (.inl (⟨0, hr⟩, true)) = ((j+1 : ℕ) : ZMod (2*j+1)) := by
  let skip : ℕ := if omitZero then 1 else 0
  change r+s+skip ≤ j at hrs
  let pos : (Fin r × Bool) ⊕ (Fin s × Bool) → Fin (2*j+1)
    | .inl (i, b) => ⟨2*(j-1-i)+1+(if b then 1 else 0), by
        have hi := i.isLt
        cases b <;> simp <;> omega⟩
    | .inr (i, b) => ⟨2*(i+skip)+(if b then 1 else 0), by
        have hi := i.isLt
        cases b <;> simp <;> omega⟩
  have pos_inj : Function.Injective pos := by
    rintro (⟨i, b⟩ | ⟨i, b⟩) (⟨k, d⟩ | ⟨k, d⟩) he
    all_goals
      have hi := i.isLt
      have hk := k.isLt
      have hv := congrArg Fin.val he
      cases b <;> cases d <;> simp [pos] at hv ⊢
      all_goals omega
  let e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ ZMod (2*j+1) :=
    ⟨pathLabel j ∘ pos, (pathLabel_inj j).comp pos_inj⟩
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho u he
    have hz : pathLabel j ⟨0, by omega⟩ = 0 := by simp [pathLabel, pathIndex]
    have hpos := congrArg Fin.val (pathLabel_inj j (he.trans hz.symm))
    rcases u with ⟨i, b⟩ | ⟨i, b⟩ <;> cases b <;> simp [pos, skip, ho] at hpos
  · intro ho hs
    change pathLabel j (pos (.inr (⟨0, hs⟩, false))) = 0
    simp [pathLabel, pathIndex, pos, skip, ho]
  · intro i
    have hi := i.isLt
    change pathLabel j (pos (.inl (i, false))) + pathLabel j (pos (.inl (i, true))) = 0
    exact path_odds j (j-1-i) (by omega)
  · intro i
    have hi := i.isLt
    change pathLabel j (pos (.inr (i, false))) + pathLabel j (pos (.inr (i, true))) = 1
    exact path_evens j (i+skip) (by omega)
  · change pathLabel j (pos (.inl (⟨0, hr⟩, true))) = _
    have hp : (pos (.inl (⟨0, hr⟩, true))).val = 2*j := by simp [pos]; omega
    have hl : pathIndex j (2*j) = j+1 := by
      unfold pathIndex
      split <;> (try split) <;> omega
    simp only [pathLabel, hp, hl]

/-- Pack both groups while reserving both midpoint labels. -/
theorem twoColourPacking_reserved (j r s : ℕ) (hrs : r+s < j) :
    ∃ e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ ZMod (2*j+1),
      (∀ u, e u ≠ 0 ∧ e u ≠ ((j+1 : ℕ) : ZMod (2*j+1))) ∧
      (∀ i, e (.inl (i, false)) + e (.inl (i, true)) = 0) ∧
      (∀ i, e (.inr (i, false)) + e (.inr (i, true)) = 1) := by
  let pos : (Fin r × Bool) ⊕ (Fin s × Bool) → Fin (2*j+1)
    | .inl (i, b) => ⟨2*i+1+(if b then 1 else 0), by
        have hi := i.isLt
        cases b <;> simp <;> omega⟩
    | .inr (i, b) => ⟨2*(j-1-i)+(if b then 1 else 0), by
        have hi := i.isLt
        cases b <;> simp <;> omega⟩
  have pos_inj : Function.Injective pos := by
    rintro (⟨i, b⟩ | ⟨i, b⟩) (⟨k, d⟩ | ⟨k, d⟩) he
    all_goals
      have hi := i.isLt
      have hk := k.isLt
      have hv := congrArg Fin.val he
      cases b <;> cases d <;> simp [pos] at hv ⊢
      all_goals omega
  have bounds (u) : 0 < (pos u).val ∧ (pos u).val < 2*j := by
    rcases u with ⟨i, b⟩ | ⟨i, b⟩ <;> have hi := i.isLt
    all_goals cases b <;> simp [pos] <;> omega
  let e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ ZMod (2*j+1) :=
    ⟨pathLabel j ∘ pos, (pathLabel_inj j).comp pos_inj⟩
  have hfirst : pathLabel j ⟨0, by omega⟩ = 0 := by simp [pathLabel, pathIndex]
  have hlast : pathLabel j ⟨2*j, by omega⟩ = ((j+1 : ℕ) : ZMod (2*j+1)) := by
    have hl : pathIndex j (2*j) = j+1 := by
      unfold pathIndex
      split <;> (try split) <;> omega
    simpa only [pathLabel] using congrArg (fun n : ℕ => (n : ZMod (2*j+1))) hl
  refine ⟨e, ?_, ?_, ?_⟩
  · intro u
    constructor <;> intro he
    · have hp := congrArg Fin.val (pathLabel_inj j (he.trans hfirst.symm))
      exact (Nat.ne_of_gt (bounds u).1) hp
    · have hp := congrArg Fin.val (pathLabel_inj j (he.trans hlast.symm))
      exact (Nat.ne_of_lt (bounds u).2) hp
  · intro i
    have hi := i.isLt
    exact path_odds j i (by omega)
  · intro i
    have hi := i.isLt
    exact path_evens j (j-1-i) (by omega)

private def signedIndex (a : ℕ) (i : Fin a) (b : Bool) : ℕ :=
  if b then 2*a+1-(i.val+1) else i.val+1

private theorem index_bounds (a : ℕ) (i : Fin a) (b : Bool) :
    0 < signedIndex a i b ∧ signedIndex a i b < 2*a+1 := by
  have hi := i.isLt
  cases b <;> simp [signedIndex] <;> omega

private theorem signed_injective (a : ℕ) :
    Function.Injective (fun p : Fin a × Bool => ((signedIndex a p.1 p.2 : ℕ) : ZMod (2*a+1))) := by
  rintro ⟨i, b⟩ ⟨k, c⟩ h
  have hi := i.isLt
  have hk := k.isLt
  have he : signedIndex a i b = signedIndex a k c := by
    simpa only [ZMod.val_natCast_of_lt (index_bounds a i b).2,
      ZMod.val_natCast_of_lt (index_bounds a k c).2] using congrArg ZMod.val h
  cases b <;> cases c <;> simp [signedIndex] at he ⊢ <;> omega

private theorem signed_nonzero (a : ℕ) (i : Fin a) (b : Bool) :
    (signedIndex a i b : ZMod (2*a+1)) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (index_bounds a i b).2, ZMod.val_zero] at he
  exact (index_bounds a i b).1.ne' he

private theorem signed_neg (a : ℕ) (i : Fin a) :
    (signedIndex a i true : ZMod (2*a+1)) = -(signedIndex a i false : ZMod (2*a+1)) := by
  have hi := i.isLt
  simp only [signedIndex, Bool.false_eq_true, if_true, if_false]
  rw [Nat.cast_sub (by omega : i.val+1 ≤ 2*a+1), ZMod.natCast_self, zero_sub]

/-- A two-midpoint packing at maximum defect count. The subgroup blocks
have order 2*a+1, and the quotient has order 2*b+1. Selecting c pairs of
nonzero quotient classes gives exactly c*(2*a+1) edges at the nonzero
midpoint. The zero label is reserved. -/
theorem compositePacking (a b c : ℕ) (ha : 0 < a) :
    let q := 2*b+1
    let d := 2*a+1
    let N := ZMod (q*d)
    ∃ e : (Fin a × Bool) ⊕ ((Fin b × ZMod d) × Bool) ↪ N,
      (∀ u, e u ≠ 0) ∧
      (∀ i, e (.inl (i, false)) + e (.inl (i, true)) = 0) ∧
      (∀ i k, e (.inr ((i, k), false)) + e (.inr ((i, k), true)) =
        if i.val < c then 2 * (q : N) else 0) ∧
      e (.inl (⟨0, ha⟩, false)) = (q : N) := by
  dsimp only
  let q := 2*b+1
  let d := 2*a+1
  let N := ZMod (q*d)
  have hq : 0 < q := by dsimp [q]; omega
  let proj := ZMod.castHom (dvd_mul_right q d) (ZMod q)
  have scale_zero : ((d : ℤ) : N) * (q : N) = 0 := by
    rw [Int.cast_natCast, mul_comm, ← Nat.cast_mul, ZMod.natCast_self]
  let mult : ℤ →+ N :=
    { toFun := fun z => (z : N) * (q : N)
      map_zero' := by simp
      map_add' := by intro x y; push_cast; ring }
  let scale := ZMod.lift d ⟨mult, scale_zero⟩
  have scale_nat (k : ℕ) : scale (k : ZMod d) = ((k*q : ℕ) : N) := by
    rw [← Int.cast_natCast, ZMod.lift_coe]
    change (k : N) * (q : N) = ((k*q : ℕ) : N)
    exact (Nat.cast_mul k q).symm
  have scale_val (k : ZMod d) : scale k = ((k.val*q : ℕ) : N) := by
    rw [← scale_nat, ZMod.natCast_zmod_val]
  have scale_inj : Function.Injective scale := by
    intro k l h
    have bound (u : ZMod d) : u.val*q < q*d := by
      rw [mul_comm q d]
      exact Nat.mul_lt_mul_of_pos_right u.val_lt hq
    have he := congrArg ZMod.val h
    rw [scale_val, scale_val, ZMod.val_natCast_of_lt (bound k),
      ZMod.val_natCast_of_lt (bound l)] at he
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_right hq he)
  have proj_q : proj (q : N) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have proj_scale (k : ZMod d) : proj (scale k) = 0 := by
    rw [scale_val, Nat.cast_mul, map_mul, proj_q, mul_zero]
  let start (i : Fin b) (k : ZMod d) : N := ((i.val+1 : ℕ) : N) + scale k
  let total (i : Fin b) : N := if i.val < c then 2 * (q : N) else 0
  let f : (Fin a × Bool) ⊕ ((Fin b × ZMod d) × Bool) → N
    | .inl (i, flag) => scale (signedIndex a i flag : ZMod d)
    | .inr ((i, k), flag) => if flag then total i - start i k else start i k
  have proj_total (i : Fin b) : proj (total i) = 0 := by
    unfold total
    split
    · rw [map_mul, proj_q, mul_zero]
    · exact map_zero _
  have proj_outer (i : Fin b) (k : ZMod d) (flag : Bool) :
      proj (f (.inr ((i,k),flag))) = (signedIndex b i flag : ZMod q) := by
    have hp : proj (start i k) = ((i.val+1 : ℕ) : ZMod q) := by
      rw [show start i k = _ by rfl, map_add, proj_scale, map_natCast, add_zero]
    cases flag
    · exact hp
    · change proj (total i - start i k) = (signedIndex b i true : ZMod q)
      rw [map_sub, proj_total, hp, zero_sub, signed_neg]
      rfl
  have inj : Function.Injective f := by
    rintro (⟨i, flag⟩ | ⟨⟨i, k⟩, flag⟩) (⟨l, flag'⟩ | ⟨⟨l, m⟩, flag'⟩) he
    · exact congrArg Sum.inl (signed_injective a (scale_inj he))
    · have h := congrArg proj he
      exact (signed_nonzero b l flag' ((proj_outer l m flag').symm.trans
        (h.symm.trans (proj_scale _)))).elim
    · have h := congrArg proj he
      exact (signed_nonzero b i flag ((proj_outer i k flag).symm.trans
        (h.trans (proj_scale _)))).elim
    · have h := congrArg proj he
      rw [proj_outer, proj_outer] at h
      have heq : (i, flag) = (l, flag') := signed_injective b h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hs : start i k = start i m := by
        cases flag
        · exact he
        · change total i - start i k = total i - start i m at he
          exact sub_right_inj.mp he
      have hkm : k = m := scale_inj (add_left_cancel hs)
      subst m
      rfl
  refine ⟨⟨f, inj⟩, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, flag⟩ | ⟨⟨i, k⟩, flag⟩) he
    · have hs : scale (signedIndex a i flag : ZMod d) = scale 0 := by
        change scale (signedIndex a i flag : ZMod d) = 0 at he
        exact he.trans (map_zero scale).symm
      exact signed_nonzero a i flag (scale_inj hs)
    · change f (.inr ((i, k), flag)) = 0 at he
      have h := congrArg proj he
      exact signed_nonzero b i flag ((proj_outer i k flag).symm.trans (h.trans (map_zero _)))
  · intro i
    change scale (signedIndex a i false : ZMod d) + scale (signedIndex a i true : ZMod d) = 0
    rw [signed_neg, map_neg, add_neg_cancel]
  · intro i k
    change start i k + (total i - start i k) = total i
    abel
  · change scale (signedIndex a ⟨0, ha⟩ false : ZMod d) = (q : N)
    rw [scale_nat]
    simp [signedIndex]

/-- Index the composite-order packing by its two midpoint groups. -/
theorem compositePacking_indexed (j a b c r s : ℕ) (ha : 0 < a) (hc : c ≤ b)
    (hn : 2*j+1 = (2*b+1)*(2*a+1)) (ht : r+s = j)
    (hs : s = c*(2*a+1)) (hr : 0 < r) :
    ∃ e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ ZMod (2*j+1),
      (∀ u, e u ≠ 0) ∧
      (∀ i, e (.inl (i, false)) + e (.inl (i, true)) = 0) ∧
      (∀ i, e (.inr (i, false)) + e (.inr (i, true)) = 2 * ((2*b+1 : ℕ) : ZMod (2*j+1))) ∧
      e (.inl (⟨0, hr⟩, true)) = ((2*b+1 : ℕ) : ZMod (2*j+1)) := by
  have hsum : j = a+b*(2*a+1) := by
    have h : (2*b+1)*(2*a+1) = 2*(a+b*(2*a+1))+1 := by ring
    omega
  rw [hn]
  classical
  let d := 2*a+1
  let T := Fin a ⊕ (Fin b × ZMod d)
  let blue : T → Prop := Sum.elim (fun _ => False) (fun p => p.1.val < c)
  let blueEquiv : {t : T // blue t} ≃ Fin c × ZMod d :=
    { toFun := by
        rintro ⟨i | ⟨i,k⟩, hp⟩
        · exact False.elim hp
        · exact (⟨i.val, hp⟩, k)
      invFun := fun p => ⟨.inr (Fin.castLEEmb hc p.1, p.2), p.1.isLt⟩
      left_inv := by
        rintro ⟨i | ⟨i,k⟩, hp⟩
        · exact False.elim hp
        · rfl
      right_inv := by rintro ⟨i,k⟩; rfl }
  have hblue : Fintype.card {t : T // blue t} = s := by
    rw [Fintype.card_congr blueEquiv, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hs.symm
  have hred : Fintype.card {t : T // ¬blue t} = r := by
    rw [Fintype.card_subtype_compl, hblue]
    have hT : Fintype.card T = j := by simp [T, d, ZMod.card, hsum]
    omega
  let special : {t : T // ¬blue t} := ⟨.inl ⟨0, ha⟩, fun h => h⟩
  let red0 : Fin r ≃ {t : T // ¬blue t} := Fintype.equivOfCardEq (by simp [hred])
  let red := red0.trans (Equiv.swap (red0 ⟨0, hr⟩) special)
  have red_first : red ⟨0, hr⟩ = special := by simp [red]
  let blu : Fin s ≃ {t : T // blue t} := Fintype.equivOfCardEq (by simp [hblue])
  let pick : (Fin r × Bool) ⊕ (Fin s × Bool) → T × Bool
    | .inl (i, flag) => (red i, !flag)
    | .inr (i, flag) => (blu i, flag)
  have pick_inj : Function.Injective pick := by
    rintro (⟨i, flag⟩ | ⟨i, flag⟩) (⟨l, flag'⟩ | ⟨l, flag'⟩) h
    · have he := Prod.mk.inj h
      exact congrArg Sum.inl (Prod.ext (red.injective (Subtype.ext he.1))
        (by have hh := he.2; cases flag <;> cases flag' <;> simp_all [pick]))
    · have he := congrArg Prod.fst h
      change (red i).val = (blu l).val at he
      exact ((red i).property (he.symm ▸ (blu l).property)).elim
    · have he := congrArg Prod.fst h
      change (blu i).val = (red l).val at he
      exact ((red l).property (he ▸ (blu i).property)).elim
    · have he := Prod.mk.inj h
      exact congrArg Sum.inr (Prod.ext (blu.injective (Subtype.ext he.1)) he.2)
  let distribute : T × Bool → (Fin a × Bool) ⊕ ((Fin b × ZMod d) × Bool)
    | (.inl i, flag) => .inl (i, flag)
    | (.inr i, flag) => .inr (i, flag)
  have distribute_inj : Function.Injective distribute := by
    rintro ⟨i | i, flag⟩ ⟨k | k, flag'⟩ h <;> simp_all [distribute]
  obtain ⟨f, fz, fL, fR, ff⟩ := compositePacking a b c ha
  let e : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ _ :=
    ⟨fun u => f (distribute (pick u)), f.injective.comp (distribute_inj.comp pick_inj)⟩
  refine ⟨e, fun u => fz _, ?_, ?_, ?_⟩
  · intro i
    have hp := (red i).property
    change ¬blue (red i).val at hp
    cases h : (red i).val with
    | inl k =>
      simpa [e, pick, distribute, h, add_comm] using fL k
    | inr p =>
      obtain ⟨k,l⟩ := p
      have hn : ¬k.val < c := by rwa [h] at hp
      simpa [e, pick, distribute, h, hn, add_comm] using fR k l
  · intro i
    have hp := (blu i).property
    change blue (blu i).val at hp
    cases h : (blu i).val with
    | inl k =>
      rw [h] at hp
      exact (show False from hp).elim
    | inr p =>
      obtain ⟨k,l⟩ := p
      have hn : k.val < c := by rwa [h] at hp
      simpa [e, pick, distribute, h, hn] using fR k l
  · simpa [e, pick, distribute, red_first, special] using ff

open SimpleGraph

private def crossColour {I : Type} [DecidableEq I] (group : I → I) (a b : I) : I :=
  if a = b then a else group a

private theorem sideProper {I : Type} [DecidableEq I]
    (inner cross : I → I → Prop) (c : I → I → I) (group : I → I)
    (inj : ∀ a, Function.Injective (c a)) (diagonal : ∀ a, c a a = a)
    (loopless : ∀ a, ¬inner a a)
    (avoid : ∀ a b d, inner a b → cross a d → a ≠ d → c a b ≠ group a)
    (extra : ∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d)
    (offDiag : ∀ a b, cross a b → a ≠ b → group a ≠ a)
    (a : I) (u v : Sum I I)
    (hu : Sum.elim (inner a) (cross a) u) (hv : Sum.elim (inner a) (cross a) v)
    (he : Sum.elim (c a) (crossColour group a) u =
      Sum.elim (c a) (crossColour group a) v) :
    u = v := by
  rcases u with b | b <;> rcases v with d | d
  · exact congrArg Sum.inl (inj a he)
  · change c a b = crossColour group a d at he
    by_cases h : a = d
    · have hb : b = a := inj a (he.trans (by simp [crossColour, h, diagonal]))
      exact (loopless a (hb ▸ hu)).elim
    · exact (avoid a b d hu hv h (by simpa [crossColour, h] using he)).elim
  · change crossColour group a b = c a d at he
    by_cases h : a = b
    · have hd : d = a := inj a (he.symm.trans (by simp [crossColour, h, diagonal]))
      exact (loopless a (hd ▸ hv)).elim
    · exact (avoid a d b hv hu h (by simpa [crossColour, h] using he.symm)).elim
  · change crossColour group a b = crossColour group a d at he
    by_cases hb : a = b <;> by_cases hd : a = d
    · exact congrArg Sum.inr (hb.symm.trans hd)
    · exact (offDiag a d hv hd (by
        simpa only [crossColour, if_pos hb, if_neg hd] using he.symm)).elim
    · exact (offDiag a b hu hb (by
        simpa only [crossColour, if_neg hb, if_pos hd] using he)).elim
    · exact congrArg Sum.inr (extra _ _ _ hu hv hb hd)

private theorem sideColour {I : Type} (j : ℕ) (e : I ≃ ZMod (2*j+1))
    (inner cross : I → I → Prop) (group partner : I → I)
    (missing : ∀ a d, cross a d → a ≠ d → ¬inner a (partner a))
    (midpoint : ∀ a d, cross a d → a ≠ d → e a + e (partner a) = 2 * e (group a)) :
    ∃ c : I → I → I, (∀ a b, c a b = c b a) ∧
      (∀ a, Function.Injective (c a)) ∧ (∀ a, c a a = a) ∧
      (∀ a b d, inner a b → cross a d → a ≠ d → c a b ≠ group a) := by
  let half : ZMod (2*j+1) := ((j+1 : ℕ) : ZMod (2*j+1))
  have h2 : 2 * half = 1 := by
    have hz : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    simp only [half]; push_cast at hz ⊢; linear_combination hz
  have hh : half * 2 = 1 := (mul_comm _ _).trans h2
  have cancel : Function.Injective (half * ·) := by
    intro a b he
    have h : 2 * (half * a) = 2 * (half * b) := congrArg (2 * ·) he
    simpa only [← mul_assoc, h2, one_mul] using h
  refine ⟨fun a b => e.symm (half * (e a + e b)), ?_, ?_, ?_, ?_⟩
  · intro a b
    exact congrArg (fun x => e.symm (half * x)) (add_comm _ _)
  · intro a b d he
    exact e.injective (add_left_cancel (cancel (e.symm.injective he)))
  · intro a
    change e.symm (half * (e a + e a)) = a
    rw [← two_mul, ← mul_assoc, hh, one_mul, e.symm_apply_apply]
  · intro a b d hab had hne he
    have hp : half * (e a + e (partner a)) = e (group a) := by
      rw [midpoint a d had hne, ← mul_assoc, hh, one_mul]
    have h : half * (e a + e b) = e (group a) := e.symm_apply_eq.mp he
    have hb : b = partner a := e.injective (add_left_cancel (cancel (h.trans hp.symm)))
    exact missing a d had hne (hb ▸ hab)

/-- Assemble the side colourings when the two sides use common names for the
cross edges. Equal indices define the ordinary cross matching. -/
theorem cycleGroup_oneFactorable {I : Type} [Fintype I] [DecidableEq I]
    (j : ℕ) (G : SimpleGraph (Sum I I)) (eL eR : I ≃ ZMod (2*j+1))
    (groupL groupR partnerL partnerR : I → I)
    (extraL : ∀ a b d : I, G.Adj (.inl a) (.inr b) → G.Adj (.inl a) (.inr d) →
      a ≠ b → a ≠ d → b = d)
    (extraR : ∀ a b d : I, G.Adj (.inr a) (.inl b) → G.Adj (.inr a) (.inl d) →
      a ≠ b → a ≠ d → b = d)
    (groupSpec : ∀ a b : I, G.Adj (.inl a) (.inr b) → a ≠ b →
      groupL a = groupR b ∧ groupL a ≠ a ∧ groupR b ≠ b)
    (missingL : ∀ a d : I, G.Adj (.inl a) (.inr d) → a ≠ d →
      ¬G.Adj (.inl a) (.inl (partnerL a)))
    (missingR : ∀ a d : I, G.Adj (.inr a) (.inl d) → a ≠ d →
      ¬G.Adj (.inr a) (.inr (partnerR a)))
    (midL : ∀ a d : I, G.Adj (.inl a) (.inr d) → a ≠ d →
      eL a + eL (partnerL a) = 2 * eL (groupL a))
    (midR : ∀ a d : I, G.Adj (.inr a) (.inl d) → a ≠ d →
      eR a + eR (partnerR a) = 2 * eR (groupR a)) :
    ∃ c : Sum I I → Sum I I → I, (∀ a b, c a b = c b a) ∧
      ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
  obtain ⟨l, ls, li, ld, la⟩ := sideColour j eL
    (fun a b => G.Adj (.inl a) (.inl b)) (fun a b => G.Adj (.inl a) (.inr b))
    groupL partnerL missingL midL
  obtain ⟨r, rs, ri, rd, ra⟩ := sideColour j eR
    (fun a b => G.Adj (.inr a) (.inr b)) (fun a b => G.Adj (.inr a) (.inl b))
    groupR partnerR missingR midR
  let c : Sum I I → Sum I I → I
    | .inl a, .inl b => l a b
    | .inr a, .inr b => r a b
    | .inl a, .inr b => crossColour groupL a b
    | .inr b, .inl a => crossColour groupL a b
  have hs : ∀ a b, c a b = c b a := by
    rintro (a | a) (b | b)
    · exact ls a b
    · rfl
    · rfl
    · exact rs a b
  have hc : ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
    rintro (a | a) b d hb hd he
    · apply sideProper (fun a b => G.Adj (.inl a) (.inl b))
        (fun a b => G.Adj (.inl a) (.inr b)) l groupL li ld
        (fun _ h => G.ne_of_adj h rfl) la extraL
        (fun a b h hn => (groupSpec a b h hn).2.1) a b d
      · cases b <;> exact hb
      · cases d <;> exact hd
      · cases b <;> cases d <;> exact he
    · have colorRight (b : Sum I I) (hb : G.Adj (.inr a) b) :
          c (.inr a) b = Sum.elim (r a) (crossColour groupR a) b.swap := by
        cases b with
        | inr b => rfl
        | inl b =>
          change crossColour groupL b a = crossColour groupR a b
          by_cases h : a = b
          · simp [crossColour, h]
          · simpa only [crossColour, if_neg h, if_neg (Ne.symm h)] using
              (groupSpec b a (G.adj_symm hb) (Ne.symm h)).1
      have h := sideProper (fun a b => G.Adj (.inr a) (.inr b))
        (fun a b => G.Adj (.inr a) (.inl b)) r groupR ri rd
        (fun _ h => G.ne_of_adj h rfl) ra extraR
        (fun a b h hn => (groupSpec b a (G.adj_symm h) (Ne.symm hn)).2.2)
        a b.swap d.swap (by cases b <;> exact hb) (by cases d <;> exact hd)
        ((colorRight b hb).symm.trans (he.trans (colorRight d hd)))
      simpa using congrArg Sum.swap h
  exact ⟨c, hs, hc⟩

/-- How the two midpoint vertices occur among the indexed defect endpoints.
The groups on a side can be ordered so that a touched midpoint is second. -/
inductive MidpointPlacement {I : Type} (j r s : ℕ)
    (d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I) (z t : I) : Prop
  | reserved (hz : z ∉ Set.range d) (ht : t ∉ Set.range d) (h : r+s < j)
  | oneTouched (hz : z ∉ Set.range d) (hr : 0 < r)
      (ht : d (.inl (⟨0, hr⟩, true)) = t) (h : r+s < j)
  | bothTouched (hr : 0 < r) (hs : 0 < s)
      (hz : d (.inr (⟨0, hs⟩, false)) = z)
      (ht : d (.inl (⟨0, hr⟩, true)) = t) (h : r+s ≤ j)

  | composite (a b c : ℕ) (ha : 0 < a) (hc : c ≤ b)
      (hz : z ∉ Set.range d) (hr : 0 < r)
      (ht : d (.inl (⟨0, hr⟩, true)) = t)
      (hn : 2*j+1 = (2*b+1)*(2*a+1)) (hrs : r+s = j) (hs : s = c*(2*a+1))

def oppositeEndpoint {r s : ℕ} : (Fin r × Bool) ⊕ (Fin s × Bool) →
    (Fin r × Bool) ⊕ (Fin s × Bool)
  | .inl (i, b) => .inl (i, !b)
  | .inr (i, b) => .inr (i, !b)

private theorem extendPackedLabels {U I N : Type} [Fintype I] [Fintype N]
    (hcard : Fintype.card I = Fintype.card N) (d : U ↪ I) (f : U ↪ N)
    (z t : I) (cz ct : N) (hzt : z ≠ t) (hct : cz ≠ ct)
    (hz : ∀ u, d u = z ↔ f u = cz) (ht : ∀ u, d u = t ↔ f u = ct) :
    ∃ e : I ≃ N, e z = cz ∧ e t = ct ∧ ∀ u, e (d u) = f u := by
  classical
  let pres (a : I) : N := if h : a ∈ Set.range d then f h.choose else if a = z then cz else ct
  have pd (u : U) : pres (d u) = f u := by
    have h : d u ∈ Set.range d := ⟨u, rfl⟩
    exact (dif_pos h).trans (congrArg f (d.injective h.choose_spec))
  have pz : pres z = cz := by
    by_cases h : z ∈ Set.range d
    · obtain ⟨u, hu⟩ := h
      exact (congrArg pres hu.symm).trans ((pd u).trans ((hz u).mp hu))
    · exact (dif_neg h).trans (if_pos rfl)
  have pt : pres t = ct := by
    by_cases h : t ∈ Set.range d
    · obtain ⟨u, hu⟩ := h
      exact (congrArg pres hu.symm).trans ((pd u).trans ((ht u).mp hu))
    · simp only [pres, dif_neg h, if_neg (Ne.symm hzt)]
  let S : Set I := Set.range d ∪ {z, t}
  have pinj : Set.InjOn pres S := by
    intro a ha b hb hab
    change (∃ u, d u = a) ∨ a = z ∨ a = t at ha
    change (∃ u, d u = b) ∨ b = z ∨ b = t at hb
    rcases ha with ⟨u, rfl⟩ | rfl | rfl <;> rcases hb with ⟨v, rfl⟩ | rfl | rfl
    · exact congrArg d (f.injective ((pd u).symm.trans (hab.trans (pd v))))
    · exact (hz u).mpr ((pd u).symm.trans (hab.trans pz))
    · exact (ht u).mpr ((pd u).symm.trans (hab.trans pt))
    · exact ((hz v).mpr ((pd v).symm.trans (hab.symm.trans pz))).symm
    · rfl
    · exact (hct (pz.symm.trans (hab.trans pt))).elim
    · exact ((ht v).mpr ((pd v).symm.trans (hab.symm.trans pt))).symm
    · exact (hct (pz.symm.trans (hab.symm.trans pt))).elim
    · rfl
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset N)) (by simpa using hcard)
    (Finset.subset_univ (S.toFinset.image pres))
    (show Set.InjOn pres (S.toFinset : Set I) by simpa using pinj)
  let E := e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hE (a : I) (ha : a ∈ S) : E a = pres a := he a (by simpa using ha)
  exact ⟨E, (hE z (Or.inr (Or.inl rfl))).trans pz, (hE t (Or.inr (Or.inr rfl))).trans pt,
    fun u => (hE (d u) (Or.inl ⟨u, rfl⟩)).trans (pd u)⟩

private theorem cycleLabels {I : Type} [Fintype I] (j r s : ℕ)
    (hI : Fintype.card I = 2*j+1)
    (d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I) (z t : I) (hzt : z ≠ t)
    (place : MidpointPlacement j r s d z t) :
    ∃ e : I ≃ ZMod (2*j+1), ∀ u,
      e (d u) + e (d (oppositeEndpoint u)) = 2 * e (Sum.elim (fun _ => z) (fun _ => t) u) := by
  let N := ZMod (2*j+1)
  let mid : N := ((j+1 : ℕ) : ZMod (2*j+1))
  have h2 : 2 * mid = 1 := by
    change 2 * ((j+1 : ℕ) : ZMod (2*j+1)) = 1
    have hz : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    push_cast at hz ⊢
    linear_combination hz
  have hmid : (0 : N) ≠ mid := by
    intro h
    have hj : 1 < 2*j+1 := by cases place <;> omega
    have hh : 2 * (0 : N) = 1 := h ▸ h2
    have hv := congrArg (ZMod.val : N → ℕ) hh
    change (2 * (0 : ZMod (2*j+1))).val = (1 : ZMod (2*j+1)).val at hv
    rw [mul_zero, ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hj] at hv
    omega
  have existsPack :
      ∃ mid : N, (0 : N) ≠ mid ∧ ∃ f : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ N,
        (∀ u, d u = z ↔ f u = 0) ∧ (∀ u, d u = t ↔ f u = mid) ∧
        (∀ i, f (.inl (i, false)) + f (.inl (i, true)) = 0) ∧
        (∀ i, f (.inr (i, false)) + f (.inr (i, true)) = 2 * mid) := by
    cases place with
    | reserved hz ht hrs =>
      obtain ⟨e, hd, hL, hR⟩ := twoColourPacking_reserved j r s hrs
      exact ⟨mid, hmid, e, fun u => iff_of_false (fun hu => hz ⟨u, hu⟩) (hd u).1,
        fun u => iff_of_false (fun hu => ht ⟨u, hu⟩) (hd u).2, hL, fun i => (hR i).trans h2.symm⟩
    | oneTouched hz hr ht hrs =>
      obtain ⟨e, en, _, hL, hR, et⟩ := twoColourPacking j r s true hr (by simpa using hrs)
      refine ⟨mid, hmid, e, fun u => iff_of_false (fun hu => hz ⟨u, hu⟩) (en rfl u),
        ?_, hL, fun i => (hR i).trans h2.symm⟩
      intro u
      change e _ = mid at et
      rw [← ht, ← et, d.injective.eq_iff, e.injective.eq_iff]
    | bothTouched hr hs hz ht hrs =>
      obtain ⟨e, _, ez, hL, hR, et⟩ := twoColourPacking j r s false hr (by simpa using hrs)
      refine ⟨mid, hmid, e, ?_, ?_, hL, fun i => (hR i).trans h2.symm⟩
      · intro u
        rw [← hz, ← ez rfl hs, d.injective.eq_iff, e.injective.eq_iff]
      · intro u
        change e _ = mid at et
        rw [← ht, ← et, d.injective.eq_iff, e.injective.eq_iff]
    | composite a b c ha hc hz hr ht hn hrs hs =>
      obtain ⟨f, fz, fL, fR, ft⟩ := compositePacking_indexed j a b c r s ha hc hn hrs hs hr
      let q : N := ((2*b+1 : ℕ) : N)
      have hq : (0 : N) ≠ q := by
        have hlt : 2*b+1 < 2*j+1 := by rw [hn]; nlinarith
        intro he
        have hv := congrArg (ZMod.val : N → ℕ) he
        change (0 : ZMod (2*j+1)).val = ((2*b+1 : ℕ) : ZMod (2*j+1)).val at hv
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt] at hv
        omega
      refine ⟨q, hq, f, fun u => iff_of_false (fun hu => hz ⟨u, hu⟩) (fz u), ?_, fL, fR⟩
      intro u
      change f _ = q at ft
      rw [← ht, ← ft, d.injective.eq_iff, f.injective.eq_iff]
  obtain ⟨mid, hmid, f, fz, ft, fL, fR⟩ := existsPack
  obtain ⟨e, ez, et, he⟩ := extendPackedLabels
    (hI.trans (ZMod.card _).symm) d f z t 0 mid hzt hmid fz ft
  refine ⟨e, ?_⟩
  rintro (⟨i, b⟩ | ⟨i, b⟩)
  · simp only [he, Sum.elim_inl, ez, mul_zero]
    cases b
    · exact fL i
    · exact (add_comm _ _).trans (fL i)
  · simp only [he, Sum.elim_inr, et]
    cases b
    · exact fR i
    · exact (add_comm _ _).trans (fR i)

private noncomputable def indexedValue {U I : Type} (d : U ↪ I) (f : U → I)
    (fallback a : I) : I := by
  classical
  exact if h : a ∈ Set.range d then f h.choose else fallback

private theorem indexedValue_apply {U I : Type} (d : U ↪ I) (f : U → I)
    (fallback : I) (u : U) : indexedValue d f fallback (d u) = f u := by
  classical
  have h : d u ∈ Set.range d := ⟨u, rfl⟩
  unfold indexedValue
  exact (dif_pos h).trans (congrArg f (d.injective h.choose_spec))

/-- Factorize a graph given the two groups of defect edges on each side and
their two distinguished matching edges. Each defect is indexed by its group,
an edge number and a Boolean indicating the endpoint. The two sides can
order their groups independently. -/
theorem twoColourMatchingDefects_oneFactorable {I : Type} [Fintype I] [DecidableEq I]
    (j rL sL rR sR : ℕ) (hI : Fintype.card I = 2*j+1)
    (G : SimpleGraph (Sum I I))
    (dL : (Fin rL × Bool) ⊕ (Fin sL × Bool) ↪ I)
    (dR : (Fin rR × Bool) ⊕ (Fin sR × Bool) ↪ I)
    (zL tL zR tR : I) (hneL : zL ≠ tL) (hneR : zR ≠ tR)
    (placeL : MidpointPlacement j rL sL dL zL tL)
    (placeR : MidpointPlacement j rR sR dR zR tR)
    (missingL : ∀ u, ¬G.Adj (.inl (dL u)) (.inl (dL (oppositeEndpoint u))))
    (missingR : ∀ u, ¬G.Adj (.inr (dR u)) (.inr (dR (oppositeEndpoint u))))
    (extraL : ∀ a b d : I, G.Adj (.inl a) (.inr b) → G.Adj (.inl a) (.inr d) →
      a ≠ b → a ≠ d → b = d)
    (extraR : ∀ a b d : I, G.Adj (.inr a) (.inl b) → G.Adj (.inr a) (.inl d) →
      a ≠ b → a ≠ d → b = d)
    (cross : ∀ a b : I, G.Adj (.inl a) (.inr b) → a ≠ b →
      ∃ u v, dL u = a ∧ dR v = b ∧
        let l := Sum.elim (fun _ => zL) (fun _ => tL) u
        let r := Sum.elim (fun _ => zR) (fun _ => tR) v
        l = r ∧ l ≠ a ∧ r ≠ b) :
    ∃ c : Sum I I → Sum I I → I, (∀ a b, c a b = c b a) ∧
      ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
  let cL : (Fin rL × Bool) ⊕ (Fin sL × Bool) → I :=
    Sum.elim (fun _ => zL) (fun _ => tL)
  let cR : (Fin rR × Bool) ⊕ (Fin sR × Bool) → I :=
    Sum.elim (fun _ => zR) (fun _ => tR)
  let gL := indexedValue dL cL zL
  let gR := indexedValue dR cR zR
  let mL := indexedValue dL (dL ∘ oppositeEndpoint) zL
  let mR := indexedValue dR (dR ∘ oppositeEndpoint) zR
  obtain ⟨eL, heL⟩ := cycleLabels j rL sL hI dL zL tL hneL placeL
  obtain ⟨eR, heR⟩ := cycleLabels j rR sR hI dR zR tR hneR placeR
  refine cycleGroup_oneFactorable j G eL eR gL gR mL mR extraL extraR
    ?_ ?_ ?_ ?_ ?_
  · intro a b hab hn
    obtain ⟨u, v, rfl, rfl, h⟩ := cross a b hab hn
    simpa only [gL, gR, indexedValue_apply] using h
  · intro a b hab hn
    obtain ⟨u, _, rfl, _, _⟩ := cross a b hab hn
    simpa only [mL, indexedValue_apply, Function.comp_apply] using missingL u
  · intro a b hab hn
    obtain ⟨_, v, _, rfl, _⟩ := cross b a (G.adj_symm hab) (Ne.symm hn)
    simpa only [mR, indexedValue_apply, Function.comp_apply] using missingR v
  · intro a b hab hn
    obtain ⟨u, _, rfl, _, _⟩ := cross a b hab hn
    simpa only [mL, gL, indexedValue_apply, Function.comp_apply] using heL u
  · intro a b hab hn
    obtain ⟨_, v, _, rfl, _⟩ := cross b a (G.adj_symm hab) (Ne.symm hn)
    simpa only [mR, gR, indexedValue_apply, Function.comp_apply] using heR v

/-! ## Deriving the indexed hypotheses from plain graph data -/

private def movedPairs {I : Type} [LinearOrder I] (m : I → I)
    (hm : Function.Involutive m) :
    {a // m a ≠ a} ≃ {a // a < m a} ⊕ {a // a < m a} where
  toFun a := if h : a.val < m a.val then .inl ⟨a.val, h⟩
    else .inr ⟨m a.val, by rw [hm]; exact lt_of_le_of_ne (le_of_not_gt h) a.property⟩
  invFun := Sum.elim (fun a => ⟨a.val, ne_of_gt a.property⟩)
    (fun a => ⟨m a.val, by rw [hm]; exact ne_of_lt a.property⟩)
  left_inv a := by
    dsimp
    split
    · rfl
    · exact Subtype.ext (hm a.val)
  right_inv a := by
    cases a with
    | inl a =>
      simp only [Sum.elim_inl]
      exact dif_pos a.property
    | inr a =>
      have h : ¬ m a.val < m (m a.val) := by rw [hm]; exact not_lt_of_gt a.property
      simp only [Sum.elim_inr]
      exact (dif_neg h).trans (congrArg Sum.inr (Subtype.ext (hm a.val)))

/-- One side of the split, indexed by the cross matching: by regularity the
missing internal edges give an involution `m`, a vertex has an off-matching
cross edge only if it is touched, and it has at most one such edge. -/
private theorem sideStructure {I : Type} [Fintype I] (j : ℕ)
    (hI : Fintype.card I = 2*j+1) (inner cross : I → I → Prop)
    [DecidableRel inner] [DecidableRel cross]
    (symm : ∀ {a b}, inner a b → inner b a)
    (degree : ∀ a, Fintype.card {b // inner a b} + Fintype.card {b // cross a b} = 2*j+1)
    (diagonal : ∀ a, cross a a)
    (missing : ∀ a b d, a ≠ b → a ≠ d → ¬inner a b → ¬inner a d → b = d) :
    ∃ m : I → I, Function.Involutive m ∧
      (∀ a, m a ≠ a ↔ ∃ b, a ≠ b ∧ ¬inner a b) ∧
      (∀ a, m a ≠ a → ¬inner a (m a)) ∧
      (∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d) ∧
      (∀ a d, cross a d → a ≠ d → m a ≠ a) := by
  classical
  let m (a : I) : I := if h : ∃ b, a ≠ b ∧ ¬inner a b then h.choose else a
  have spec (a b : I) (hab : a ≠ b) (h : ¬inner a b) : m a = b := by
    have hex : ∃ b, a ≠ b ∧ ¬inner a b := ⟨b, hab, h⟩
    exact (dif_pos hex).trans
      (missing a _ b hex.choose_spec.1 hab hex.choose_spec.2 h)
  have mne (a : I) (ha : m a ≠ a) : ¬inner a (m a) := by
    by_cases h : ∃ b, a ≠ b ∧ ¬inner a b
    · have he : m a = h.choose := dif_pos h
      rw [he]
      exact h.choose_spec.2
    · exact (ha (dif_neg h)).elim
  have hm : Function.Involutive m := by
    intro a
    by_cases ha : m a = a
    · exact (congrArg m ha).trans ha
    · exact spec (m a) a ha (fun h => mne a ha (symm h))
  have cardCross (a : I) :
      Fintype.card {b // cross a b} = Fintype.card {b // ¬inner a b} := by
    have h := Fintype.card_congr (Equiv.sumCompl (inner a))
    rw [Fintype.card_sum, hI] at h
    have hd := degree a
    omega
  have cardMissing (a : I) : Fintype.card {b // ¬inner a b} ≤ 2 := by
    let f (b : {b // ¬inner a b}) : Bool := decide (a = b.val)
    have inj : Function.Injective f := by
      intro b d he
      apply Subtype.ext
      have h : (a = (b : I)) ↔ a = (d : I) := by
        simpa only [f, decide_eq_decide] using he
      by_cases hb : a = b.val
      · exact hb.symm.trans (h.mp hb)
      · exact missing a b d hb (fun hd => hb (h.mpr hd)) b.property d.property
    simpa using Fintype.card_le_of_injective f inj
  have crossNe (a d : I) (hd : cross a d) (hne : a ≠ d) : m a ≠ a := by
    intro ha
    have missSubsingleton : Subsingleton {b // ¬inner a b} := ⟨fun b d => by
      have eq (b : {b // ¬inner a b}) : a = b.val := by
        by_contra h
        exact h (ha.symm.trans (spec a b h b.property))
      exact Subtype.ext ((eq b).symm.trans (eq d))⟩
    have hc : Fintype.card {b // cross a b} ≤ 1 :=
      (cardCross a).trans_le (Fintype.card_le_one_iff_subsingleton.mpr missSubsingleton)
    have : Subsingleton {b // cross a b} := Fintype.card_le_one_iff_subsingleton.mp hc
    exact hne (congrArg Subtype.val (Subsingleton.elim
      (⟨a, diagonal a⟩ : {b // cross a b}) ⟨d, hd⟩))
  refine ⟨m, hm, ?_, mne, ?_, crossNe⟩
  · intro a
    constructor
    · intro ha
      exact ⟨m a, Ne.symm ha, mne a ha⟩
    · rintro ⟨b, hab, hb⟩
      rw [spec a b hab hb]
      exact Ne.symm hab
  · intro a b d hb hd hab had
    by_contra hbd
    let f (i : Fin 3) : {b // cross a b} :=
      (![⟨a, diagonal a⟩, ⟨b, hb⟩, ⟨d, hd⟩] : Fin 3 → {b // cross a b}) i
    have inj : Function.Injective f := by
      intro i k h
      have hv := congrArg (Subtype.val : {b // cross a b} → I) h
      fin_cases i <;> fin_cases k <;> simp [f] at hv ⊢ <;> grind
    have hc := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin, cardCross] at hc
    have hBound := cardMissing a
    omega

/-- An enumeration of the touched vertices of one side: the first group
(value `γ` of `g`) is indexed by `Fin r`, the second by `Fin s`, and the
Boolean flag picks the endpoint of the missing edge. -/
private def Enumeration {I : Type} {r s : ℕ} (m : I → I) (g : I → Bool) (γ : Bool)
    (d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I) : Prop :=
  (∀ a, a ∈ Set.range d ↔ m a ≠ a) ∧ (∀ u, d (oppositeEndpoint u) = m (d u)) ∧
    ∀ u, g (d u) = Sum.elim (fun _ => γ) (fun _ => !γ) u

private theorem sideEnum {I : Type} [Fintype I] [DecidableEq I] (m : I → I)
    (hm : Function.Involutive m) (g : I → Bool) (hg : ∀ a, g (m a) = g a) (γ : Bool) :
    ∃ (r s : ℕ) (d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I),
      Enumeration m g γ d ∧ 2 * (r + s) = Fintype.card {a // m a ≠ a} := by
  classical
  let base : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let _ : LinearOrder I := LinearOrder.lift' (fun a => base a) base.injective
  let L := {a : I // a < m a}
  let p : L → Prop := fun x => g x.1 = γ
  let eR : Fin (Fintype.card {x : L // p x}) ≃ {x : L // p x} := (Fintype.equivFin _).symm
  let eS : Fin (Fintype.card {x : L // ¬p x}) ≃ {x : L // ¬p x} := (Fintype.equivFin _).symm
  let rep := (Equiv.sumCongr eR eS).trans (Equiv.sumCompl p)
  let pos := (Equiv.sumProdDistrib _ _ Bool).symm.trans (Equiv.prodCongr rep (Equiv.refl Bool))
  let F : L × Bool → I := fun x => if x.2 then m x.1.1 else x.1.1
  have Finj : Function.Injective F := by
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    have hx := x.2
    have hy := y.2
    cases b <;> cases c <;> simp only [F, Bool.false_eq_true, if_true, if_false] at h
    · exact Prod.ext (Subtype.ext h) rfl
    · have h' : m x.1 = y.1 := by rw [h, hm]
      rw [h'] at hx
      rw [← h] at hy
      exact absurd hx (lt_asymm hy)
    · have h' : x.1 = m y.1 := by rw [← h, hm]
      rw [h] at hx
      rw [← h'] at hy
      exact absurd hx (lt_asymm hy)
    · exact Prod.ext (Subtype.ext (hm.injective h)) rfl
  refine ⟨_, _, ⟨F ∘ pos, Finj.comp pos.injective⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    constructor
    · rintro ⟨u, rfl⟩
      change m (F (pos u)) ≠ F (pos u)
      obtain ⟨x, b⟩ := pos u
      cases b
      · exact ne_of_gt x.2
      · change m (m x.1) ≠ m x.1
        rw [hm]
        exact ne_of_lt x.2
    · intro ha
      rcases lt_or_gt_of_ne ha with h | h
      · have h' : m a < m (m a) := by rw [hm]; exact h
        refine ⟨pos.symm (⟨m a, h'⟩, true), ?_⟩
        change F (pos (pos.symm _)) = a
        rw [Equiv.apply_symm_apply]
        exact hm a
      · refine ⟨pos.symm (⟨a, h⟩, false), ?_⟩
        change F (pos (pos.symm _)) = a
        rw [Equiv.apply_symm_apply]
        rfl
  · rintro (⟨i, b⟩ | ⟨i, b⟩) <;> cases b <;>
      simp [oppositeEndpoint, F, pos, Equiv.sumProdDistrib] <;> exact (hm _).symm
  · rintro (⟨i, b⟩ | ⟨i, b⟩)
    · have hp : g (rep (.inl i)).1 = γ := (eR i).2
      cases b <;> simpa [F, pos, Equiv.sumProdDistrib, hg] using hp
    · have hp' : ¬g (rep (.inr i)).1 = γ := (eS i).2
      have hp : g (rep (.inr i)).1 = !γ := by
        revert hp'
        cases g (rep (.inr i)).1 <;> cases γ <;> simp
      cases b <;> simpa [F, pos, Equiv.sumProdDistrib, hg] using hp
  · have h1 := Fintype.card_congr (movedPairs m hm)
    have h2 := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum] at h1 h2
    have h3 : Fintype.card {a // a < m a} = Fintype.card L := Fintype.card_congr (Equiv.refl _)
    omega

private theorem exists_shift {r : ℕ} (k i : Fin r) (c b : Bool) :
    ∃ σ : Fin r × Bool ≃ Fin r × Bool,
      (∀ p : Fin r × Bool, σ (p.1, !p.2) = ((σ p).1, !(σ p).2)) ∧ σ (k, c) = (i, b) := by
  let w := xor c b
  refine ⟨⟨fun p => (Equiv.swap k i p.1, xor p.2 w), fun p => (Equiv.swap k i p.1, xor p.2 w),
    ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩
    cases y <;> cases w <;> simp
  · rintro ⟨x, y⟩
    cases y <;> cases w <;> simp
  · rintro ⟨x, y⟩
    cases y <;> cases w <;> simp
  · simp only [Equiv.coe_fn_mk, Equiv.swap_apply_left, w]
    cases c <;> cases b <;> rfl

private theorem Enumeration.shift {I : Type} {r s : ℕ} {m : I → I} {g : I → Bool} {γ : Bool}
    {d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I} (hd : Enumeration m g γ d)
    (σL : Fin r × Bool ≃ Fin r × Bool) (σR : Fin s × Bool ≃ Fin s × Bool)
    (hL : ∀ p : Fin r × Bool, σL (p.1, !p.2) = ((σL p).1, !(σL p).2))
    (hR : ∀ p : Fin s × Bool, σR (p.1, !p.2) = ((σR p).1, !(σR p).2)) :
    Enumeration m g γ ((Equiv.sumCongr σL σR).toEmbedding.trans d) := by
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h1]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(Equiv.sumCongr σL σR).symm u, by simp⟩
  · rintro (⟨i, b⟩ | ⟨i, b⟩)
    · change d (.inl (σL (i, !b))) = m (d (.inl (σL (i, b))))
      rw [hL (i, b)]
      exact h2 (.inl (σL (i, b)))
    · change d (.inr (σR (i, !b))) = m (d (.inr (σR (i, b))))
      rw [hR (i, b)]
      exact h2 (.inr (σR (i, b)))
  · rintro (p | p)
    · exact h3 (.inl (σL p))
    · exact h3 (.inr (σR p))

/-- Choose the midpoint placement on one side. The groups are named so that
a touched midpoint vertex is the second one. -/
private theorem sidePlacement {I : Type} [Fintype I] [DecidableEq I] (j : ℕ)
    (hI : Fintype.card I = 2*j+1) (m : I → I) (hm : Function.Involutive m)
    (g : I → Bool) (hg : ∀ a, g (m a) = g a) (x₀ x₁ : I) (hx : x₀ ≠ x₁)
    (h₀ : m x₀ ≠ x₀ → g x₀ = true) (h₁ : m x₁ ≠ x₁ → g x₁ = false)
    (hcount : Fintype.card {a // m a ≠ a} < 2*j ∨ (m x₀ ≠ x₀ ∧ m x₁ ≠ x₁)) :
    ∃ (r s : ℕ) (d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I) (z t : I), z ≠ t ∧
      MidpointPlacement j r s d z t ∧ (∀ a, a ∈ Set.range d ↔ m a ≠ a) ∧
      (∀ u, d (oppositeEndpoint u) = m (d u)) ∧
      (∀ u, Sum.elim (fun _ => z) (fun _ => t) u = if g (d u) then x₁ else x₀) := by
  classical
  have hsub : Fintype.card {a // m a ≠ a} = (Finset.univ.filter fun a => m a ≠ a).card :=
    Fintype.card_subtype _
  have total : Fintype.card {a // m a ≠ a} ≤ 2*j+1 := hI ▸ Fintype.card_subtype_le _
  -- locate a touched vertex in the first or second group of an enumeration
  have locate {r s : ℕ} {γ : Bool} {d : (Fin r × Bool) ⊕ (Fin s × Bool) ↪ I}
      (hd : Enumeration m g γ d) (a : I) (ha : m a ≠ a) :
      (g a = γ → ∃ i b, d (.inl (i, b)) = a) ∧ (g a = !γ → ∃ i b, d (.inr (i, b)) = a) := by
    obtain ⟨u, hu⟩ := (hd.1 a).2 ha
    have hgu := hd.2.2 u
    rw [hu] at hgu
    rcases u with ⟨i, b⟩ | ⟨i, b⟩
    · refine ⟨fun _ => ⟨i, b, hu⟩, fun h => ?_⟩
      simp only [Sum.elim_inl] at hgu
      cases γ <;> simp_all
    · refine ⟨fun h => ?_, fun _ => ⟨i, b, hu⟩⟩
      simp only [Sum.elim_inr] at hgu
      cases γ <;> simp_all
  by_cases T₀ : m x₀ = x₀ <;> by_cases T₁ : m x₁ = x₁
  · -- both midpoint vertices untouched
    obtain ⟨r, s, d, hd, hcard⟩ := sideEnum m hm g hg false
    have two : Fintype.card {a // m a ≠ a} + 2 ≤ 2*j+1 := by
      rw [hsub, ← hI, ← Finset.card_univ]
      have hs : (Finset.univ.filter fun a => m a ≠ a) ⊆ (Finset.univ.erase x₀).erase x₁ := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => ha (h ▸ T₁), fun h => ha (h ▸ T₀)⟩
      have := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (by simpa using Ne.symm hx),
        Finset.card_erase_of_mem (Finset.mem_univ _)] at this
      have : 2 ≤ (Finset.univ : Finset I).card := by
        rw [Finset.card_univ, hI]
        have : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h | h
          · subst h
            exact absurd (Fintype.card_le_one_iff.mp (by omega) x₀ x₁) hx
          · exact h
        omega
      omega
    refine ⟨r, s, d, x₀, x₁, hx, .reserved (fun h => ((hd.1 x₀).1 h) T₀)
      (fun h => ((hd.1 x₁).1 h) T₁) (by omega), hd.1, hd.2.1, ?_⟩
    rintro (p | p)
    · simp [hd.2.2 (.inl p)]
    · simp [hd.2.2 (.inr p)]
  · -- only the second named midpoint is touched
    obtain ⟨r, s, d, hd, hcard⟩ := sideEnum m hm g hg false
    obtain ⟨i, b, hib⟩ := (locate hd x₁ T₁).1 (h₁ T₁)
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    obtain ⟨σ, hσ, hσk⟩ := exists_shift ⟨0, hr⟩ i true b
    have hd' := hd.shift σ (Equiv.refl _) hσ (fun _ => rfl)
    refine ⟨r, s, _, x₀, x₁, hx, .oneTouched (fun h => ((hd'.1 x₀).1 h) T₀) hr ?_ ?_,
      hd'.1, hd'.2.1, ?_⟩
    · change d (.inl (σ (⟨0, hr⟩, true))) = x₁
      rw [hσk, hib]
    · rcases hcount with h | h
      · omega
      · exact absurd T₀ h.1
    · rintro (p | p) <;> rw [hd'.2.2] <;> rfl
  · -- only the first named midpoint is touched: swap the roles of the groups
    obtain ⟨r, s, d, hd, hcard⟩ := sideEnum m hm g hg true
    obtain ⟨i, b, hib⟩ := (locate hd x₀ T₀).1 (h₀ T₀)
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    obtain ⟨σ, hσ, hσk⟩ := exists_shift ⟨0, hr⟩ i true b
    have hd' := hd.shift σ (Equiv.refl _) hσ (fun _ => rfl)
    refine ⟨r, s, _, x₁, x₀, Ne.symm hx,
      .oneTouched (fun h => ((hd'.1 x₁).1 h) T₁) hr ?_ ?_, hd'.1, hd'.2.1, ?_⟩
    · change d (.inl (σ (⟨0, hr⟩, true))) = x₀
      rw [hσk, hib]
    · rcases hcount with h | h
      · omega
      · exact absurd T₁ h.2
    · rintro (p | p) <;> rw [hd'.2.2] <;> rfl
  · -- both midpoint vertices touched
    obtain ⟨r, s, d, hd, hcard⟩ := sideEnum m hm g hg false
    obtain ⟨i, b, hib⟩ := (locate hd x₁ T₁).1 (h₁ T₁)
    obtain ⟨k, c, hkc⟩ := (locate hd x₀ T₀).2 (h₀ T₀)
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    obtain ⟨σ, hσ, hσk⟩ := exists_shift ⟨0, hr⟩ i true b
    obtain ⟨τ, hτ, hτk⟩ := exists_shift ⟨0, hs⟩ k false c
    have hd' := hd.shift σ τ hσ hτ
    refine ⟨r, s, _, x₀, x₁, hx, .bothTouched hr hs ?_ ?_ (by omega), hd'.1, hd'.2.1, ?_⟩
    · change d (.inr (τ (⟨0, hs⟩, false))) = x₀
      rw [hτk, hkc]
    · change d (.inl (σ (⟨0, hr⟩, true))) = x₁
      rw [hσk, hib]
    · rintro (p | p) <;> rw [hd'.2.2] <;> rfl

private theorem card_filter_image {I α : Type} [Fintype I] (S : Finset α) (φ : I → α)
    (hφ : Function.Injective φ) (hS : ∀ x, x ∈ S ↔ ∃ a, φ a = x) (P : α → Prop)
    [DecidablePred P] : Fintype.card {a // P (φ a)} = (S.filter P).card := by
  classical
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.ofBijective
    (fun a => ⟨φ a.1, Finset.mem_filter.2 ⟨(hS _).2 ⟨a.1, rfl⟩, a.2⟩⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (hφ (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨hxS, hP⟩ := Finset.mem_filter.1 hx
    obtain ⟨a, rfl⟩ := (hS x).1 hxS
    exact ⟨⟨a, hP⟩, rfl⟩

lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

/-- Two-group matching defects with the hypotheses split by side. -/
theorem two_group_defects_aux : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (grp : Fin (2 * n) → Bool)
        (a0 a1 : Fin (2 * n)), A.card = n →
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) → Set.InjOn f A →
        (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ w ∈ Aᶜ, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → grp x = grp y) →
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, x ≠ y → ¬ G.Adj x y → grp x = grp y) →
        (∀ x ∈ A, ∀ y ∈ Aᶜ, G.Adj x y → y ≠ f x → grp x = grp y) →
        a0 ∈ A → a1 ∈ A → a0 ≠ a1 →
        ((∃ y ∈ A, y ≠ a0 ∧ ¬ G.Adj a0 y) → grp a0 = true) →
        ((∃ y ∈ Aᶜ, y ≠ f a0 ∧ ¬ G.Adj (f a0) y) → grp (f a0) = true) →
        ((∃ y ∈ A, y ≠ a1 ∧ ¬ G.Adj a1 y) → grp a1 = false) →
        ((∃ y ∈ Aᶜ, y ≠ f a1 ∧ ¬ G.Adj (f a1) y) → grp (f a1) = false) →
        ((A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ((∃ y ∈ A, y ≠ a0 ∧ ¬ G.Adj a0 y) ∧ (∃ y ∈ A, y ≠ a1 ∧ ¬ G.Adj a1 y))) →
        ((Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ((∃ y ∈ Aᶜ, y ≠ f a0 ∧ ¬ G.Adj (f a0) y) ∧ (∃ y ∈ Aᶜ, y ≠ f a1 ∧ ¬ G.Adj (f a1) y))) →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n hodd _ G _ hreg A f grp a0 a1 hA hf hinj hmA hmB hgA hgB hgC ha0 ha1 hne
    h0A h0B h1A h1B hcA hcB
  classical
  obtain ⟨j, hj⟩ := hodd
  let I := {x // x ∈ A}
  have hIn : Fintype.card I = n := by simp [I, hA]
  have hI : Fintype.card I = 2 * j + 1 := hIn.trans hj
  have fout : ∀ a : I, f a.1 ∈ Aᶜ := fun a => Finset.mem_compl.2 (hf a.1 a.2).1
  let e : Sum I I → Fin (2 * n) := Sum.elim (fun a => a.1) (fun a => f a.1)
  have einj : Function.Injective e := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : a.1 = f b.1 := h
      exact ((hf b.1 b.2).1 (h' ▸ a.2)).elim
    · have h' : f a.1 = b.1 := h
      exact ((hf a.1 a.2).1 (h'.symm ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (hinj a.2 b.2 h))
  have ebij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨einj, ?_⟩
    simp only [Fintype.card_sum, hIn, Fintype.card_fin]; ring
  let E := Equiv.ofBijective e ebij
  have hE : ∀ u, E u = e u := fun _ => rfl
  let G' : SimpleGraph (Sum I I) := G.comap e
  have hreg' : G'.IsRegularOfDegree (2 * j + 1) := by
    intro u
    have hdeg : G'.degree u = G.degree (e u) := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.subtypeEquiv E (fun v => Iff.rfl))
    rw [hdeg, hreg (e u), hj]
  have ne_of : ∀ a b : I, a ≠ b → a.1 ≠ b.1 := fun a b h h' => h (Subtype.ext h')
  have fne_of : ∀ a b : I, a ≠ b → f a.1 ≠ f b.1 :=
    fun a b h h' => h (Subtype.ext (hinj a.2 b.2 h'))
  have fsurj : ∀ y ∈ Aᶜ, ∃ b : I, f b.1 = y := by
    intro y hy
    obtain ⟨u, hu⟩ := ebij.2 y
    rcases u with b | b
    · exact absurd (hu ▸ b.2) (Finset.mem_compl.1 hy)
    · exact ⟨b, hu⟩
  have deg (v : Sum I I) :
      Fintype.card {b : I // G'.Adj v (.inl b)} +
        Fintype.card {b : I // G'.Adj v (.inr b)} = 2*j+1 := by
    have he := Fintype.card_congr (Equiv.subtypeSum (p := G'.Adj v))
    rw [Fintype.card_sum] at he
    exact he.symm.trans ((G'.card_neighborSet_eq_degree v).trans (hreg'.degree_eq v))
  obtain ⟨mL, hmL, touchL, mneL, extraL, crossL⟩ := sideStructure j hI
    (fun a b => G'.Adj (.inl a) (.inl b)) (fun a b => G'.Adj (.inl a) (.inr b))
    (fun h => G'.adj_symm h) (fun a => deg (.inl a)) (fun a => (hf a.1 a.2).2)
    (fun a b d hab had h1 h2 => Subtype.ext
      (hmA a.1 a.2 b.1 b.2 d.1 d.2 (ne_of a b hab) (ne_of a d had) h1 h2))
  obtain ⟨mR, hmR, touchR, mneR, extraR, crossR⟩ := sideStructure j hI
    (fun a b => G'.Adj (.inr a) (.inr b)) (fun a b => G'.Adj (.inr a) (.inl b))
    (fun h => G'.adj_symm h) (fun a => (Nat.add_comm _ _).trans (deg (.inr a)))
    (fun a => G'.adj_symm ((hf a.1 a.2).2))
    (fun a b d hab had h1 h2 => Subtype.ext (hinj b.2 d.2 (hmB _ (fout a) _ (fout b) _ (fout d)
      (fne_of a b hab) (fne_of a d had) h1 h2)))
  -- touched vertices in plain terms
  have tL : ∀ a : I, (∃ y ∈ A, y ≠ a.1 ∧ ¬ G.Adj a.1 y) ↔ mL a ≠ a := by
    intro a
    rw [touchL]
    constructor
    · rintro ⟨y, hy, hya, hadj⟩
      exact ⟨⟨y, hy⟩, fun h => hya (congrArg Subtype.val h).symm, hadj⟩
    · rintro ⟨b, hb, hadj⟩
      exact ⟨b.1, b.2, fun h => hb (Subtype.ext h.symm), hadj⟩
  have tR : ∀ a : I, (∃ y ∈ Aᶜ, y ≠ f a.1 ∧ ¬ G.Adj (f a.1) y) ↔ mR a ≠ a := by
    intro a
    rw [touchR]
    constructor
    · rintro ⟨y, hy, hya, hadj⟩
      obtain ⟨b, rfl⟩ := fsurj y hy
      exact ⟨b, fun h => hya (h ▸ rfl), hadj⟩
    · rintro ⟨b, hb, hadj⟩
      exact ⟨f b.1, fout b, fne_of b a (Ne.symm hb), hadj⟩
  let gL : I → Bool := fun a => grp a.1
  let gR : I → Bool := fun a => grp (f a.1)
  have hgL : ∀ a, gL (mL a) = gL a := by
    intro a
    by_cases h : mL a = a
    · rw [h]
    · exact hgA _ (mL a).2 _ a.2 (ne_of _ _ h) (fun hadj => mneL a h (G.adj_symm hadj))
  have hgR : ∀ a, gR (mR a) = gR a := by
    intro a
    by_cases h : mR a = a
    · rw [h]
    · exact hgB _ (fout _) _ (fout a) (fne_of _ _ h) (fun hadj => mneR a h (G.adj_symm hadj))
  let x₀ : I := ⟨a0, ha0⟩
  let x₁ : I := ⟨a1, ha1⟩
  have hx : x₀ ≠ x₁ := fun h => hne (congrArg Subtype.val h)
  have cardL : Fintype.card {a : I // mL a ≠ a} =
      (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card := by
    rw [← card_filter_image A (fun a : I => a.1) (fun a b h => Subtype.ext h)
      (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => (tL a).symm))
  have cardR : Fintype.card {a : I // mR a ≠ a} =
      (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card := by
    rw [← card_filter_image Aᶜ (fun a : I => f a.1)
      (fun a b h => Subtype.ext (hinj a.2 b.2 h))
      (fun x => ⟨fun hx => fsurj x hx, by rintro ⟨a, rfl⟩; exact fout a⟩)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => (tR a).symm))
  obtain ⟨rL, sL, dL, zL, tL', hzL, placeL, rangeL, oppL, elimL⟩ :=
    sidePlacement j hI mL hmL gL hgL x₀ x₁ hx
      (fun h => h0A ((tL x₀).2 h)) (fun h => h1A ((tL x₁).2 h)) (by
        rcases hcA with h | ⟨h0, h1⟩
        · left; rw [cardL]; omega
        · exact Or.inr ⟨(tL x₀).1 h0, (tL x₁).1 h1⟩)
  obtain ⟨rR, sR, dR, zR, tR', hzR, placeR, rangeR, oppR, elimR⟩ :=
    sidePlacement j hI mR hmR gR hgR x₀ x₁ hx
      (fun h => h0B ((tR x₀).2 h)) (fun h => h1B ((tR x₁).2 h)) (by
        rcases hcB with h | ⟨h0, h1⟩
        · left; rw [cardR]; omega
        · exact Or.inr ⟨(tR x₀).1 h0, (tR x₁).1 h1⟩)
  obtain ⟨c, hcs, hcp⟩ := twoColourMatchingDefects_oneFactorable j rL sL rR sR hI G'
    dL dR zL tL' zR tR' hzL hzR placeL placeR
    (fun u => by rw [oppL u]; exact mneL _ ((rangeL _).1 ⟨u, rfl⟩))
    (fun u => by rw [oppR u]; exact mneR _ ((rangeR _).1 ⟨u, rfl⟩))
    extraL extraR (by
      intro a b hab hn
      obtain ⟨u, hu⟩ := (rangeL a).2 (crossL a b hab hn)
      obtain ⟨v, hv⟩ := (rangeR b).2 (crossR b a (G'.adj_symm hab) (Ne.symm hn))
      refine ⟨u, v, hu, hv, ?_⟩
      show Sum.elim (fun _ => zL) (fun _ => tL') u = Sum.elim (fun _ => zR) (fun _ => tR') v ∧
        Sum.elim (fun _ => zL) (fun _ => tL') u ≠ a ∧ Sum.elim (fun _ => zR) (fun _ => tR') v ≠ b
      rw [elimL u, elimR v, hu, hv]
      have hga : gL a = gR b := hgC a.1 a.2 (f b.1) (fout b) hab (fne_of b a (Ne.symm hn))
      have ta := crossL a b hab hn
      have tb := crossR b a (G'.adj_symm hab) (Ne.symm hn)
      have keyL : ∀ (b : Bool) (a : I), gL a = b → mL a ≠ a → (if b then x₁ else x₀) ≠ a := by
        intro b a hb ta he
        cases b
        · simp only [Bool.false_eq_true, if_false] at he
          subst he
          exact Bool.false_ne_true (hb.symm.trans (h0A ((tL x₀).2 ta)))
        · simp only [if_true] at he
          subst he
          exact Bool.false_ne_true ((h1A ((tL x₁).2 ta)).symm.trans hb)
      have keyR : ∀ (b : Bool) (a : I), gR a = b → mR a ≠ a → (if b then x₁ else x₀) ≠ a := by
        intro b a hb ta he
        cases b
        · simp only [Bool.false_eq_true, if_false] at he
          subst he
          exact Bool.false_ne_true (hb.symm.trans (h0B ((tR x₀).2 ta)))
        · simp only [if_true] at he
          subst he
          exact Bool.false_ne_true ((h1B ((tR x₁).2 ta)).symm.trans hb)
      exact ⟨by rw [hga], keyL _ a rfl ta, keyR _ b rfl tb⟩)
  let q : I ≃ Fin n := Fintype.equivFinOfCardEq hIn
  refine coloring_of_pair' G (fun x y => q (c (E.symm x) (E.symm y))) (fun x y => by rw [hcs]) ?_
  intro v y w hvy hvw h
  have h' := q.injective h
  have ad : ∀ x : Fin (2 * n), G.Adj v x → G'.Adj (E.symm v) (E.symm x) := by
    intro x hx
    change G.Adj (e (E.symm v)) (e (E.symm x))
    rw [← hE, ← hE, E.apply_symm_apply, E.apply_symm_apply]; exact hx
  have := hcp _ _ _ (ad y hvy) (ad w hvw) h'
  simpa using congrArg E this

/-- Two-group matching defects on the site's vertex type. A balanced split
`A | Aᶜ` has missing internal edges forming a matching on each side and a cross
perfect matching `f : A → Aᶜ`. The function `grp` is constant along missing
internal edges and along cross edges outside the matching, so it splits the
alternating cycles into two groups. The matching edges at `a0` and `a1` are
distinct, and neither end of the edge at `a0` (resp. `a1`) is touched by group
`false` (resp. `true`). On each side, either fewer than `n - 1` vertices are
touched (that is, fewer than `(n - 1)/2` defects), or the two matching edge
ends on that side are both touched. -/
theorem two_group_defects_site : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (grp : Fin (2 * n) → Bool)
        (a0 a1 : Fin (2 * n)), A.card = n →
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) → Set.InjOn f A →
        (∀ x y w, (x ∈ A ↔ y ∈ A) → (x ∈ A ↔ w ∈ A) → x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w →
          y = w) →
        (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y ≠ f x → grp x = grp y) →
        (∀ x y, (x ∈ A ↔ y ∈ A) → x ≠ y → ¬ G.Adj x y → grp x = grp y ∧
          (x = a0 ∨ x = f a0 → grp x = true) ∧ (x = a1 ∨ x = f a1 → grp x = false)) →
        a0 ∈ A → a1 ∈ A → a0 ≠ a1 →
        ((A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∈ A, ∃ w ∈ A, y ≠ a0 ∧ w ≠ a1 ∧ ¬ G.Adj a0 y ∧ ¬ G.Adj a1 w) →
        ((Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card < n - 1 ∨
          ∃ y ∉ A, ∃ w ∉ A, y ≠ f a0 ∧ w ≠ f a1 ∧ ¬ G.Adj (f a0) y ∧ ¬ G.Adj (f a1) w) →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n hodd hn G _ hreg A f grp a0 a1 hA hf hinj hm hgC hg ha0 ha1 hne hcA hcB
  have outA : ∀ {y}, y ∈ Aᶜ → y ∉ A := fun hy => Finset.mem_compl.1 hy
  refine two_group_defects_aux n hodd hn G hreg A f grp a0 a1 hA hf hinj
    (fun x hx y hy w hw => hm x y w (iff_of_true hx hy) (iff_of_true hx hw))
    (fun x hx y hy w hw => hm x y w (iff_of_false (outA hx) (outA hy)) (iff_of_false (outA hx) (outA hw)))
    (fun x hx y hy hxy h => (hg x y (iff_of_true hx hy) hxy h).1)
    (fun x hx y hy hxy h => (hg x y (iff_of_false (outA hx) (outA hy)) hxy h).1)
    (fun x hx y hy => hgC x hx y (outA hy)) ha0 ha1 hne ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, hy, hya, h⟩
    exact (hg a0 y (iff_of_true ha0 hy) (Ne.symm hya) h).2.1 (Or.inl rfl)
  · rintro ⟨y, hy, hya, h⟩
    exact (hg (f a0) y (iff_of_false (hf a0 ha0).1 (outA hy)) (Ne.symm hya) h).2.1 (Or.inr rfl)
  · rintro ⟨y, hy, hya, h⟩
    exact (hg a1 y (iff_of_true ha1 hy) (Ne.symm hya) h).2.2 (Or.inl rfl)
  · rintro ⟨y, hy, hya, h⟩
    exact (hg (f a1) y (iff_of_false (hf a1 ha1).1 (outA hy)) (Ne.symm hya) h).2.2 (Or.inr rfl)
  · rcases hcA with h | ⟨y, hy, w, hw, hya, hwa, h0, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨y, hy, hya, h0⟩, ⟨w, hw, hwa, h1⟩⟩
  · rcases hcB with h | ⟨y, hy, w, hw, hya, hwa, h0, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨y, Finset.mem_compl.2 hy, hya, h0⟩, ⟨w, Finset.mem_compl.2 hw, hwa, h1⟩⟩

end OneFactorization.MatchingDefects

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OneFactorization.MatchingDefects.two_group_defects_site
