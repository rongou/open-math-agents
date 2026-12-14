import OMAStatements.S_oeis_a279144

/-!
# Extremal populations on the axis of Rule 137

At an even site a dark cell lights on the next step, and two lit stages
are followed by a dark stage. Thus dark stages are two or three steps apart.
In a word of length 2P+1 there are at most P+1 dark stages. In a word of
length 3P+2 there are at least P. Equality fixes the entire word in each case.

The two hypotheses ask for saturation of these bounds on disjoint pairs of
even columns at arbitrarily large dyadic scales. Each hypothesis counts all
dark cells in a box without specifying when individual cells are dark.
The scales witnessing the two hypotheses may differ. The parity update on
the even axis sites then determines the odd sites, starting at position one.

The local Rule 137 lemmas follow the A279143 R1 reduction by @mw079 and
the preceding A279141 work by @connoranderson. The moving-front certificate
adapts the A279141 verification of depth 31 by @teamwong111, following
@zxcipo753. The recurrence and power series calculation is from the
A279144 R1 reduction by @qu1r0ra (PR 37879).
-/

namespace OMA.R_oeis_a279144_R2
open Finset PowerSeries OMA.S_oeis_a279144

/-- At arbitrarily large dyadic scales, the two columns at offsets 2 and 4
attain the maximum possible dark population. -/
def H1 : Prop := ∀ m : ℕ, ∃ e ≥ m, let P := 2^e
  P * (2*(P+1)) ≤ ∑ k ∈ range P, ∑ j ∈ range (2*P+1),
    let dark := fun r : ℕ => (!cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0).toNat
    dark 2 + dark 4

/-- At arbitrarily large dyadic scales, the two columns at offsets 6 and 8
attain the minimum possible dark population. -/
def H2 : Prop := ∀ m : ℕ, ∃ e ≥ m, let P := 2^e
  (∑ k ∈ range P, ∑ j ∈ range (3*P+2),
    let dark := fun r : ℕ => (!cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0).toNat
    dark 6 + dark 8) ≤ P * (2*P)

theorem mirrorX (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega,ih]
    ac_rfl

theorem mirrorY (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega,ih]
    ac_rfl

theorem swap (t : ℕ) (x y : ℤ) : cell 137 t x y = cell 137 t y x := by
  induction t generalizing x y with
  | zero => simp only [cell,and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y,ih (x+1) y,ih (x-1) y,ih x (y+1),ih x (y-1)]
    ac_rfl

private theorem adjacent_abs (u v : ℤ) (hl : u-1≤v) (hr : v≤u+1) : |u| ≤ |v|+1 := by
  have hv := abs_le.mp (le_refl |v|)
  exact abs_le.mpr (by omega)

theorem outside (t : ℕ) (x y : ℤ) (h : (t:ℤ) < |x| + |y|) :
    cell 137 t x y = decide (t%2=1) := by
  induction t generalizing x y with
  | zero =>
    change decide (x=0 ∧ y=0) = false
    apply decide_eq_false
    rintro ⟨rfl,rfl⟩
    simp at h
  | succ t ih =>
    have xp := adjacent_abs x (x+1) (by omega) (by omega)
    have xm := adjacent_abs x (x-1) (by omega) (by omega)
    have yp := adjacent_abs y (y+1) (by omega) (by omega)
    have ym := adjacent_abs y (y-1) (by omega) (by omega)
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rcases show t%2=0 ∨ t%2=1 by omega with h | h
    · simp [h,show (t+1)%2=1 by omega]
    · simp [h,show (t+1)%2=0 by omega]; decide

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem local_rules :
    (∀ (t : ℕ) (x y : ℤ), (x+y)%2=1 → cell 137 t x y=true →
      cell 137 t (x+1) y=true ∧ cell 137 t (x-1) y=true ∧
      cell 137 t x (y+1)=true ∧ cell 137 t x (y-1)=true) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 t x x =
      if x=0 then decide (t%2=0) else decide (t%2=1)) ∧
    (∀ t : ℕ, cell 137 t 1 0 = false) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 (t+1) x 0 =
      if x%2=0 then !cell 137 t x 0 || (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)
      else !(cell 137 t (x-1) 0 || cell 137 t (x+1) 0 || cell 137 t x 1)) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  /- On a diagonal the four neighbors occur in equal pairs, so no live cell survives. -/
  have diagonal_flip (t : ℕ) (x : ℤ) : cell 137 (t+1) x x = !cell 137 t x x := by
    rw [cell_step]
    cases h : cell 137 t x x with
    | false => exact dark_even_birth (cell_dominated t) x x (by omega) h
    | true =>
      unfold step
      rw [h,swap t (x+1) x,swap t (x-1) x]
      cases cell 137 t x (x+1) <;> cases cell 137 t x (x-1) <;> decide

  have diagonal_phase (t : ℕ) (x : ℤ) :
      cell 137 t x x = if x=0 then decide (t%2=0) else decide (t%2=1) := by
    induction t with
    | zero => by_cases h : x=0 <;> simp [cell,h]
    | succ t ih =>
      rw [diagonal_flip,ih]
      by_cases hx : x=0 <;> rcases show t%2=0 ∨ t%2=1 by omega with hp|hp <;>
        simp [hx,hp,show (t+1)%2=1-t%2 by omega]

  have first_axis_off (t : ℕ) : cell 137 t 1 0 = false := by
    cases h : cell 137 t 1 0 with
    | false => rfl
    | true =>
      obtain ⟨_,w,n,_⟩ := cell_dominated t 1 0 (by decide) h
      change cell 137 t 0 0 = true at w
      change cell 137 t 1 1 = true at n
      rw [diagonal_phase] at w n
      simp at w n
      omega

  let axisNext (x : ℤ) (c l r u : Bool) : Bool :=
    if x%2=0 then !c || (l ^^ r) else !(l || r || u)

  /- Reflection cancels the two transverse contributions in the parity test for survival. -/
  have native_axis_update (t : ℕ) (x : ℤ) :
      cell 137 (t+1) x 0 = axisNext x (cell 137 t x 0) (cell 137 t (x-1) 0)
        (cell 137 t (x+1) 0) (cell 137 t x 1) := by
    rw [cell_step]
    unfold axisNext
    by_cases hp : x%2=0
    · rw [if_pos hp]
      cases hc : cell 137 t x 0 with
      | false => simpa using dark_even_birth (cell_dominated t) x 0 (by simpa using hp) hc
      | true =>
        unfold step
        simp only [hc,zero_add,zero_sub,mirrorY t x 1]
        cases cell 137 t (x-1) 0 <;> cases cell 137 t (x+1) 0 <;> cases cell 137 t x 1 <;> decide
    · rw [if_neg hp]
      apply Bool.eq_iff_iff.mpr
      rw [odd_birth_neighbors (cell_dominated t) x 0 (by omega)]
      simp [mirrorY t x 1,and_comm,and_left_comm]
  exact ⟨cell_dominated, diagonal_phase, first_axis_off, native_axis_update⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem edge :
    let phase (t : ℕ) : ℕ := if t < 32 then t else 32 + (t-32)%8
    let word (p : ℕ) : ℕ := (#[1, 0, 5, 0, 21, 0, 85, 0, 373, 160, 1045, 896, 5493, 160, 21525, 896, 87413, 160, 351253, 11136, 1377653, 57504, 5592085, 896, 22500725, 655520, 88169493, 3681152, 357893493, 57504, 1440044053, 41943936, 1347900789, 235536544, 1430346773, 3681152, 1968506229, 2684412064, 366302229, 2189427584] : Array ℕ)[p]?.getD 0
    ∀ t d : ℕ, d < 32 → d ≤ t → cell 137 t ((t:ℤ)-d) 0 = (word (phase t)).testBit d := by
  intro phase word t d hd ht
  -- Pack 32 depths and 32 transverse sites into one 1024-bit state.
  -- A stored bit is the difference from the alternating exterior.
  let mask := (2:ℕ)^1024-1
  let bottom := mask / (2^32-1)
  let top := bottom <<< 31
  let advance (q f : ℕ) : ℕ := Id.run do
    let c := (f <<< 32) &&& mask
    let e := (c <<< 32) &&& mask
    let n := (c >>> 1) &&& (mask ^^^ top)
    let s := ((c <<< 1) &&& (mask ^^^ bottom)) ||| ((c >>> 1) &&& bottom)
    let parity := f ^^^ e ^^^ n ^^^ s
    if q%2=0 then
      return (c ||| f ||| e ||| n ||| s) &&& (mask ^^^ (c &&& parity))
    else
      return (c &&& f &&& e &&& n &&& s) ||| ((mask ^^^ c) &&& parity)
  let checkpoints : Array ℕ := #[
    0x1,
    0x1000000000000000100000000000000050000000300000011000000080000015d0000000800000011000000030000000500000000000000010000000000000001,
    0x10000000000000005000000030000001100000008000000550000002200000115000000880000054500000220000011510000088000015d5500000880000011510000022000000545000000880000011500000022000000550000000800000011000000030000000500000000000000010000000000000001,
    0x23000141150000a08800055545000220200011505100088080015d55d5000880800011505100022020000555450000a08800014115000000230001005100000000000000110000000000000015000000280000005500000022000001550000000800000011000000030000000500000000000000010000000000000001,
    0x880820011505551022002200545454500882088011541140023a220005550540008a88a00115015000222000005050500008aa00001055500002283000055d100000880000011510000022000000545000000880000011500000022000000550000000800000011000000030000000500000000000000010000000000000001,
    0x8388e00117155000222a00005474500008e200001155400002000000054140000080a0000115500000220000005450000008800000115000000230000005100000000000000110000000000000015000000280000005500000022000001550000000800000011000000030000000500000000000000010000000000000001,
    0x88e000011550000022000000545000000880000011400000020000001540000008a00000015000002000000150500000aa00000455500002283000155d100000880000011510000022000000545000000880000011500000022000000550000000800000011000000030000000500000000000000010000000000000001,
    0x2a8e00014155000002a000144545000802200045455400222000015554140008880a0011515500022220000555450000a08800014115000000230001005100000000000000110000000000000015000000280000005500000022000001550000000800000011000000030000000500000000000000010000000000000001,
    0x888888e11515155022202200545454500882088011541140023a220005550540008a88a00115015000222000005050500008aa00001055500002283000055d100000880000011510000022000000545000000880000011500000022000000550000000800000011000000030000000500000000000000010000000000000001]
  let frame (s : ℕ) := (List.range (s%8)).foldl (fun f k => advance k f) checkpoints[s/8]!
  let edgePhase (t : ℕ) : ℕ :=
    if t < 34 then t else 34 + (t - 34) % 32

  let edgeRow (s : ℕ) (u y : ℤ) : Bool :=
    if u < 0 ∨ y < -31 ∨ 31 < y then decide (s % 2 = 1)
    else if s = 0 then decide (u = 0 ∧ y = 0)
    else (frame s).testBit (32 * u.toNat + y.natAbs) ^^ decide (s%2=1)

  let edgeUpdate (s : ℕ) (u y : ℤ) : Bool :=
    (137 : ℕ).testBit ((edgeRow s (u - 1) y).toNat + 2 * (
      (edgeRow s (u - 2) y).toNat + (edgeRow s u y).toNat +
      (edgeRow s (u - 1) (y + 1)).toNat + (edgeRow s (u - 1) (y - 1)).toNat))

  have edgeRow_neg_y (s : ℕ) (u y : ℤ) : edgeRow s u (-y) = edgeRow s u y := by
    unfold edgeRow
    have hcond : (u < 0 ∨ -y < -31 ∨ 31 < -y) ↔ (u < 0 ∨ y < -31 ∨ 31 < y) := by omega
    simp only [hcond, neg_eq_zero, Int.natAbs_neg]

  have edgeUpdate_neg_y (s : ℕ) (u y : ℤ) : edgeUpdate s u (-y) = edgeUpdate s u y := by
    unfold edgeUpdate
    have h1 : (-y : ℤ) + 1 = -(y - 1) := by omega
    have h2 : (-y : ℤ) - 1 = -(y + 1) := by omega
    rw [h1, h2, edgeRow_neg_y, edgeRow_neg_y, edgeRow_neg_y, edgeRow_neg_y, edgeRow_neg_y]
    ac_rfl

  have edgeRow_abs_y (s : ℕ) (u y : ℤ) : edgeRow s u |y| = edgeRow s u y := by
    rcases le_total 0 y with hy | hy
    · simp [abs_of_nonneg hy]
    · simp [abs_of_nonpos hy, edgeRow_neg_y]

  have edgeUpdate_abs_y (s : ℕ) (u y : ℤ) : edgeUpdate s u |y| = edgeUpdate s u y := by
    rcases le_total 0 y with hy | hy
    · simp [abs_of_nonneg hy]
    · simp [abs_of_nonpos hy, edgeUpdate_neg_y]

  have edge_check_part (lo hi : ℕ)
      (h : ∀ q ∈ List.range (hi - lo),
        ∀ (v : Fin 32) (w : Fin 33),
          edgeUpdate (lo + q) v.1 w.1 =
            edgeRow (if lo + q = 65 then 34 else lo + q + 1) v.1 w.1) :
      ∀ s : Fin 66, lo ≤ s.1 → s.1 < hi → ∀ (v : Fin 32) (w : Fin 33),
        edgeUpdate s.1 v.1 w.1 =
          edgeRow (if s.1 = 65 then 34 else s.1 + 1) v.1 w.1 := by
    intro s hs1 hs2 v w
    have hm : s.1 - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
    have heq : lo + (s.1 - lo) = s.1 := by omega
    simpa [heq] using h (s.1 - lo) hm v w

  have ec0 : ∀ q ∈ List.range (11 - 0), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (0 + q) v.1 w.1 = edgeRow (if 0 + q = 65 then 34 else 0 + q + 1) v.1 w.1 := by
    decide +kernel

  have ec1 : ∀ q ∈ List.range (22 - 11), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (11 + q) v.1 w.1 = edgeRow (if 11 + q = 65 then 34 else 11 + q + 1) v.1 w.1 := by
    decide +kernel

  have ec2 : ∀ q ∈ List.range (33 - 22), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (22 + q) v.1 w.1 = edgeRow (if 22 + q = 65 then 34 else 22 + q + 1) v.1 w.1 := by
    decide +kernel

  have ec3 : ∀ q ∈ List.range (44 - 33), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (33 + q) v.1 w.1 = edgeRow (if 33 + q = 65 then 34 else 33 + q + 1) v.1 w.1 := by
    decide +kernel

  have ec4 : ∀ q ∈ List.range (55 - 44), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (44 + q) v.1 w.1 = edgeRow (if 44 + q = 65 then 34 else 44 + q + 1) v.1 w.1 := by
    decide +kernel

  have ec5 : ∀ q ∈ List.range (66 - 55), ∀ (v : Fin 32) (w : Fin 33),
      edgeUpdate (55 + q) v.1 w.1 = edgeRow (if 55 + q = 65 then 34 else 55 + q + 1) v.1 w.1 := by
    decide +kernel

  have edge_transition (s : Fin 66) (u y : ℤ) (hu : u ≤ 31) :
      edgeUpdate s.1 u y = edgeRow (if s.1 = 65 then 34 else s.1 + 1) u y := by
    by_cases inner : 0 ≤ u ∧ -32 ≤ y ∧ y ≤ 32
    · rw [← edgeUpdate_abs_y, ← edgeRow_abs_y]
      have hy0 : 0 ≤ |y| := abs_nonneg y
      have hy32 : |y| ≤ 32 := by
        rcases le_total 0 y with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_nonpos h]; omega
      let v : Fin 32 := ⟨u.toNat, by omega⟩
      let w : Fin 33 := ⟨(|y|).toNat, by omega⟩
      have hv : (v.1 : ℤ) = u := by dsimp [v]; omega
      have hw : (w.1 : ℤ) = |y| := by dsimp [w]; omega
      rw [← hv, ← hw]
      rcases (by omega : s.1 < 11 ∨ (11 ≤ s.1 ∧ s.1 < 22) ∨ (22 ≤ s.1 ∧ s.1 < 33) ∨
          (33 ≤ s.1 ∧ s.1 < 44) ∨ (44 ≤ s.1 ∧ s.1 < 55) ∨ 55 ≤ s.1) with
        h | h | h | h | h | h
      · exact edge_check_part 0 11 ec0 s (by omega) h v w
      · exact edge_check_part 11 22 ec1 s h.1 h.2 v w
      · exact edge_check_part 22 33 ec2 s h.1 h.2 v w
      · exact edge_check_part 33 44 ec3 s h.1 h.2 v w
      · exact edge_check_part 44 55 ec4 s h.1 h.2 v w
      · exact edge_check_part 55 66 ec5 s h s.2 v w
    · have off (q : ℕ) (v z : ℤ) (h : v < 0 ∨ z < -31 ∨ 31 < z) :
          edgeRow q v z = decide (q % 2 = 1) := if_pos h
      simp only [edgeUpdate,
        off _ _ _ (show u - 1 < 0 ∨ y < -31 ∨ 31 < y by omega),
        off _ _ _ (show u < 0 ∨ y < -31 ∨ 31 < y by omega),
        off _ _ _ (show u - 2 < 0 ∨ y < -31 ∨ 31 < y by omega),
        off _ _ _ (show u - 1 < 0 ∨ y + 1 < -31 ∨ 31 < y + 1 by omega),
        off _ _ _ (show u - 1 < 0 ∨ y - 1 < -31 ∨ 31 < y - 1 by omega)]
      rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
      · have hs' : (if s.1 = 65 then 34 else s.1 + 1) % 2 = 1 := by split_ifs <;> omega
        simp [hs, hs']
      · have hs' : (if s.1 = 65 then 34 else s.1 + 1) % 2 = 0 := by split_ifs <;> omega
        simp [hs, hs']
        decide

  have edge_live (t : ℕ) (u y : ℤ) (hu : u ≤ 31) :
      cell 137 t ((t : ℤ) - u) y = edgeRow (edgePhase t) u y := by
    induction t generalizing u y with
    | zero =>
      simp only [edgePhase, show 0 < 34 by decide, if_true, edgeRow, Nat.cast_zero, zero_sub,
        cell, neg_eq_zero]
      split_ifs with h
      · change decide (u = 0 ∧ y = 0) = false
        exact decide_eq_false (by omega)
      · rfl
    | succ t ih =>
      have hbound : edgePhase t < 66 := by unfold edgePhase; split <;> omega
      have hnext : edgePhase (t + 1) = if edgePhase t = 65 then 34 else edgePhase t + 1 := by
        simp only [edgePhase]
        split_ifs <;> omega
      rw [hnext, cell]
      dsimp only
      have ab : ((t + 1 : ℕ) : ℤ) - u = (t : ℤ) - (u - 1) := by omega
      have ar : ((t + 1 : ℕ) : ℤ) - u + 1 = (t : ℤ) - (u - 2) := by omega
      have al : ((t + 1 : ℕ) : ℤ) - u - 1 = (t : ℤ) - u := by omega
      rw [ar, al, ab, ih (u - 1) y (by omega), ih u y hu, ih (u - 2) y (by omega),
        ih (u - 1) (y + 1) (by omega), ih (u - 1) (y - 1) (by omega)]
      exact edge_transition ⟨_, hbound⟩ u y hu

  have table : ∀ (s : Fin 66) (d : Fin 32), d.val ≤ s.val →
      edgeRow s d 0 = (word (phase s)).testBit d := by decide +kernel
  have hs : edgePhase t < 66 := by simp only [edgePhase]; split <;> omega
  have hsd : d ≤ edgePhase t := by simp only [edgePhase]; split <;> omega
  have hphase : phase (edgePhase t) = phase t := by unfold edgePhase phase; split_ifs <;> omega
  rw [edge_live t d 0 (by omega), ← hphase]
  exact table ⟨_,hs⟩ ⟨_,hd⟩ hsd


theorem even_update (t : ℕ) (x : ℤ) (hx : x%2=0) :
    cell 137 (t+1) x 0 =
      (!cell 137 t x 0 ^^ (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)) := by
  rw [local_rules.2.2.2, if_pos hx]
  have hL := local_rules.1 t (x-1) 0 (by omega)
  have hR := local_rules.1 t (x+1) 0 (by omega)
  rw [show x-1+1=x by omega] at hL
  rw [show x+1-1=x by omega] at hR
  cases a : cell 137 t x 0 <;> cases b : cell 137 t (x-1) 0 <;>
    cases c : cell 137 t (x+1) 0 <;> simp_all

theorem sixFromSchedules
    (dark : ∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+3:ℕ):ℤ) 0 = false ∧
      cell 137 (8*k+21+j) ((8*k+5:ℕ):ℤ) 0 = false ∧
      cell 137 (8*k+21+j) ((8*k+9:ℕ):ℤ) 0 = false)
    (pulse : ∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+7:ℕ):ℤ) 0 = decide (j%3=0))
    (t x : ℕ) (ht : x+21 ≤ t ∨ (x≤8 ∧ 21≤t)) :
    cell 137 (t+6) (x:ℤ) 0 = cell 137 t (x:ℤ) 0 := by
  have odd3 (s z : ℕ) (hz : z%2=1) (hs : z+19 ≤ s ∨ (z≤9 ∧ 21≤ s)) :
      cell 137 (s+3) (z:ℤ) 0 = cell 137 s (z:ℤ) 0 := by
    by_cases one : z = 1
    · subst z
      simp only [Nat.cast_one, local_rules.2.2.1]
    let k := (z-3)/8
    let j := s-(8*k+21)
    have hrep : z=8*k+3 ∨ z=8*k+5 ∨ z=8*k+7 ∨ z=8*k+9 := by dsimp [k]; omega
    have htime : 8*k+21+j=s := by dsimp [k,j]; omega
    have htime3 : 8*k+21+(j+3)=s+3 := by omega
    have d := dark k j
    have d' := dark k (j+3)
    have p := pulse k j
    have p' := pulse k (j+3)
    rw [htime] at d p
    rw [htime3] at d' p'
    rcases hrep with h|h|h|h
    · rw [h,d.1,d'.1]
    · rw [h,d.2.1,d'.2.1]
    · rw [h,p,p',Nat.add_mod]; simp
    · rw [h,d.2.2,d'.2.2]
  by_cases odd : x%2=1
  · exact (odd3 (t+3) x odd (by omega)).trans (odd3 t x odd (by omega))
  by_cases zero : x=0
  · subst x
    simp [local_rules.2.1, Nat.add_mod]
  let b (s : ℕ) := cell 137 s (x:ℤ) 0
  let f (s : ℕ) := cell 137 s ((x-1:ℕ):ℤ) 0 ^^ cell 137 s ((x+1:ℕ):ℤ) 0
  have hstep (s : ℕ) : b (s+1) = (!b s ^^ f s) := by
    have h := even_update s (x:ℤ) (by omega)
    simpa only [b,f,show ((x-1:ℕ):ℤ)=(x:ℤ)-1 by omega,Nat.cast_add,Nat.cast_one] using h
  have hf (s : ℕ) (hs : t ≤ s) : f (s+3) = f s := by
    simp only [f,odd3 s (x-1) (by omega) (by omega),odd3 s (x+1) (by omega) (by omega)]
  change b (t+6) = b t
  rw [hstep (t+5),hstep (t+4),hstep (t+3),hstep (t+2),hstep (t+1),hstep t,
    hf (t+2) (by omega),hf (t+1) (by omega),hf t (by omega)]
  cases b t <;> cases f t <;> cases f (t+1) <;> cases f (t+2) <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem fromSchedules
    (dark : ∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+3:ℕ):ℤ) 0 = false ∧
      cell 137 (8*k+21+j) ((8*k+5:ℕ):ℤ) 0 = false ∧
      cell 137 (8*k+21+j) ((8*k+9:ℕ):ℤ) 0 = false)
    (pulse : ∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+7:ℕ):ℤ) 0 = decide (j%3=0)) :
    type_of% @OMA.S_oeis_a279144.main := by
  let phase (t : ℕ) : ℕ := if t < 32 then t else 32 + (t-32)%8

  let word (p : ℕ) : ℕ := (#[1, 0, 5, 0, 21, 0, 85, 0, 373, 160, 1045, 896, 5493, 160, 21525, 896, 87413, 160, 351253, 11136, 1377653, 57504, 5592085, 896, 22500725, 655520, 88169493, 3681152, 357893493, 57504, 1440044053, 41943936, 1347900789, 235536544, 1430346773, 3681152, 1968506229, 2684412064, 366302229, 2189427584] : Array ℕ)[p]?.getD 0
  have lowAxisBit (t d : ℕ) (hd : d<32) (ht : d≤t) :
      cell 137 t ((t:ℤ)-d) 0 = (word (phase t)).testBit d := edge t d hd ht
  have earlyBit (s z : ℕ) (hs : s<32) (hz : z≤ s) :
      cell 137 s (z:ℤ) 0 = (word (phase s)).testBit (s-z) := by
    have a := lowAxisBit s (s-z) (by omega) (by omega)
    rwa [show (s:ℤ)-↑(s-z:ℕ)=z by omega] at a
  have six := sixFromSchedules dark pulse
  have shallowShift (t x : ℕ) (ht : 4 ≤ t) (hx : 0 < x) (hxt : x ≤ t) (hdepth : t-x < 32) :
      cell 137 (t+8) ((x+8:ℕ):ℤ) 0 = cell 137 t (x:ℤ) 0 := by
    have checked : ∀ (p : Fin 40) (d : Fin 32), 4 ≤ p.val → d.val < p.val →
        (word (phase (p+8 : ℕ))).testBit d = (word p).testBit d := by decide +kernel
    let d := t-x
    have ha := lowAxisBit t d hdepth (by dsimp [d]; omega)
    have hb := lowAxisBit (t+8) d hdepth (by dsimp [d]; omega)
    have h₁ : (t:ℤ)-d = x := by dsimp [d]; omega
    have h₂ : ((t+8:ℕ):ℤ)-d = ((x+8:ℕ):ℤ) := by omega
    have hp : phase t < 40 := by unfold phase; split <;> omega
    have hp4 : 4 ≤ phase t := by unfold phase; split <;> omega
    have hpd : d < phase t := by dsimp [d]; unfold phase; split <;> omega
    have hs : phase (t+8) = phase (phase t + 8) := by unfold phase; split_ifs <;> omega
    rw [h₁] at ha
    rw [h₂, hs] at hb
    exact hb.trans ((checked ⟨_,hp⟩ ⟨_,hdepth⟩ hp4 hpd).trans ha.symm)
  have hOne (t x : ℕ) (ht : 4≤t) (hx : 0<x) (hxt : x≤t) :
      cell 137 (t+8) ((x+8:ℕ):ℤ) 0 = cell 137 t (x:ℤ) 0 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases h : t-x<32
      · exact shallowShift t x ht hx hxt h
      have a := six (t-6) x (by omega)
      have b := six (t-6+8) (x+8) (by omega)
      rw [show t-6+6=t by omega] at a
      rw [show t-6+8+6=t+8 by omega] at b
      exact b.trans ((ih (t-6) (by omega) (by omega) (by omega)).trans a.symm)
  let c137 (n : ℕ) : ℤ :=
    match n % 6 with
    | 0 => 342
    | 1 => 5
    | 2 => 335
    | 3 => 7
    | 4 => 340
    | _ => 0
  let initial137 (n : ℕ) : ℤ :=
    match n with
    | 0 => 1
    | 1 => 0
    | 2 => 5
    | 3 => 0
    | 4 => 21
    | 5 => 0
    | 6 => 85
    | 7 => 0
    | 8 => 373
    | 9 => 160
    | 10 => 1045
    | 11 => 896
    | 12 => 5493
    | 13 => 160
    | 14 => 21525
    | 15 => 896
    | _ => 0
  have hTwo (t : ℕ) (ht : 4≤t) :
      (∑ x ∈ range 9, if cell 137 (t+8) (x:ℤ) 0 then (2:ℤ)^(8-x) else 0) -
        (if cell 137 t 0 0 then 1 else 0) = c137 (t+8) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases small : t<19
      · have bits : (∑ x ∈ range 9, if cell 137 (t+8) (x:ℤ) 0 then (2:ℤ)^(8-x) else 0) =
            ∑ x ∈ range 9, if (word (phase (t+8))).testBit (t+8-x) then (2:ℤ)^(8-x) else 0 := by
          apply sum_congr rfl
          intro x hx
          have h := mem_range.mp hx
          rw [earlyBit _ _ (by omega) (by omega)]
        have tab : ∀ p : Fin 19, 4≤p.val →
            (∑ x ∈ range 9, if (word (phase (p.val+8))).testBit (p.val+8-x) then (2:ℤ)^(8-x) else 0) -
            (if (word (phase p.val)).testBit p.val then 1 else 0) = c137 (p.val+8) := by decide +kernel
        have z0 := earlyBit t 0 (by omega) (by omega)
        simp only [Nat.cast_zero,Nat.sub_zero] at z0
        rw [bits,z0]
        exact tab ⟨_,small⟩ ht
      · have h := ih (t-6) (by omega) (by omega)
        have bits : (∑ x ∈ range 9, if cell 137 (t+8) (x:ℤ) 0 then (2:ℤ)^(8-x) else 0) =
            ∑ x ∈ range 9, if cell 137 (t-6+8) (x:ℤ) 0 then (2:ℤ)^(8-x) else 0 := by
          apply sum_congr rfl
          intro x hx
          have h := mem_range.mp hx
          have a := six (t-6+8) x (by omega)
          rw [show t-6+8+6=t+8 by omega] at a
          rw [a]
        have cen : cell 137 t 0 0 = cell 137 (t-6) 0 0 := by
          rw [local_rules.2.1,local_rules.2.1,show t%2=(t-6)%2 by omega]
        have cper : c137 (t-6+8) = c137 (t+8) := by
          unfold c137
          rw [show (t-6+8)%6 = (t+8)%6 by omega]
        rwa [bits,cen,← cper]
  have hinit (n : ℕ) (hn : n<16) : a n = initial137 n := by
    unfold a
    have bits : (∑ k ∈ range (n+1), if cell 137 n (k:ℤ) 0 then (2:ℤ)^(n-k) else 0) =
          ∑ k ∈ range (n+1), if (word (phase n)).testBit (n-k) then (2:ℤ)^(n-k) else 0 := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      rw [earlyBit n k (by omega) (by omega)]
    rw [bits]
    have tab : ∀ p : Fin 16, (∑ k ∈ range (p.val+1), if (word (phase p.val)).testBit (p.val-k)
        then (2:ℤ)^(p.val-k) else 0) = initial137 p.val := by decide +kernel
    exact tab ⟨_,hn⟩
  have c137_rec (n : ℕ) (hn : 4 ≤ n) :
      c137 n = -c137 (n - 1) + c137 (n - 3) + c137 (n - 4) := by
    have hnmod : n % 6 < 6 := Nat.mod_lt _ (by decide)
    generalize h : n % 6 = r at hnmod
    have h₁ : (n - 1) % 6 = (r + 5) % 6 := by omega
    have h₃ : (n - 3) % 6 = (r + 3) % 6 := by omega
    have h₄ : (n - 4) % 6 = (r + 2) % 6 := by omega
    unfold c137
    rw [h, h₁, h₃, h₄]
    interval_cases r <;> decide

  have recur137 (b : ℕ → ℤ)
      (hshift : ∀ n, 12 ≤ n → b n - b (n - 8) = (2 : ℤ) ^ (n - 8) * c137 n)
      (n : ℕ) (hn : 16 ≤ n) :
      (b n : ℚ) = -2 * b (n - 1) + 8 * b (n - 3) + 16 * b (n - 4) +
        b (n - 8) + 2 * b (n - 9) - 8 * b (n - 11) - 16 * b (n - 12) := by
    have h₀ := hshift n (by omega)
    have h₁ := hshift (n - 1) (by omega)
    have h₃ := hshift (n - 3) (by omega)
    have h₄ := hshift (n - 4) (by omega)
    rw [show n - 1 - 8 = n - 9 by omega] at h₁
    rw [show n - 3 - 8 = n - 11 by omega] at h₃
    rw [show n - 4 - 8 = n - 12 by omega] at h₄
    have h : b n - b (n - 8) =
        -2 * (b (n - 1) - b (n - 9)) + 8 * (b (n - 3) - b (n - 11)) +
          16 * (b (n - 4) - b (n - 12)) := by
      rw [h₀, h₁, h₃, h₄, c137_rec n (by omega),
        show n - 8 = (n - 12) + 4 by omega, show n - 9 = (n - 12) + 3 by omega,
        show n - 11 = (n - 12) + 1 by omega]
      simp only [pow_add]
      ring
    have h' : b n = -2 * b (n - 1) + 8 * b (n - 3) + 16 * b (n - 4) +
        b (n - 8) + 2 * b (n - 9) - 8 * b (n - 11) - 16 * b (n - 12) := by linarith
    exact_mod_cast h'

  have gf137 (b : ℕ → ℤ)
      (hinit : ∀ n, n < 16 → b n = initial137 n)
      (hrec : ∀ n : ℕ, 16 ≤ n → (b n : ℚ) =
        -2 * b (n - 1) + 8 * b (n - 3) + 16 * b (n - 4) + b (n - 8) +
        2 * b (n - 9) - 8 * b (n - 11) - 16 * b (n - 12)) :
      mk (fun n => (b n : ℚ)) *
        (16 * X ^ 12 + 8 * X ^ 11 - 2 * X ^ 9 - X ^ 8 - 16 * X ^ 4 - 8 * X ^ 3 + 2 * X + 1 :
          PowerSeries ℚ) =
      -14336 * X ^ 15 - 2048 * X ^ 14 + 224 * X ^ 13 + 32 * X ^ 12 + 224 * X ^ 9 + 36 * X ^ 8 +
        2 * X ^ 7 + 5 * X ^ 6 + 2 * X ^ 5 + 5 * X ^ 4 + 2 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 := by
    set F : PowerSeries ℚ := mk (fun n => (b n : ℚ)) with hF
    have lhs : F *
        (16 * X ^ 12 + 8 * X ^ 11 - 2 * X ^ 9 - X ^ 8 - 16 * X ^ 4 - 8 * X ^ 3 + 2 * X + 1 :
          PowerSeries ℚ) =
        F + (16 : ℤ) • (F * X ^ 12) + (8 : ℤ) • (F * X ^ 11) + (-2 : ℤ) • (F * X ^ 9) +
          (-1 : ℤ) • (F * X ^ 8) + (-16 : ℤ) • (F * X ^ 4) + (-8 : ℤ) • (F * X ^ 3) +
          (2 : ℤ) • (F * X ^ 1) := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    have rhs :
        (-14336 * X ^ 15 - 2048 * X ^ 14 + 224 * X ^ 13 + 32 * X ^ 12 + 224 * X ^ 9 + 36 * X ^ 8 +
          2 * X ^ 7 + 5 * X ^ 6 + 2 * X ^ 5 + 5 * X ^ 4 + 2 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 :
          PowerSeries ℚ) =
        (-14336 : ℤ) • X ^ 15 + (-2048 : ℤ) • X ^ 14 + (224 : ℤ) • X ^ 13 + (32 : ℤ) • X ^ 12 +
          (224 : ℤ) • X ^ 9 + (36 : ℤ) • X ^ 8 + (2 : ℤ) • X ^ 7 + (5 : ℤ) • X ^ 6 +
          (2 : ℤ) • X ^ 5 + (5 : ℤ) • X ^ 4 + (2 : ℤ) • X ^ 3 + (5 : ℤ) • X ^ 2 +
          (2 : ℤ) • X ^ 1 + (1 : ℤ) • X ^ 0 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [lhs, rhs]
    ext n
    simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
    simp only [zsmul_eq_mul]
    by_cases hn : 16 ≤ n
    · have hr := hrec n hn
      simp only [show 12 ≤ n by omega, show 11 ≤ n by omega, show 9 ≤ n by omega,
        show 8 ≤ n by omega, show 4 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ n by omega,
        show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega,
        show n ≠ 12 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega,
        show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega,
        show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega, ite_true, ite_false]
      push_cast
      linarith
    · rw [hinit n (by omega), hinit (n - 12) (by omega), hinit (n - 11) (by omega),
        hinit (n - 9) (by omega), hinit (n - 8) (by omega), hinit (n - 4) (by omega),
        hinit (n - 3) (by omega), hinit (n - 1) (by omega)]
      interval_cases n <;> norm_num [initial137]


  have axis_shift (h₁ : ∀ t x : ℕ, 4 ≤ t → 0 < x → x ≤ t → cell 137 (t + 8) ((x + 8 : ℕ) : ℤ) 0 =
        cell 137 t (x : ℤ) 0) (h₂ : ∀ t : ℕ, 4 ≤ t →
        (∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0 then (2 : ℤ) ^ (8 - x) else 0) -
          (if cell 137 t 0 0 then 1 else 0) = c137 (t + 8)) (t : ℕ) (ht : 4 ≤ t) :
      a (t + 8) - a t = (2 : ℤ) ^ t * c137 (t + 8) := by
    unfold a
    rw [show t + 8 + 1 = 9 + t by omega, Finset.sum_range_add,
      Finset.sum_range_succ' (fun k => if cell 137 t (k : ℤ) 0 then (2 : ℤ) ^ (t - k) else 0)]
    have htail :
        (∑ x ∈ Finset.range t, if cell 137 (t + 8) ((9 + x : ℕ) : ℤ) 0
          then (2 : ℤ) ^ (t + 8 - (9 + x)) else 0) =
        ∑ x ∈ Finset.range t, if cell 137 t ((x + 1 : ℕ) : ℤ) 0
          then (2 : ℤ) ^ (t - (x + 1)) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show 9 + x = x + 1 + 8 by omega, h₁ t (x + 1) ht (by omega) (by omega),
        show t + 8 - (x + 1 + 8) = t - (x + 1) by omega]
    have hfront :
        (∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0
          then (2 : ℤ) ^ (t + 8 - x) else 0) =
        (2 : ℤ) ^ t *
          ∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0 then (2 : ℤ) ^ (8 - x) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show t + 8 - x = t + (8 - x) by omega, pow_add]
      split <;> rename_i hc <;> simp [hc]
    have hzero :
        (if cell 137 t (0 : ℤ) 0 then (2 : ℤ) ^ (t - 0) else 0) =
        (2 : ℤ) ^ t * (if cell 137 t (0 : ℤ) 0 then 1 else 0) := by
      split <;> rename_i hc <;> simp [hc]
    rw [htail, hfront]
    simp only [Nat.cast_zero]
    rw [hzero]
    linear_combination (2 : ℤ) ^ t * (h₂ t ht)

  have diff8 (h₁ : ∀ t x : ℕ, 4 ≤ t → 0 < x → x ≤ t → cell 137 (t + 8) ((x + 8 : ℕ) : ℤ) 0 =
        cell 137 t (x : ℤ) 0) (h₂ : ∀ t : ℕ, 4 ≤ t →
        (∑ x ∈ Finset.range 9, if cell 137 (t + 8) (x : ℤ) 0 then (2 : ℤ) ^ (8 - x) else 0) -
          (if cell 137 t 0 0 then 1 else 0) = c137 (t + 8)) (n : ℕ) (hn : 12 ≤ n) :
      a n - a (n - 8) = (2 : ℤ) ^ (n - 8) * c137 n := by
    have h := axis_shift h₁ h₂ (n - 8) (by omega)
    simpa only [show n - 8 + 8 = n by omega] using h


  exact ⟨recur137 a (diff8 hOne hTwo), gf137 a hinit (recur137 a (diff8 hOne hTwo))⟩

/-- Dark even axis sites light immediately. Two successive lit stages force
the following stage to be dark. -/
theorem clock
    (axis : ∀ (t : ℕ) (x : ℤ), cell 137 (t+1) x 0 =
      if x%2=0 then !cell 137 t x 0 || (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)
      else !(cell 137 t (x-1) 0 || cell 137 t (x+1) 0 || cell 137 t x 1))
    (t : ℕ) (x : ℤ) (even : x%2=0) :
    (cell 137 t x 0=false → cell 137 (t+1) x 0=true) ∧
    (cell 137 t x 0=true → cell 137 (t+1) x 0=true → cell 137 (t+2) x 0=false) := by
  constructor
  · intro dark
    rw [axis, if_pos even, dark]
    simp
  · intro lit next
    have left : cell 137 (t+1) (x-1) 0=false := by
      rw [axis, if_neg (by omega), sub_add_cancel, lit]
      simp
    have right : cell 137 (t+1) (x+1) 0=false := by
      rw [axis, if_neg (by omega), add_sub_cancel_right, lit]
      simp
    rw [show t+2=(t+1)+1 by omega, axis, if_pos even, next, left, right]
    decide

/-- In a word of length 3m+2 with no three consecutive zeroes, at least m
bits are one. The unique minimizer has its ones at indices 2 modulo 3. -/
theorem minimal_word (f : ℕ → Bool)
    (hit : ∀ j, f j = true ∨ f (j+1) = true ∨ f (j+2) = true) (m : ℕ) :
    m ≤ (∑ j ∈ range (3*m+2), (f j).toNat) ∧
    ((∑ j ∈ range (3*m+2), (f j).toNat) = m →
      ∀ j < 3*m+2, f j = decide (j%3=2)) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_le, true_and]
    intro h j hj
    have h' : (f 0).toNat + (f 1).toNat = 0 := by simpa [sum_range_succ] using h
    rcases (by omega : j=0 ∨ j=1) with rfl | rfl <;>
      cases h0 : f 0 <;> cases h1 : f 1 <;> simp_all
  | succ m ih =>
    let s := 3*m+2
    have splitSum : (∑ j ∈ range (3*(m+1)+2), (f j).toNat) =
        (∑ j ∈ range (3*m+2), (f j).toNat) +
        ((f s).toNat + (f (s+1)).toNat + (f (s+2)).toNat) := by
      rw [show 3*(m+1)+2=(3*m+2)+1+1+1 by omega, sum_range_succ, sum_range_succ,
          sum_range_succ]
      simp [s, Nat.add_assoc]
    have one : 1 ≤ (f s).toNat + (f (s+1)).toNat + (f (s+2)).toNat := by
      have h := hit s
      cases a : f s <;> cases b : f (s+1) <;> cases c : f (s+2) <;> simp_all
    rw [splitSum]
    constructor
    · omega
    intro eq
    have prev := ih.2 (by omega)
    have a : f (3*m) = false := by simpa using prev (3*m) (by omega)
    have b : f (3*m+1) = false := by simpa using prev (3*m+1) (by omega)
    have hs : f s = true := by
      have := hit (3*m)
      simpa [s, a, b] using this
    have tail : f (s+1)=false ∧ f (s+2)=false := by
      cases b' : f (s+1) <;> cases c' : f (s+2) <;> simp_all <;> omega
    intro j hj
    by_cases hj' : j < 3*m+2
    · exact prev j hj'
    rcases (show j=s ∨ j=s+1 ∨ j=s+2 by dsimp [s]; omega) with rfl | rfl | rfl
    · simp [hs, s, Nat.add_mod]
    · simp [tail.1, s, Nat.add_mod]
    · simp [tail.2, s, Nat.add_mod]

theorem fast_word (f : ℕ → Bool) (gap : ∀ j, f j=true → f (j+1)=false) (m : ℕ) :
    (∑ j ∈ range (2*m+1), (f j).toNat) ≤ m+1 ∧
    ((∑ j ∈ range (2*m+1), (f j).toNat) = m+1 →
      ∀ j ≤ 2*m, f j = decide (j%2=0)) := by
  induction m with
  | zero => cases h : f 0 <;> simp [h]
  | succ m ih =>
    let s := 2*m
    have cap : (f (s+1)).toNat + (f (s+2)).toNat ≤ 1 := by
      have a := gap (s+1)
      change f (s+1)=true → f (s+2)=false at a
      cases h1 : f (s+1) <;> cases h2 : f (s+2) <;> simp_all
    have eq : (∑ j ∈ range (2*(m+1)+1), (f j).toNat) =
        (∑ j ∈ range (2*m+1), (f j).toNat) + ((f (s+1)).toNat + (f (s+2)).toNat) := by
      rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega, sum_range_succ, sum_range_succ]
      simp [s, Nat.add_assoc]
    rw [eq]
    refine ⟨by omega, ?_⟩
    intro full
    have prev := ih.2 (by omega)
    have last : f s=true := by simpa [s] using prev (2*m) le_rfl
    have off := gap s last
    have on : f (s+2)=true := by cases h : f (s+2) <;> simp_all
    intro j hj
    by_cases h : j≤2*m
    · exact prev j h
    have tail : j=s+1 ∨ j=s+2 := by dsimp [s]; omega
    rcases tail with rfl | rfl <;> simp [off,on,s]

/-- Equality in a sum bound forces every summand to attain its bound. -/
private theorem saturated {P B : ℕ} (f : ℕ → ℕ) (k : ℕ) (hk : k<P) :
    ((∀ i, f i≤B) → P*B≤∑ i ∈ range P, f i → f k=B) ∧
    ((∀ i, B≤f i) → (∑ i ∈ range P, f i)≤P*B → f k=B) := by
  constructor
  · intro cap total
    by_contra neq
    have h := sum_lt_sum (s:=range P) (f:=f) (g:=fun _ => B)
      (fun i _ => cap i) ⟨k,mem_range.mpr hk,by have := cap k; omega⟩
    simp at h
    omega
  · intro floor total
    by_contra neq
    have h := sum_lt_sum (s:=range P) (f:=fun _ => B) (g:=f)
      (fun i _ => floor i) ⟨k,mem_range.mpr hk,by have := floor k; omega⟩
    simp at h
    omega

theorem even_schedules (high : H1) (low : H2)
    (isolated : ∀ k r j : ℕ, r%2=0 →
      cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0=false →
      cell 137 (8*k+21+(j+1)) ((8*k+r : ℕ) : ℤ) 0=true)
    (minimum : ∀ (k r P : ℕ), r%2=0 →
      let f := fun j : ℕ => !cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0
      P ≤ (∑ j ∈ range (3*P+2), (f j).toNat) ∧
      ((∑ j ∈ range (3*P+2), (f j).toNat) = P →
        ∀ j < 3*P+2, f j = decide (j%3=2))) :
    ∀ k j : ℕ,
      let bit := fun r : ℕ => cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0
      bit 2 = decide (j%2=1) ∧ bit 4 = decide (j%2=1) ∧
      bit 6 = decide (j%3≠2) ∧ bit 8 = decide (j%3≠2) := by
  let f (k r j : ℕ) := !cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0
  let count (k r L : ℕ) := ∑ j ∈ range L, (f k r j).toNat
  have fast (k r P : ℕ) (hr : r%2=0) := fast_word (f k r) (fun j hj => by
    simpa only [f, Bool.not_eq_false'] using isolated k r j hr (by simpa [f] using hj)) P
  intro k j
  obtain ⟨e,he,top⟩ := high (k+j+1)
  let P := 2^e
  have hp : k+j+1 < P := lt_of_le_of_lt he Nat.lt_two_pow_self
  change P*(2*(P+1)) ≤ ∑ k ∈ range P, ∑ j ∈ range (2*P+1),
    ((f k 2 j).toNat + (f k 4 j).toNat) at top
  simp only [sum_add_distrib] at top
  rw [← sum_add_distrib] at top
  have fcap (i : ℕ) : count i 2 (2*P+1) + count i 4 (2*P+1) ≤ 2*(P+1) := by
    have a : count i 2 (2*P+1) ≤ P+1 := (fast i 2 P (by decide)).1
    have b : count i 4 (2*P+1) ≤ P+1 := (fast i 4 P (by decide)).1
    omega
  have exactFast := (saturated (fun i => count i 2 (2*P+1) + count i 4 (2*P+1))
    k (by omega : k<P)).1 fcap top
  have fbits (r : ℕ) (hr : r=2 ∨ r=4) : f k r j = decide (j%2=0) := by
    have a := fast k 2 P (by decide)
    have b := fast k 4 P (by decide)
    change count k 2 (2*P+1) + count k 4 (2*P+1) = 2*(P+1) at exactFast
    change count k 2 (2*P+1) ≤ P+1 ∧ _ at a
    change count k 4 (2*P+1) ≤ P+1 ∧ _ at b
    rcases hr with rfl | rfl
    · exact a.2 (show count k 2 (2*P+1)=P+1 by omega) j (by omega)
    · exact b.2 (show count k 4 (2*P+1)=P+1 by omega) j (by omega)
  obtain ⟨e',he',bottom⟩ := low (k+j+1)
  let Q := 2^e'
  have hq : k+j+1 < Q := lt_of_le_of_lt he' Nat.lt_two_pow_self
  change (∑ k ∈ range Q, ∑ j ∈ range (3*Q+2),
    ((f k 6 j).toNat + (f k 8 j).toNat)) ≤ Q*(2*Q) at bottom
  simp only [sum_add_distrib] at bottom
  rw [← sum_add_distrib] at bottom
  have scap (i : ℕ) : 2*Q ≤ count i 6 (3*Q+2) + count i 8 (3*Q+2) := by
    have a : Q ≤ count i 6 (3*Q+2) := (minimum i 6 Q (by decide)).1
    have b : Q ≤ count i 8 (3*Q+2) := (minimum i 8 Q (by decide)).1
    omega
  have exactSlow := (saturated (fun i => count i 6 (3*Q+2) + count i 8 (3*Q+2))
    k (by omega : k<Q)).2 scap bottom
  have sbits (r : ℕ) (hr : r=6 ∨ r=8) : f k r j = decide (j%3=2) := by
    have a := minimum k 6 Q (by decide)
    have b := minimum k 8 Q (by decide)
    change count k 6 (3*Q+2) + count k 8 (3*Q+2) = 2*Q at exactSlow
    change Q ≤ count k 6 (3*Q+2) ∧ _ at a
    change Q ≤ count k 8 (3*Q+2) ∧ _ at b
    rcases hr with rfl | rfl
    · exact a.2 (show count k 6 (3*Q+2)=Q by omega) j (by omega)
    · exact b.2 (show count k 8 (3*Q+2)=Q by omega) j (by omega)
  have recover (b d : Bool) (h : (!b)=d) : b = !d := by cases b <;> cases d <;> simp_all
  have fe (r : ℕ) (hr : r=2 ∨ r=4) := recover _ _ (fbits r hr)
  have se (r : ℕ) (hr : r=6 ∨ r=8) := recover _ _ (sbits r hr)
  have parity : (!(decide (j%2=0))) = decide (j%2=1) := by
    rcases (show j%2=0 ∨ j%2=1 by omega) with h | h <;> simp [h]
  have modThree : (!(decide (j%3=2))) = decide (j%3≠2) := by simp
  exact ⟨(fe 2 (Or.inl rfl)).trans parity,(fe 4 (Or.inr rfl)).trans parity,
    (se 6 (Or.inl rfl)).trans modThree,(se 8 (Or.inr rfl)).trans modThree⟩

/-- The update at an even site determines its right odd neighbor when its left
odd neighbor and its two successive states are known. Sweep from the axis
site at one, which is dark at every stage. -/
theorem recover_odd_schedules
    (even_step : ∀ (t : ℕ) (x : ℤ), x%2=0 →
      cell 137 (t+1) x 0 = (!cell 137 t x 0 ^^ (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)))
    (origin_neighbor : ∀ t, cell 137 t 1 0=false)
    (evens : ∀ k j : ℕ,
      let bit := fun r : ℕ => cell 137 (8*k+21+j) ((8*k+r : ℕ) : ℤ) 0
      bit 2 = decide (j%2=1) ∧ bit 4 = decide (j%2=1) ∧
      bit 6 = decide (j%3≠2) ∧ bit 8 = decide (j%3≠2)) :
    (∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+3 : ℕ) : ℤ) 0 = false ∧
                cell 137 (8*k+21+j) ((8*k+5 : ℕ) : ℤ) 0 = false ∧
                cell 137 (8*k+21+j) ((8*k+9 : ℕ) : ℤ) 0 = false) ∧
    (∀ k j : ℕ, cell 137 (8*k+21+j) ((8*k+7 : ℕ) : ℤ) 0 = decide (j%3=0)) := by
  let b (k j r : ℕ) := cell 137 (8*k+21+j) ((8*k+r:ℕ):ℤ) 0
  have step (k j r : ℕ) (he : r%2=0) (hr : 0<r) :
      b k (j+1) r = (!b k j r ^^ (b k j (r-1) ^^ b k j (r+1))) := by
    have h := even_step (8*k+21+j) ((8*k+r:ℕ):ℤ) (by omega)
    simpa only [b, Nat.add_assoc, show ((8*k+(r-1):ℕ):ℤ) = ((8*k+r:ℕ):ℤ)-1 by omega,
      show ((8*k+(r+1):ℕ):ℤ) = ((8*k+r:ℕ):ℤ)+1 by omega] using h
  have inv (a l r c : Bool) (h : c=(!a ^^ (l ^^ r))) : r=(l ^^ (!a ^^ c)) := by
    cases a <;> cases l <;> cases r <;> subst c <;> decide
  have block (k j : ℕ) (left : b k j 1=false) :
      b k j 3=false ∧ b k j 5=false ∧ b k j 7=decide (j%3=0) ∧ b k j 9=false := by
    have now := evens k j
    have nxt := evens k (j+1)
    change b k j 2=_ ∧ b k j 4=_ ∧ b k j 6=_ ∧ b k j 8=_ at now
    change b k (j+1) 2=_ ∧ b k (j+1) 4=_ ∧ b k (j+1) 6=_ ∧ b k (j+1) 8=_ at nxt
    have fastParity :
        (!(decide (j%2=1)) ^^ decide ((j+1)%2=1)) = false := by
      rcases (show j%2=0 ∨ j%2=1 by omega) with h|h <;>
        simp [Nat.add_mod, h]
    have slowParity :
        (!(decide (j%3≠2)) ^^ decide ((j+1)%3≠2)) = decide (j%3=0) := by
      rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with h|h|h <;>
        simp [Nat.add_mod, h]
    have h3 := inv _ _ _ _ (step k j 2 (by decide) (by decide))
    have h5 := inv _ _ _ _ (step k j 4 (by decide) (by decide))
    have h7 := inv _ _ _ _ (step k j 6 (by decide) (by decide))
    have h9 := inv _ _ _ _ (step k j 8 (by decide) (by decide))
    change b k j 3 = (b k j 1 ^^ (!b k j 2 ^^ b k (j+1) 2)) at h3
    change b k j 5 = (b k j 3 ^^ (!b k j 4 ^^ b k (j+1) 4)) at h5
    change b k j 7 = (b k j 5 ^^ (!b k j 6 ^^ b k (j+1) 6)) at h7
    change b k j 9 = (b k j 7 ^^ (!b k j 8 ^^ b k (j+1) 8)) at h9
    simp only [left,now.1,nxt.1,fastParity,Bool.false_xor] at h3
    simp only [h3,now.2.1,nxt.2.1,fastParity,Bool.false_xor] at h5
    simp only [h5,now.2.2.1,nxt.2.2.1,slowParity,Bool.false_xor] at h7
    simp only [h7,now.2.2.2,nxt.2.2.2,slowParity,Bool.xor_self] at h9
    exact ⟨h3,h5,h7,h9⟩
  have allBlocks (k : ℕ) : ∀ j,
      b k j 3=false ∧ b k j 5=false ∧ b k j 7=decide (j%3=0) ∧ b k j 9=false := by
    induction k with
    | zero =>
      intro j
      apply block
      exact origin_neighbor _
    | succ k ih =>
      intro j
      apply block
      simpa only [b,show 8*(k+1)+21+j=8*k+21+(j+8) by omega,
        show 8*(k+1)+1=8*k+9 by omega] using (ih (j+8)).2.2.2
  exact ⟨fun k j => ⟨(allBlocks k j).1,(allBlocks k j).2.1,(allBlocks k j).2.2.2⟩,
    fun k j => (allBlocks k j).2.2.1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279144.main := by
  intro high low
  have tick (k r j : ℕ) (hr : r%2=0) :=
    clock local_rules.2.2.2 (8*k+21+j) ((8*k+r:ℕ):ℤ) (by omega)
  have bounds := even_schedules high low (fun k r j hr => by
    simpa only [Nat.add_assoc] using (tick k r j hr).1) (fun k r P hr => by
      apply minimal_word
      intro j
      have h := (tick k r j hr).2
      rw [show 8*k+21+j+1=8*k+21+(j+1) by omega,
          show 8*k+21+j+2=8*k+21+(j+2) by omega] at h
      simp only [Bool.not_eq_true']
      by_contra! bad
      simp_all)
  obtain ⟨dark,pulse⟩ := recover_odd_schedules even_update local_rules.2.2.1 bounds
  exact fromSchedules dark pulse

end OMA.R_oeis_a279144_R2
