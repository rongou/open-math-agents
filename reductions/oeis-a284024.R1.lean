import OMAStatements.S_oeis_a284024

/-!
# The reversed Rule 782 axis in base 10

For every n ≥ 22, a(n) equals 1 plus the central digit at x=1 times the base, plus
base^(n-15) times a moving border word with period eight. This also proves necessity:
the generating-function denominator has constant term one and fixes every coefficient,
so the conjecture forces the same axial clock. The generic base calculation is shared
with the sister sequence A284026.

The reflected grid and moving-border certificate are adapted from @qu1r0ra,
https://github.com/lefttosolve2/open-math-agents/pull/39638 .
The finite checkerboard invariant establishing the first and third core bits is
adapted from @thehalvo, https://github.com/lefttosolve2/open-math-agents/pull/136697 .
The original OEIS conjecture is by Chai Wah Wu. The target formalization is by
@clementtrecourt. The fixed-cell clock remains open.
-/
namespace OMA.R_oeis_a284024_R1
open OMA.S_oeis_a284024 (cell)

namespace Rule782
open OMA.S_oeis_a284024 (cell)

private def SafeAxis : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false

private def Clock : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2)

section

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

/-- The axis between the core and the band is OFF. -/
private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

lemma good (h1 : SafeAxis) (t : ℕ) (ht : 22 ≤ t) : Inv t ∧ Mid t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨inv_base, mid_base⟩
  | succ t ht ih => exact ⟨inv_step t ht ih.1, mid_step t ih.1 ih.2 (h1 t ht).2⟩

end
namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem safeAxis : SafeAxis := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩


end Rule782

namespace Rule782
open Finset

/-- A half-axis written with its origin digit least significant. -/
private def reverseAxis (b : ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ range (n+1), if cell 782 n (x:ℤ) 0 then b^x else 0

lemma reflectAxis (b : ℤ) (n : ℕ) :
    (∑ j ∈ range (n+1), if cell 782 n ((j:ℤ)-n) 0 then b^(n-j) else 0) =
      reverseAxis b n := by
  unfold reverseAxis
  rw [← sum_range_reflect (fun x => if cell 782 n (x:ℤ) 0 then b^x else 0) (n+1)]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show n+1-1-j = n-j by omega, show (j:ℤ)-n = -((n-j:ℕ):ℤ) by omega, cell_neg_i]

private def band (b : ℤ) (r : ℕ) : ℤ :=
  ∑ d ∈ range 16, if tv r 0 (18-d) then b^d else 0

private def central (b : ℤ) (n : ℕ) : ℤ := if n%4 = 1 ∨ n%4 = 2 then b else 0

private def finiteDigits (b : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), if gridVal n k 0 then b^k else 0

private def expected (b : ℤ) (n : ℕ) : ℤ := if n<22 then finiteDigits b n else
  1 + central b n + b^(n-15) * band b (n%8)

lemma reverse_closed (b : ℤ) (n : ℕ) (hn : 22 ≤ n) :
    reverseAxis b n = 1 + (if cell 782 n 1 0 then b else 0) + b^(n-15) * band b (n%8) := by
  obtain ⟨hI,hM⟩ := good safeAxis n hn
  obtain ⟨c0,c2⟩ := safeAxis n hn
  let f (k : ℕ) : ℤ := if cell 782 n (k : ℤ) 0 then b^k else 0
  change ∑ k ∈ range (n+1), f k = _
  rw [show n+1 = 3 + (n-18) + 16 by omega, sum_range_add, sum_range_add]
  have first : ∑ k ∈ range 3, f k = 1 + (if cell 782 n 1 0 then b else 0) := by
    simp [sum_range_succ,f,c0,c2]
  have middle : ∑ k ∈ range (n-18), f (3+k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp only [f]
    rw [hM (3+k) (by omega) (by omega)]
    rfl
  have last : ∑ d ∈ range 16, f (3+(n-18)+d) = b^(n-15) * band b (n%8) := by
    unfold band
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    have := mem_range.mp hd
    have edge := hI ((3+(n-18)+d : ℕ):ℤ) 0 0 (18-d) (by simp) (by omega) (by omega)
    simp only [f,edge]
    rw [show 3+(n-18)+d = (n-15)+d by omega,pow_add]
    split <;> simp
  rw [first,middle,last,add_zero]

lemma reverse_small (b : ℤ) (n : ℕ) (hn : n<22) : reverseAxis b n = finiteDigits b n := by
  unfold reverseAxis finiteDigits
  apply sum_congr rfl
  intro k _
  rw [cell_eq_gridVal n (by omega),Int.natAbs_natCast,Int.natAbs_zero]

theorem expected_iff_clock (b : ℤ) (hb : b ≠ 0) : (reverseAxis b = expected b) ↔ Clock := by
  constructor
  · intro h n hn
    have eqn := congrFun h n
    rw [reverse_closed b n hn] at eqn
    simp only [expected, if_neg (by omega : ¬ n<22), central] at eqn
    cases hcell : cell 782 n 1 0 <;> by_cases hp : n%4=1 ∨ n%4=2 <;>
      simp_all [hcell,hp]
  · intro h
    funext n
    by_cases hn : n < 22
    · simpa [expected,hn] using reverse_small b n hn
    · have hct := h n (by omega)
      rw [reverse_closed b n (by omega),expected,if_neg hn,hct]
      simp [central]

/-- The contribution of the moving border returns to the same phase after eight steps. -/
lemma model_diff (b : ℤ) (n : ℕ) (hn : 30 ≤ n) :
    expected b n - b^8 * expected b (n-8) = (1-b^8)*(1+central b n) := by
  have hphase : (n-8)%8 = n%8 := by omega
  have hcentral : central b (n-8) = central b n := by simp [central,show (n-8)%4=n%4 by omega]
  have hpow : b^(n-15) = b^8 * b^(n-8-15) := by rw [←pow_add]; congr 1; omega
  simp only [expected,if_neg (show ¬n<22 by omega),if_neg (show ¬n-8<22 by omega),hphase,hcentral,hpow]
  ring

theorem model_recurrence (b : ℤ) (n : ℕ) (hn : 33 ≤ n) :
    expected b n = expected b (n-1) - expected b (n-2) + expected b (n-3) +
      b^8*expected b (n-8) - b^8*expected b (n-9) + b^8*expected b (n-10) - b^8*expected b (n-11) := by
  have h0 := model_diff b n (by omega)
  have h1 := model_diff b (n-1) (by omega)
  have h2 := model_diff b (n-2) (by omega)
  have h3 := model_diff b (n-3) (by omega)
  rw [show n-1-8=n-9 by omega] at h1
  rw [show n-2-8=n-10 by omega] at h2
  rw [show n-3-8=n-11 by omega] at h3
  have hc : central b n - central b (n-1) + central b (n-2) - central b (n-3) = 0 := by
    unfold central
    split_ifs <;> first | (exfalso; omega) | ring
  linear_combination h0-h1+h2-h3+(1-b^8)*hc

end Rule782

namespace Rule782.Base10
open PowerSeries

private def Spec (seq : ℕ → ℤ) : Prop := (∀ n : ℕ, 33 ≤ n → (seq n : ℚ) = seq (n - 1) - seq (n - 2) + seq (n - 3) + 100000000 * seq (n - 8) - 100000000 * seq (n - 9) + 100000000 * seq (n - 10) - 100000000 * seq (n - 11)) ∧
    (PowerSeries.mk (fun n => (seq n : ℚ)) * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = 1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1)

private def initialValue : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 111
  | 3 => 1101
  | 4 => 11001
  | 5 => 111011
  | 6 => 1111111
  | 7 => 11010111
  | 8 => 110010111
  | 9 => 1110111101
  | 10 => 11111101101
  | 11 => 110101100101
  | 12 => 1100100100101
  | 13 => 11101110001101
  | 14 => 111111110011001
  | 15 => 1101011100011011
  | 16 => 11001011000011111
  | 17 => 111011111000010111
  | 18 => 1111110101100010111
  | 19 => 11010110000100010101
  | 20 => 110010010000100010001
  | 21 => 1110111000000100010011
  | 22 => 11111111000000000000011
  | 23 => 110101110000000000000001
  | 24 => 1100101100000000000000001
  | 25 => 11101111100000000000000011
  | 26 => 111111010110000000000000011
  | 27 => 1101011000010000000000000001
  | 28 => 11001001000010000000000000001
  | 29 => 111011100000010000000000000011
  | 30 => 1111111100000000000000000000011
  | 31 => 11010111000000000000000000000001
  | 32 => 110010110000000000000000000000001
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma prefix_low : ∀ n : Fin 17, expected 10 n.val = initialValue n.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma prefix_high : ∀ n : Fin 16, expected 10 (n.val+17) = initialValue (n.val+17) := by decide +kernel

lemma prefix_eq (n : ℕ) (hn : n<33) : expected 10 n = initialValue n := by
  by_cases h : n<17
  · exact prefix_low ⟨n,h⟩
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+17 := ⟨n-17,by omega⟩
    exact prefix_high ⟨k,by omega⟩

set_option maxHeartbeats 8000000 in
theorem model_spec : Spec (expected 10) := by
  have recur := model_recurrence (10:ℤ)
  constructor
  · intro n hn
    have h := recur n hn
    norm_num at h
    exact_mod_cast h
  let F : PowerSeries ℚ := mk (fun n => (expected 10 n : ℚ))
  change F * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1) = 1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1
  have lhs : F * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = F + (-1:ℤ) • (F*X^1) + (1:ℤ) • (F*X^2) + (-1:ℤ) • (F*X^3) + (-100000000:ℤ) • (F*X^8) + (100000000:ℤ) • (F*X^9) + (-100000000:ℤ) • (F*X^10) + (100000000:ℤ) • (F*X^11) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) = (1000000000000:ℤ) • X^32 + (1010000000000:ℤ) • X^30 + (10000000000:ℤ) • X^28 + (101000000000:ℤ) • X^27 + (-10000000000:ℤ) • X^26 + (99000000000:ℤ) • X^25 + (-1000100010000:ℤ) • X^24 + (-101000000000:ℤ) • X^23 + (-990100010100:ℤ) • X^22 + (-101000000000:ℤ) • X^21 + (-9900000100:ℤ) • X^20 + (-1010:ℤ) • X^19 + (-9999999900:ℤ) • X^18 + (989999010:ℤ) • X^17 + (-99990000:ℤ) • X^16 + (-98990:ℤ) • X^15 + (-990100:ℤ) • X^14 + (-100000:ℤ) • X^13 + (-10000:ℤ) • X^12 + (-9900010:ℤ) • X^11 + (-10000:ℤ) • X^10 + (9999990:ℤ) • X^9 + (100:ℤ) • X^8 + (9999010:ℤ) • X^7 + (1010000:ℤ) • X^6 + (101000:ℤ) • X^5 + (10000:ℤ) • X^4 + (1000:ℤ) • X^3 + (101:ℤ) • X^2 + (10:ℤ) • X^1 + (1:ℤ) • X^0 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_zsmul,coeff_mul_X_pow',F,coeff_mk,coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 33 ≤ n
  · have hr := recur n hn
    norm_num at hr
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show n ≠ 32 by omega, show n ≠ 30 by omega, show n ≠ 28 by omega, show n ≠ 27 by omega, show n ≠ 26 by omega, show n ≠ 25 by omega, show n ≠ 24 by omega, show n ≠ 23 by omega, show n ≠ 22 by omega, show n ≠ 21 by omega, show n ≠ 20 by omega, show n ≠ 19 by omega, show n ≠ 18 by omega, show n ≠ 17 by omega, show n ≠ 16 by omega, show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega, show n ≠ 10 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,ite_true,ite_false]
    have hRat : (expected 10 n : ℚ) = expected 10 (n-1) - expected 10 (n-2) + expected 10 (n-3) + 100000000*expected 10 (n-8) - 100000000*expected 10 (n-9) + 100000000*expected 10 (n-10) - 100000000*expected 10 (n-11) := by exact_mod_cast hr
    norm_num
    linarith [hRat]
  · rw [prefix_eq n (by omega), prefix_eq (n-1) (by omega), prefix_eq (n-2) (by omega), prefix_eq (n-3) (by omega), prefix_eq (n-8) (by omega), prefix_eq (n-9) (by omega), prefix_eq (n-10) (by omega), prefix_eq (n-11) (by omega)]
    interval_cases n <;> norm_num [initialValue]

theorem spec_iff_expected (seq : ℕ → ℤ) : Spec seq ↔ seq = expected 10 := by
  constructor
  · intro h
    let D : PowerSeries ℚ := 100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1
    have d0 : constantCoeff D = 1 := by simp [D]
    have d : D ≠ 0 := by intro hz; rw [hz,map_zero] at d0; exact zero_ne_one d0
    have product : mk (fun n => (seq n : ℚ)) * D = mk (fun n => (expected 10 n : ℚ)) * D :=
      h.2.trans model_spec.2.symm
    have series := mul_right_cancel₀ d product
    funext n
    have eqn := congrArg (coeff n) series
    simp only [coeff_mk] at eqn
    exact_mod_cast eqn
  · rintro rfl
    exact model_spec

theorem spec_iff_clock : Spec (reverseAxis 10) ↔ Clock :=
  (spec_iff_expected _).trans (expected_iff_clock _ (by decide))
end Rule782.Base10

namespace Rule782

private def NoRepeat : Prop := ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = true →
  cell 782 (t+2) 1 0 = false

private def NoSkip : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → cell 782 t 1 0 = false →
  cell 782 (t+2) 1 0 = true

lemma site22 : cell 782 22 1 0 = true := by rw [cell_eq_gridVal 22 le_rfl]; decide
lemma site23 : cell 782 23 1 0 = false := by
  rw [show 23 = 22+1 by decide,cell_succ]
  norm_num only
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

/-- The active and silent phases alternate precisely under the two one-sided rules. -/
theorem clock_iff : Clock ↔ NoRepeat ∧ NoSkip := by
  constructor
  · intro h
    constructor
    · intro t ht on
      rw [h t ht] at on
      have on' := of_decide_eq_true on
      rw [h (t+2) (by omega)]
      apply decide_eq_false
      omega
    intro t ht odd off
    rw [h t ht] at off
    rw [h (t+2) (by omega)]
    simp only [decide_eq_false_iff_not] at off
    apply decide_eq_true
    omega
  · rintro ⟨quiet,fire⟩
    have oddSteps (k : ℕ) : cell 782 (23+2*k) 1 0 =
        decide ((23+2*k)%4=1 ∨ (23+2*k)%4=2) := by
      induction k with
      | zero => exact site23
      | succ k ih =>
        let t := 23+2*k
        change cell 782 (t+2) 1 0 = decide ((t+2)%4=1 ∨ (t+2)%4=2)
        change cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2) at ih
        have odd : t%2=1 := by dsimp [t];omega
        have ht : 22 ≤ t := by dsimp [t];omega
        by_cases on : t%4=1 ∨ t%4=2
        · have hn : ¬ ((t+2)%4=1 ∨ (t+2)%4=2) := by omega
          simpa [hn] using quiet t ht (by simpa [on] using ih)
        · have hn : (t+2)%4=1 ∨ (t+2)%4=2 := by omega
          simpa [hn] using fire t ht odd (by simpa [on] using ih)
    intro t ht
    by_cases initial : t=22
    · subst t;exact site22
    by_cases odd : t%2=1
    · have e : 23+2*((t-23)/2)=t := by omega
      simpa only [e] using oddSteps ((t-23)/2)
    · let s := t-1
      have hs : 23+2*((s-23)/2)=s := by dsimp [s];omega
      have pair := Rule782Core.paired s 1 0 (by dsimp [s];omega)
      have same : (s%4=1 ∨ s%4=2) ↔ (t%4=1 ∨ t%4=2) := by dsimp [s];omega
      calc
        cell 782 t 1 0 = cell 782 s 1 0 := by simpa only [show s+1=t by dsimp [s];omega] using pair
        _ = decide (s%4=1 ∨ s%4=2) := by simpa only [hs] using oddSteps ((s-23)/2)
        _ = decide (t%4=1 ∨ t%4=2) := by
          by_cases z : s%4=1 ∨ s%4=2
          · simp [z,same.mp z]
          · exact (decide_eq_false z).trans (decide_eq_false (fun h => z (same.mpr h))).symm
end Rule782

/-- A firing prevents a second firing two generations later. -/
def H1 : Prop := ∀ t : ℕ, 22 ≤ t → OMA.S_oeis_a284024.cell 782 t 1 0 = true → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = false

/-- Each silent odd generation is followed by a firing two generations later. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → OMA.S_oeis_a284024.cell 782 t 1 0 = false → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = true

/-- The registered coefficient identity forces both dynamical conditions as well. -/
theorem iff_clock : (type_of% @OMA.S_oeis_a284024.main) ↔ H1 ∧ H2 := by
  have aeq : OMA.S_oeis_a284024.a = Rule782.reverseAxis 10 := by
    funext n
    exact Rule782.reflectAxis _ n
  change Rule782.Base10.Spec OMA.S_oeis_a284024.a ↔ H1 ∧ H2
  rw [aeq]
  exact Rule782.Base10.spec_iff_clock.trans Rule782.clock_iff

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284024.main := fun h₁ h₂ => iff_clock.mpr ⟨h₁,h₂⟩
end OMA.R_oeis_a284024_R1
