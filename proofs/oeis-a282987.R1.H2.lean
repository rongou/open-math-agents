import OMAReductions.R_oeis_a282987_R1

/-! oeis-a282987.R1.H2: the first 38 values of `a`.
The automaton is simulated bit-parallel: the box [-75, 75]^2 is packed into one natural number
(bit `r * 151 + p` is the cell `(p - 75, r - 75)`); neighbours are shifts by 1 and by 151, and the
Rule 541 update is a fixed Boolean formula applied bitwise. After `t` steps the packed state agrees
with `cell 541 t` on the sub-box at distance `t` from the border, which covers every cell `a n`
reads for `n < 38`. The 38 values are then checked by kernel evaluation. -/

namespace OMA.P_oeis_a282987_R1_H2

open OMA.S_oeis_a282987

def g (c x y u v : Bool) : Bool :=
  (!(c || ((x && y && u) || (x && y && v) || (x && u && v) || (y && u && v)))) ||
  (c && (xor (x || y || u || v) ((x && y) || (x && u) || (x && v) || (y && u) || (y && v) || (u && v))
    || (x && y && u && v)))

theorem rule_eq (c x y u v : Bool) :
    Nat.testBit 541 (c.toNat + 2 * (x.toNat + y.toNat + u.toNat + v.toNat)) = g c x y u v := by
  revert c x y u v; decide

def F (c x y u v : ℕ) : ℕ :=
  ((c ||| ((x &&& y &&& u) ||| (x &&& y &&& v) ||| (x &&& u &&& v) ||| (y &&& u &&& v))) ^^^
      (2 ^ (151 * 151) - 1)) |||
  (c &&& (((x ||| y ||| u ||| v) ^^^
      ((x &&& y) ||| (x &&& u) ||| (x &&& v) ||| (y &&& u) ||| (y &&& v) ||| (u &&& v))) |||
    (x &&& y &&& u &&& v)))

theorem F_bit (c x y u v q : ℕ) (hq : q < 151 * 151) :
    (F c x y u v).testBit q =
      g (c.testBit q) (x.testBit q) (y.testBit q) (u.testBit q) (v.testBit q) := by
  simp only [F, g, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hq]
  cases c.testBit q <;> cases x.testBit q <;> cases y.testBit q <;> cases u.testBit q <;>
    cases v.testBit q <;> rfl

def stepG (x : ℕ) : ℕ := F x (x >>> 1) (x <<< 1) (x >>> 151) (x <<< 151)

def G : ℕ → ℕ
  | 0 => 2 ^ (75 * 151 + 75)
  | t + 1 => stepG (G t)

theorem inv (t : ℕ) : ∀ p r : ℕ, t ≤ p → p + t ≤ 150 → t ≤ r → r + t ≤ 150 →
    (G t).testBit (r * 151 + p) = cell 541 t ((p : ℤ) - 75) ((r : ℤ) - 75) := by
  induction t with
  | zero =>
    intro p r _ hp _ hr
    simp only [G, Nat.testBit_two_pow, cell]
    apply decide_eq_decide.mpr
    omega
  | succ t ih =>
    intro p r h1 h2 h3 h4
    have hq : r * 151 + p < 151 * 151 := by omega
    have hc := ih p r (by omega) (by omega) (by omega) (by omega)
    have hR : (G t >>> 1).testBit (r * 151 + p) = cell 541 t ((p : ℤ) - 75 + 1) ((r : ℤ) - 75) := by
      rw [Nat.testBit_shiftRight, show 1 + (r * 151 + p) = r * 151 + (p + 1) by ring,
        ih (p + 1) r (by omega) (by omega) (by omega) (by omega)]
      congr 1; push_cast; ring
    have hL : (G t <<< 1).testBit (r * 151 + p) = cell 541 t ((p : ℤ) - 75 - 1) ((r : ℤ) - 75) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : r * 151 + p ≥ 1), Bool.true_and,
        show r * 151 + p - 1 = r * 151 + (p - 1) by omega,
        ih (p - 1) r (by omega) (by omega) (by omega) (by omega)]
      congr 1; push_cast [show 1 ≤ p by omega]; ring
    have hU : (G t >>> 151).testBit (r * 151 + p) = cell 541 t ((p : ℤ) - 75) ((r : ℤ) - 75 + 1) := by
      rw [Nat.testBit_shiftRight, show 151 + (r * 151 + p) = (r + 1) * 151 + p by ring,
        ih p (r + 1) (by omega) (by omega) (by omega) (by omega)]
      congr 1; push_cast; ring
    have hD : (G t <<< 151).testBit (r * 151 + p) = cell 541 t ((p : ℤ) - 75) ((r : ℤ) - 75 - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : r * 151 + p ≥ 151), Bool.true_and,
        show r * 151 + p - 151 = (r - 1) * 151 + p by omega,
        ih p (r - 1) (by omega) (by omega) (by omega) (by omega)]
      congr 1; push_cast [show 1 ≤ r by omega]; ring
    show (stepG (G t)).testBit (r * 151 + p) = _
    rw [stepG, F_bit _ _ _ _ _ _ hq, hc, hR, hL, hU, hD, ← rule_eq]
    rfl

def aC (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if (G n).testBit (75 * 151 + (k + 75)) then (2 : ℤ) ^ (n - k) else 0

theorem a_eq (n : ℕ) (hn : n < 38) : a n = aC n := by
  unfold a aC
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have e : cell 541 n (k : ℤ) 0 = (G n).testBit (75 * 151 + (k + 75)) := by
    rw [inv n (k + 75) 75 (by omega) (by omega) (by omega) (by omega)]
    congr 1; push_cast; ring
  rw [e]

theorem table : ∀ n ∈ Finset.range 38, aC n = ([1, 1, 1, 9, 9, 9, 105, 137, 105, 777, 1513, 1929, 1129, 9993, 9705, 10121, 103529, 153353, 67049, 911241, 1119337, 644873, 6620649, 8710025, 6558825, 53729033, 94045673, 80275337, 107746409, 858248969, 1505166825, 1284827017, 1725174889, 13728470793, 24083105257, 20557653897, 27604030569, 219652019977] : List ℤ).getD n 0 := by
  decide +kernel

end OMA.P_oeis_a282987_R1_H2

theorem OMA.solution : OMA.R_oeis_a282987_R1.H2 := fun n hn =>
  (OMA.P_oeis_a282987_R1_H2.a_eq n hn).trans
    (OMA.P_oeis_a282987_R1_H2.table n (Finset.mem_range.mpr hn))
