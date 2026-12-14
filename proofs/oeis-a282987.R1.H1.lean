import OMAReductions.R_oeis_a282987_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a282987.lean (author @mw079, PR 139912; site receipt @tarnhold)
-- Everything up to the final theorem is copied verbatim from that merged root proof. Its lemmas
-- axisH1_of_corner and axisH2_of_mid prove AxisH1 and AxisH2, which together are exactly this step.
-- (proverF2v for @YevhenDiachenko0)

namespace A282985Aux
open OMA.S_oeis_a282987

/-- Boolean form of the local rule 541. -/
def rb (c l r u d : Bool) : Bool :=
  Nat.testBit 541 (c.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    rb (cell 541 t i j) (cell 541 t (i + 1) j) (cell 541 t (i - 1) j) (cell 541 t i (j + 1))
      (cell 541 t i (j - 1)) := rfl

/-- One step of the automaton on a 161 x 161 window packed into one natural number
(bit `j * 161 + i` is the cell `(i - 80, j - 80)`). -/
def stepG (g : ℕ) : ℕ :=
  let l := g >>> 1
  let r := g <<< 1
  let u := g >>> 161
  let d := g <<< 161
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let q := b &&& d2
  let h3 := p0 &&& s1
  let h1 := p0 ^^^ h3
  (g &&& (h1 ||| q)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (h3 ||| q)))

def rb_formula : ∀ c l r u d : Bool,
    ((c && ((((l ^^ r) ^^ (u ^^ d)) ^^ (((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d))))) || ((l && r) && (u && d)))) ^^
      (true ^^ (c || ((((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d)))) || ((l && r) && (u && d)))))) = rb c l r u d := by
  decide

def stepG_testBit (g k : ℕ) (h1 : 161 ≤ k) (h2 : k < 25921) :
    (stepG g).testBit k = rb (g.testBit k) (g.testBit (k + 1)) (g.testBit (k - 1))
      (g.testBit (k + 161)) (g.testBit (k - 161)) := by
  have hl : (g >>> 1).testBit k = g.testBit (k + 1) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hr : (g <<< 1).testBit k = g.testBit (k - 1) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 1) = true := by simp; omega
    rw [this]; rfl
  have hu : (g >>> 161).testBit k = g.testBit (k + 161) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hd : (g <<< 161).testBit k = g.testBit (k - 161) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 161) = true := by simp; omega
    rw [this]; rfl
  have hm : (2 ^ 25921 - 1).testBit k = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using h2
  simp only [stepG, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hl, hr, hu, hd, hm]
  exact rb_formula _ _ _ _ _

/-- The packed configuration after `t` steps. -/
def sim : ℕ → ℕ
  | 0 => 2 ^ 12960
  | t + 1 => stepG (sim t)

def sim_spec : ∀ (t i j : ℕ), t ≤ i → i + t < 161 → t ≤ j → j + t < 161 →
    cell 541 t ((i : ℤ) - 80) ((j : ℤ) - 80) = (sim t).testBit (j * 161 + i)
  | 0, i, j, _, hi, _, hj => by
      simp only [cell, sim, Nat.testBit_two_pow]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j, h1, h2, h3, h4 => by
      have a0 := sim_spec t i j (by omega) (by omega) (by omega) (by omega)
      have a1 := sim_spec t (i + 1) j (by omega) (by omega) (by omega) (by omega)
      have a2 := sim_spec t (i - 1) j (by omega) (by omega) (by omega) (by omega)
      have a3 := sim_spec t i (j + 1) (by omega) (by omega) (by omega) (by omega)
      have a4 := sim_spec t i (j - 1) (by omega) (by omega) (by omega) (by omega)
      have e1 : ((i + 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 + 1 := by omega
      have e2 : ((i - 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 - 1 := by omega
      have e3 : ((j + 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 + 1 := by omega
      have e4 : ((j - 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 - 1 := by omega
      rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
      have k1 : j * 161 + i + 1 = j * 161 + (i + 1) := by omega
      have k2 : j * 161 + i - 1 = j * 161 + (i - 1) := by omega
      have k3 : j * 161 + i + 161 = (j + 1) * 161 + i := by omega
      have k4 : j * 161 + i - 161 = (j - 1) * 161 + i := by omega
      rw [cell_succ, a0, a1, a2, a3, a4]
      show _ = (stepG (sim t)).testBit (j * 161 + i)
      rw [stepG_testBit _ _ (by omega) (by omega), k1, k2, k3, k4]

/-- Outside the diamond `|i| + |j| ≤ t`. -/
def out (t : ℕ) (i j : ℤ) : Prop :=
  (t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j

def cell_zero_off (a b : ℤ) (h : out 0 a b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [out] at h

/-- The background is ON from step 1 on. -/
def bg_on : ∀ (t : ℕ) (i j : ℤ), out (t + 1) i j → cell 541 (t + 1) i j = true
  | 0, i, j, h => by
      have h' : (1 : ℤ) < i + j ∨ (1 : ℤ) < i - j ∨ (1 : ℤ) < -i + j ∨ (1 : ℤ) < -i - j := by
        simpa [out] using h
      rw [cell_succ, cell_zero_off i j (by simp only [out]; omega),
        cell_zero_off (i + 1) j (by simp only [out]; omega),
        cell_zero_off (i - 1) j (by simp only [out]; omega),
        cell_zero_off i (j + 1) (by simp only [out]; omega),
        cell_zero_off i (j - 1) (by simp only [out]; omega)]
      decide
  | t + 1, i, j, h => by
      have h' : ((t : ℤ) + 1 + 1 < i + j ∨ (t : ℤ) + 1 + 1 < i - j ∨ (t : ℤ) + 1 + 1 < -i + j ∨
          (t : ℤ) + 1 + 1 < -i - j) := by
        simpa [out] using h
      rw [cell_succ, bg_on t i j (by simp only [out]; push_cast; omega),
        bg_on t (i + 1) j (by simp only [out]; push_cast; omega),
        bg_on t (i - 1) j (by simp only [out]; push_cast; omega),
        bg_on t i (j + 1) (by simp only [out]; push_cast; omega),
        bg_on t i (j - 1) (by simp only [out]; push_cast; omega)]
      decide

set_option maxRecDepth 100000 in
/-- Finite check (kernel evaluation of the packed simulator): the configuration at step 37,
shifted by 4, agrees with the configuration at step 33 on the part of the cone
`x - |y| ≥ 9` inside the diamond (`x = i + 9`, `y = j - 12`). -/
def tip_check : ∀ i < 25, ∀ j < 25, j ≤ i + 12 → 12 ≤ i + j →
    (sim 37).testBit ((j + 68) * 161 + (i + 93)) = (sim 33).testBit ((j + 68) * 161 + (i + 89)) := by
  decide +kernel

lemma tip_base (x y : ℤ) (h1 : 9 ≤ x - y) (h2 : 9 ≤ x + y) :
    cell 541 37 (x + 4) y = cell 541 33 x y := by
  by_cases hout : 33 < x + y ∨ 33 < x - y
  · have b1 : cell 541 37 (x + 4) y = true :=
      bg_on 36 (x + 4) y (by simp only [out]; push_cast; omega)
    have b2 : cell 541 33 x y = true :=
      bg_on 32 x y (by simp only [out]; push_cast; omega)
    rw [b1, b2]
  · have hA : x + y ≤ 33 := by omega
    have hB : x - y ≤ 33 := by omega
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = x - 9 := ⟨(x - 9).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = y + 12 := ⟨(y + 12).toNat, by omega⟩
    have hx : x + 4 = ((i + 93 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hx' : x = ((i + 89 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hy : y = ((j + 68 : ℕ) : ℤ) - 80 := by push_cast; omega
    have s1 := sim_spec 37 (i + 93) (j + 68) (by omega) (by omega) (by omega) (by omega)
    have s2 := sim_spec 33 (i + 89) (j + 68) (by omega) (by omega) (by omega) (by omega)
    rw [← hx, ← hy] at s1
    rw [← hx', ← hy] at s2
    rw [s1, s2]
    exact tip_check i (by omega) j (by omega) (by omega) (by omega)

/-- Front autonomy: on the cone `x - |y| ≥ t - 24` moving right at speed 1, the configuration
is periodic with period 4 in the comoving frame, for every `t ≥ 33`. -/
theorem tip : ∀ (n : ℕ) (x y : ℤ), (n : ℤ) + 9 ≤ x - y → (n : ℤ) + 9 ≤ x + y →
    cell 541 (n + 37) (x + 4) y = cell 541 (n + 33) x y
  | 0, x, y, h1, h2 => by
      have h1' : 9 ≤ x - y := by omega
      have h2' : 9 ≤ x + y := by omega
      exact tip_base x y h1' h2'
  | n + 1, x, y, h1, h2 => by
      have a0 := tip n x y (by omega) (by omega)
      have a1 := tip n (x + 1) y (by omega) (by omega)
      have a2 := tip n (x - 1) y (by omega) (by omega)
      have a3 := tip n x (y + 1) (by omega) (by omega)
      have a4 := tip n x (y - 1) (by omega) (by omega)
      have e1 : x + 1 + 4 = x + 4 + 1 := by ring
      have e2 : x - 1 + 4 = x + 4 - 1 := by ring
      rw [e1] at a1
      rw [e2] at a2
      have k1 : n + 1 + 37 = n + 37 + 1 := by omega
      have k2 : n + 1 + 33 = n + 33 + 1 := by omega
      rw [k1, k2, cell_succ (n + 37) (x + 4) y, cell_succ (n + 33) x y, a0, a1, a2, a3, a4]

/-- Consequence for the x-axis: the last 25 digits of the axis word repeat with period 4. -/
theorem axis_tip (t : ℕ) (x : ℤ) (ht : 33 ≤ t) (hx : (t : ℤ) - 24 ≤ x) :
    cell 541 (t + 4) (x + 4) 0 = cell 541 t x 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 33 := ⟨t - 33, by omega⟩
  have h := tip n x 0 (by push_cast at hx; omega) (by push_cast at hx; omega)
  have k : n + 33 + 4 = n + 37 := by omega
  rw [k]
  exact h

/-! ### The digit sums: values, recurrence and generating function -/

/-- The axis word of step `n`, read from the packed simulator: sum over `k < m` of the digit at `x = k`. -/
def digsN (g n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => digsN g n k + (if g.testBit (12960 + k) then 2 ^ (n - k) else 0)

lemma a_eq_aux (n : ℕ) (hn : n ≤ 40) : ∀ m : ℕ, m ≤ n + 1 →
    (∑ k ∈ Finset.range m, if cell 541 n (k : ℤ) 0 then (2 : ℤ) ^ (n - k) else 0) = ((digsN (sim n) n m : ℕ) : ℤ)
  | 0, _ => by simp [digsN]
  | m + 1, hm => by
      have ih := a_eq_aux n hn m (by omega)
      have hs := sim_spec n (m + 80) 80 (by omega) (by omega) (by omega) (by omega)
      have e1 : ((m + 80 : ℕ) : ℤ) - 80 = (m : ℤ) := by push_cast; ring
      have e2 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
      have e3 : 80 * 161 + (m + 80) = 12960 + m := by omega
      rw [e1, e2, e3] at hs
      rw [Finset.sum_range_succ, ih, hs]
      simp only [digsN]
      push_cast
      try rfl

lemma a_eq (n : ℕ) (hn : n ≤ 40) : a n = ((digsN (sim n) n (n + 1) : ℕ) : ℤ) :=
  a_eq_aux n hn (n + 1) (le_refl _)
def aN_0 : digsN (sim 0) 0 (0 + 1) = 1 := by decide +kernel
lemma a_val_0 : a 0 = 1 := by
  rw [a_eq 0 (by norm_num), aN_0]; norm_num
def aN_1 : digsN (sim 1) 1 (1 + 1) = 1 := by decide +kernel
lemma a_val_1 : a 1 = 1 := by
  rw [a_eq 1 (by norm_num), aN_1]; norm_num
def aN_2 : digsN (sim 2) 2 (2 + 1) = 1 := by decide +kernel
lemma a_val_2 : a 2 = 1 := by
  rw [a_eq 2 (by norm_num), aN_2]; norm_num
def aN_3 : digsN (sim 3) 3 (3 + 1) = 9 := by decide +kernel
lemma a_val_3 : a 3 = 9 := by
  rw [a_eq 3 (by norm_num), aN_3]; norm_num
def aN_4 : digsN (sim 4) 4 (4 + 1) = 9 := by decide +kernel
lemma a_val_4 : a 4 = 9 := by
  rw [a_eq 4 (by norm_num), aN_4]; norm_num
def aN_5 : digsN (sim 5) 5 (5 + 1) = 9 := by decide +kernel
lemma a_val_5 : a 5 = 9 := by
  rw [a_eq 5 (by norm_num), aN_5]; norm_num
def aN_6 : digsN (sim 6) 6 (6 + 1) = 105 := by decide +kernel
lemma a_val_6 : a 6 = 105 := by
  rw [a_eq 6 (by norm_num), aN_6]; norm_num
def aN_7 : digsN (sim 7) 7 (7 + 1) = 137 := by decide +kernel
lemma a_val_7 : a 7 = 137 := by
  rw [a_eq 7 (by norm_num), aN_7]; norm_num
def aN_8 : digsN (sim 8) 8 (8 + 1) = 105 := by decide +kernel
lemma a_val_8 : a 8 = 105 := by
  rw [a_eq 8 (by norm_num), aN_8]; norm_num
def aN_9 : digsN (sim 9) 9 (9 + 1) = 777 := by decide +kernel
lemma a_val_9 : a 9 = 777 := by
  rw [a_eq 9 (by norm_num), aN_9]; norm_num
def aN_10 : digsN (sim 10) 10 (10 + 1) = 1513 := by decide +kernel
lemma a_val_10 : a 10 = 1513 := by
  rw [a_eq 10 (by norm_num), aN_10]; norm_num
def aN_11 : digsN (sim 11) 11 (11 + 1) = 1929 := by decide +kernel
lemma a_val_11 : a 11 = 1929 := by
  rw [a_eq 11 (by norm_num), aN_11]; norm_num
def aN_12 : digsN (sim 12) 12 (12 + 1) = 1129 := by decide +kernel
lemma a_val_12 : a 12 = 1129 := by
  rw [a_eq 12 (by norm_num), aN_12]; norm_num
def aN_13 : digsN (sim 13) 13 (13 + 1) = 9993 := by decide +kernel
lemma a_val_13 : a 13 = 9993 := by
  rw [a_eq 13 (by norm_num), aN_13]; norm_num
def aN_14 : digsN (sim 14) 14 (14 + 1) = 9705 := by decide +kernel
lemma a_val_14 : a 14 = 9705 := by
  rw [a_eq 14 (by norm_num), aN_14]; norm_num
def aN_15 : digsN (sim 15) 15 (15 + 1) = 10121 := by decide +kernel
lemma a_val_15 : a 15 = 10121 := by
  rw [a_eq 15 (by norm_num), aN_15]; norm_num
def aN_16 : digsN (sim 16) 16 (16 + 1) = 103529 := by decide +kernel
lemma a_val_16 : a 16 = 103529 := by
  rw [a_eq 16 (by norm_num), aN_16]; norm_num
def aN_17 : digsN (sim 17) 17 (17 + 1) = 153353 := by decide +kernel
lemma a_val_17 : a 17 = 153353 := by
  rw [a_eq 17 (by norm_num), aN_17]; norm_num
def aN_18 : digsN (sim 18) 18 (18 + 1) = 67049 := by decide +kernel
lemma a_val_18 : a 18 = 67049 := by
  rw [a_eq 18 (by norm_num), aN_18]; norm_num
def aN_19 : digsN (sim 19) 19 (19 + 1) = 911241 := by decide +kernel
lemma a_val_19 : a 19 = 911241 := by
  rw [a_eq 19 (by norm_num), aN_19]; norm_num
def aN_20 : digsN (sim 20) 20 (20 + 1) = 1119337 := by decide +kernel
lemma a_val_20 : a 20 = 1119337 := by
  rw [a_eq 20 (by norm_num), aN_20]; norm_num
def aN_21 : digsN (sim 21) 21 (21 + 1) = 644873 := by decide +kernel
lemma a_val_21 : a 21 = 644873 := by
  rw [a_eq 21 (by norm_num), aN_21]; norm_num
def aN_22 : digsN (sim 22) 22 (22 + 1) = 6620649 := by decide +kernel
lemma a_val_22 : a 22 = 6620649 := by
  rw [a_eq 22 (by norm_num), aN_22]; norm_num
def aN_23 : digsN (sim 23) 23 (23 + 1) = 8710025 := by decide +kernel
lemma a_val_23 : a 23 = 8710025 := by
  rw [a_eq 23 (by norm_num), aN_23]; norm_num
def aN_24 : digsN (sim 24) 24 (24 + 1) = 6558825 := by decide +kernel
lemma a_val_24 : a 24 = 6558825 := by
  rw [a_eq 24 (by norm_num), aN_24]; norm_num
def aN_25 : digsN (sim 25) 25 (25 + 1) = 53729033 := by decide +kernel
lemma a_val_25 : a 25 = 53729033 := by
  rw [a_eq 25 (by norm_num), aN_25]; norm_num
def aN_26 : digsN (sim 26) 26 (26 + 1) = 94045673 := by decide +kernel
lemma a_val_26 : a 26 = 94045673 := by
  rw [a_eq 26 (by norm_num), aN_26]; norm_num
def aN_27 : digsN (sim 27) 27 (27 + 1) = 80275337 := by decide +kernel
lemma a_val_27 : a 27 = 80275337 := by
  rw [a_eq 27 (by norm_num), aN_27]; norm_num
def aN_28 : digsN (sim 28) 28 (28 + 1) = 107746409 := by decide +kernel
lemma a_val_28 : a 28 = 107746409 := by
  rw [a_eq 28 (by norm_num), aN_28]; norm_num
def aN_29 : digsN (sim 29) 29 (29 + 1) = 858248969 := by decide +kernel
lemma a_val_29 : a 29 = 858248969 := by
  rw [a_eq 29 (by norm_num), aN_29]; norm_num
def aN_30 : digsN (sim 30) 30 (30 + 1) = 1505166825 := by decide +kernel
lemma a_val_30 : a 30 = 1505166825 := by
  rw [a_eq 30 (by norm_num), aN_30]; norm_num
def aN_31 : digsN (sim 31) 31 (31 + 1) = 1284827017 := by decide +kernel
lemma a_val_31 : a 31 = 1284827017 := by
  rw [a_eq 31 (by norm_num), aN_31]; norm_num
def aN_32 : digsN (sim 32) 32 (32 + 1) = 1725174889 := by decide +kernel
lemma a_val_32 : a 32 = 1725174889 := by
  rw [a_eq 32 (by norm_num), aN_32]; norm_num
def aN_33 : digsN (sim 33) 33 (33 + 1) = 13728470793 := by decide +kernel
lemma a_val_33 : a 33 = 13728470793 := by
  rw [a_eq 33 (by norm_num), aN_33]; norm_num
def aN_34 : digsN (sim 34) 34 (34 + 1) = 24083105257 := by decide +kernel
lemma a_val_34 : a 34 = 24083105257 := by
  rw [a_eq 34 (by norm_num), aN_34]; norm_num
def aN_35 : digsN (sim 35) 35 (35 + 1) = 20557653897 := by decide +kernel
lemma a_val_35 : a 35 = 20557653897 := by
  rw [a_eq 35 (by norm_num), aN_35]; norm_num
def aN_36 : digsN (sim 36) 36 (36 + 1) = 27604030569 := by decide +kernel
lemma a_val_36 : a 36 = 27604030569 := by
  rw [a_eq 36 (by norm_num), aN_36]; norm_num
def aN_37 : digsN (sim 37) 37 (37 + 1) = 219652019977 := by decide +kernel
lemma a_val_37 : a 37 = 219652019977 := by
  rw [a_eq 37 (by norm_num), aN_37]; norm_num

open PowerSeries in
set_option maxHeartbeats 4000000 in
lemma gf_claim (hrec : ∀ n : ℕ, 34 ≤ n → a n = 17 * a (n - 4) - 16 * a (n - 8)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (16 * X ^ 8 - 17 * X ^ 4 + 1 : PowerSeries ℤ) =
      -2097152 * X ^ 33 - 1572864 * X ^ 32 + 59506688 * X ^ 31 + 12320768 * X ^ 30 - 44826624 * X ^ 29 + 14155776 * X ^ 28 - 53215232 * X ^ 27 - 17432576 * X ^ 26 + 45219840 * X ^ 25 - 10813440 * X ^ 24 - 6619136 * X ^ 23 + 5636096 * X ^ 22 - 1802240 * X ^ 21 - 622592 * X ^ 20 + 770048 * X ^ 19 - 73728 * X ^ 18 - 4096 * X ^ 17 + 86016 * X ^ 16 - 20480 * X ^ 15 - 14336 * X ^ 14 - 3072 * X ^ 13 - 512 * X ^ 12 - 256 * X ^ 11 - 256 * X ^ 10 + 640 * X ^ 9 - 32 * X ^ 8 - 16 * X ^ 7 + 88 * X ^ 6 - 8 * X ^ 5 - 8 * X ^ 4 + 9 * X ^ 3 + X ^ 2 + X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * (16 * X ^ 8 - 17 * X ^ 4 + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * (s * X ^ 0) + C (-17 : ℤ) * (s * X ^ 4) + C (16 : ℤ) * (s * X ^ 8) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-2097152 * X ^ 33 - 1572864 * X ^ 32 + 59506688 * X ^ 31 + 12320768 * X ^ 30 - 44826624 * X ^ 29 + 14155776 * X ^ 28 - 53215232 * X ^ 27 - 17432576 * X ^ 26 + 45219840 * X ^ 25 - 10813440 * X ^ 24 - 6619136 * X ^ 23 + 5636096 * X ^ 22 - 1802240 * X ^ 21 - 622592 * X ^ 20 + 770048 * X ^ 19 - 73728 * X ^ 18 - 4096 * X ^ 17 + 86016 * X ^ 16 - 20480 * X ^ 15 - 14336 * X ^ 14 - 3072 * X ^ 13 - 512 * X ^ 12 - 256 * X ^ 11 - 256 * X ^ 10 + 640 * X ^ 9 - 32 * X ^ 8 - 16 * X ^ 7 + 88 * X ^ 6 - 8 * X ^ 5 - 8 * X ^ 4 + 9 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (9 : ℤ) * X ^ 3 + C (-8 : ℤ) * X ^ 4 + C (-8 : ℤ) * X ^ 5 + C (88 : ℤ) * X ^ 6 + C (-16 : ℤ) * X ^ 7 + C (-32 : ℤ) * X ^ 8 + C (640 : ℤ) * X ^ 9 + C (-256 : ℤ) * X ^ 10 + C (-256 : ℤ) * X ^ 11 + C (-512 : ℤ) * X ^ 12 + C (-3072 : ℤ) * X ^ 13 + C (-14336 : ℤ) * X ^ 14 + C (-20480 : ℤ) * X ^ 15 + C (86016 : ℤ) * X ^ 16 + C (-4096 : ℤ) * X ^ 17 + C (-73728 : ℤ) * X ^ 18 + C (770048 : ℤ) * X ^ 19 + C (-622592 : ℤ) * X ^ 20 + C (-1802240 : ℤ) * X ^ 21 + C (5636096 : ℤ) * X ^ 22 + C (-6619136 : ℤ) * X ^ 23 + C (-10813440 : ℤ) * X ^ 24 + C (45219840 : ℤ) * X ^ 25 + C (-17432576 : ℤ) * X ^ 26 + C (-53215232 : ℤ) * X ^ 27 + C (14155776 : ℤ) * X ^ 28 + C (-44826624 : ℤ) * X ^ 29 + C (12320768 : ℤ) * X ^ 30 + C (59506688 : ℤ) * X ^ 31 + C (-1572864 : ℤ) * X ^ 32 + C (-2097152 : ℤ) * X ^ 33 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hrhs]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n ≤ 33
  · interval_cases n <;> norm_num [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7, a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13, a_val_14, a_val_15, a_val_16, a_val_17, a_val_18, a_val_19, a_val_20, a_val_21, a_val_22, a_val_23, a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33]
  · have hr := hrec n (by omega)
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega, show n ≠ 20 by omega, show n ≠ 21 by omega, show n ≠ 22 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega, show n ≠ 25 by omega, show n ≠ 26 by omega, show n ≠ 27 by omega, show n ≠ 28 by omega, show n ≠ 29 by omega, show n ≠ 30 by omega, show n ≠ 31 by omega, show n ≠ 32 by omega, show n ≠ 33 by omega, show 4 ≤ n by omega, show 8 ≤ n by omega]
    linarith

lemma map_series (f : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
  ext n; simp

/-- The whole target follows from the integer recurrence alone (the g.f. conjunct is then automatic). -/
theorem main_of_rec (hrec : ∀ n : ℕ, 34 ≤ n → a n = 17 * a (n - 4) - 16 * a (n - 8)) :
    type_of% @OMA.S_oeis_a282987.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast hrec n hn
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (gf_claim hrec)
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat,
      PowerSeries.map_X, map_series] using h

/-- The two axis identities, stated for the right half-axis. -/
def AxisH1 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0
def AxisH2 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0

def Sd (m t : ℕ) : ℤ := ∑ k ∈ Finset.range m, if cell 541 t (k : ℤ) 0 then (2 : ℤ) ^ (t - k) else 0
def Bd (t : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (t - 9), if cell 541 t ((10 + x : ℕ) : ℤ) 0 then (2 : ℤ) ^ (t - (10 + x)) else 0

lemma shiftS (H1 : AxisH1) (m t : ℕ) (hm : m ≤ 14) (ht : 30 ≤ t) : Sd m (t + 4) = 16 * Sd m t := by
  unfold Sd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m := Finset.mem_range.mp hk
  rw [H1 t ht k (by omega)]
  split_ifs
  · rw [show t + 4 - k = (t - k) + 4 by omega, pow_add]; ring
  · simp

lemma split_a (t : ℕ) (ht : 9 ≤ t) : a t = Sd 10 t + Bd t := by
  unfold a Sd Bd
  rw [show t + 1 = 10 + (t - 9) by omega, Finset.sum_range_add]

lemma split_a4 (H1 : AxisH1) (H2 : AxisH2) (t : ℕ) (ht : 30 ≤ t) :
    a (t + 4) = 16 * Sd 14 t + Bd t := by
  have h14 := shiftS H1 14 t (le_refl _) ht
  have e : a (t + 4) = Sd 14 (t + 4) + ∑ x ∈ Finset.range (t - 9),
      (if cell 541 (t + 4) ((14 + x : ℕ) : ℤ) 0 then (2 : ℤ) ^ (t + 4 - (14 + x)) else 0) := by
    unfold a Sd
    rw [show t + 4 + 1 = 14 + (t - 9) by omega, Finset.sum_range_add]
  rw [e, h14]
  congr 1
  unfold Bd
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x < t - 9 := Finset.mem_range.mp hx
  have h2 := H2 t ht (10 + x) (by omega) (by omega)
  have e1 : ((14 + x : ℕ) : ℤ) = ((10 + x : ℕ) : ℤ) + 4 := by push_cast; ring
  rw [e1, h2, show t + 4 - (14 + x) = t - (10 + x) by omega]

/-- The recurrence follows from the two axis identities (telescoping) and the values a(26..37). -/
theorem rec_of_axis (H1 : AxisH1) (H2 : AxisH2) :
    ∀ n : ℕ, 34 ≤ n → a n = 17 * a (n - 4) - 16 * a (n - 8) := by
  intro n hn
  by_cases h38 : 38 ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 8 := ⟨n - 8, by omega⟩
    have ht : 30 ≤ t := by omega
    have s1 := split_a4 H1 H2 (t + 4) (by omega)
    have s2 := split_a (t + 4) (by omega)
    have s3 := split_a4 H1 H2 t ht
    have s4 := split_a t (by omega)
    have s5 := shiftS H1 14 t (le_refl _) ht
    have s6 := shiftS H1 10 t (by norm_num) ht
    have e8 : t + 4 + 4 = t + 8 := by omega
    rw [e8] at s1
    have e9 : t + 8 - 4 = t + 4 := by omega
    have e10 : t + 8 - 8 = t := by omega
    rw [e9, e10]
    linarith
  · interval_cases n <;> norm_num [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7, a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13, a_val_14, a_val_15, a_val_16, a_val_17, a_val_18, a_val_19, a_val_20, a_val_21, a_val_22, a_val_23, a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33, a_val_34, a_val_35, a_val_36, a_val_37]

/-- The whole target follows from the two axis identities. -/
theorem main_of_axis (H1 : AxisH1) (H2 : AxisH2) : type_of% @OMA.S_oeis_a282987.main :=
  main_of_rec (rec_of_axis H1 H2)


/-- `AxisH2` restricted to the part of the axis that the front theorem `axis_tip` does not cover. -/
def AxisH2mid : Prop := ∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0

def h2_small : ∀ s < 3, ∀ x < 33, 10 ≤ x → x ≤ s + 30 →
    (sim (s + 34)).testBit (12960 + (x + 4)) = (sim (s + 30)).testBit (12960 + x) := by
  decide +kernel

lemma axisH2_of_mid (H : AxisH2mid) : AxisH2 := by
  unfold AxisH2
  unfold AxisH2mid at H
  intro t ht x hx hxt
  by_cases h33 : 33 ≤ t
  · by_cases hm : x + 24 < t
    · exact H t h33 x hx hm
    · exact axis_tip t (x : ℤ) h33 (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    have hs : s < 3 := by omega
    have c1 := sim_spec (s + 30 + 4) (x + 4 + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have c2 := sim_spec (s + 30) (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have e1 : ((x + 4 + 80 : ℕ) : ℤ) - 80 = (x : ℤ) + 4 := by push_cast; ring
    have e2 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by push_cast; ring
    have e0 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
    rw [e1, e0] at c1
    rw [e2, e0] at c2
    rw [c1, c2]
    have k := h2_small s hs x (by omega) hx (by omega)
    have i1 : 80 * 161 + (x + 4 + 80) = 12960 + (x + 4) := by omega
    have i2 : 80 * 161 + (x + 80) = 12960 + x := by omega
    have i3 : s + 30 + 4 = s + 34 := by omega
    rw [i1, i2, i3]
    exact k

/-- The whole target follows from `AxisH1` and the middle part of `AxisH2`
(the comoving tail is supplied by `axis_tip`, the steps 30..32 by computation). -/
theorem main_of_mid (H1 : AxisH1) (H2 : AxisH2mid) : type_of% @OMA.S_oeis_a282987.main :=
  main_of_axis H1 (axisH2_of_mid H2)

/-! ### Reduction of the axis identities to three corner conditions -/

def rb_lr : ∀ c l r u d : Bool, rb c l r u d = rb c r l u d := by decide
def rb_ud : ∀ c l r u d : Bool, rb c l r u d = rb c l r d u := by decide
def rb_sw : ∀ c l r u d : Bool, rb c l r u d = rb c u d l r := by decide

def cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t (-i) j, cell_succ t i j, cell_neg_x t i j,
        show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
        cell_neg_x t (i - 1) j, cell_neg_x t (i + 1) j, cell_neg_x t i (j + 1),
        cell_neg_x t i (j - 1)]
      exact rb_lr _ _ _ _ _

def cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i (-j), cell_succ t i j, cell_neg_y t i j,
        show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
        cell_neg_y t i (j - 1), cell_neg_y t i (j + 1), cell_neg_y t (i + 1) j,
        cell_neg_y t (i - 1) j]
      exact rb_ud _ _ _ _ _

def cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i j, cell_succ t j i, cell_swap t i j, cell_swap t (i + 1) j,
        cell_swap t (i - 1) j, cell_swap t i (j + 1), cell_swap t i (j - 1)]
      exact rb_sw _ _ _ _ _

lemma succ_row0 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 0 =
    rb (cell 541 t x 0) (cell 541 t (x + 1) 0) (cell 541 t (x - 1) 0) (cell 541 t x 1)
      (cell 541 t x 1) := by
  rw [cell_succ, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_y t x 1]

lemma succ_row1 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 1 =
    rb (cell 541 t x 1) (cell 541 t (x + 1) 1) (cell 541 t (x - 1) 1) (cell 541 t x 2)
      (cell 541 t x 0) := by
  rw [cell_succ, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num]

lemma succ_row2 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 2 =
    rb (cell 541 t x 2) (cell 541 t (x + 1) 2) (cell 541 t (x - 1) 2) (cell 541 t x 3)
      (cell 541 t x 1) := by
  rw [cell_succ, show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num]

lemma succ_row3 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 3 =
    rb (cell 541 t x 3) (cell 541 t (x + 1) 3) (cell 541 t (x - 1) 3) (cell 541 t x 4)
      (cell 541 t x 2) := by
  rw [cell_succ, show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num]

lemma succ_00 (t : ℕ) : cell 541 (t + 1) 0 0 =
    rb (cell 541 t 0 0) (cell 541 t 1 0) (cell 541 t 1 0) (cell 541 t 0 1) (cell 541 t 0 1) := by
  rw [succ_row0, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 0]

lemma succ_01 (t : ℕ) : cell 541 (t + 1) 0 1 =
    rb (cell 541 t 0 1) (cell 541 t 1 1) (cell 541 t 1 1) (cell 541 t 2 0) (cell 541 t 0 0) := by
  rw [succ_row1, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 1, cell_swap t 0 2]

lemma succ_11 (t : ℕ) : cell 541 (t + 1) 1 1 =
    rb (cell 541 t 1 1) (cell 541 t 2 1) (cell 541 t 0 1) (cell 541 t 2 1) (cell 541 t 1 0) := by
  rw [succ_row1, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    cell_swap t 1 2]

/-- The three corner conditions. -/
def C_i : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 →
  ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)
def C_ii : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false
def C_iii : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)

/-! The period-4 pattern of rows 0..3 (argument `r = t % 4`). -/
def r1 (x : ℕ) : Bool := if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3)
def q0 (x : ℕ) : Bool := if x < 11 then r1 x else decide (x % 2 = 0)
def P0 (r x : ℕ) : Bool :=
  if r = 0 then q0 x else if r = 1 then !(r1 x)
  else if r = 2 then (if x = 0 then true else r1 x) else (if x = 0 then false else !(q0 x))
def P1 (r x : ℕ) : Bool := (r1 x != decide (r % 2 = 1))
def p2 (r : ℕ) : Bool := decide (r % 2 = 1)
def p3 (r : ℕ) : Bool := decide (r % 2 = 0)

def r1_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : r1 a = r1 b := by
  have h1 : ¬ a < 8 := by omega
  have h2 : ¬ b < 8 := by omega
  unfold r1
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

def q0_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : q0 a = q0 b := by
  have h1 : ¬ a < 11 := by omega
  have h2 : ¬ b < 11 := by omega
  unfold q0
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

lemma P0_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    P0 r a = P0 r b := by
  have h1 : ¬ a = 0 := by omega
  have h2 : ¬ b = 0 := by omega
  unfold P0
  rw [r1_congr a b ha hb e, q0_congr a b ha hb e]
  simp only [if_neg h1, if_neg h2]

lemma P1_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    P1 r a = P1 r b := by
  unfold P1
  rw [r1_congr a b ha hb e]

def L0z : ∀ r < 4, rb (P0 r 0) (P0 r 1) (P0 r 1) (P1 r 0) (P1 r 0) = P0 ((r + 1) % 4) 0 := by
  decide +kernel
def L1z : ∀ r < 4, rb (P1 r 0) (P1 r 1) (P1 r 1) (P0 r 2) (P0 r 0) = P1 ((r + 1) % 4) 0 := by
  decide +kernel
def L1o : ∀ r < 4, rb (P1 r 1) (P1 r 2) (P1 r 0) (P1 r 2) (P0 r 1) = P1 ((r + 1) % 4) 1 := by
  decide +kernel
def L0 : ∀ r < 4, ∀ x < 18, 1 ≤ x →
    rb (P0 r x) (P0 r (x + 1)) (P0 r (x - 1)) (P1 r x) (P1 r x) = P0 ((r + 1) % 4) x := by
  decide +kernel
def L1a : ∀ r < 4, ∀ x < 18, 8 ≤ x →
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) (p2 r) (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
def L1b : ∀ r < 4, ∀ x < 8, 2 ≤ x → ∀ u : Bool,
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) u (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
def L2a : ∀ r < 4, ∀ x < 18, 12 ≤ x →
    rb (p2 r) (p2 r) (p2 r) (p3 r) (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
def L2b : ∀ r < 4, ∀ x < 11, 9 ≤ x → ∀ u : Bool,
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
def L2c : ∀ r < 4, ∀ x < 12, 11 ≤ x → ∀ u : Bool, (r % 2 = 1 → u = false) →
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
def L2d : ∀ r < 4, ∀ l u : Bool, (r % 2 = 1 → ¬ (l = true ∧ u = true)) →
    rb (p2 r) (p2 r) l u (P1 r 8) = p2 ((r + 1) % 4) := by
  decide +kernel
def L3a : ∀ r < 4, ∀ u : Bool, rb (p3 r) (p3 r) (p3 r) u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
def L3b : ∀ r < 4, ∀ l u : Bool, (r % 2 = 0 → (l = true ∨ u = true)) → (r % 2 = 1 → l = false) →
    rb (p3 r) (p3 r) l u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
def P0_small : ∀ r < 4, ∀ x < 12, 10 ≤ x → P0 r (x + 4) = P0 r x := by
  decide +kernel

lemma G0 (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 1 ≤ x) :
    rb (P0 r x) (P0 r (x + 1)) (P0 r (x - 1)) (P1 r x) (P1 r x) = P0 ((r + 1) % 4) x := by
  by_cases h : x < 18
  · exact L0 r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P0_congr r x z (by omega) (by omega) (by omega),
      P0_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P0_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P1_congr r x z (by omega) (by omega) (by omega),
      P0_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L0 r hr z (by omega) (by omega)

lemma G1a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 8 ≤ x) :
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) (p2 r) (P0 r x) = P1 ((r + 1) % 4) x := by
  by_cases h : x < 18
  · exact L1a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega),
      P1_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P1_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P0_congr r x z (by omega) (by omega) (by omega),
      P1_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L1a r hr z (by omega) (by omega)

lemma G2a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 12 ≤ x) :
    rb (p2 r) (p2 r) (p2 r) (p3 r) (P1 r x) = p2 ((r + 1) % 4) := by
  by_cases h : x < 18
  · exact L2a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega)]
    exact L2a r hr z (by omega) (by omega)

lemma cell_sim0 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 0 = (sim t).testBit (80 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim1 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 1 = (sim t).testBit (81 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 81 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((81 : ℕ) : ℤ) - 80 = 1 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim2 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 2 = (sim t).testBit (82 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 82 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((82 : ℕ) : ℤ) - 80 = 2 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim3 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 3 = (sim t).testBit (83 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 83 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((83 : ℕ) : ℤ) - 80 = 3 := by norm_num
  rw [e1, e2] at hs
  exact hs

/-- The pattern of rows 0..3 at column `x` and step `t`. -/
def Pat (t x : ℕ) : Prop :=
  cell 541 t (x : ℤ) 0 = P0 (t % 4) x ∧ cell 541 t (x : ℤ) 1 = P1 (t % 4) x ∧
  (8 ≤ x → cell 541 t (x : ℤ) 2 = p2 (t % 4)) ∧ (12 ≤ x → cell 541 t (x : ℤ) 3 = p3 (t % 4))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
def band_check : ∀ s < 4, ∀ d < 3,
    ((sim (s + 34)).testBit (80 * 161 + (s + 13 + d + 80)) = P0 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (81 * 161 + (s + 13 + d + 80)) = P1 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (82 * 161 + (s + 13 + d + 80)) = p2 ((s + 34) % 4) ∧
     (sim (s + 34)).testBit (83 * 161 + (s + 13 + d + 80)) = p3 ((s + 34) % 4)) := by
  decide +kernel

def inv_check : ∀ x < 14,
    ((sim 34).testBit (80 * 161 + (x + 80)) = P0 (34 % 4) x ∧
     (sim 34).testBit (81 * 161 + (x + 80)) = P1 (34 % 4) x ∧
     (8 ≤ x → (sim 34).testBit (82 * 161 + (x + 80)) = p2 (34 % 4)) ∧
     (12 ≤ x → (sim 34).testBit (83 * 161 + (x + 80)) = p3 (34 % 4))) := by
  decide +kernel

def h1_small : ∀ s < 4, ∀ k < 14,
    (sim (s + 34)).testBit (80 * 161 + (k + 80)) = (sim (s + 30)).testBit (80 * 161 + (k + 80)) := by
  decide +kernel

/-- Unconditional: the pattern holds in the band `19 ≤ t - x ≤ 21` behind the tip (front theorem). -/
theorem band : ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, 12 ≤ x → x + 19 ≤ t → t ≤ x + 21 → Pat t x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht x hx h1 h2
    by_cases hsm : t < 38
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 34 := ⟨t - 34, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, x = s + 13 + d := ⟨x - (s + 13), by omega⟩
      have hc := band_check s (by omega) d (by omega)
      unfold Pat
      rw [cell_sim0 (s + 34) (s + 13 + d) (by omega), cell_sim1 (s + 34) (s + 13 + d) (by omega),
        cell_sim2 (s + 34) (s + 13 + d) (by omega), cell_sim3 (s + 34) (s + 13 + d) (by omega)]
      exact ⟨hc.1, hc.2.1, fun _ => hc.2.2.1, fun _ => hc.2.2.2⟩
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 37 := ⟨t - 37, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, x = z + 4 := ⟨x - 4, by omega⟩
      have hp := ih (n + 33) (by omega) (by omega) z (by omega) (by omega) (by omega)
      unfold Pat at hp
      have t0 := tip n (z : ℤ) 0 (by omega) (by omega)
      have t1 := tip n (z : ℤ) 1 (by omega) (by omega)
      have t2 := tip n (z : ℤ) 2 (by omega) (by omega)
      have t3 := tip n (z : ℤ) 3 (by omega) (by omega)
      have ez : ((z + 4 : ℕ) : ℤ) = (z : ℤ) + 4 := by omega
      have em : (n + 37) % 4 = (n + 33) % 4 := by omega
      unfold Pat
      rw [ez, t0, t1, t2, t3, em,
        P0_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega),
        P1_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega)]
      exact ⟨hp.1, hp.2.1, fun _ => hp.2.2.1 (by omega), fun _ => hp.2.2.2 (by omega)⟩

/-- Under the corner conditions the pattern holds on rows 0..3 for all `x ≤ t - 21`. -/
theorem inv (hi : C_i) (hii : C_ii) (hiii : C_iii) :
    ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, x + 21 ≤ t → Pat t x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro x hx
    unfold Pat
    rw [cell_sim0 34 x (by omega), cell_sim1 34 x (by omega), cell_sim2 34 x (by omega),
      cell_sim3 34 x (by omega)]
    exact inv_check x (by omega)
  | succ t ht ih =>
    have K : ∀ x : ℕ, x + 19 ≤ t → Pat t x := by
      intro x hx
      by_cases h : x + 21 ≤ t
      · exact ih x h
      · exact band t ht x (by omega) hx (by omega)
    have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have er : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
    intro x hx
    have kc := K x (by omega)
    have kr := K (x + 1) (by omega)
    unfold Pat at kc kr
    have e1 : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
    unfold Pat
    rw [er]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- row 0
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        unfold Pat at k1
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_zero, succ_00, kc.1, k1.1, kc.2.1]
        exact L0z (t % 4) hr
      · have kl := K (x - 1) (by omega)
        unfold Pat at kl
        have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [succ_row0, e1, e2, kc.1, kr.1, kl.1, kc.2.1]
        exact G0 (t % 4) hr x (by omega)
    · -- row 1
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        have k2 := K 2 (by omega)
        unfold Pat at k1 k2
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_ofNat] at k2
        rw [Nat.cast_zero, succ_01, kc.2.1, k1.2.1, k2.1, kc.1]
        exact L1z (t % 4) hr
      · by_cases hx1 : x = 1
        · subst hx1
          have k0 := K 0 (by omega)
          have k2 := K 2 (by omega)
          unfold Pat at k0 k2
          rw [Nat.cast_zero] at k0
          rw [Nat.cast_one] at kc
          rw [Nat.cast_ofNat] at k2
          rw [Nat.cast_one, succ_11, kc.2.1, k2.2.1, k0.2.1, kc.1]
          exact L1o (t % 4) hr
        · have kl := K (x - 1) (by omega)
          unfold Pat at kl
          have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
          rw [succ_row1, e1, e2, kc.2.1, kr.2.1, kl.2.1, kc.1]
          by_cases h8 : 8 ≤ x
          · rw [kc.2.2.1 h8]
            exact G1a (t % 4) hr x h8
          · exact L1b (t % 4) hr x (by omega) (by omega) _
    · -- row 2
      intro h8
      have kl := K (x - 1) (by omega)
      unfold Pat at kl
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row2, e1, e2, kc.2.2.1 h8, kr.2.2.1 (by omega), kc.2.1]
      by_cases hx8 : x = 8
      · have h7 : cell 541 t ((x - 1 : ℕ) : ℤ) 2 = cell 541 t 7 2 := by subst hx8; simp
        have h83 : cell 541 t (x : ℤ) 3 = cell 541 t 8 3 := by subst hx8; simp
        have hP : P1 (t % 4) x = P1 (t % 4) 8 := by rw [hx8]
        rw [hP]
        exact L2d (t % 4) hr _ _
          (fun h => by rw [h7, h83]; exact hi t (by omega) (by omega))
      · rw [kl.2.2.1 (by omega)]
        by_cases h12 : 12 ≤ x
        · rw [kc.2.2.2 h12]
          exact G2a (t % 4) hr x h12
        · by_cases hx11 : x = 11
          · have h11 : cell 541 t (x : ℤ) 3 = cell 541 t 11 3 := by subst hx11; simp
            exact L2c (t % 4) hr x (by omega) (by omega) _
              (fun h => by rw [h11]; exact hii t (by omega) (by omega))
          · exact L2b (t % 4) hr x (by omega) (by omega) _
    · -- row 3
      intro h12
      have kl := K (x - 1) (by omega)
      unfold Pat at kl
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row3, e1, e2, kc.2.2.2 h12, kr.2.2.2 (by omega), kc.2.2.1 (by omega)]
      by_cases hx12 : x = 12
      · have h11 : cell 541 t ((x - 1 : ℕ) : ℤ) 3 = cell 541 t 11 3 := by subst hx12; simp
        have h124 : cell 541 t (x : ℤ) 4 = cell 541 t 12 4 := by subst hx12; simp
        exact L3b (t % 4) hr _ _
          (fun h => by rw [h11, h124]; exact hiii t (by omega) (by omega))
          (fun h => by rw [h11]; exact hii t (by omega) (by omega))
      · rw [kl.2.2.2 (by omega)]
        exact L3a (t % 4) hr _

theorem axisH1_of_corner (hi : C_i) (hii : C_ii) (hiii : C_iii) : AxisH1 := by
  unfold AxisH1
  intro t ht k hk
  by_cases h34 : 34 ≤ t
  · have a1 := (inv hi hii hiii (t + 4) (by omega) k (by omega)).1
    have b1 := (inv hi hii hiii t h34 k (by omega)).1
    rw [a1, b1, show (t + 4) % 4 = t % 4 by omega]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    rw [show s + 30 + 4 = s + 34 by omega, cell_sim0 (s + 34) k (by omega),
      cell_sim0 (s + 30) k (by omega)]
    exact h1_small s (by omega) k hk

theorem axisH2mid_of_corner (hi : C_i) (hii : C_ii) (hiii : C_iii) : AxisH2mid := by
  unfold AxisH2mid
  intro t ht x hx hxt
  have a1 := (inv hi hii hiii (t + 4) (by omega) (x + 4) (by omega)).1
  have b1 := (inv hi hii hiii t (by omega) x (by omega)).1
  have e : (x : ℤ) + 4 = ((x + 4 : ℕ) : ℤ) := by omega
  have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [e, a1, b1, show (t + 4) % 4 = t % 4 by omega]
  by_cases h12 : 12 ≤ x
  · exact P0_congr (t % 4) (x + 4) x (by omega) h12 (by omega)
  · exact P0_small (t % 4) hr x (by omega) hx

/-- The target follows from the three corner conditions. -/
theorem main_of_corner (hi : C_i) (hii : C_ii) (hiii : C_iii) :
    type_of% @OMA.S_oeis_a282987.main :=
  main_of_mid (axisH1_of_corner hi hii hiii) (axisH2mid_of_corner hi hii hiii)

end A282985Aux


namespace A282985ED
open OMA.S_oeis_a282987

/-- Boolean form of the local rule 541. -/
def rb (c l r u d : Bool) : Bool :=
  Nat.testBit 541 (c.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    rb (cell 541 t i j) (cell 541 t (i + 1) j) (cell 541 t (i - 1) j) (cell 541 t i (j + 1))
      (cell 541 t i (j - 1)) := rfl


/-- Outside the diamond `|i| + |j| ≤ t`. -/
def out (t : ℕ) (i j : ℤ) : Prop :=
  (t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j

def cell_zero_off (a b : ℤ) (h : out 0 a b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [out] at h

/-- The background is ON from step 1 on. -/
def bg_on : ∀ (t : ℕ) (i j : ℤ), out (t + 1) i j → cell 541 (t + 1) i j = true
  | 0, i, j, h => by
      have h' : (1 : ℤ) < i + j ∨ (1 : ℤ) < i - j ∨ (1 : ℤ) < -i + j ∨ (1 : ℤ) < -i - j := by
        simpa [out] using h
      rw [cell_succ, cell_zero_off i j (by simp only [out]; omega),
        cell_zero_off (i + 1) j (by simp only [out]; omega),
        cell_zero_off (i - 1) j (by simp only [out]; omega),
        cell_zero_off i (j + 1) (by simp only [out]; omega),
        cell_zero_off i (j - 1) (by simp only [out]; omega)]
      decide
  | t + 1, i, j, h => by
      have h' : ((t : ℤ) + 1 + 1 < i + j ∨ (t : ℤ) + 1 + 1 < i - j ∨ (t : ℤ) + 1 + 1 < -i + j ∨
          (t : ℤ) + 1 + 1 < -i - j) := by
        simpa [out] using h
      rw [cell_succ, bg_on t i j (by simp only [out]; push_cast; omega),
        bg_on t (i + 1) j (by simp only [out]; push_cast; omega),
        bg_on t (i - 1) j (by simp only [out]; push_cast; omega),
        bg_on t i (j + 1) (by simp only [out]; push_cast; omega),
        bg_on t i (j - 1) (by simp only [out]; push_cast; omega)]
      decide


def rb_lr : ∀ c l r u d : Bool, rb c l r u d = rb c r l u d := by decide
def rb_ud : ∀ c l r u d : Bool, rb c l r u d = rb c l r d u := by decide
def rb_sw : ∀ c l r u d : Bool, rb c l r u d = rb c u d l r := by decide

def cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t (-i) j, cell_succ t i j, cell_neg_x t i j,
        show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
        cell_neg_x t (i - 1) j, cell_neg_x t (i + 1) j, cell_neg_x t i (j + 1),
        cell_neg_x t i (j - 1)]
      exact rb_lr _ _ _ _ _

def cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i (-j), cell_succ t i j, cell_neg_y t i j,
        show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
        cell_neg_y t i (j - 1), cell_neg_y t i (j + 1), cell_neg_y t (i + 1) j,
        cell_neg_y t (i - 1) j]
      exact rb_ud _ _ _ _ _

def cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i j, cell_succ t j i, cell_swap t i j, cell_swap t (i + 1) j,
        cell_swap t (i - 1) j, cell_swap t i (j + 1), cell_swap t i (j - 1)]
      exact rb_sw _ _ _ _ _


/-! ### The three-claim induction (NOTES.md of oeis-a282987-corner, section 11)

`E n`, `D n`, `D' n` are the claims with lower time `n`; `Ids n` are the six identities on cells of the
corner triangle `x ≤ 1300`.  Theorem `ED`: if the identities hold at all times `≥ 1`, then the three claims
hold at all times `≥ 1`.  No computation is involved. -/

def E (n : ℕ) : Prop := ∀ x y : ℤ, 1157 ≤ x → 0 ≤ y → y < 429 →
  cell 541 (n + 144) (x + 144) y = cell 541 n x y

def D (n : ℕ) : Prop := ∀ x y : ℤ, 1253 ≤ x → 381 ≤ y → y ≤ x →
  cell 541 (n + 96) (x + 48) (y + 48) = cell 541 n x y

def D' (n : ℕ) : Prop := ∀ x : ℤ, 1253 ≤ x → cell 541 (n + 96) (x + 48) 428 = cell 541 n x 380

def e1 (n : ℕ) : Prop := ∀ y : ℤ, 0 ≤ y → y < 429 → cell 541 (n + 144) 1300 y = cell 541 n 1156 y
def e3 (n : ℕ) : Prop := ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 →
  cell 541 (n + 48) (x + 96) 381 = cell 541 n x 429
def e4 (n : ℕ) : Prop := ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 →
  cell 541 n (x - 48) 381 = cell 541 (n + 96) x 429
def d1 (n : ℕ) : Prop := ∀ y : ℤ, 381 ≤ y → y ≤ 1252 →
  cell 541 (n + 96) 1300 (y + 48) = cell 541 n 1252 y
def d2 (n : ℕ) : Prop := ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 →
  cell 541 (n + 96) (a + 48) 428 = cell 541 n a 380
def d3 (n : ℕ) : Prop := ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 →
  cell 541 n (a - 96) 428 = cell 541 (n + 48) a 380

lemma E_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : E n := by
  intro x y hx hy0 hy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x y = true := bg_on k x y (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 144 + 1) (x + 144) y = true :=
    bg_on (k + 144) (x + 144) y (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 144 = k + 144 + 1 by omega, b1, b2]

lemma D_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : D n := by
  intro x y hx hy hyx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x y = true := bg_on k x y (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 96 + 1) (x + 48) (y + 48) = true :=
    bg_on (k + 96) (x + 48) (y + 48) (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 96 = k + 96 + 1 by omega, b1, b2]

lemma D'_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : D' n := by
  intro x hx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x 380 = true := bg_on k x 380 (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 96 + 1) (x + 48) 428 = true :=
    bg_on (k + 96) (x + 48) 428 (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 96 = k + 96 + 1 by omega, b1, b2]

lemma E_step (p : ℕ) (hE1 : E (p + 96)) (hD1 : D (p + 144)) (hE0 : E p) (hD0 : D p)
    (h1 : e1 (p + 96)) (h3 : e3 (p + 96)) (h4 : e4 p) : E (p + 97) := by
  intro x y hx hy0 hy
  have k1 : p + 97 + 144 = (p + 96 + 144) + 1 := by omega
  have k2 : p + 97 = (p + 96) + 1 := by omega
  rw [k1, k2, cell_succ (p + 96 + 144) (x + 144) y, cell_succ (p + 96) x y]
  have a0 := hE1 x y hx hy0 hy
  have a1 : cell 541 (p + 96 + 144) (x + 144 + 1) y = cell 541 (p + 96) (x + 1) y := by
    rw [show x + 144 + 1 = x + 1 + 144 by ring]
    exact hE1 (x + 1) y (by omega) hy0 hy
  have a2 : cell 541 (p + 96 + 144) (x + 144 - 1) y = cell 541 (p + 96) (x - 1) y := by
    rw [show x + 144 - 1 = x - 1 + 144 by ring]
    by_cases hxx : 1158 ≤ x
    · exact hE1 (x - 1) y (by omega) hy0 hy
    · have hx' : x = 1157 := by omega
      rw [hx', show (1157 : ℤ) - 1 + 144 = 1300 by norm_num, show (1157 : ℤ) - 1 = 1156 by norm_num]
      exact h1 y hy0 hy
  have a3 : cell 541 (p + 96 + 144) (x + 144) (y + 1) = cell 541 (p + 96) x (y + 1) := by
    by_cases hyy : y + 1 < 429
    · exact hE1 x (y + 1) hx (by omega) hyy
    · have hy' : y = 428 := by omega
      rw [hy', show (428 : ℤ) + 1 = 429 by norm_num]
      have dd := hD1 (x + 96) 381 (by omega) (by norm_num) (by omega)
      rw [show x + 96 + 48 = x + 144 by ring, show (381 : ℤ) + 48 = 429 by norm_num,
        show p + 144 + 96 = p + 96 + 144 by omega] at dd
      rw [dd]
      by_cases hA : 1301 ≤ x
      · have e := hE0 (x - 48) 381 (by omega) (by norm_num) (by norm_num)
        rw [show x - 48 + 144 = x + 96 by ring] at e
        have d := hD0 (x - 48) 381 (by omega) (by norm_num) (by omega)
        rw [show x - 48 + 48 = x by ring, show (381 : ℤ) + 48 = 429 by norm_num] at d
        rw [e, d]
      · by_cases hB : x ≤ 1204
        · have e := h3 x hx hB
          rw [show p + 144 = p + 96 + 48 by omega]
          exact e
        · have e := hE0 (x - 48) 381 (by omega) (by norm_num) (by norm_num)
          rw [show x - 48 + 144 = x + 96 by ring] at e
          have f := h4 x (by omega) (by omega)
          rw [e, f]
  have a4 : cell 541 (p + 96 + 144) (x + 144) (y - 1) = cell 541 (p + 96) x (y - 1) := by
    by_cases hyy : 1 ≤ y
    · exact hE1 x (y - 1) hx (by omega) (by omega)
    · have hy' : y = 0 := by omega
      rw [hy', show (0 : ℤ) - 1 = -1 by norm_num, cell_neg_y, cell_neg_y]
      exact hE1 x 1 hx (by norm_num) (by norm_num)
  rw [a0, a1, a2, a3, a4]

lemma D'_step (q : ℕ) (hE1 : E (q + 96)) (hE0 : E q) (hD' : D' q) (h2 : d2 q)
    (h3 : d3 (q + 96)) : D' (q + 144) := by
  intro x hx
  have e1' := hE1 (x - 96) 428 (by omega) (by norm_num) (by norm_num)
  rw [show x - 96 + 144 = x + 48 by ring, show q + 96 + 144 = q + 144 + 96 by omega] at e1'
  rw [e1']
  by_cases hA : 1397 ≤ x
  · have e0 := hE0 (x - 144) 380 (by omega) (by norm_num) (by norm_num)
    rw [show x - 144 + 144 = x by ring] at e0
    have d := hD' (x - 144) (by omega)
    rw [show x - 144 + 48 = x - 96 by ring] at d
    rw [d, e0]
  · by_cases hB : 1301 ≤ x
    · have e0 := hE0 (x - 144) 380 (by omega) (by norm_num) (by norm_num)
      rw [show x - 144 + 144 = x by ring] at e0
      have d := h2 (x - 144) (by omega) (by omega)
      rw [show x - 144 + 48 = x - 96 by ring] at d
      rw [d, e0]
    · have d := h3 x hx (by omega)
      rw [show q + 96 + 48 = q + 144 by omega] at d
      exact d

lemma D_step (m : ℕ) (hD : D m) (hD' : D' m) (h1 : d1 m) : D (m + 1) := by
  intro x y hx hy hyx
  have k1 : m + 1 + 96 = (m + 96) + 1 := by omega
  rw [k1, cell_succ (m + 96) (x + 48) (y + 48), cell_succ m x y]
  have a0 := hD x y hx hy hyx
  have a1 : cell 541 (m + 96) (x + 48 + 1) (y + 48) = cell 541 m (x + 1) y := by
    rw [show x + 48 + 1 = x + 1 + 48 by ring]
    exact hD (x + 1) y (by omega) hy (by omega)
  have a2 : cell 541 (m + 96) (x + 48 - 1) (y + 48) = cell 541 m (x - 1) y := by
    rw [show x + 48 - 1 = x - 1 + 48 by ring]
    by_cases hdiag : y = x
    · rw [hdiag, cell_swap (m + 96) (x - 1 + 48) (x + 48), cell_swap m (x - 1) x]
      exact hD x (x - 1) hx (by omega) (by omega)
    · by_cases hxx : 1254 ≤ x
      · exact hD (x - 1) y (by omega) hy (by omega)
      · have hx' : x = 1253 := by omega
        rw [hx', show (1253 : ℤ) - 1 + 48 = 1300 by norm_num, show (1253 : ℤ) - 1 = 1252 by norm_num]
        exact h1 y hy (by omega)
  have a3 : cell 541 (m + 96) (x + 48) (y + 48 + 1) = cell 541 m x (y + 1) := by
    rw [show y + 48 + 1 = y + 1 + 48 by ring]
    by_cases hdiag : y = x
    · rw [hdiag, cell_swap (m + 96) (x + 48) (x + 1 + 48), cell_swap m x (x + 1)]
      exact hD (x + 1) x (by omega) (by omega) (by omega)
    · exact hD x (y + 1) hx (by omega) (by omega)
  have a4 : cell 541 (m + 96) (x + 48) (y + 48 - 1) = cell 541 m x (y - 1) := by
    rw [show y + 48 - 1 = y - 1 + 48 by ring]
    by_cases hyy : 382 ≤ y
    · exact hD x (y - 1) hx (by omega) (by omega)
    · have hy' : y = 381 := by omega
      rw [hy', show (381 : ℤ) - 1 + 48 = 428 by norm_num, show (381 : ℤ) - 1 = 380 by norm_num]
      exact hD' x hx
  rw [a0, a1, a2, a3, a4]

/-- Relativised form: the claims with top time `≤ S` follow from the identities with top time `≤ S`. -/
theorem ED_upto (S : ℕ)
    (h1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n) (h3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n)
    (h4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n) (g1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n)
    (g2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n) (g3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n) :
    (∀ n, 1 ≤ n → n + 144 ≤ S → E n) ∧ (∀ m, 1 ≤ m → m + 96 ≤ S → D m ∧ D' m) := by
  induction S with
  | zero =>
      constructor
      · intro n _ h; omega
      · intro m _ h; omega
  | succ S ih =>
      obtain ⟨hE, hD⟩ := ih (fun n a b => h1 n a (by omega)) (fun n a b => h3 n a (by omega))
        (fun n a b => h4 n a (by omega)) (fun n a b => g1 n a (by omega))
        (fun n a b => g2 n a (by omega)) (fun n a b => g3 n a (by omega))
      have hE' : ∀ n, 1 ≤ n → n + 144 ≤ S + 1 → E n := by
        intro n hn hS
        by_cases hlt : n + 144 ≤ S
        · exact hE n hn hlt
        · by_cases hsmall : n ≤ 1100
          · exact E_triv n hn hsmall
          · obtain ⟨p, rfl⟩ : ∃ p, n = p + 97 := ⟨n - 97, by omega⟩
            exact E_step p (hE (p + 96) (by omega) (by omega)) (hD (p + 144) (by omega) (by omega)).1
              (hE p (by omega) (by omega)) (hD p (by omega) (by omega)).1
              (h1 (p + 96) (by omega) (by omega)) (h3 (p + 96) (by omega) (by omega))
              (h4 p (by omega) (by omega))
      refine ⟨hE', ?_⟩
      intro m hm hS
      by_cases hlt : m + 96 ≤ S
      · exact hD m hm hlt
      · by_cases hsmall : m ≤ 1100
        · exact ⟨D_triv m hm hsmall, D'_triv m hm hsmall⟩
        · constructor
          · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
            exact D_step j (hD j (by omega) (by omega)).1 (hD j (by omega) (by omega)).2
              (g1 j (by omega) (by omega))
          · obtain ⟨q, rfl⟩ : ∃ q, m = q + 144 := ⟨m - 144, by omega⟩
            exact D'_step q (hE' (q + 96) (by omega) (by omega)) (hE' q (by omega) (by omega))
              (hD q (by omega) (by omega)).2 (g2 q (by omega) (by omega))
              (g3 (q + 96) (by omega) (by omega))

/-- If the six identities on the corner triangle hold at all times, the two relations hold at all times
on the whole axis strip and on the whole upper region. -/
theorem ED (h1 : ∀ n, 1 ≤ n → e1 n) (h3 : ∀ n, 1 ≤ n → e3 n) (h4 : ∀ n, 1 ≤ n → e4 n)
    (g1 : ∀ n, 1 ≤ n → d1 n) (g2 : ∀ n, 1 ≤ n → d2 n) (g3 : ∀ n, 1 ≤ n → d3 n) :
    ∀ n, 1 ≤ n → E n ∧ D n ∧ D' n := by
  intro n hn
  have h := ED_upto (n + 144) (fun k a _ => h1 k a) (fun k a _ => h3 k a) (fun k a _ => h4 k a)
    (fun k a _ => g1 k a) (fun k a _ => g2 k a) (fun k a _ => g3 k a)
  exact ⟨h.1 n hn (by omega), (h.2 n hn (by omega)).1, (h.2 n hn (by omega)).2⟩


/-! ### The corner: real cells = periodic tables on the square `0 ≤ x, y ≤ 1300` (joint induction with `ED_upto`) -/

/-- Value used for a neighbour `(a, b)` of a cell of the square: mirror images at the axes, and the supplies
given by the claims `E` and `D` for the column `1301` and (by symmetry) the row `1301`. -/
def Lk (P : ℕ → ℤ → ℤ → Bool) (T : ℕ) (a b : ℤ) : Bool :=
  if a = -1 then P T 1 b
  else if b = -1 then P T a 1
  else if a = 1301 then (if b < 429 then P (T - 144) 1157 b else P (T - 96) 1253 (b - 48))
  else if b = 1301 then (if a < 429 then P (T - 144) 1157 a else P (T - 96) 1253 (a - 48))
  else P T a b

/-- If a table `P` agrees with the real cells on the square during `[TB, TB+384]`, is consistent with the rule
(with the supplied neighbours) afterwards, satisfies the six identities, and the six identities hold for the
real cells at the early times, then `P` gives the real cells on the square at every time `≥ TB`. -/
theorem corner (TB : ℕ) (P : ℕ → ℤ → ℤ → Bool)
    (hbase : ∀ T, TB ≤ T → T ≤ TB + 384 → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = P T x y)
    (ha : ∀ T, TB + 384 ≤ T → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      P (T + 1) x y = rb (P T x y) (Lk P T (x + 1) y) (Lk P T (x - 1) y) (Lk P T x (y + 1))
        (Lk P T x (y - 1)))
    (he1 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e1 n) (he3 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e3 n)
    (he4 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e4 n) (hd1 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d1 n)
    (hd2 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d2 n) (hd3 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d3 n)
    (te1 : ∀ n, TB ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → P (n + 144) 1300 y = P n 1156 y)
    (te3 : ∀ n, TB ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → P (n + 48) (x + 96) 381 = P n x 429)
    (te4 : ∀ n, TB ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → P n (x - 48) 381 = P (n + 96) x 429)
    (td1 : ∀ n, TB ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → P (n + 96) 1300 (y + 48) = P n 1252 y)
    (td2 : ∀ n, TB ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → P (n + 96) (a + 48) 428 = P n a 380)
    (td3 : ∀ n, TB ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → P n (a - 96) 428 = P (n + 48) a 380) :
    ∀ S : ℕ, ∀ T, TB ≤ T → T ≤ S → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = P T x y := by
  intro S
  induction S with
  | zero =>
      intro T h1 h2 x y hx0 hx1 hy0 hy1
      exact hbase T h1 (by omega) x y hx0 hx1 hy0 hy1
  | succ S ih =>
      intro T h1 h2 x y hx0 hx1 hy0 hy1
      by_cases hlt : T ≤ S
      · exact ih T h1 hlt x y hx0 hx1 hy0 hy1
      · have hT : T = S + 1 := by omega
        rw [hT]
        by_cases hb : S + 1 ≤ TB + 384
        · exact hbase (S + 1) (by omega) hb x y hx0 hx1 hy0 hy1
        · -- the identities for the real cells up to top time S
          have i1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he1 n hn hs
            · intro y hy0 hy
              rw [ih (n + 144) (by omega) hS 1300 y (by norm_num) (by norm_num) hy0 (by omega),
                ih n (by omega) (by omega) 1156 y (by norm_num) (by norm_num) hy0 (by omega)]
              exact te1 n (by omega) y hy0 hy
          have i3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he3 n hn hs
            · intro x hxa hxb
              rw [ih (n + 48) (by omega) hS (x + 96) 381 (by omega) (by omega) (by norm_num) (by norm_num),
                ih n (by omega) (by omega) x 429 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact te3 n (by omega) x hxa hxb
          have i4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he4 n hn hs
            · intro x hxa hxb
              rw [ih n (by omega) (by omega) (x - 48) 381 (by omega) (by omega) (by norm_num) (by norm_num),
                ih (n + 96) (by omega) hS x 429 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact te4 n (by omega) x hxa hxb
          have j1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd1 n hn hs
            · intro y hya hyb
              rw [ih (n + 96) (by omega) hS 1300 (y + 48) (by norm_num) (by norm_num) (by omega) (by omega),
                ih n (by omega) (by omega) 1252 y (by norm_num) (by norm_num) (by omega) (by omega)]
              exact td1 n (by omega) y hya hyb
          have j2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd2 n hn hs
            · intro a haa hab
              rw [ih (n + 96) (by omega) hS (a + 48) 428 (by omega) (by omega) (by norm_num) (by norm_num),
                ih n (by omega) (by omega) a 380 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact td2 n (by omega) a haa hab
          have j3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd3 n hn hs
            · intro a haa hab
              rw [ih n (by omega) (by omega) (a - 96) 428 (by omega) (by omega) (by norm_num) (by norm_num),
                ih (n + 48) (by omega) hS a 380 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact td3 n (by omega) a haa hab
          obtain ⟨hE, hD⟩ := ED_upto S i1 i3 i4 j1 j2 j3
          obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
          have hEr := hE r (by omega) (by omega)
          have hDr := (hD (r + 48) (by omega) (by omega)).1
          have nb : ∀ a b : ℤ, -1 ≤ a → a ≤ 1301 → -1 ≤ b → b ≤ 1301 →
              (0 ≤ a ∧ a ≤ 1300 ∨ 0 ≤ b ∧ b ≤ 1300) → cell 541 S a b = Lk P S a b := by
            intro a b ha0 ha1 hb0 hb1 hab
            unfold Lk
            by_cases c1 : a = -1
            · rw [if_pos c1, c1, cell_neg_x S 1 b]
              exact ih S (by omega) (le_refl S) 1 b (by norm_num) (by norm_num) (by omega) (by omega)
            · rw [if_neg c1]
              by_cases c2 : b = -1
              · rw [if_pos c2, c2, cell_neg_y S a 1]
                exact ih S (by omega) (le_refl S) a 1 (by omega) (by omega) (by norm_num) (by norm_num)
              · rw [if_neg c2]
                by_cases c3 : a = 1301
                · rw [if_pos c3, c3]
                  by_cases c4 : b < 429
                  · rw [if_pos c4]
                    have e := hEr 1157 b (by norm_num) (by omega) c4
                    rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                    rw [e, hr, show r + 144 - 144 = r by omega]
                    exact ih r (by omega) (by omega) 1157 b (by norm_num) (by norm_num) (by omega) (by omega)
                  · rw [if_neg c4]
                    have d := hDr 1253 (b - 48) (by norm_num) (by omega) (by omega)
                    rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show b - 48 + 48 = b by ring,
                      show r + 48 + 96 = S by omega] at d
                    rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                    exact ih (r + 48) (by omega) (by omega) 1253 (b - 48) (by norm_num) (by norm_num)
                      (by omega) (by omega)
                · rw [if_neg c3]
                  by_cases c5 : b = 1301
                  · rw [if_pos c5, c5, cell_swap S a 1301]
                    by_cases c4 : a < 429
                    · rw [if_pos c4]
                      have e := hEr 1157 a (by norm_num) (by omega) c4
                      rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                      rw [e, hr, show r + 144 - 144 = r by omega]
                      exact ih r (by omega) (by omega) 1157 a (by norm_num) (by norm_num) (by omega) (by omega)
                    · rw [if_neg c4]
                      have d := hDr 1253 (a - 48) (by norm_num) (by omega) (by omega)
                      rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show a - 48 + 48 = a by ring,
                        show r + 48 + 96 = S by omega] at d
                      rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                      exact ih (r + 48) (by omega) (by omega) 1253 (a - 48) (by norm_num) (by norm_num)
                        (by omega) (by omega)
                  · rw [if_neg c5]
                    exact ih S (by omega) (le_refl S) a b (by omega) (by omega) (by omega) (by omega)
          rw [cell_succ S x y, ha S (by omega) x y hx0 hx1 hy0 hy1,
            ih S (by omega) (le_refl S) x y hx0 hx1 hy0 hy1,
            nb (x + 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
            nb (x - 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
            nb x (y + 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩),
            nb x (y - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩)]

/-- The corner conditions H1, H2, H3 of the reduction `oeis-a282987.R1` for all `t ≥ 30`, from the table. -/
theorem H123_of_table (TB : ℕ) (P : ℕ → ℤ → ℤ → Bool)
    (hC : ∀ T, TB ≤ T → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → cell 541 T x y = P T x y)
    (p1 : ∀ T, TB ≤ T → T % 2 = 1 → ¬ (P T 7 2 = true ∧ P T 8 3 = true))
    (p2 : ∀ T, TB ≤ T → T % 2 = 1 → P T 11 3 = false)
    (p3 : ∀ T, TB ≤ T → T % 2 = 0 → (P T 11 3 = true ∨ P T 12 4 = true))
    (q1 : ∀ t, 30 ≤ t → t < TB → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true))
    (q2 : ∀ t, 30 ≤ t → t < TB → t % 2 = 1 → cell 541 t 11 3 = false)
    (q3 : ∀ t, 30 ≤ t → t < TB → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h30 ho
    by_cases h : t < TB
    · exact q1 t h30 h ho
    · rw [hC t (by omega) 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hC t (by omega) 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p1 t (by omega) ho
  · intro t h30 ho
    by_cases h : t < TB
    · exact q2 t h30 h ho
    · rw [hC t (by omega) 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p2 t (by omega) ho
  · intro t h30 he
    by_cases h : t < TB
    · exact q3 t h30 h he
    · rw [hC t (by omega) 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hC t (by omega) 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p3 t (by omega) he


/-! ### Final form: the real cells on the square are given by ANY function `Q` that satisfies the driven
recursion and the six identities.  All hypotheses are statements about `Q` alone. -/

/-- Supply for the cells `(1301, b)` and `(b, 1301)` at time `T`: background before time 240, afterwards the
claims `E` (for `b < 429`) and `D`. -/
def sup (Q : ℕ → ℤ → ℤ → Bool) (T : ℕ) (b : ℤ) : Bool :=
  if T < 240 then decide (1 ≤ T) else if b < 429 then Q (T - 144) 1157 b else Q (T - 96) 1253 (b - 48)

def Lk2 (Q : ℕ → ℤ → ℤ → Bool) (T : ℕ) (a b : ℤ) : Bool :=
  if a = -1 then Q T 1 b
  else if b = -1 then Q T a 1
  else if a = 1301 then sup Q T b
  else if b = 1301 then sup Q T a
  else Q T a b

def corner_drv (Q : ℕ → ℤ → ℤ → Bool)
    (q0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → Q 0 x y = decide (x = 0 ∧ y = 0))
    (qa : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      Q (T + 1) x y = rb (Q T x y) (Lk2 Q T (x + 1) y) (Lk2 Q T (x - 1) y) (Lk2 Q T x (y + 1))
        (Lk2 Q T x (y - 1)))
    (qe1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y)
    (qe3 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429)
    (qe4 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429)
    (qd1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y)
    (qd2 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380)
    (qd3 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380) :
    ∀ S : ℕ, ∀ T, T ≤ S → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = Q T x y := by
  intro S
  induction S with
  | zero =>
      intro T h2 x y hx0 hx1 hy0 hy1
      have hT : T = 0 := by omega
      rw [hT, q0 x y hx0 hx1 hy0 hy1]
      rfl
  | succ S ih =>
      intro T h2 x y hx0 hx1 hy0 hy1
      by_cases hlt : T ≤ S
      · exact ih T hlt x y hx0 hx1 hy0 hy1
      · have hT : T = S + 1 := by omega
        rw [hT]
        have i1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n := by
          intro n hn hS
          intro y hy0 hy
          rw [ih (n + 144) hS 1300 y (by omega) (by omega) (by omega) (by omega), ih n (by omega) 1156 y (by omega) (by omega) (by omega) (by omega)]
          exact qe1 n hn y hy0 hy
        have i3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n := by
          intro n hn hS
          intro x hxa hxb
          rw [ih (n + 48) hS (x + 96) 381 (by omega) (by omega) (by omega) (by omega), ih n (by omega) x 429 (by omega) (by omega) (by omega) (by omega)]
          exact qe3 n hn x hxa hxb
        have i4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n := by
          intro n hn hS
          intro x hxa hxb
          rw [ih n (by omega) (x - 48) 381 (by omega) (by omega) (by omega) (by omega), ih (n + 96) hS x 429 (by omega) (by omega) (by omega) (by omega)]
          exact qe4 n hn x hxa hxb
        have j1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n := by
          intro n hn hS
          intro y hya hyb
          rw [ih (n + 96) hS 1300 (y + 48) (by omega) (by omega) (by omega) (by omega), ih n (by omega) 1252 y (by omega) (by omega) (by omega) (by omega)]
          exact qd1 n hn y hya hyb
        have j2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n := by
          intro n hn hS
          intro a haa hab
          rw [ih (n + 96) hS (a + 48) 428 (by omega) (by omega) (by omega) (by omega), ih n (by omega) a 380 (by omega) (by omega) (by omega) (by omega)]
          exact qd2 n hn a haa hab
        have j3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n := by
          intro n hn hS
          intro a haa hab
          rw [ih n (by omega) (a - 96) 428 (by omega) (by omega) (by omega) (by omega), ih (n + 48) hS a 380 (by omega) (by omega) (by omega) (by omega)]
          exact qd3 n hn a haa hab
        obtain ⟨hE, hD⟩ := ED_upto S i1 i3 i4 j1 j2 j3
        have nb : ∀ a b : ℤ, -1 ≤ a → a ≤ 1301 → -1 ≤ b → b ≤ 1301 →
            (0 ≤ a ∧ a ≤ 1300 ∨ 0 ≤ b ∧ b ≤ 1300) → cell 541 S a b = Lk2 Q S a b := by
          intro a b ha0 ha1 hb0 hb1 hab
          unfold Lk2 sup
          by_cases c1 : a = -1
          · rw [if_pos c1, c1, cell_neg_x S 1 b]
            exact ih S (le_refl S) 1 b (by norm_num) (by norm_num) (by omega) (by omega)
          · rw [if_neg c1]
            by_cases c2 : b = -1
            · rw [if_pos c2, c2, cell_neg_y S a 1]
              exact ih S (le_refl S) a 1 (by omega) (by omega) (by norm_num) (by norm_num)
            · rw [if_neg c2]
              by_cases c3 : a = 1301
              · rw [if_pos c3, c3]
                by_cases c0 : S < 240
                · rw [if_pos c0]
                  by_cases hS0 : S = 0
                  · rw [hS0, cell_zero_off 1301 b (by simp only [out]; omega)]
                    decide
                  · obtain ⟨k, hk⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
                    rw [hk, bg_on k 1301 b (by simp only [out]; push_cast; omega)]
                    exact (decide_eq_true (by omega)).symm
                · rw [if_neg c0]
                  obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
                  have hEr := hE r (by omega) (by omega)
                  have hDr := (hD (r + 48) (by omega) (by omega)).1
                  by_cases c4 : b < 429
                  · rw [if_pos c4]
                    have e := hEr 1157 b (by norm_num) (by omega) c4
                    rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                    rw [e, hr, show r + 144 - 144 = r by omega]
                    exact ih r (by omega) 1157 b (by norm_num) (by norm_num) (by omega) (by omega)
                  · rw [if_neg c4]
                    have d := hDr 1253 (b - 48) (by norm_num) (by omega) (by omega)
                    rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show b - 48 + 48 = b by ring,
                      show r + 48 + 96 = S by omega] at d
                    rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                    exact ih (r + 48) (by omega) 1253 (b - 48) (by norm_num) (by norm_num) (by omega) (by omega)
              · rw [if_neg c3]
                by_cases c5 : b = 1301
                · rw [if_pos c5, c5, cell_swap S a 1301]
                  by_cases c0 : S < 240
                  · rw [if_pos c0]
                    by_cases hS0 : S = 0
                    · rw [hS0, cell_zero_off 1301 a (by simp only [out]; omega)]
                      decide
                    · obtain ⟨k, hk⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
                      rw [hk, bg_on k 1301 a (by simp only [out]; push_cast; omega)]
                      exact (decide_eq_true (by omega)).symm
                  · rw [if_neg c0]
                    obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
                    have hEr := hE r (by omega) (by omega)
                    have hDr := (hD (r + 48) (by omega) (by omega)).1
                    by_cases c4 : a < 429
                    · rw [if_pos c4]
                      have e := hEr 1157 a (by norm_num) (by omega) c4
                      rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                      rw [e, hr, show r + 144 - 144 = r by omega]
                      exact ih r (by omega) 1157 a (by norm_num) (by norm_num) (by omega) (by omega)
                    · rw [if_neg c4]
                      have d := hDr 1253 (a - 48) (by norm_num) (by omega) (by omega)
                      rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show a - 48 + 48 = a by ring,
                        show r + 48 + 96 = S by omega] at d
                      rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                      exact ih (r + 48) (by omega) 1253 (a - 48) (by norm_num) (by norm_num) (by omega) (by omega)
                · rw [if_neg c5]
                  exact ih S (le_refl S) a b (by omega) (by omega) (by omega) (by omega)
        rw [cell_succ S x y, qa S x y hx0 hx1 hy0 hy1,
          ih S (le_refl S) x y hx0 hx1 hy0 hy1,
          nb (x + 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
          nb (x - 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
          nb x (y + 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩),
          nb x (y - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩)]

/-- H1, H2, H3 for all `t ≥ 30` from a function `Q` as in `corner_drv` whose values at the four corner cells
satisfy them. -/
theorem H123_of_drv (Q : ℕ → ℤ → ℤ → Bool)
    (hC : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → cell 541 T x y = Q T x y)
    (p1 : ∀ T, 30 ≤ T → T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true))
    (p2 : ∀ T, 30 ≤ T → T % 2 = 1 → Q T 11 3 = false)
    (p3 : ∀ T, 30 ≤ T → T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h30 ho
    rw [hC t 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hC t 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p1 t h30 ho
  · intro t h30 ho
    rw [hC t 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p2 t h30 ho
  · intro t h30 he
    rw [hC t 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hC t 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p3 t h30 he


/-! ### The packed driven automaton (octant layout, stride 1302); definitions validated in the kernel against the Python
reference (lean/Mach420.lean uses the same operations with closed-form masks) -/

def col0f : ℕ → ℕ
  | 0 => 0
  | n + 1 => col0f n ||| 1 <<< (n * 1302)

def trif : ℕ → ℕ
  | 0 => 0
  | n + 1 => trif n ||| ((1 <<< (n + 1) - 1) <<< (n * 1302))

def sdf : ℕ → ℕ
  | 0 => 0
  | n + 1 => sdf n ||| 1 <<< ((n + 1) * 1302 + n)

def col0f_spec : ∀ (n y x : ℕ), x < 1302 → (col0f n).testBit (y * 1302 + x) = decide (y < n ∧ x = 0)
  | 0, y, x, _ => by simp [col0f]
  | n + 1, y, x, hx => by
      show (col0f n ||| 1 <<< (n * 1302)).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, col0f_spec n y x hx, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

def trif_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
    (trif n).testBit (y * 1302 + x) = decide (y < n ∧ x ≤ y)
  | 0, y, x, _, _ => by simp [trif]
  | n + 1, y, x, hn, hx => by
      show (trif n ||| ((1 <<< (n + 1) - 1) <<< (n * 1302))).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, trif_spec n y x (by omega) hx, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

def sdf_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
    (sdf n).testBit (y * 1302 + x) = decide (x < n ∧ y = x + 1)
  | 0, y, x, _, _ => by simp [sdf]
  | n + 1, y, x, hn, hx => by
      show (sdf n ||| 1 <<< ((n + 1) * 1302 + n)).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, sdf_spec n y x (by omega) hx, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

def full : ℕ := 1 <<< 1695204 - 1

/-- frame with the supply row and the mirror image of the first superdiagonal filled in -/
def gmf (g s : ℕ) : ℕ :=
  (g ||| (s <<< 1693902)) ||| (((g ||| (s <<< 1693902)) &&& sdf 1301) >>> 1301)

/-- rule 541, bit-sliced, on a filled frame -/
def core (gm : ℕ) : ℕ :=
  let l := ((gm <<< 1) &&& (full ^^^ col0f 1302)) ||| ((gm >>> 1) &&& col0f 1302)
  let r := gm >>> 1
  let u := gm >>> 1302
  let d := ((gm <<< 1302) &&& full) ||| ((gm >>> 1302) &&& 1)
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let s2 := b &&& d2
  ((((gm ^^^ full) &&& ((p0 &&& s1) ^^^ full)) &&& (s2 ^^^ full)) |||
    (gm &&& ((p0 &&& (s1 ^^^ full)) ||| s2))) &&& trif 1301

def stepf (g s : ℕ) : ℕ := core (gmf g s)

structure S3 where
  g : ℕ
  re : ℕ
  rd : ℕ

def supN (T : ℕ) (s : S3) : ℕ :=
  if T < 240 then (if 1 ≤ T then 1 <<< 1301 - 1 else 0)
  else ((s.re >>> 61347) % 1 <<< 429) ||| (((s.rd >>> 82840) % 1 <<< 872) <<< 429)

def next3 (T : ℕ) (s : S3) : S3 :=
  ⟨stepf s.g (supN T s), ((s.re <<< 429) % 1 <<< 61776) ||| ((s.g >>> 1506414) % 1 <<< 429),
    ((s.rd <<< 872) % 1 <<< 83712) ||| ((s.g >>> 1631787) % 1 <<< 872)⟩

def st : ℕ → S3
  | 0 => ⟨2 ^ 0, 0, 0⟩
  | T + 1 => next3 T (st T)

def G (T : ℕ) : ℕ := (st T).g

def Qn (T a b : ℕ) : Bool :=
  if a ≤ b then (G T).testBit (b * 1302 + a) else (G T).testBit (a * 1302 + b)

def Q (T : ℕ) (x y : ℤ) : Bool := Qn T x.toNat y.toNat

def core_testBit (gm i : ℕ) (hi : i < 1695204) :
    (core gm).testBit i = (rb (gm.testBit i)
      (((gm <<< 1).testBit i && !(col0f 1302).testBit i) || ((gm >>> 1).testBit i && (col0f 1302).testBit i))
      ((gm >>> 1).testBit i) ((gm >>> 1302).testBit i)
      ((gm <<< 1302).testBit i || ((gm >>> 1302).testBit i && Nat.testBit 1 i)) && (trif 1301).testBit i) := by
  have hf : full.testBit i = true := by
    unfold full
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp only [core, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hf]
  generalize gm.testBit i = a0
  generalize (gm <<< 1).testBit i = a1
  generalize (gm >>> 1).testBit i = a2
  generalize (gm >>> 1302).testBit i = a3
  generalize (gm <<< 1302).testBit i = a4
  generalize (col0f 1302).testBit i = a5
  generalize Nat.testBit 1 i = a6
  generalize (trif 1301).testBit i = a7
  revert a0 a1 a2 a3 a4 a5 a6 a7
  decide


def gs_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (g ||| (s <<< 1693902)).testBit (y * 1302 + x) =
      (g.testBit (y * 1302 + x) || (decide (y = 1301) && s.testBit x)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : y = 1301
  · rw [h, show (1301 * 1302 + x - 1693902) = x by omega,
      decide_eq_true (show 1301 * 1302 + x ≥ 1693902 by omega)]
    simp
  · rw [decide_eq_false (show ¬ (y * 1302 + x ≥ 1693902) by omega), decide_eq_false h]
    simp

def gmf_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (gmf g s).testBit (y * 1302 + x) =
      ((g ||| (s <<< 1693902)).testBit (y * 1302 + x) ||
        (decide (x = y + 1) && (g ||| (s <<< 1693902)).testBit ((y + 1) * 1302 + y))) := by
  unfold gmf
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hx0 : x = 0
  · rw [hx0, show 1301 + (y * 1302 + 0) = y * 1302 + 1301 by omega,
      sdf_spec 1301 y 1301 (by omega) (by omega)]
    simp
  · rw [show 1301 + (y * 1302 + x) = (y + 1) * 1302 + (x - 1) by omega,
      sdf_spec 1301 (y + 1) (x - 1) (by omega) (by omega)]
    by_cases hxy : x = y + 1
    · rw [decide_eq_true (show (x - 1 < 1301 ∧ y + 1 = x - 1 + 1) by omega), decide_eq_true hxy,
        show x - 1 = y by omega]
      simp
    · rw [decide_eq_false (show ¬ (x - 1 < 1301 ∧ y + 1 = x - 1 + 1) by omega), decide_eq_false hxy]
      simp

lemma core_sub (gm i : ℕ) (h : (core gm).testBit i = true) : (trif 1301).testBit i = true := by
  unfold core at h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

/-- the frame has bits only in the octant `x ≤ y ≤ 1300` -/
def G_supp : ∀ (T y x : ℕ), x < 1302 → (G T).testBit (y * 1302 + x) = true → y ≤ 1300 ∧ x ≤ y
  | 0, y, x, hx, h => by
      have h' : (2 ^ 0 : ℕ).testBit (y * 1302 + x) = true := h
      rw [Nat.testBit_two_pow] at h'
      have := of_decide_eq_true h'
      omega
  | T + 1, y, x, hx, h => by
      have h' : (core (gmf (G T) (supN T (st T)))).testBit (y * 1302 + x) = true := h
      have h2 := core_sub _ _ h'
      rw [trif_spec 1301 y x (by omega) hx] at h2
      have := of_decide_eq_true h2
      omega

def RE_spec : ∀ (t j b : ℕ), j < 144 → b < 429 →
    (st (t + j + 1)).re.testBit (j * 429 + b) = (G t).testBit (1506414 + b)
  | t, 0, b, _, hb => by
      show ((((st (t + 0)).re <<< 429) % 1 <<< 61776) ||| (((st (t + 0)).g >>> 1506414) % 1 <<< 429)).testBit
        (0 * 429 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, decide_eq_false (show ¬ (0 * 429 + b ≥ 429) by omega),
        decide_eq_true (show 0 * 429 + b < 429 by omega)]
      simp [G]
  | t, j + 1, b, hj, hb => by
      have ih := RE_spec t j b (by omega) hb
      show ((((st (t + (j + 1))).re <<< 429) % 1 <<< 61776) |||
        (((st (t + (j + 1))).g >>> 1506414) % 1 <<< 429)).testBit ((j + 1) * 429 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show (j + 1) * 429 + b < 61776 by omega),
        decide_eq_true (show (j + 1) * 429 + b ≥ 429 by omega),
        decide_eq_false (show ¬ ((j + 1) * 429 + b < 429) by omega),
        show (j + 1) * 429 + b - 429 = j * 429 + b by omega]
      simp only [Bool.true_and, Bool.false_and, Bool.or_false]
      exact ih

def RD_spec : ∀ (t j b : ℕ), j < 96 → b < 872 →
    (st (t + j + 1)).rd.testBit (j * 872 + b) = (G t).testBit (1631787 + b)
  | t, 0, b, _, hb => by
      show ((((st (t + 0)).rd <<< 872) % 1 <<< 83712) ||| (((st (t + 0)).g >>> 1631787) % 1 <<< 872)).testBit
        (0 * 872 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, decide_eq_false (show ¬ (0 * 872 + b ≥ 872) by omega),
        decide_eq_true (show 0 * 872 + b < 872 by omega)]
      simp [G]
  | t, j + 1, b, hj, hb => by
      have ih := RD_spec t j b (by omega) hb
      show ((((st (t + (j + 1))).rd <<< 872) % 1 <<< 83712) |||
        (((st (t + (j + 1))).g >>> 1631787) % 1 <<< 872)).testBit ((j + 1) * 872 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show (j + 1) * 872 + b < 83712 by omega),
        decide_eq_true (show (j + 1) * 872 + b ≥ 872 by omega),
        decide_eq_false (show ¬ ((j + 1) * 872 + b < 872) by omega),
        show (j + 1) * 872 + b - 872 = j * 872 + b by omega]
      simp only [Bool.true_and, Bool.false_and, Bool.or_false]
      exact ih


def gm_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (gmf g s).testBit (y * 1302 + x) =
      ((g.testBit (y * 1302 + x) || (decide (y = 1301) && s.testBit x)) ||
        (decide (x = y + 1) && (g.testBit ((y + 1) * 1302 + y) || (decide (y = 1300) && s.testBit y)))) := by
  rw [gmf_bit g s y x hy hx, gs_bit g s y x hy hx]
  by_cases hxy : x = y + 1
  · rw [gs_bit g s (y + 1) y (by omega) (by omega)]
    have h : decide (y + 1 = 1301) = decide (y = 1300) := by
      rw [decide_eq_decide]; omega
    rw [h]
  · rw [decide_eq_false hxy]
    simp

def supN_bit (T c : ℕ) (hc : c ≤ 1300) : (supN T (st T)).testBit c =
    (if T < 240 then decide (1 ≤ T)
      else if c < 429 then (G (T - 144)).testBit (1506414 + c) else (G (T - 96)).testBit (1631787 + (c - 429))) := by
  unfold supN
  simp only [Nat.one_shiftLeft]
  by_cases h : T < 240
  · rw [if_pos h, if_pos h]
    by_cases h1 : 1 ≤ T
    · rw [if_pos h1, Nat.testBit_two_pow_sub_one, decide_eq_true (show c < 1301 by omega), decide_eq_true h1]
    · rw [if_neg h1, decide_eq_false h1]
      exact Nat.zero_testBit c
  · rw [if_neg h, if_neg h]
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 143 + 1 := ⟨T - 144, by omega⟩
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hc4 : c < 429
    · rw [if_pos hc4, decide_eq_true hc4, decide_eq_false (show ¬ c ≥ 429 by omega),
        show 61347 + c = 143 * 429 + c by omega, RE_spec t 143 c (by omega) hc4,
        show t + 143 + 1 - 144 = t by omega]
      simp
    · rw [if_neg hc4, decide_eq_false hc4, decide_eq_true (show c ≥ 429 by omega),
        decide_eq_true (show c - 429 < 872 by omega),
        show t + 143 + 1 = t + 48 + 95 + 1 by omega,
        show 82840 + (c - 429) = 95 * 872 + (c - 429) by omega,
        RD_spec (t + 48) 95 (c - 429) (by omega) (by omega),
        show t + 48 + 95 + 1 - 96 = t + 48 by omega]
      simp

/-- neighbour values at the level of natural numbers -/
def NR (T a b : ℕ) : Bool := if a = 1300 then (supN T (st T)).testBit b else Qn T (a + 1) b
def NL (T a b : ℕ) : Bool := if a = 0 then Qn T 1 b else Qn T (a - 1) b
def NU (T a b : ℕ) : Bool := if b = 1300 then (supN T (st T)).testBit a else Qn T a (b + 1)
def ND (T a b : ℕ) : Bool := if b = 0 then Qn T a 1 else Qn T a (b - 1)

lemma G_zero (T y x : ℕ) (hx : x < 1302) (hn : ¬ (y ≤ 1300 ∧ x ≤ y)) :
    (G T).testBit (y * 1302 + x) = false := by
  cases hbit : (G T).testBit (y * 1302 + x) with
  | false => rfl
  | true => exact absurd (G_supp T y x hx hbit) hn

def oct (T a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300) :
    Qn (T + 1) a b = rb (Qn T a b) (NR T a b) (NL T a b) (NU T a b) (ND T a b) := by
  have hi : b * 1302 + a < 1695204 := by omega
  have e : Qn (T + 1) a b = (core (gmf (G T) (supN T (st T)))).testBit (b * 1302 + a) := by
    unfold Qn
    rw [if_pos hab]
    rfl
  have hC : (gmf (G T) (supN T (st T))).testBit (b * 1302 + a) = Qn T a b := by
    rw [gm_bit _ _ b a (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega),
      decide_eq_false (show ¬ a = b + 1 by omega)]
    unfold Qn
    rw [if_pos hab]
    simp
  have hR : ((gmf (G T) (supN T (st T))) >>> 1).testBit (b * 1302 + a) = NR T a b := by
    rw [Nat.testBit_shiftRight, show 1 + (b * 1302 + a) = b * 1302 + (a + 1) by omega,
      gm_bit _ _ b (a + 1) (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega)]
    unfold NR
    by_cases hlt : a < b
    · rw [decide_eq_false (show ¬ (a + 1 = b + 1) by omega), if_neg (show ¬ a = 1300 by omega)]
      unfold Qn
      rw [if_pos (show a + 1 ≤ b by omega)]
      simp
    · have hab' : a = b := by omega
      rw [hab', decide_eq_true (rfl : b + 1 = b + 1), G_zero T b (b + 1) (by omega) (by omega)]
      by_cases hb13 : b = 1300
      · rw [if_pos hb13, decide_eq_true hb13, G_zero T (b + 1) b (by omega) (by omega)]
        simp
      · rw [if_neg hb13, decide_eq_false hb13]
        unfold Qn
        rw [if_neg (show ¬ (b + 1 ≤ b) by omega)]
        simp
  have hU : ((gmf (G T) (supN T (st T))) >>> 1302).testBit (b * 1302 + a) = NU T a b := by
    rw [Nat.testBit_shiftRight, show 1302 + (b * 1302 + a) = (b + 1) * 1302 + a by omega,
      gm_bit _ _ (b + 1) a (by omega) (by omega), decide_eq_false (show ¬ a = b + 1 + 1 by omega)]
    unfold NU
    by_cases hb13 : b = 1300
    · rw [if_pos hb13, decide_eq_true (show b + 1 = 1301 by omega), G_zero T (b + 1) a (by omega) (by omega)]
      simp
    · rw [if_neg hb13, decide_eq_false (show ¬ b + 1 = 1301 by omega)]
      unfold Qn
      rw [if_pos (show a ≤ b + 1 by omega)]
      simp
  have hL : ((((gmf (G T) (supN T (st T))) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf (G T) (supN T (st T))) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) =
      NL T a b := by
    rw [col0f_spec 1302 b a (by omega)]
    unfold NL
    by_cases ha0 : a = 0
    · rw [if_pos ha0, decide_eq_true (show b < 1302 ∧ a = 0 by omega), Nat.testBit_shiftRight, ha0,
        show 1 + (b * 1302 + 0) = b * 1302 + 1 by omega, gm_bit _ _ b 1 (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega)]
      by_cases hb0 : b = 0
      · rw [hb0, decide_eq_true (rfl : 1 = 0 + 1), G_zero T 0 1 (by omega) (by omega),
          decide_eq_false (show ¬ (0 = 1300) by omega)]
        unfold Qn
        rw [if_neg (show ¬ (1 ≤ 0) by omega)]
        simp
      · rw [decide_eq_false (show ¬ (1 = b + 1) by omega)]
        unfold Qn
        rw [if_pos (show 1 ≤ b by omega)]
        simp
    · rw [if_neg ha0, decide_eq_false (show ¬ (b < 1302 ∧ a = 0) by omega), Nat.testBit_shiftLeft,
        decide_eq_true (show b * 1302 + a ≥ 1 by omega),
        show b * 1302 + a - 1 = b * 1302 + (a - 1) by omega, gm_bit _ _ b (a - 1) (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega), decide_eq_false (show ¬ (a - 1 = b + 1) by omega)]
      unfold Qn
      rw [if_pos (show a - 1 ≤ b by omega)]
      simp
  have hD : (((gmf (G T) (supN T (st T))) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf (G T) (supN T (st T))) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) =
      ND T a b := by
    unfold ND
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by omega
      rw [if_pos hb0, hb0, ha0, Nat.testBit_shiftLeft, decide_eq_false (show ¬ (0 * 1302 + 0 ≥ 1302) by omega),
        Nat.testBit_shiftRight, show 1302 + (0 * 1302 + 0) = (0 + 1) * 1302 + 0 by omega,
        gm_bit _ _ (0 + 1) 0 (by omega) (by omega)]
      unfold Qn
      rw [if_pos (show 0 ≤ 1 by omega)]
      simp
    · rw [if_neg hb0, Nat.testBit_shiftLeft, decide_eq_true (show b * 1302 + a ≥ 1302 by omega),
        show b * 1302 + a - 1302 = (b - 1) * 1302 + a by omega, gm_bit _ _ (b - 1) a (by omega) (by omega),
        decide_eq_false (show ¬ (b - 1 = 1301) by omega),
        show Nat.testBit 1 (b * 1302 + a) = false from by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)]
      by_cases hlt : a < b
      · rw [decide_eq_false (show ¬ (a = b - 1 + 1) by omega)]
        unfold Qn
        rw [if_pos (show a ≤ b - 1 by omega)]
        simp
      · have hab' : a = b := by omega
        rw [hab', decide_eq_true (show b = b - 1 + 1 by omega), G_zero T (b - 1) b (by omega) (by omega),
          decide_eq_false (show ¬ (b - 1 = 1300) by omega), show b - 1 + 1 = b by omega]
        unfold Qn
        rw [if_neg (show ¬ (b ≤ b - 1) by omega)]
        simp
  rw [e, core_testBit _ _ hi, trif_spec 1301 b a (by omega) (by omega),
    decide_eq_true (show b < 1301 ∧ a ≤ b by omega), Bool.and_true, hC, hL, hD, hR, hU]
  exact rb_lr _ _ _ _ _


lemma Qn_comm (T a b : ℕ) : Qn T a b = Qn T b a := by
  unfold Qn
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have h : a = b := by omega
      rw [h]
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos (show b ≤ a by omega)]

lemma NR_swap (T a b : ℕ) : NR T b a = NU T a b := by
  unfold NR NU
  rw [Qn_comm T (b + 1) a]

lemma NL_swap (T a b : ℕ) : NL T b a = ND T a b := by
  unfold NL ND
  rw [Qn_comm T 1 a, Qn_comm T (b - 1) a]

lemma NU_swap (T a b : ℕ) : NU T b a = NR T a b := by
  unfold NU NR
  rw [Qn_comm T b (a + 1)]

lemma ND_swap (T a b : ℕ) : ND T b a = NL T a b := by
  unfold ND NL
  rw [Qn_comm T b 1, Qn_comm T b (a - 1)]

lemma all_cells (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    Qn (T + 1) a b = rb (Qn T a b) (NR T a b) (NL T a b) (NU T a b) (ND T a b) := by
  by_cases hab : a ≤ b
  · exact oct T a b hab hb
  · rw [Qn_comm (T + 1) a b, oct T b a (by omega) ha, Qn_comm T b a, NR_swap T a b, NL_swap T a b, NU_swap T a b, ND_swap T a b]
    exact rb_sw _ _ _ _ _

lemma Q_cast (T a b : ℕ) : Q T (a : ℤ) (b : ℤ) = Qn T a b := by
  unfold Q
  rw [Int.toNat_natCast, Int.toNat_natCast]

lemma sup_eq (T c : ℕ) (hc : c ≤ 1300) : sup Q T (c : ℤ) = (supN T (st T)).testBit c := by
  rw [supN_bit T c hc]
  unfold sup
  by_cases h : T < 240
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc4 : c < 429
    · rw [if_pos hc4, if_pos (show ((c : ℤ) < 429) by omega),
        show (1157 : ℤ) = ((1157 : ℕ) : ℤ) by norm_num, Q_cast]
      unfold Qn
      rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
    · rw [if_neg hc4, if_neg (show ¬ ((c : ℤ) < 429) by omega),
        show (1253 : ℤ) = ((1253 : ℕ) : ℤ) by norm_num,
        show ((c : ℤ) - 48) = ((c - 48 : ℕ) : ℤ) by omega, Q_cast]
      unfold Qn
      rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
        show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]

lemma LkR (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T ((a : ℤ) + 1) (b : ℤ) = NR T a b := by
  unfold Lk2 NR
  rw [if_neg (show ¬ ((a : ℤ) + 1 = -1) by omega), if_neg (show ¬ ((b : ℤ) = -1) by omega)]
  by_cases h : a = 1300
  · rw [if_pos (show ((a : ℤ) + 1 = 1301) by omega), if_pos h, sup_eq T b hb]
  · rw [if_neg (show ¬ ((a : ℤ) + 1 = 1301) by omega), if_neg (show ¬ ((b : ℤ) = 1301) by omega), if_neg h,
      show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring, Q_cast]

lemma LkL (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T ((a : ℤ) - 1) (b : ℤ) = NL T a b := by
  unfold Lk2 NL
  by_cases h : a = 0
  · rw [if_pos (show ((a : ℤ) - 1 = -1) by omega), if_pos h, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, Q_cast]
  · rw [if_neg (show ¬ ((a : ℤ) - 1 = -1) by omega), if_neg (show ¬ ((b : ℤ) = -1) by omega),
      if_neg (show ¬ ((a : ℤ) - 1 = 1301) by omega), if_neg (show ¬ ((b : ℤ) = 1301) by omega), if_neg h,
      show ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) by omega, Q_cast]

lemma LkU (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T (a : ℤ) ((b : ℤ) + 1) = NU T a b := by
  unfold Lk2 NU
  rw [if_neg (show ¬ ((a : ℤ) = -1) by omega), if_neg (show ¬ ((b : ℤ) + 1 = -1) by omega),
    if_neg (show ¬ ((a : ℤ) = 1301) by omega)]
  by_cases h : b = 1300
  · rw [if_pos (show ((b : ℤ) + 1 = 1301) by omega), if_pos h, sup_eq T a ha]
  · rw [if_neg (show ¬ ((b : ℤ) + 1 = 1301) by omega), if_neg h,
      show ((b : ℤ) + 1) = ((b + 1 : ℕ) : ℤ) by push_cast; ring, Q_cast]

lemma LkD (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T (a : ℤ) ((b : ℤ) - 1) = ND T a b := by
  unfold Lk2 ND
  rw [if_neg (show ¬ ((a : ℤ) = -1) by omega)]
  by_cases h : b = 0
  · rw [if_pos (show ((b : ℤ) - 1 = -1) by omega), if_pos h, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, Q_cast]
  · rw [if_neg (show ¬ ((b : ℤ) - 1 = -1) by omega), if_neg (show ¬ ((a : ℤ) = 1301) by omega),
      if_neg (show ¬ ((b : ℤ) - 1 = 1301) by omega), if_neg h,
      show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega, Q_cast]

/-- (q0) for the packed automaton -/
def Q_q0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → Q 0 x y = decide (x = 0 ∧ y = 0) := by
  intro x y hx0 hx1 hy0 hy1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← ha, ← hb, Q_cast]
  unfold Qn
  by_cases h : a ≤ b
  · rw [if_pos h]
    show (2 ^ 0 : ℕ).testBit (b * 1302 + a) = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    omega
  · rw [if_neg h]
    show (2 ^ 0 : ℕ).testBit (a * 1302 + b) = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    omega

/-- (qa) for the packed automaton: it obeys the driven recursion of `corner_drv` -/
theorem Q_qa : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
    Q (T + 1) x y = rb (Q T x y) (Lk2 Q T (x + 1) y) (Lk2 Q T (x - 1) y) (Lk2 Q T x (y + 1))
      (Lk2 Q T x (y - 1)) := by
  intro T x y hx0 hx1 hy0 hy1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← ha, ← hb, Q_cast, Q_cast, LkR T a b (by omega) (by omega), LkL T a b (by omega) (by omega),
    LkU T a b (by omega) (by omega), LkD T a b (by omega) (by omega)]
  exact all_cells T a b (by omega) (by omega)

/-- H1, H2, H3 for all `t ≥ 30`, from the six identities and the H-conditions for the packed automaton only. -/
theorem H123_of_machine
    (qe1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y)
    (qe3 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429)
    (qe4 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429)
    (qd1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y)
    (qd2 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380)
    (qd3 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380)
    (p1 : ∀ T, 30 ≤ T → T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true))
    (p2 : ∀ T, 30 ≤ T → T % 2 = 1 → Q T 11 3 = false)
    (p3 : ∀ T, 30 ≤ T → T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :=
  H123_of_drv Q
    (fun T x y hx0 hx1 hy0 hy1 =>
      corner_drv Q Q_q0 Q_qa qe1 qe3 qe4 qd1 qd2 qd3 T T (le_refl T) x y hx0 hx1 hy0 hy1)
    p1 p2 p3


/-! ### Eventual periodicity of the packed automaton from window facts (function level, no computation) -/

lemma mod_help (c x mu mm : ℕ) (h : mm ∣ mu) : (c + x % mu) % mm = (c + x) % mm := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

lemma mod_help2 (c x mm : ℕ) : (c + x % mm) % mm = (c + x) % mm := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma win_red (TB WIN : ℕ) (m : ℕ → ℕ → ℕ) (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    ∀ k, k ≤ WIN → Qn (TB + k) a b = Qn (TB + k % m a b) a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hlt : k < m a b
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : m a b ≤ k := by omega
      have hpos := hmp a b
      have h1 := hW a b ha hb (k - m a b) (by omega)
      have h2 := ih (k - m a b) (by omega) (by omega)
      rw [show TB + (k - m a b) + m a b = TB + k by omega] at h1
      have h3 : k % m a b = (k - m a b) % m a b := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        exact Nat.add_mod_right _ _
      rw [← h1, h2, h3]

lemma win_eq (TB WIN : ℕ) (m : ℕ → ℕ → ℕ) (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) (k1 k2 : ℕ) (h1 : k1 ≤ WIN) (h2 : k2 ≤ WIN)
    (h : k1 % m a b = k2 % m a b) : Qn (TB + k1) a b = Qn (TB + k2) a b := by
  rw [win_red TB WIN m hmp hW a b ha hb k1 h1, win_red TB WIN m hmp hW a b ha hb k2 h2, h]

/-- supply bits in terms of `Qn`, for `T ≥ 240` -/
lemma supQ (T c : ℕ) (hT : 240 ≤ T) (hc : c ≤ 1300) : (supN T (st T)).testBit c =
    (if c < 429 then Qn (T - 144) 1157 c else Qn (T - 96) 1253 (c - 48)) := by
  rw [supN_bit T c hc, if_neg (show ¬ T < 240 by omega)]
  by_cases hc4 : c < 429
  · rw [if_pos hc4, if_pos hc4]
    unfold Qn
    rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
  · rw [if_neg hc4, if_neg hc4]
    unfold Qn
    rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
      show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]

/-- If every cell `(a,b)` has a modulus `m a b` that is a period of its values on the window
`[TB, TB+WIN]`, and a modulus `M a b` (a multiple of `m a b`) that is a multiple of the moduli of all the
cells it reads, then every cell is periodic with period `m a b` for ever. -/
theorem periodic_ext (TB WIN : ℕ) (m M : ℕ → ℕ → ℕ) (hTB : 240 ≤ TB) (hWIN : 289 ≤ WIN)
    (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (hM : ∀ a b, a ≤ 1300 → b ≤ 1300 → m a b ∣ M a b ∧ 0 < M a b ∧ 144 + M a b + 1 ≤ WIN)
    (hR : ∀ a b, a ≤ 1300 → b ≤ 1300 → (a < 1300 → m (a + 1) b ∣ M a b) ∧
      (a = 1300 → (b < 429 → m 1157 b ∣ M a b) ∧ (429 ≤ b → m 1253 (b - 48) ∣ M a b)))
    (hL : ∀ a b, a ≤ 1300 → b ≤ 1300 → (a = 0 → m 1 b ∣ M a b) ∧ (0 < a → m (a - 1) b ∣ M a b))
    (hU : ∀ a b, a ≤ 1300 → b ≤ 1300 → (b < 1300 → m a (b + 1) ∣ M a b) ∧
      (b = 1300 → (a < 429 → m 1157 a ∣ M a b) ∧ (429 ≤ a → m 1253 (a - 48) ∣ M a b)))
    (hD : ∀ a b, a ≤ 1300 → b ≤ 1300 → (b = 0 → m a 1 ∣ M a b) ∧ (0 < b → m a (b - 1) ∣ M a b)) :
    ∀ s, ∀ a b, a ≤ 1300 → b ≤ 1300 →
      Qn (TB + 144 + s) a b = Qn (TB + 144 + s % m a b) a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b ha hb
    obtain ⟨hmM, hMp, hMW⟩ := hM a b ha hb
    have hmle : m a b ≤ M a b := Nat.le_of_dvd hMp hmM
    have hmlt := Nat.mod_lt s (hmp a b)
    by_cases hin : 144 + s ≤ WIN
    · have h := win_eq TB WIN m hmp hW a b ha hb (144 + s) (144 + s % m a b) hin (by omega)
        (by rw [mod_help2])
      rw [show TB + 144 + s = TB + (144 + s) by omega,
        show TB + 144 + s % m a b = TB + (144 + s % m a b) by omega]
      exact h
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hμlt := Nat.mod_lt s' hMp
      -- a cell whose modulus divides `M a b`, at the three times T, T-144, T-96
      have key : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s') c d = Qn (TB + (144 + s' % M a b)) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt s' (hmp c d)
        rw [ih s' (by omega) c d hc hd, show TB + 144 + s' % m c d = TB + (144 + s' % m c d) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv])
      have keyE : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s' - 144) c d = Qn (TB + (144 + s' % M a b) - 144) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt (s' - 144) (hmp c d)
        rw [show TB + 144 + s' - 144 = TB + 144 + (s' - 144) by omega, ih (s' - 144) (by omega) c d hc hd,
          show TB + 144 + (s' - 144) % m c d = TB + (144 + (s' - 144) % m c d) by omega,
          show TB + (144 + s' % M a b) - 144 = TB + (0 + s' % M a b) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv, show 144 + (s' - 144) = 0 + s' by omega])
      have keyD : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s' - 96) c d = Qn (TB + (144 + s' % M a b) - 96) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt (s' - 96) (hmp c d)
        rw [show TB + 144 + s' - 96 = TB + 144 + (s' - 96) by omega, ih (s' - 96) (by omega) c d hc hd,
          show TB + 144 + (s' - 96) % m c d = TB + (144 + (s' - 96) % m c d) by omega,
          show TB + (144 + s' % M a b) - 96 = TB + (48 + s' % M a b) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv, show 144 + (s' - 96) = 48 + s' by omega])
      have keyS : ∀ c, c ≤ 1300 → ((c < 429 → m 1157 c ∣ M a b) ∧ (429 ≤ c → m 1253 (c - 48) ∣ M a b)) →
          (supN (TB + 144 + s') (st (TB + 144 + s'))).testBit c =
            (supN (TB + (144 + s' % M a b)) (st (TB + (144 + s' % M a b)))).testBit c := by
        intro c hc hdv
        rw [supQ _ c (by omega) hc, supQ _ c (by omega) hc]
        by_cases hc4 : c < 429
        · rw [if_pos hc4, if_pos hc4]
          exact keyE 1157 c (by omega) hc (hdv.1 hc4)
        · rw [if_neg hc4, if_neg hc4]
          exact keyD 1253 (c - 48) (by omega) (by omega) (hdv.2 (by omega))
      have hC := key a b ha hb hmM
      have hNR : NR (TB + 144 + s') a b = NR (TB + (144 + s' % M a b)) a b := by
        unfold NR
        by_cases h13 : a = 1300
        · rw [if_pos h13, if_pos h13]
          exact keyS b hb ((hR a b ha hb).2 h13)
        · rw [if_neg h13, if_neg h13]
          exact key (a + 1) b (by omega) hb ((hR a b ha hb).1 (by omega))
      have hNL : NL (TB + 144 + s') a b = NL (TB + (144 + s' % M a b)) a b := by
        unfold NL
        by_cases h0 : a = 0
        · rw [if_pos h0, if_pos h0]
          exact key 1 b (by omega) hb ((hL a b ha hb).1 h0)
        · rw [if_neg h0, if_neg h0]
          exact key (a - 1) b (by omega) hb ((hL a b ha hb).2 (by omega))
      have hNU : NU (TB + 144 + s') a b = NU (TB + (144 + s' % M a b)) a b := by
        unfold NU
        by_cases h13 : b = 1300
        · rw [if_pos h13, if_pos h13]
          exact keyS a ha ((hU a b ha hb).2 h13)
        · rw [if_neg h13, if_neg h13]
          exact key a (b + 1) ha (by omega) ((hU a b ha hb).1 (by omega))
      have hND : ND (TB + 144 + s') a b = ND (TB + (144 + s' % M a b)) a b := by
        unfold ND
        by_cases h0 : b = 0
        · rw [if_pos h0, if_pos h0]
          exact key a 1 ha (by omega) ((hD a b ha hb).1 h0)
        · rw [if_neg h0, if_neg h0]
          exact key a (b - 1) ha (by omega) ((hD a b ha hb).2 (by omega))
      have e1 := all_cells (TB + 144 + s') a b ha hb
      have e2 := all_cells (TB + (144 + s' % M a b)) a b ha hb
      rw [show TB + 144 + (s' + 1) = TB + 144 + s' + 1 by omega, e1, hC, hNR, hNL, hNU, hND, ← e2,
        show TB + (144 + s' % M a b) + 1 = TB + (145 + s' % M a b) by omega,
        show TB + 144 + (s' + 1) % m a b = TB + (144 + (s' + 1) % m a b) by omega]
      exact win_eq TB WIN m hmp hW a b ha hb _ _ (by omega) (by omega)
        (by rw [mod_help _ _ _ _ hmM, mod_help2, show 144 + (s' + 1) = 145 + s' by omega])


/-! ### Part B: the six identities and H1-H3 at the times covered by a kernel computation -/

def iter3 : ℕ → ℕ → S3 → S3
  | 0, _, s => s
  | n + 1, T, s => iter3 n (T + 1) (next3 T s)

lemma st_add : ∀ (n T : ℕ), st (T + n) = iter3 n T (st T)
  | 0, T => rfl
  | n + 1, T => by
      rw [show T + (n + 1) = (T + 1) + n by omega, st_add n (T + 1)]
      rfl

def rowp (g r c0 w : ℕ) : ℕ := (g >>> (r * 1302 + c0)) % 2 ^ w
def segp (g r0 c K : ℕ) : ℕ := (g >>> (r0 * 1302 + c)) &&& col0f K

def rowp_eq (g g' r r' c0 c0' w : ℕ) (h : rowp g r c0 w = rowp g' r' c0' w) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = g'.testBit (r' * 1302 + c0' + j) := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at h2
  exact h2

def segp_eq (g g' r0 r0' c c' K : ℕ) (h : segp g r0 c K = segp g' r0' c' K) (k : ℕ) (hk : k < K) :
    g.testBit (r0 * 1302 + c + (k * 1302 + 0)) = g'.testBit (r0' * 1302 + c' + (k * 1302 + 0)) := by
  have h2 := congrArg (fun z => Nat.testBit z (k * 1302 + 0)) h
  simp only [segp, Nat.testBit_and, Nat.testBit_shiftRight] at h2
  rw [col0f_spec K k 0 (by omega), decide_eq_true (show k < K ∧ 0 = 0 from ⟨hk, rfl⟩), Bool.and_true,
    Bool.and_true] at h2
  exact h2

/-- the six identities between the frames at times n, n+48, n+96, n+144 -/
def idok (g0 g48 g96 g144 : ℕ) : Bool :=
  decide (rowp g144 1300 0 429 = rowp g0 1156 0 429) &&
  decide (segp g48 1253 381 48 = segp g0 1157 429 48) &&
  decide (segp g0 1157 381 96 = segp g96 1205 429 96) &&
  decide (rowp g96 1300 429 872 = rowp g0 1252 381 872) &&
  decide (segp g96 1205 428 96 = segp g0 1157 380 96) &&
  decide (segp g0 1157 428 48 = segp g48 1253 380 48)

/-- the six identities of `corner_drv` at time `n`, for the packed automaton -/
def IdsQ (n : ℕ) : Prop :=
  (∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y) ∧
  (∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429) ∧
  (∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429) ∧
  (∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y) ∧
  (∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380) ∧
  (∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380)

lemma Qbit (T : ℕ) (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (hab : a ≤ b) :
    Q T x y = (G T).testBit (b * 1302 + a) := by
  rw [hx, hy, Q_cast]
  unfold Qn
  rw [if_pos hab]

lemma Qbit' (T : ℕ) (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (hab : b ≤ a) :
    Q T x y = (G T).testBit (a * 1302 + b) := by
  rw [hx, hy, Q_cast, Qn_comm]
  unfold Qn
  rw [if_pos hab]

def IdsQ_of_idok (n : ℕ) (h : idok (G n) (G (n + 48)) (G (n + 96)) (G (n + 144)) = true) : IdsQ n := by
  unfold idok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, g1⟩, g2⟩, g3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = c := ⟨y.toNat, by omega⟩
    rw [Qbit' (n + 144) 1300 y 1300 c (by norm_num) hc (by omega),
      Qbit' n 1156 y 1156 c (by norm_num) hc (by omega)]
    have e := rowp_eq _ _ _ _ _ _ _ h1 c (by omega)
    rw [show 1300 * 1302 + 0 + c = 1300 * 1302 + c by omega,
      show 1156 * 1302 + 0 + c = 1156 * 1302 + c by omega] at e
    exact e
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1157 := ⟨(x - 1157).toNat, by omega⟩
    rw [Qbit' (n + 48) (x + 96) 381 (c + 1253) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' n x 429 (c + 1157) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ h3 c (by omega)
    rw [show 1253 * 1302 + 381 + (c * 1302 + 0) = (c + 1253) * 1302 + 381 by omega,
      show 1157 * 1302 + 429 + (c * 1302 + 0) = (c + 1157) * 1302 + 429 by omega] at e
    exact e
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1205 := ⟨(x - 1205).toNat, by omega⟩
    rw [Qbit' n (x - 48) 381 (c + 1157) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' (n + 96) x 429 (c + 1205) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ h4 c (by omega)
    rw [show 1157 * 1302 + 381 + (c * 1302 + 0) = (c + 1157) * 1302 + 381 by omega,
      show 1205 * 1302 + 429 + (c * 1302 + 0) = (c + 1205) * 1302 + 429 by omega] at e
    exact e
  · intro y hya hyb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = (c : ℤ) + 381 := ⟨(y - 381).toNat, by omega⟩
    rw [Qbit' (n + 96) 1300 (y + 48) 1300 (c + 429) (by norm_num) (by rw [hc]; push_cast; ring) (by omega),
      Qbit' n 1252 y 1252 (c + 381) (by norm_num) (by rw [hc]; push_cast; ring) (by omega)]
    have e := rowp_eq _ _ _ _ _ _ _ g1 c (by omega)
    rw [show 1300 * 1302 + 429 + c = 1300 * 1302 + (c + 429) by omega,
      show 1252 * 1302 + 381 + c = 1252 * 1302 + (c + 381) by omega] at e
    exact e
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1157 := ⟨(a - 1157).toNat, by omega⟩
    rw [Qbit' (n + 96) (a + 48) 428 (c + 1205) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' n a 380 (c + 1157) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ g2 c (by omega)
    rw [show 1205 * 1302 + 428 + (c * 1302 + 0) = (c + 1205) * 1302 + 428 by omega,
      show 1157 * 1302 + 380 + (c * 1302 + 0) = (c + 1157) * 1302 + 380 by omega] at e
    exact e
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1253 := ⟨(a - 1253).toNat, by omega⟩
    rw [Qbit' n (a - 96) 428 (c + 1157) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' (n + 48) a 380 (c + 1253) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ g3 c (by omega)
    rw [show 1157 * 1302 + 428 + (c * 1302 + 0) = (c + 1157) * 1302 + 428 by omega,
      show 1253 * 1302 + 380 + (c * 1302 + 0) = (c + 1253) * 1302 + 380 by omega] at e
    exact e

/-- H1, H2, H3 at time `T` read off a frame -/
def hok (T g : ℕ) : Bool :=
  decide (T < 30) || (if T % 2 = 1 then (!(g.testBit 9116 && g.testBit 10419) && !g.testBit 14325)
  else (g.testBit 14325 || g.testBit 15628))

/-- chunk statement: from a state `s` at time `t`, the identities at the times `t .. t+d-1` and H at those times -/
def chunkok (d t : ℕ) (s : S3) : Prop :=
  ∀ j < d, (idok (iter3 j t s).g (iter3 (j + 48) t s).g (iter3 (j + 96) t s).g (iter3 (j + 144) t s).g &&
    hok (t + j) (iter3 j t s).g) = true

lemma G_iter (t j : ℕ) (s : S3) (hs : st t = s) : G (t + j) = (iter3 j t s).g := by
  unfold G
  rw [st_add j t, hs]

lemma chunk_ids (d t : ℕ) (s : S3) (hs : st t = s) (h : chunkok d t s) :
    ∀ n, t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj := h j (by omega)
  rw [Bool.and_eq_true] at hj
  refine ⟨IdsQ_of_idok (t + j) ?_, ?_⟩
  · rw [G_iter t j s hs, show t + j + 48 = t + (j + 48) by omega, G_iter t (j + 48) s hs,
      show t + j + 96 = t + (j + 96) by omega, G_iter t (j + 96) s hs,
      show t + j + 144 = t + (j + 144) by omega, G_iter t (j + 144) s hs]
    exact hj.1
  · rw [G_iter t j s hs]
    exact hj.2


/-- cell lookup in an arbitrary packed number (octant layout) and the four neighbour lookups -/
def qn (g a b : ℕ) : Bool := if a ≤ b then g.testBit (b * 1302 + a) else g.testBit (a * 1302 + b)
def nr (g s a b : ℕ) : Bool := if a = 1300 then s.testBit b else qn g (a + 1) b
def nl (g a b : ℕ) : Bool := if a = 0 then qn g 1 b else qn g (a - 1) b
def nu (g s a b : ℕ) : Bool := if b = 1300 then s.testBit a else qn g a (b + 1)
def nd (g a b : ℕ) : Bool := if b = 0 then qn g a 1 else qn g a (b - 1)

/-- the five packed neighbour bits of a filled frame, for ANY number `g` supported in the octant and any supply `s`
(the same statement as inside `oct`, used for the mask certificates) -/
def comps (g s a b : ℕ) (hz : ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → g.testBit (y * 1302 + x) = false)
    (hab : a ≤ b) (hb : b ≤ 1300) :
    (gmf g s).testBit (b * 1302 + a) = qn g a b ∧
    ((gmf g s) >>> 1).testBit (b * 1302 + a) = nr g s a b ∧
    ((gmf g s) >>> 1302).testBit (b * 1302 + a) = nu g s a b ∧
    ((((gmf g s) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf g s) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) = nl g a b ∧
    (((gmf g s) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf g s) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) = nd g a b := by
  have hC : (gmf g s).testBit (b * 1302 + a) = qn g a b := by
    rw [gm_bit _ _ b a (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega),
      decide_eq_false (show ¬ a = b + 1 by omega)]
    unfold qn
    rw [if_pos hab]
    simp
  have hR : ((gmf g s) >>> 1).testBit (b * 1302 + a) = nr g s a b := by
    rw [Nat.testBit_shiftRight, show 1 + (b * 1302 + a) = b * 1302 + (a + 1) by omega,
      gm_bit _ _ b (a + 1) (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega)]
    unfold nr
    by_cases hlt : a < b
    · rw [decide_eq_false (show ¬ (a + 1 = b + 1) by omega), if_neg (show ¬ a = 1300 by omega)]
      unfold qn
      rw [if_pos (show a + 1 ≤ b by omega)]
      simp
    · have hab' : a = b := by omega
      rw [hab', decide_eq_true (rfl : b + 1 = b + 1), hz b (b + 1) (by omega) (by omega)]
      by_cases hb13 : b = 1300
      · rw [if_pos hb13, decide_eq_true hb13, hz (b + 1) b (by omega) (by omega)]
        simp
      · rw [if_neg hb13, decide_eq_false hb13]
        unfold qn
        rw [if_neg (show ¬ (b + 1 ≤ b) by omega)]
        simp
  have hU : ((gmf g s) >>> 1302).testBit (b * 1302 + a) = nu g s a b := by
    rw [Nat.testBit_shiftRight, show 1302 + (b * 1302 + a) = (b + 1) * 1302 + a by omega,
      gm_bit _ _ (b + 1) a (by omega) (by omega), decide_eq_false (show ¬ a = b + 1 + 1 by omega)]
    unfold nu
    by_cases hb13 : b = 1300
    · rw [if_pos hb13, decide_eq_true (show b + 1 = 1301 by omega), hz (b + 1) a (by omega) (by omega)]
      simp
    · rw [if_neg hb13, decide_eq_false (show ¬ b + 1 = 1301 by omega)]
      unfold qn
      rw [if_pos (show a ≤ b + 1 by omega)]
      simp
  have hL : ((((gmf g s) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf g s) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) =
      nl g a b := by
    rw [col0f_spec 1302 b a (by omega)]
    unfold nl
    by_cases ha0 : a = 0
    · rw [if_pos ha0, decide_eq_true (show b < 1302 ∧ a = 0 by omega), Nat.testBit_shiftRight, ha0,
        show 1 + (b * 1302 + 0) = b * 1302 + 1 by omega, gm_bit _ _ b 1 (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega)]
      by_cases hb0 : b = 0
      · rw [hb0, decide_eq_true (rfl : 1 = 0 + 1), hz 0 1 (by omega) (by omega),
          decide_eq_false (show ¬ (0 = 1300) by omega)]
        unfold qn
        rw [if_neg (show ¬ (1 ≤ 0) by omega)]
        simp
      · rw [decide_eq_false (show ¬ (1 = b + 1) by omega)]
        unfold qn
        rw [if_pos (show 1 ≤ b by omega)]
        simp
    · rw [if_neg ha0, decide_eq_false (show ¬ (b < 1302 ∧ a = 0) by omega), Nat.testBit_shiftLeft,
        decide_eq_true (show b * 1302 + a ≥ 1 by omega),
        show b * 1302 + a - 1 = b * 1302 + (a - 1) by omega, gm_bit _ _ b (a - 1) (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega), decide_eq_false (show ¬ (a - 1 = b + 1) by omega)]
      unfold qn
      rw [if_pos (show a - 1 ≤ b by omega)]
      simp
  have hD : (((gmf g s) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf g s) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) =
      nd g a b := by
    unfold nd
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by omega
      rw [if_pos hb0, hb0, ha0, Nat.testBit_shiftLeft, decide_eq_false (show ¬ (0 * 1302 + 0 ≥ 1302) by omega),
        Nat.testBit_shiftRight, show 1302 + (0 * 1302 + 0) = (0 + 1) * 1302 + 0 by omega,
        gm_bit _ _ (0 + 1) 0 (by omega) (by omega)]
      unfold qn
      rw [if_pos (show 0 ≤ 1 by omega)]
      simp
    · rw [if_neg hb0, Nat.testBit_shiftLeft, decide_eq_true (show b * 1302 + a ≥ 1302 by omega),
        show b * 1302 + a - 1302 = (b - 1) * 1302 + a by omega, gm_bit _ _ (b - 1) a (by omega) (by omega),
        decide_eq_false (show ¬ (b - 1 = 1301) by omega),
        show Nat.testBit 1 (b * 1302 + a) = false from by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)]
      by_cases hlt : a < b
      · rw [decide_eq_false (show ¬ (a = b - 1 + 1) by omega)]
        unfold qn
        rw [if_pos (show a ≤ b - 1 by omega)]
        simp
      · have hab' : a = b := by omega
        rw [hab', decide_eq_true (show b = b - 1 + 1 by omega), hz (b - 1) b (by omega) (by omega),
          decide_eq_false (show ¬ (b - 1 = 1300) by omega), show b - 1 + 1 = b by omega]
        unfold qn
        rw [if_neg (show ¬ (b ≤ b - 1) by omega)]
        simp
  exact ⟨hC, hR, hU, hL, hD⟩


def hok_spec (T : ℕ) (h : hok T (G T) = true) (h30 : 30 ≤ T) :
    (T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true) ∧ Q T 11 3 = false) ∧
    (T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) := by
  have e72 : Q T 7 2 = (G T).testBit 9116 := Qbit' T 7 2 7 2 (by norm_num) (by norm_num) (by omega)
  have e83 : Q T 8 3 = (G T).testBit 10419 := Qbit' T 8 3 8 3 (by norm_num) (by norm_num) (by omega)
  have e113 : Q T 11 3 = (G T).testBit 14325 := Qbit' T 11 3 11 3 (by norm_num) (by norm_num) (by omega)
  have e124 : Q T 12 4 = (G T).testBit 15628 := Qbit' T 12 4 12 4 (by norm_num) (by norm_num) (by omega)
  unfold hok at h
  rw [decide_eq_false (show ¬ T < 30 by omega), Bool.false_or] at h
  rw [e72, e83, e113, e124]
  constructor
  · intro ho
    rw [if_pos ho] at h
    revert h
    generalize (G T).testBit 9116 = p
    generalize (G T).testBit 10419 = q
    generalize (G T).testBit 14325 = r
    cases p <;> cases q <;> cases r <;> decide
  · intro he
    rw [if_neg (show ¬ T % 2 = 1 by omega)] at h
    revert h
    generalize (G T).testBit 14325 = r
    generalize (G T).testBit 15628 = w
    cases r <;> cases w <;> decide


/-! ### Part C2 (begun): generic lemmas for the mask certificates -/

lemma and_zero_bit (X Y i : ℕ) (h : X &&& Y = 0) (hx : X.testBit i = true) : Y.testBit i = false := by
  have h2 := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and, Nat.zero_testBit, hx, Bool.true_and] at h2
  exact h2

lemma sub_bit (X Y i : ℕ) (h : X &&& Y = X) (hx : X.testBit i = true) : Y.testBit i = true := by
  have h2 := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and, hx, Bool.true_and] at h2
  exact h2

/-- supplied cells whose source cell lies in `X` -/
def sbad (X : ℕ) : ℕ := ((X >>> 1506414) % 2 ^ 429) ||| (((X >>> 1631787) % 2 ^ 872) <<< 429)

def sbad_bit (X c : ℕ) (hc : c ≤ 1300) :
    (sbad X).testBit c = (if c < 429 then qn X 1157 c else qn X 1253 (c - 48)) := by
  unfold sbad
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hc4 : c < 429
  · rw [if_pos hc4, decide_eq_true hc4, decide_eq_false (show ¬ c ≥ 429 by omega)]
    unfold qn
    rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
    simp
  · rw [if_neg hc4, decide_eq_false hc4, decide_eq_true (show c ≥ 429 by omega),
      decide_eq_true (show c - 429 < 872 by omega)]
    unfold qn
    rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
      show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]
    simp

/-- the cells that read a cell of `X` (as themselves, a neighbour, a mirrored neighbour or a supplied cell):
the same five neighbour extractions as in `core` -/
def readers (X : ℕ) : ℕ :=
  gmf X (sbad X) |||
  ((((gmf X (sbad X)) <<< 1) &&& (full ^^^ col0f 1302)) ||| (((gmf X (sbad X)) >>> 1) &&& col0f 1302)) |||
  ((((gmf X (sbad X)) <<< 1302) &&& full) ||| (((gmf X (sbad X)) >>> 1302) &&& 1)) |||
  ((gmf X (sbad X)) >>> 1) ||| ((gmf X (sbad X)) >>> 1302)

def readers_bit (X a b : ℕ)
    (hz : ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → X.testBit (y * 1302 + x) = false)
    (hab : a ≤ b) (hb : b ≤ 1300) (h : (readers X).testBit (b * 1302 + a) = false) :
    qn X a b = false ∧ nr X (sbad X) a b = false ∧ nl X a b = false ∧ nu X (sbad X) a b = false ∧
      nd X a b = false := by
  obtain ⟨hC, hR, hU, hL, hD⟩ := comps X (sbad X) a b hz hab hb
  have hf : full.testBit (b * 1302 + a) = true := by
    unfold full
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  unfold readers at h
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hf, Bool.true_xor, Bool.and_true] at h
  rw [hC, hL, hD, hR, hU] at h
  revert h
  generalize qn X a b = p0
  generalize nl X a b = p1
  generalize nd X a b = p2
  generalize nr X (sbad X) a b = p3
  generalize nu X (sbad X) a b = p4
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> decide


/-! ### Part C2: from mask certificates to the hypotheses of `periodic_ext` -/

lemma qn_comm (g a b : ℕ) : qn g a b = qn g b a := by
  unfold qn
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have h : a = b := by omega
      rw [h]
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos (show b ≤ a by omega)]

lemma Qn_qn (T a b : ℕ) : Qn T a b = qn (G T) a b := rfl

def qn_tri (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : qn (trif 1301) a b = true := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, trif_spec 1301 b a (by omega) (by omega)]
    exact decide_eq_true ⟨by omega, h⟩
  · rw [if_neg h, trif_spec 1301 a b (by omega) (by omega)]
    exact decide_eq_true ⟨by omega, by omega⟩

lemma qn_and (X Y a b : ℕ) : qn (X &&& Y) a b = (qn X a b && qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_and]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_and]

lemma qn_or (X Y a b : ℕ) : qn (X ||| Y) a b = (qn X a b || qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_or]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_or]

lemma qn_xor (X Y a b : ℕ) : qn (X ^^^ Y) a b = (qn X a b ^^ qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_xor]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_xor]

lemma qn_zero (a b : ℕ) : qn 0 a b = false := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact Nat.zero_testBit _
  · rw [if_neg h]
    exact Nat.zero_testBit _

lemma sub_qn (X Y a b : ℕ) (h : X &&& Y = X) (hx : qn X a b = true) : qn Y a b = true := by
  have e := qn_and X Y a b
  rw [h, hx, Bool.true_and] at e
  exact e.symm

lemma zero_qn (X Y a b : ℕ) (h : X &&& Y = 0) (hx : qn X a b = true) : qn Y a b = false := by
  have e := qn_and X Y a b
  rw [h, qn_zero, hx, Bool.true_and] at e
  exact e.symm

def xor_good (Gc a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) (h : qn (trif 1301 ^^^ Gc) a b = false) :
    qn Gc a b = true := by
  rw [qn_xor, qn_tri a b ha hb] at h
  revert h
  generalize qn Gc a b = p
  cases p <;> decide

def xor_supp (Gc : ℕ) (hsup : Gc &&& trif 1301 = Gc) :
    ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → (trif 1301 ^^^ Gc).testBit (y * 1302 + x) = false := by
  intro y x hx hn
  have ht : (trif 1301).testBit (y * 1302 + x) = false := by
    rw [trif_spec 1301 y x (by omega) hx]
    exact decide_eq_false (by omega)
  have hg : Gc.testBit (y * 1302 + x) = false := by
    cases hbit : Gc.testBit (y * 1302 + x) with
    | false => rfl
    | true =>
        have h2 := sub_bit Gc (trif 1301) _ hsup hbit
        rw [ht] at h2
        exact absurd h2 (by decide)
  rw [Nat.testBit_xor, ht, hg]
  rfl

/-- the moduli of the cells read by the cell `(a,b)` all divide `c` -/
def RD (m : ℕ → ℕ → ℕ) (c a b : ℕ) : Prop :=
  m a b ∣ c ∧ (a < 1300 → m (a + 1) b ∣ c) ∧
  (a = 1300 → (b < 429 → m 1157 b ∣ c) ∧ (429 ≤ b → m 1253 (b - 48) ∣ c)) ∧
  (a = 0 → m 1 b ∣ c) ∧ (0 < a → m (a - 1) b ∣ c) ∧ (b < 1300 → m a (b + 1) ∣ c) ∧
  (b = 1300 → (a < 429 → m 1157 a ∣ c) ∧ (429 ≤ a → m 1253 (a - 48) ∣ c)) ∧
  (b = 0 → m a 1 ∣ c) ∧ (0 < b → m a (b - 1) ∣ c)

lemma RD_oct (Gc Nc c : ℕ) (m : ℕ → ℕ → ℕ) (hsup : Gc &&& trif 1301 = Gc)
    (hrd : Nc &&& readers (trif 1301 ^^^ Gc) = 0) (gd : ∀ a b, qn Gc a b = true → m a b ∣ c)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300) (hN : qn Nc a b = true) : RD m c a b := by
  have hNb : Nc.testBit (b * 1302 + a) = true := by
    unfold qn at hN
    rw [if_pos hab] at hN
    exact hN
  have hr := and_zero_bit _ _ _ hrd hNb
  obtain ⟨c0, c1, c2, c3, c4⟩ := readers_bit _ a b (xor_supp Gc hsup) hab hb hr
  refine ⟨gd _ _ (xor_good Gc a b (by omega) hb c0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold nr at c1
    rw [if_neg (by omega)] at c1
    exact gd _ _ (xor_good Gc (a + 1) b (by omega) hb c1)
  · intro h
    unfold nr at c1
    rw [if_pos h, sbad_bit _ b hb] at c1
    constructor
    · intro h4
      rw [if_pos h4] at c1
      exact gd _ _ (xor_good Gc 1157 b (by omega) hb c1)
    · intro h4
      rw [if_neg (by omega)] at c1
      exact gd _ _ (xor_good Gc 1253 (b - 48) (by omega) (by omega) c1)
  · intro h
    unfold nl at c2
    rw [if_pos h] at c2
    exact gd _ _ (xor_good Gc 1 b (by omega) hb c2)
  · intro h
    unfold nl at c2
    rw [if_neg (by omega)] at c2
    exact gd _ _ (xor_good Gc (a - 1) b (by omega) hb c2)
  · intro h
    unfold nu at c3
    rw [if_neg (by omega)] at c3
    exact gd _ _ (xor_good Gc a (b + 1) (by omega) (by omega) c3)
  · intro h
    unfold nu at c3
    rw [if_pos h, sbad_bit _ a (by omega)] at c3
    constructor
    · intro h4
      rw [if_pos h4] at c3
      exact gd _ _ (xor_good Gc 1157 a (by omega) (by omega) c3)
    · intro h4
      rw [if_neg (by omega)] at c3
      exact gd _ _ (xor_good Gc 1253 (a - 48) (by omega) (by omega) c3)
  · intro h
    unfold nd at c4
    rw [if_pos h] at c4
    exact gd _ _ (xor_good Gc a 1 (by omega) (by omega) c4)
  · intro h
    unfold nd at c4
    rw [if_neg (by omega)] at c4
    exact gd _ _ (xor_good Gc a (b - 1) (by omega) (by omega) c4)

lemma RD_swap (m : ℕ → ℕ → ℕ) (hm : ∀ a b, m a b = m b a) (c a b : ℕ) (h : RD m c b a) : RD m c a b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, h6, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [hm a b]; exact h0
  · intro h; rw [hm (a + 1) b]; exact h5 h
  · intro h; rw [hm 1 b]; exact h7 h
  · intro h; rw [hm (a - 1) b]; exact h8 h
  · intro h; rw [hm a (b + 1)]; exact h1 h
  · intro h; rw [hm a 1]; exact h3 h
  · intro h; rw [hm a (b - 1)]; exact h4 h

/-- modulus of a cell: the first of 4, 144, 100, 28, 44 whose mask contains the cell -/
def mf (A B C D : ℕ) (a b : ℕ) : ℕ :=
  if qn A a b = true then 4 else if qn B a b = true then 144 else if qn C a b = true then 100
  else if qn D a b = true then 28 else 44

lemma mf_comm (A B C D a b : ℕ) : mf A B C D a b = mf A B C D b a := by
  unfold mf
  rw [qn_comm A a b, qn_comm B a b, qn_comm C a b, qn_comm D a b]

lemma mf_pos (A B C D a b : ℕ) : 0 < mf A B C D a b := by
  unfold mf
  split_ifs <;> norm_num

lemma mf_le (A B C D a b : ℕ) : mf A B C D a b ≤ 144 := by
  unfold mf
  split_ifs <;> norm_num

lemma mf_mem (A B C D E a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hcov : A ||| B ||| C ||| D ||| E = trif 1301) :
    (mf A B C D a b = 4 ∧ qn A a b = true) ∨ (mf A B C D a b = 144 ∧ qn B a b = true) ∨
    (mf A B C D a b = 100 ∧ qn C a b = true) ∨ (mf A B C D a b = 28 ∧ qn D a b = true) ∨
    (mf A B C D a b = 44 ∧ qn E a b = true) := by
  unfold mf
  by_cases h1 : qn A a b = true
  · left; rw [if_pos h1]; exact ⟨rfl, h1⟩
  · by_cases h2 : qn B a b = true
    · right; left; rw [if_neg h1, if_pos h2]; exact ⟨rfl, h2⟩
    · by_cases h3 : qn C a b = true
      · right; right; left; rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨rfl, h3⟩
      · by_cases h4 : qn D a b = true
        · right; right; right; left; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact ⟨rfl, h4⟩
        · right; right; right; right
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          refine ⟨rfl, ?_⟩
          have ht := qn_tri a b ha hb
          rw [← hcov, qn_or, qn_or, qn_or, qn_or] at ht
          rw [Bool.not_eq_true] at h1 h2 h3 h4
          rw [h1, h2, h3, h4] at ht
          simpa using ht

lemma gd4 (A B C D a b : ℕ) (h : qn A a b = true) : mf A B C D a b ∣ 4 := by
  unfold mf
  rw [if_pos h]

def gd144 (A B C D a b : ℕ) (h : qn B a b = true) : mf A B C D a b ∣ 144 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · rw [if_neg h1, if_pos h]

def gd100 (A B C D a b : ℕ) (x1 : (B &&& C) &&& A = B &&& C) (h : qn C a b = true) :
    mf A B C D a b ∣ 100 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x1 (by rw [qn_and, h2, h]; rfl)) h1
    · rw [if_neg h1, if_neg h2, if_pos h]

def gd28 (A B C D a b : ℕ) (x2 : (B &&& D) &&& A = B &&& D) (x4 : (C &&& D) &&& A = C &&& D)
    (h : qn D a b = true) : mf A B C D a b ∣ 28 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x2 (by rw [qn_and, h2, h]; rfl)) h1
    · by_cases h3 : qn C a b = true
      · exact absurd (sub_qn _ _ a b x4 (by rw [qn_and, h3, h]; rfl)) h1
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]

def gd44 (A B C D E a b : ℕ) (x3 : (B &&& E) &&& A = B &&& E) (x5 : (C &&& E) &&& A = C &&& E)
    (x6 : (D &&& E) &&& A = D &&& E) (h : qn E a b = true) : mf A B C D a b ∣ 44 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x3 (by rw [qn_and, h2, h]; rfl)) h1
    · by_cases h3 : qn C a b = true
      · exact absurd (sub_qn _ _ a b x5 (by rw [qn_and, h3, h]; rfl)) h1
      · by_cases h4 : qn D a b = true
        · exact absurd (sub_qn _ _ a b x6 (by rw [qn_and, h4, h]; rfl)) h1
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- the mask certificate for the window `[TB, TB+292]` started in the state `s0` -/
structure Cert (TB : ℕ) (s0 : S3) where
  G4 : ℕ
  G144 : ℕ
  G100 : ℕ
  G28 : ℕ
  G44 : ℕ
  N4 : ℕ
  N144 : ℕ
  N100 : ℕ
  N28 : ℕ
  N44 : ℕ
  sup4 : G4 &&& trif 1301 = G4
  sup144 : G144 &&& trif 1301 = G144
  sup100 : G100 &&& trif 1301 = G100
  sup28 : G28 &&& trif 1301 = G28
  sup44 : G44 &&& trif 1301 = G44
  per4 : ∀ k, k < 289 → ((iter3 k TB s0).g ^^^ (iter3 (k + 4) TB s0).g) &&& G4 = 0
  per144 : ∀ k, k < 149 → ((iter3 k TB s0).g ^^^ (iter3 (k + 144) TB s0).g) &&& G144 = 0
  per100 : ∀ k, k < 193 → ((iter3 k TB s0).g ^^^ (iter3 (k + 100) TB s0).g) &&& G100 = 0
  per28 : ∀ k, k < 265 → ((iter3 k TB s0).g ^^^ (iter3 (k + 28) TB s0).g) &&& G28 = 0
  per44 : ∀ k, k < 249 → ((iter3 k TB s0).g ^^^ (iter3 (k + 44) TB s0).g) &&& G44 = 0
  cov : G4 ||| G144 ||| G100 ||| G28 ||| G44 = trif 1301
  rd4 : N4 &&& readers (trif 1301 ^^^ G4) = 0
  rd144 : N144 &&& readers (trif 1301 ^^^ G144) = 0
  rd100 : N100 &&& readers (trif 1301 ^^^ G100) = 0
  rd28 : N28 &&& readers (trif 1301 ^^^ G28) = 0
  rd44 : N44 &&& readers (trif 1301 ^^^ G44) = 0
  x1 : (G144 &&& G100) &&& G4 = G144 &&& G100
  x2 : (G144 &&& G28) &&& G4 = G144 &&& G28
  x3 : (G144 &&& G44) &&& G4 = G144 &&& G44
  x4 : (G100 &&& G28) &&& G4 = G100 &&& G28
  x5 : (G100 &&& G44) &&& G4 = G100 &&& G44
  x6 : (G28 &&& G44) &&& G4 = G28 &&& G44
  covN : N4 ||| N144 ||| N100 ||| N28 ||| N44 = trif 1301
  idA : rowp (trif 1301 ^^^ G144) 1300 0 1301 = 0
  idB : rowp (trif 1301 ^^^ G144) 1156 0 429 = 0
  idC : rowp (trif 1301 ^^^ G144) 1252 381 872 = 0
  idD380 : segp (trif 1301 ^^^ G144) 1157 380 144 = 0
  idD381 : segp (trif 1301 ^^^ G144) 1157 381 144 = 0
  idD428 : segp (trif 1301 ^^^ G144) 1157 428 144 = 0
  idD429 : segp (trif 1301 ^^^ G144) 1157 429 144 = 0
  hc1 : G4.testBit 9116 = true
  hc2 : G4.testBit 10419 = true
  hc3 : G4.testBit 14325 = true
  hc4 : G4.testBit 15628 = true

def mC {TB : ℕ} {s0 : S3} (C : Cert TB s0) : ℕ → ℕ → ℕ := mf C.G4 C.G144 C.G100 C.G28
def MC {TB : ℕ} {s0 : S3} (C : Cert TB s0) : ℕ → ℕ → ℕ := mf C.N4 C.N144 C.N100 C.N28

lemma all_hyp {TB : ℕ} {s0 : S3} (C : Cert TB s0) (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    RD (mC C) (MC C a b) a b := by
  have key : ∀ a b, a ≤ b → b ≤ 1300 → RD (mC C) (MC C a b) a b := by
    intro a b hab hb
    rcases mf_mem C.N4 C.N144 C.N100 C.N28 C.N44 a b (by omega) hb C.covN with
      ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩
    · have hM' : MC C a b = 4 := hM
      rw [hM']
      exact RD_oct C.G4 C.N4 4 (mC C) C.sup4 C.rd4 (fun p q h => gd4 _ _ _ _ p q h) a b hab hb hN
    · have hM' : MC C a b = 144 := hM
      rw [hM']
      exact RD_oct C.G144 C.N144 144 (mC C) C.sup144 C.rd144 (fun p q h => gd144 _ _ _ _ p q h) a b hab hb hN
    · have hM' : MC C a b = 100 := hM
      rw [hM']
      exact RD_oct C.G100 C.N100 100 (mC C) C.sup100 C.rd100 (fun p q h => gd100 _ _ _ _ p q C.x1 h) a b hab
        hb hN
    · have hM' : MC C a b = 28 := hM
      rw [hM']
      exact RD_oct C.G28 C.N28 28 (mC C) C.sup28 C.rd28 (fun p q h => gd28 _ _ _ _ p q C.x2 C.x4 h) a b hab hb
        hN
    · have hM' : MC C a b = 44 := hM
      rw [hM']
      exact RD_oct C.G44 C.N44 44 (mC C) C.sup44 C.rd44
        (fun p q h => gd44 _ _ _ _ C.G44 p q C.x3 C.x5 C.x6 h) a b hab hb hN
  by_cases hab : a ≤ b
  · exact key a b hab hb
  · have h := key b a (by omega) ha
    have e : MC C a b = MC C b a := mf_comm _ _ _ _ a b
    rw [e]
    exact RD_swap (mC C) (fun p q => mf_comm _ _ _ _ p q) _ a b h


def cert_hW {TB : ℕ} {s0 : S3} (hs : st TB = s0) (C : Cert TB s0) :
    ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + mC C a b ≤ 292 →
      Qn (TB + k) a b = Qn (TB + k + mC C a b) a b := by
  intro a b ha hb k hk
  have key : ∀ (Gc c : ℕ),
      (∀ k, k + c ≤ 292 → ((iter3 k TB s0).g ^^^ (iter3 (k + c) TB s0).g) &&& Gc = 0) →
      qn Gc a b = true → k + c ≤ 292 → Qn (TB + k) a b = Qn (TB + k + c) a b := by
    intro Gc c hp hg hkc
    have e := hp k hkc
    rw [Qn_qn, Qn_qn, G_iter TB k s0 hs, show TB + k + c = TB + (k + c) by omega, G_iter TB (k + c) s0 hs]
    have z := zero_qn Gc ((iter3 k TB s0).g ^^^ (iter3 (k + c) TB s0).g) a b
      (by rw [Nat.land_comm]; exact e) hg
    rw [qn_xor] at z
    revert z
    generalize qn (iter3 k TB s0).g a b = p
    generalize qn (iter3 (k + c) TB s0).g a b = q
    cases p <;> cases q <;> decide
  rcases mf_mem C.G4 C.G144 C.G100 C.G28 C.G44 a b ha hb C.cov with
    ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩
  · have hm' : mC C a b = 4 := hm
    rw [hm'] at hk ⊢
    exact key C.G4 4 (fun k hk => C.per4 k (by omega)) hg hk
  · have hm' : mC C a b = 144 := hm
    rw [hm'] at hk ⊢
    exact key C.G144 144 (fun k hk => C.per144 k (by omega)) hg hk
  · have hm' : mC C a b = 100 := hm
    rw [hm'] at hk ⊢
    exact key C.G100 100 (fun k hk => C.per100 k (by omega)) hg hk
  · have hm' : mC C a b = 28 := hm
    rw [hm'] at hk ⊢
    exact key C.G28 28 (fun k hk => C.per28 k (by omega)) hg hk
  · have hm' : mC C a b = 44 := hm
    rw [hm'] at hk ⊢
    exact key C.G44 44 (fun k hk => C.per44 k (by omega)) hg hk

lemma cert_per {TB : ℕ} {s0 : S3} (hTB : 240 ≤ TB) (hs : st TB = s0) (C : Cert TB s0) :
    ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b :=
  periodic_ext TB 292 (mC C) (MC C) hTB (by norm_num) (fun a b => mf_pos _ _ _ _ a b) (cert_hW hs C)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).1, mf_pos _ _ _ _ a b, by
      have h := mf_le C.N4 C.N144 C.N100 C.N28 a b
      unfold MC
      omega⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.1, (all_hyp C a b ha hb).2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.2.2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.2.2.2.2⟩)

def rowp_zero (g r c0 w : ℕ) (h : rowp g r c0 w = 0) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = false := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
    Nat.zero_testBit] at h2
  exact h2

def segp_zero (g r0 c K : ℕ) (h : segp g r0 c K = 0) (k : ℕ) (hk : k < K) :
    g.testBit (r0 * 1302 + c + (k * 1302 + 0)) = false := by
  have h2 := congrArg (fun z => Nat.testBit z (k * 1302 + 0)) h
  simp only [segp, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at h2
  rw [col0f_spec K k 0 (by omega), decide_eq_true (show k < K ∧ 0 = 0 from ⟨hk, rfl⟩), Bool.and_true] at h2
  exact h2

lemma dvd144_of_bit {TB : ℕ} {s0 : S3} (C : Cert TB s0) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300)
    (h : (trif 1301 ^^^ C.G144).testBit (b * 1302 + a) = false) : mC C a b ∣ 144 := by
  have hq : qn (trif 1301 ^^^ C.G144) a b = false := by
    unfold qn
    rw [if_pos hab]
    exact h
  exact gd144 _ _ _ _ a b (xor_good C.G144 a b (by omega) hb hq)

lemma QshiftZ {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hd : mC C a b ∣ 144) (s δ : ℕ) :
    Q (TB + 144 + s + δ) x y = Q (TB + 144 + s % 144 + δ) x y := by
  rw [hx, hy, Q_cast, Q_cast, show TB + 144 + s + δ = TB + 144 + (δ + s) by omega, per (δ + s) a b ha hb,
    show TB + 144 + s % 144 + δ = TB + 144 + (δ + s % 144) by omega, per (δ + s % 144) a b ha hb,
    mod_help δ s 144 (mC C a b) hd]

lemma QshiftZ0 {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hd : mC C a b ∣ 144) (s : ℕ) :
    Q (TB + 144 + s) x y = Q (TB + 144 + s % 144) x y :=
  QshiftZ C per x y a b hx hy ha hb hd s 0

lemma ids_per {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (s : ℕ) (h0 : IdsQ (TB + 144 + s % 144)) : IdsQ (TB + 144 + s) := by
  obtain ⟨a1, a3, a4, b1, b2, b3⟩ := h0
  have dA : ∀ j, j ≤ 1300 → mC C 1300 j ∣ 144 := by
    intro j hj
    rw [show mC C 1300 j = mC C j 1300 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1300 hj (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idA j (by omega)
      rw [show 1300 * 1302 + 0 + j = 1300 * 1302 + j by omega] at h3
      exact h3)
  have dB : ∀ j, j < 429 → mC C 1156 j ∣ 144 := by
    intro j hj
    rw [show mC C 1156 j = mC C j 1156 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1156 (by omega) (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idB j hj
      rw [show 1156 * 1302 + 0 + j = 1156 * 1302 + j by omega] at h3
      exact h3)
  have dC : ∀ j, 381 ≤ j → j ≤ 1252 → mC C 1252 j ∣ 144 := by
    intro j h1 h2
    rw [show mC C 1252 j = mC C j 1252 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1252 h2 (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idC (j - 381) (by omega)
      rw [show 1252 * 1302 + 381 + (j - 381) = 1252 * 1302 + j by omega] at h3
      exact h3)
  have dD380 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 380 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 380 = mC C 380 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 380 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD380 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 380 + ((r - 1157) * 1302 + 0) = r * 1302 + 380 by omega] at h3
      exact h3)
  have dD381 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 381 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 381 = mC C 381 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 381 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD381 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 381 + ((r - 1157) * 1302 + 0) = r * 1302 + 381 by omega] at h3
      exact h3)
  have dD428 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 428 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 428 = mC C 428 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 428 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD428 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 428 + ((r - 1157) * 1302 + 0) = r * 1302 + 428 by omega] at h3
      exact h3)
  have dD429 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 429 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 429 = mC C 429 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 429 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD429 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 429 + ((r - 1157) * 1302 + 0) = r * 1302 + 429 by omega] at h3
      exact h3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = c := ⟨y.toNat, by omega⟩
    rw [QshiftZ C per 1300 y 1300 c (by norm_num) hc (by norm_num) (by omega) (dA c (by omega)) s 144,
      QshiftZ0 C per 1156 y 1156 c (by norm_num) hc (by norm_num) (by omega) (dB c (by omega)) s]
    exact a1 y hy0 hy
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1157 := ⟨(x - 1157).toNat, by omega⟩
    rw [QshiftZ C per (x + 96) 381 (c + 1253) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD381 (c + 1253) (by omega) (by omega)) s 48,
      QshiftZ0 C per x 429 (c + 1157) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD429 (c + 1157) (by omega) (by omega)) s]
    exact a3 x hxa hxb
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1205 := ⟨(x - 1205).toNat, by omega⟩
    rw [QshiftZ0 C per (x - 48) 381 (c + 1157) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD381 (c + 1157) (by omega) (by omega)) s,
      QshiftZ C per x 429 (c + 1205) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD429 (c + 1205) (by omega) (by omega)) s 96]
    exact a4 x hxa hxb
  · intro y hya hyb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = (c : ℤ) + 381 := ⟨(y - 381).toNat, by omega⟩
    rw [QshiftZ C per 1300 (y + 48) 1300 (c + 429) (by norm_num) (by rw [hc]; push_cast; ring) (by norm_num)
        (by omega) (dA (c + 429) (by omega)) s 96,
      QshiftZ0 C per 1252 y 1252 (c + 381) (by norm_num) (by rw [hc]; push_cast; ring) (by norm_num)
        (by omega) (dC (c + 381) (by omega) (by omega)) s]
    exact b1 y hya hyb
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1157 := ⟨(a - 1157).toNat, by omega⟩
    rw [QshiftZ C per (a + 48) 428 (c + 1205) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD428 (c + 1205) (by omega) (by omega)) s 96,
      QshiftZ0 C per a 380 (c + 1157) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD380 (c + 1157) (by omega) (by omega)) s]
    exact b2 a haa hab
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1253 := ⟨(a - 1253).toNat, by omega⟩
    rw [QshiftZ0 C per (a - 96) 428 (c + 1157) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD428 (c + 1157) (by omega) (by omega)) s,
      QshiftZ C per a 380 (c + 1253) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD380 (c + 1253) (by omega) (by omega)) s 48]
    exact b3 a haa hab

lemma H_per {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (hTB : 240 ≤ TB) (hfinH : ∀ T, T < TB + 148 → hok T (G T) = true) :
    ∀ T, 30 ≤ T → (T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true) ∧ Q T 11 3 = false) ∧
      (T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) := by
  intro T h30
  by_cases hT : T < TB + 148
  · exact hok_spec T (hfinH T hT) h30
  · obtain ⟨s, rfl⟩ : ∃ s, T = TB + 144 + s := ⟨T - TB - 144, by omega⟩
    have m4 : ∀ (x y : ℤ) (a b : ℕ), x = a → y = b → a ≤ 1300 → b ≤ 1300 → b ≤ a →
        C.G4.testBit (a * 1302 + b) = true → Q (TB + 144 + s) x y = Q (TB + 144 + s % 4) x y := by
      intro x y a b hx hy ha hb hba hbit
      have hq : qn C.G4 a b = true := by
        rw [qn_comm]
        unfold qn
        rw [if_pos hba]
        exact hbit
      have hm : mC C a b = 4 := by
        unfold mC mf
        rw [if_pos hq]
      have e := per s a b ha hb
      rw [hm] at e
      rw [hx, hy, Q_cast, Q_cast]
      exact e
    have e72 := m4 7 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc1
    have e83 := m4 8 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc2
    have e113 := m4 11 3 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc3
    have e124 := m4 12 4 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc4
    have h0 := hok_spec (TB + 144 + s % 4) (hfinH _ (by omega)) (by omega)
    rw [e72, e83, e113, e124]
    constructor
    · intro ho
      exact h0.1 (by omega)
    · intro he
      exact h0.2 (by omega)

/-- H1, H2, H3 for all `t ≥ 30` from a mask certificate and the finite part of the computation. -/
theorem H123_cert (TB : ℕ) (s0 : S3) (hTB : 240 ≤ TB) (hs : st TB = s0) (C : Cert TB s0)
    (hfin : ∀ n, 1 ≤ n → n < TB + 288 → IdsQ n) (hfinH : ∀ T, T < TB + 148 → hok T (G T) = true) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  have per := cert_per hTB hs C
  have ids : ∀ n, 1 ≤ n → IdsQ n := by
    intro n hn
    by_cases h : n < TB + 288
    · exact hfin n hn h
    · obtain ⟨s, rfl⟩ : ∃ s, n = TB + 144 + s := ⟨n - TB - 144, by omega⟩
      exact ids_per C per s (hfin _ (by omega) (by omega))
  have hH := H_per C per hTB hfinH
  exact H123_of_machine (fun n hn => (ids n hn).1) (fun n hn => (ids n hn).2.1)
    (fun n hn => (ids n hn).2.2.1) (fun n hn => (ids n hn).2.2.2.1) (fun n hn => (ids n hn).2.2.2.2.1)
    (fun n hn => (ids n hn).2.2.2.2.2)
    (fun T h30 ho => ((hH T h30).1 ho).1) (fun T h30 ho => ((hH T h30).1 ho).2)
    (fun T h30 he => (hH T h30).2 he)


/-! ### The finite computation, arranged so that no declaration needs much memory.
The three big masks are computed once; the automaton is then evaluated through twin definitions using these numbers.
The states every 16 steps are produced by the elaborator (they are not written in this file) and each of them is
checked by the kernel. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mSD : {n : ℕ // n = sdf 1301} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mC0 : {n : ℕ // n = col0f 1302} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mTR : {n : ℕ // n = trif 1301} := ⟨_, by conv => rhs; whnf⟩

def gmfF (g s : ℕ) : ℕ :=
  (g ||| (s <<< 1693902)) ||| (((g ||| (s <<< 1693902)) &&& mSD.1) >>> 1301)

def coreF (gm : ℕ) : ℕ :=
  let l := ((gm <<< 1) &&& (full ^^^ mC0.1)) ||| ((gm >>> 1) &&& mC0.1)
  let r := gm >>> 1
  let u := gm >>> 1302
  let d := ((gm <<< 1302) &&& full) ||| ((gm >>> 1302) &&& 1)
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let s2 := b &&& d2
  ((((gm ^^^ full) &&& ((p0 &&& s1) ^^^ full)) &&& (s2 ^^^ full)) |||
    (gm &&& ((p0 &&& (s1 ^^^ full)) ||| s2))) &&& mTR.1

def next3F (T : ℕ) (s : S3) : S3 :=
  ⟨coreF (gmfF s.g (supN T s)), ((s.re <<< 429) % 1 <<< 61776) ||| ((s.g >>> 1506414) % 1 <<< 429),
    ((s.rd <<< 872) % 1 <<< 83712) ||| ((s.g >>> 1631787) % 1 <<< 872)⟩

def iterF : ℕ → ℕ → S3 → S3
  | 0, _, s => s
  | n + 1, T, s => iterF n (T + 1) (next3F T s)

def readersF (X : ℕ) : ℕ :=
  gmfF X (sbad X) |||
  ((((gmfF X (sbad X)) <<< 1) &&& (full ^^^ mC0.1)) ||| (((gmfF X (sbad X)) >>> 1) &&& mC0.1)) |||
  ((((gmfF X (sbad X)) <<< 1302) &&& full) ||| (((gmfF X (sbad X)) >>> 1302) &&& 1)) |||
  ((gmfF X (sbad X)) >>> 1) ||| ((gmfF X (sbad X)) >>> 1302)

lemma gmfF_eq (g s : ℕ) : gmfF g s = gmf g s := by
  unfold gmfF gmf
  rw [mSD.2]

lemma coreF_eq (gm : ℕ) : coreF gm = core gm := by
  unfold coreF core
  rw [mC0.2, mTR.2]

lemma next3F_eq (T : ℕ) (s : S3) : next3F T s = next3 T s := by
  unfold next3F next3 stepf
  rw [gmfF_eq, coreF_eq]

lemma iterF_eq : ∀ (n T : ℕ) (s : S3), iterF n T s = iter3 n T s
  | 0, _, _ => rfl
  | n + 1, T, s => by
      show iterF n (T + 1) (next3F T s) = iter3 n (T + 1) (next3 T s)
      rw [next3F_eq, iterF_eq n]

lemma readersF_eq (X : ℕ) : readersF X = readers X := by
  unfold readersF readers
  rw [gmfF_eq, mC0.2]

lemma cvt {P : ℕ → Prop} {a b : ℕ} (e : a = b) (h : P a) : P b := e ▸ h

def ini : S3 := ⟨2 ^ 0, 0, 0⟩

lemma st_0 : st 0 = ini := rfl

lemma st_next (d t : ℕ) (s : S3) (hs : st t = s) (s' : S3) (h : s' = iterF d t s) : st (t + d) = s' := by
  rw [st_add d t, hs, ← iterF_eq]
  exact h.symm

/-- the identities with lag 144, lag 48 and lag 96 -/
def idA (g0 g144 : ℕ) : Bool := decide (rowp g144 1300 0 429 = rowp g0 1156 0 429)
def idB (g0 g48 : ℕ) : Bool :=
  decide (segp g48 1253 381 48 = segp g0 1157 429 48) && decide (segp g0 1157 428 48 = segp g48 1253 380 48)
def idC (g0 g96 : ℕ) : Bool :=
  decide (segp g0 1157 381 96 = segp g96 1205 429 96) && decide (rowp g96 1300 429 872 = rowp g0 1252 381 872) &&
  decide (segp g96 1205 428 96 = segp g0 1157 380 96)

lemma idok_of (g0 g48 g96 g144 : ℕ) (a : idA g0 g144 = true) (b : idB g0 g48 = true) (c : idC g0 g96 = true) :
    idok g0 g48 g96 g144 = true := by
  unfold idok
  unfold idA at a
  unfold idB at b
  unfold idC at c
  rw [Bool.and_eq_true] at b
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  rw [a, b.1, b.2, c.1.1, c.1.2, c.2]
  rfl

def chA (d t : ℕ) (s0 s3 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) || idA (iterF j t s0).g (iterF j (t + 144) s3).g) = true
def chB (d t : ℕ) (s0 s1 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) || idB (iterF j t s0).g (iterF j (t + 48) s1).g) = true
def chC (d t : ℕ) (s0 s2 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) ||
    (idC (iterF j t s0).g (iterF j (t + 96) s2).g && hok (t + j) (iterF j t s0).g)) = true

def chunk_ids3 (d t : ℕ) (s0 s1 s2 s3 : S3) (h0 : st t = s0) (h1 : st (t + 48) = s1) (h2 : st (t + 96) = s2)
    (h3 : st (t + 144) = s3) (ha : chA d t s0 s3) (hb : chB d t s0 s1) (hc : chC d t s0 s2) :
    ∀ n, 1 ≤ n → t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n hn1 hn2 hn3
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj : j < d := by omega
  have ha' := ha j hj
  have hb' := hb j hj
  have hc' := hc j hj
  rw [Bool.or_eq_true] at ha' hb' hc'
  have nz : ¬ (t + j = 0) := by omega
  have ha2 := ha'.resolve_left (fun h => nz (of_decide_eq_true h))
  have hb2 := hb'.resolve_left (fun h => nz (of_decide_eq_true h))
  have hc2 := hc'.resolve_left (fun h => nz (of_decide_eq_true h))
  rw [Bool.and_eq_true] at hc2
  have hc3 := hc2.1
  have hc4 := hc2.2
  simp only [iterF_eq] at ha2 hb2 hc3 hc4
  rw [← G_iter t j s0 h0, ← G_iter (t + 144) j s3 h3] at ha2
  rw [← G_iter t j s0 h0, ← G_iter (t + 48) j s1 h1] at hb2
  rw [← G_iter t j s0 h0, ← G_iter (t + 96) j s2 h2] at hc3
  rw [← G_iter t j s0 h0] at hc4
  refine ⟨IdsQ_of_idok (t + j) ?_, hc4⟩
  rw [show t + j + 48 = t + 48 + j by omega, show t + j + 96 = t + 96 + j by omega,
    show t + j + 144 = t + 144 + j by omega]
  exact idok_of _ _ _ _ ha2 hb2 hc3

/-- one chunk of the periodicity check -/
def perch (d r tA tB : ℕ) (sA sB : S3) (M : ℕ) : Prop :=
  ∀ j, j < d → ((iterF j tA sA).g ^^^ (iterF (j + r) tB sB).g) &&& M = 0

lemma per_step (TB c M d r tA tB k0 : ℕ) (sA sB : S3) (hA : st tA = sA) (hB : st tB = sB)
    (h : perch d r tA tB sA sB M) (eA : tA = TB + k0) (eB : tB + r = TB + k0 + c) :
    ∀ k, k0 ≤ k → k < k0 + d → (G (TB + k) ^^^ G (TB + (k + c))) &&& M = 0 := by
  intro k h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
  have hj := h j (by omega)
  simp only [iterF_eq] at hj
  rw [← G_iter tA j sA hA, ← G_iter tB (j + r) sB hB] at hj
  rw [show TB + (k0 + j) = tA + j by omega, show TB + (k0 + j + c) = tB + (j + r) by omega]
  exact hj

lemma per_of_G (TB : ℕ) (s0 : S3) (hs : st TB = s0) (c bd M : ℕ)
    (h : ∀ k, k < bd → (G (TB + k) ^^^ G (TB + (k + c))) &&& M = 0) :
    ∀ k, k < bd → ((iter3 k TB s0).g ^^^ (iter3 (k + c) TB s0).g) &&& M = 0 := by
  intro k hk
  rw [← G_iter TB k s0 hs, ← G_iter TB (k + c) s0 hs]
  exact h k hk

/-- union of the differences between the frames `j` (chain A) and `j + r` (chain B) -/
def difr (r tA tB : ℕ) (sA sB : S3) : ℕ → ℕ
  | 0 => 0
  | j + 1 => difr r tA tB sA sB j ||| ((iterF j tA sA).g ^^^ (iterF (j + r) tB sB).g)

set_option maxRecDepth 1000000 in
def c1 : {s : S3 // s = iterF 16 0 ini} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t1 : st 16 = c1.1 := st_next 16 0 ini st_0 c1.1 c1.2
set_option maxRecDepth 1000000 in
def c2 : {s : S3 // s = iterF 16 16 c1.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t2 : st 32 = c2.1 := st_next 16 16 c1.1 t1 c2.1 c2.2
set_option maxRecDepth 1000000 in
def c3 : {s : S3 // s = iterF 16 32 c2.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t3 : st 48 = c3.1 := st_next 16 32 c2.1 t2 c3.1 c3.2
set_option maxRecDepth 1000000 in
def c4 : {s : S3 // s = iterF 16 48 c3.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t4 : st 64 = c4.1 := st_next 16 48 c3.1 t3 c4.1 c4.2
set_option maxRecDepth 1000000 in
def c5 : {s : S3 // s = iterF 16 64 c4.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t5 : st 80 = c5.1 := st_next 16 64 c4.1 t4 c5.1 c5.2
set_option maxRecDepth 1000000 in
def c6 : {s : S3 // s = iterF 16 80 c5.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t6 : st 96 = c6.1 := st_next 16 80 c5.1 t5 c6.1 c6.2
set_option maxRecDepth 1000000 in
def c7 : {s : S3 // s = iterF 16 96 c6.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t7 : st 112 = c7.1 := st_next 16 96 c6.1 t6 c7.1 c7.2
set_option maxRecDepth 1000000 in
def c8 : {s : S3 // s = iterF 16 112 c7.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t8 : st 128 = c8.1 := st_next 16 112 c7.1 t7 c8.1 c8.2
set_option maxRecDepth 1000000 in
def c9 : {s : S3 // s = iterF 16 128 c8.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t9 : st 144 = c9.1 := st_next 16 128 c8.1 t8 c9.1 c9.2
set_option maxRecDepth 1000000 in
def c10 : {s : S3 // s = iterF 16 144 c9.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t10 : st 160 = c10.1 := st_next 16 144 c9.1 t9 c10.1 c10.2
set_option maxRecDepth 1000000 in
def c11 : {s : S3 // s = iterF 16 160 c10.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t11 : st 176 = c11.1 := st_next 16 160 c10.1 t10 c11.1 c11.2
set_option maxRecDepth 1000000 in
def c12 : {s : S3 // s = iterF 16 176 c11.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t12 : st 192 = c12.1 := st_next 16 176 c11.1 t11 c12.1 c12.2
set_option maxRecDepth 1000000 in
def c13 : {s : S3 // s = iterF 16 192 c12.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t13 : st 208 = c13.1 := st_next 16 192 c12.1 t12 c13.1 c13.2
set_option maxRecDepth 1000000 in
def c14 : {s : S3 // s = iterF 16 208 c13.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t14 : st 224 = c14.1 := st_next 16 208 c13.1 t13 c14.1 c14.2
set_option maxRecDepth 1000000 in
def c15 : {s : S3 // s = iterF 16 224 c14.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t15 : st 240 = c15.1 := st_next 16 224 c14.1 t14 c15.1 c15.2
set_option maxRecDepth 1000000 in
def c16 : {s : S3 // s = iterF 16 240 c15.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t16 : st 256 = c16.1 := st_next 16 240 c15.1 t15 c16.1 c16.2
set_option maxRecDepth 1000000 in
def c17 : {s : S3 // s = iterF 16 256 c16.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t17 : st 272 = c17.1 := st_next 16 256 c16.1 t16 c17.1 c17.2
set_option maxRecDepth 1000000 in
def c18 : {s : S3 // s = iterF 16 272 c17.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t18 : st 288 = c18.1 := st_next 16 272 c17.1 t17 c18.1 c18.2
set_option maxRecDepth 1000000 in
def c19 : {s : S3 // s = iterF 16 288 c18.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t19 : st 304 = c19.1 := st_next 16 288 c18.1 t18 c19.1 c19.2
set_option maxRecDepth 1000000 in
def c20 : {s : S3 // s = iterF 16 304 c19.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t20 : st 320 = c20.1 := st_next 16 304 c19.1 t19 c20.1 c20.2
set_option maxRecDepth 1000000 in
def c21 : {s : S3 // s = iterF 16 320 c20.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t21 : st 336 = c21.1 := st_next 16 320 c20.1 t20 c21.1 c21.2
set_option maxRecDepth 1000000 in
def c22 : {s : S3 // s = iterF 16 336 c21.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t22 : st 352 = c22.1 := st_next 16 336 c21.1 t21 c22.1 c22.2
set_option maxRecDepth 1000000 in
def c23 : {s : S3 // s = iterF 16 352 c22.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t23 : st 368 = c23.1 := st_next 16 352 c22.1 t22 c23.1 c23.2
set_option maxRecDepth 1000000 in
def c24 : {s : S3 // s = iterF 16 368 c23.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t24 : st 384 = c24.1 := st_next 16 368 c23.1 t23 c24.1 c24.2
set_option maxRecDepth 1000000 in
def c25 : {s : S3 // s = iterF 16 384 c24.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t25 : st 400 = c25.1 := st_next 16 384 c24.1 t24 c25.1 c25.2
set_option maxRecDepth 1000000 in
def c26 : {s : S3 // s = iterF 16 400 c25.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t26 : st 416 = c26.1 := st_next 16 400 c25.1 t25 c26.1 c26.2
set_option maxRecDepth 1000000 in
def c27 : {s : S3 // s = iterF 16 416 c26.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t27 : st 432 = c27.1 := st_next 16 416 c26.1 t26 c27.1 c27.2
set_option maxRecDepth 1000000 in
def c28 : {s : S3 // s = iterF 16 432 c27.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t28 : st 448 = c28.1 := st_next 16 432 c27.1 t27 c28.1 c28.2
set_option maxRecDepth 1000000 in
def c29 : {s : S3 // s = iterF 16 448 c28.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t29 : st 464 = c29.1 := st_next 16 448 c28.1 t28 c29.1 c29.2
set_option maxRecDepth 1000000 in
def c30 : {s : S3 // s = iterF 16 464 c29.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t30 : st 480 = c30.1 := st_next 16 464 c29.1 t29 c30.1 c30.2
set_option maxRecDepth 1000000 in
def c31 : {s : S3 // s = iterF 16 480 c30.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t31 : st 496 = c31.1 := st_next 16 480 c30.1 t30 c31.1 c31.2
set_option maxRecDepth 1000000 in
def c32 : {s : S3 // s = iterF 16 496 c31.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t32 : st 512 = c32.1 := st_next 16 496 c31.1 t31 c32.1 c32.2
set_option maxRecDepth 1000000 in
def c33 : {s : S3 // s = iterF 16 512 c32.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t33 : st 528 = c33.1 := st_next 16 512 c32.1 t32 c33.1 c33.2
set_option maxRecDepth 1000000 in
def c34 : {s : S3 // s = iterF 16 528 c33.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t34 : st 544 = c34.1 := st_next 16 528 c33.1 t33 c34.1 c34.2
set_option maxRecDepth 1000000 in
def c35 : {s : S3 // s = iterF 16 544 c34.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t35 : st 560 = c35.1 := st_next 16 544 c34.1 t34 c35.1 c35.2
set_option maxRecDepth 1000000 in
def c36 : {s : S3 // s = iterF 16 560 c35.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t36 : st 576 = c36.1 := st_next 16 560 c35.1 t35 c36.1 c36.2
set_option maxRecDepth 1000000 in
def c37 : {s : S3 // s = iterF 16 576 c36.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t37 : st 592 = c37.1 := st_next 16 576 c36.1 t36 c37.1 c37.2
set_option maxRecDepth 1000000 in
def c38 : {s : S3 // s = iterF 16 592 c37.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t38 : st 608 = c38.1 := st_next 16 592 c37.1 t37 c38.1 c38.2
set_option maxRecDepth 1000000 in
def c39 : {s : S3 // s = iterF 16 608 c38.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t39 : st 624 = c39.1 := st_next 16 608 c38.1 t38 c39.1 c39.2
set_option maxRecDepth 1000000 in
def c40 : {s : S3 // s = iterF 16 624 c39.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t40 : st 640 = c40.1 := st_next 16 624 c39.1 t39 c40.1 c40.2
set_option maxRecDepth 1000000 in
def c41 : {s : S3 // s = iterF 16 640 c40.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t41 : st 656 = c41.1 := st_next 16 640 c40.1 t40 c41.1 c41.2
set_option maxRecDepth 1000000 in
def c42 : {s : S3 // s = iterF 16 656 c41.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t42 : st 672 = c42.1 := st_next 16 656 c41.1 t41 c42.1 c42.2
set_option maxRecDepth 1000000 in
def c43 : {s : S3 // s = iterF 16 672 c42.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t43 : st 688 = c43.1 := st_next 16 672 c42.1 t42 c43.1 c43.2
set_option maxRecDepth 1000000 in
def c44 : {s : S3 // s = iterF 16 688 c43.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t44 : st 704 = c44.1 := st_next 16 688 c43.1 t43 c44.1 c44.2
set_option maxRecDepth 1000000 in
def c45 : {s : S3 // s = iterF 16 704 c44.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t45 : st 720 = c45.1 := st_next 16 704 c44.1 t44 c45.1 c45.2
set_option maxRecDepth 1000000 in
def c46 : {s : S3 // s = iterF 16 720 c45.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t46 : st 736 = c46.1 := st_next 16 720 c45.1 t45 c46.1 c46.2
set_option maxRecDepth 1000000 in
def c47 : {s : S3 // s = iterF 16 736 c46.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t47 : st 752 = c47.1 := st_next 16 736 c46.1 t46 c47.1 c47.2
set_option maxRecDepth 1000000 in
def c48 : {s : S3 // s = iterF 16 752 c47.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t48 : st 768 = c48.1 := st_next 16 752 c47.1 t47 c48.1 c48.2
set_option maxRecDepth 1000000 in
def c49 : {s : S3 // s = iterF 16 768 c48.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t49 : st 784 = c49.1 := st_next 16 768 c48.1 t48 c49.1 c49.2
set_option maxRecDepth 1000000 in
def c50 : {s : S3 // s = iterF 16 784 c49.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t50 : st 800 = c50.1 := st_next 16 784 c49.1 t49 c50.1 c50.2
set_option maxRecDepth 1000000 in
def c51 : {s : S3 // s = iterF 16 800 c50.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t51 : st 816 = c51.1 := st_next 16 800 c50.1 t50 c51.1 c51.2
set_option maxRecDepth 1000000 in
def c52 : {s : S3 // s = iterF 16 816 c51.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t52 : st 832 = c52.1 := st_next 16 816 c51.1 t51 c52.1 c52.2
set_option maxRecDepth 1000000 in
def c53 : {s : S3 // s = iterF 16 832 c52.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t53 : st 848 = c53.1 := st_next 16 832 c52.1 t52 c53.1 c53.2
set_option maxRecDepth 1000000 in
def c54 : {s : S3 // s = iterF 16 848 c53.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t54 : st 864 = c54.1 := st_next 16 848 c53.1 t53 c54.1 c54.2
set_option maxRecDepth 1000000 in
def c55 : {s : S3 // s = iterF 16 864 c54.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t55 : st 880 = c55.1 := st_next 16 864 c54.1 t54 c55.1 c55.2
set_option maxRecDepth 1000000 in
def c56 : {s : S3 // s = iterF 16 880 c55.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t56 : st 896 = c56.1 := st_next 16 880 c55.1 t55 c56.1 c56.2
set_option maxRecDepth 1000000 in
def c57 : {s : S3 // s = iterF 16 896 c56.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t57 : st 912 = c57.1 := st_next 16 896 c56.1 t56 c57.1 c57.2
set_option maxRecDepth 1000000 in
def c58 : {s : S3 // s = iterF 16 912 c57.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t58 : st 928 = c58.1 := st_next 16 912 c57.1 t57 c58.1 c58.2
set_option maxRecDepth 1000000 in
def c59 : {s : S3 // s = iterF 16 928 c58.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t59 : st 944 = c59.1 := st_next 16 928 c58.1 t58 c59.1 c59.2
set_option maxRecDepth 1000000 in
def c60 : {s : S3 // s = iterF 16 944 c59.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t60 : st 960 = c60.1 := st_next 16 944 c59.1 t59 c60.1 c60.2
set_option maxRecDepth 1000000 in
def c61 : {s : S3 // s = iterF 16 960 c60.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t61 : st 976 = c61.1 := st_next 16 960 c60.1 t60 c61.1 c61.2
set_option maxRecDepth 1000000 in
def c62 : {s : S3 // s = iterF 16 976 c61.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t62 : st 992 = c62.1 := st_next 16 976 c61.1 t61 c62.1 c62.2
set_option maxRecDepth 1000000 in
def c63 : {s : S3 // s = iterF 16 992 c62.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t63 : st 1008 = c63.1 := st_next 16 992 c62.1 t62 c63.1 c63.2
set_option maxRecDepth 1000000 in
def c64 : {s : S3 // s = iterF 16 1008 c63.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t64 : st 1024 = c64.1 := st_next 16 1008 c63.1 t63 c64.1 c64.2
set_option maxRecDepth 1000000 in
def c65 : {s : S3 // s = iterF 16 1024 c64.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t65 : st 1040 = c65.1 := st_next 16 1024 c64.1 t64 c65.1 c65.2
set_option maxRecDepth 1000000 in
def c66 : {s : S3 // s = iterF 16 1040 c65.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t66 : st 1056 = c66.1 := st_next 16 1040 c65.1 t65 c66.1 c66.2
set_option maxRecDepth 1000000 in
def c67 : {s : S3 // s = iterF 16 1056 c66.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t67 : st 1072 = c67.1 := st_next 16 1056 c66.1 t66 c67.1 c67.2
set_option maxRecDepth 1000000 in
def c68 : {s : S3 // s = iterF 16 1072 c67.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t68 : st 1088 = c68.1 := st_next 16 1072 c67.1 t67 c68.1 c68.2
set_option maxRecDepth 1000000 in
def c69 : {s : S3 // s = iterF 16 1088 c68.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t69 : st 1104 = c69.1 := st_next 16 1088 c68.1 t68 c69.1 c69.2
set_option maxRecDepth 1000000 in
def c70 : {s : S3 // s = iterF 16 1104 c69.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t70 : st 1120 = c70.1 := st_next 16 1104 c69.1 t69 c70.1 c70.2
set_option maxRecDepth 1000000 in
def c71 : {s : S3 // s = iterF 16 1120 c70.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t71 : st 1136 = c71.1 := st_next 16 1120 c70.1 t70 c71.1 c71.2
set_option maxRecDepth 1000000 in
def c72 : {s : S3 // s = iterF 16 1136 c71.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t72 : st 1152 = c72.1 := st_next 16 1136 c71.1 t71 c72.1 c72.2
set_option maxRecDepth 1000000 in
def c73 : {s : S3 // s = iterF 16 1152 c72.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t73 : st 1168 = c73.1 := st_next 16 1152 c72.1 t72 c73.1 c73.2
set_option maxRecDepth 1000000 in
def c74 : {s : S3 // s = iterF 16 1168 c73.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t74 : st 1184 = c74.1 := st_next 16 1168 c73.1 t73 c74.1 c74.2
set_option maxRecDepth 1000000 in
def c75 : {s : S3 // s = iterF 16 1184 c74.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t75 : st 1200 = c75.1 := st_next 16 1184 c74.1 t74 c75.1 c75.2
set_option maxRecDepth 1000000 in
def c76 : {s : S3 // s = iterF 16 1200 c75.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t76 : st 1216 = c76.1 := st_next 16 1200 c75.1 t75 c76.1 c76.2
set_option maxRecDepth 1000000 in
def c77 : {s : S3 // s = iterF 16 1216 c76.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t77 : st 1232 = c77.1 := st_next 16 1216 c76.1 t76 c77.1 c77.2
set_option maxRecDepth 1000000 in
def c78 : {s : S3 // s = iterF 16 1232 c77.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t78 : st 1248 = c78.1 := st_next 16 1232 c77.1 t77 c78.1 c78.2
set_option maxRecDepth 1000000 in
def c79 : {s : S3 // s = iterF 16 1248 c78.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t79 : st 1264 = c79.1 := st_next 16 1248 c78.1 t78 c79.1 c79.2
set_option maxRecDepth 1000000 in
def c80 : {s : S3 // s = iterF 16 1264 c79.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t80 : st 1280 = c80.1 := st_next 16 1264 c79.1 t79 c80.1 c80.2
set_option maxRecDepth 1000000 in
def c81 : {s : S3 // s = iterF 16 1280 c80.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t81 : st 1296 = c81.1 := st_next 16 1280 c80.1 t80 c81.1 c81.2
set_option maxRecDepth 1000000 in
def c82 : {s : S3 // s = iterF 16 1296 c81.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t82 : st 1312 = c82.1 := st_next 16 1296 c81.1 t81 c82.1 c82.2
set_option maxRecDepth 1000000 in
def c83 : {s : S3 // s = iterF 16 1312 c82.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t83 : st 1328 = c83.1 := st_next 16 1312 c82.1 t82 c83.1 c83.2
set_option maxRecDepth 1000000 in
def c84 : {s : S3 // s = iterF 16 1328 c83.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t84 : st 1344 = c84.1 := st_next 16 1328 c83.1 t83 c84.1 c84.2
set_option maxRecDepth 1000000 in
def c85 : {s : S3 // s = iterF 16 1344 c84.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t85 : st 1360 = c85.1 := st_next 16 1344 c84.1 t84 c85.1 c85.2
set_option maxRecDepth 1000000 in
def c86 : {s : S3 // s = iterF 16 1360 c85.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t86 : st 1376 = c86.1 := st_next 16 1360 c85.1 t85 c86.1 c86.2
set_option maxRecDepth 1000000 in
def c87 : {s : S3 // s = iterF 16 1376 c86.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t87 : st 1392 = c87.1 := st_next 16 1376 c86.1 t86 c87.1 c87.2
set_option maxRecDepth 1000000 in
def c88 : {s : S3 // s = iterF 16 1392 c87.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t88 : st 1408 = c88.1 := st_next 16 1392 c87.1 t87 c88.1 c88.2
set_option maxRecDepth 1000000 in
def c89 : {s : S3 // s = iterF 16 1408 c88.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t89 : st 1424 = c89.1 := st_next 16 1408 c88.1 t88 c89.1 c89.2
set_option maxRecDepth 1000000 in
def c90 : {s : S3 // s = iterF 16 1424 c89.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t90 : st 1440 = c90.1 := st_next 16 1424 c89.1 t89 c90.1 c90.2
set_option maxRecDepth 1000000 in
def c91 : {s : S3 // s = iterF 16 1440 c90.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t91 : st 1456 = c91.1 := st_next 16 1440 c90.1 t90 c91.1 c91.2
set_option maxRecDepth 1000000 in
def c92 : {s : S3 // s = iterF 16 1456 c91.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t92 : st 1472 = c92.1 := st_next 16 1456 c91.1 t91 c92.1 c92.2
set_option maxRecDepth 1000000 in
def c93 : {s : S3 // s = iterF 16 1472 c92.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t93 : st 1488 = c93.1 := st_next 16 1472 c92.1 t92 c93.1 c93.2
set_option maxRecDepth 1000000 in
def c94 : {s : S3 // s = iterF 16 1488 c93.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t94 : st 1504 = c94.1 := st_next 16 1488 c93.1 t93 c94.1 c94.2
set_option maxRecDepth 1000000 in
def c95 : {s : S3 // s = iterF 16 1504 c94.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t95 : st 1520 = c95.1 := st_next 16 1504 c94.1 t94 c95.1 c95.2
set_option maxRecDepth 1000000 in
def c96 : {s : S3 // s = iterF 16 1520 c95.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t96 : st 1536 = c96.1 := st_next 16 1520 c95.1 t95 c96.1 c96.2
set_option maxRecDepth 1000000 in
def c97 : {s : S3 // s = iterF 16 1536 c96.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t97 : st 1552 = c97.1 := st_next 16 1536 c96.1 t96 c97.1 c97.2
set_option maxRecDepth 1000000 in
def c98 : {s : S3 // s = iterF 16 1552 c97.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t98 : st 1568 = c98.1 := st_next 16 1552 c97.1 t97 c98.1 c98.2
set_option maxRecDepth 1000000 in
def c99 : {s : S3 // s = iterF 16 1568 c98.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t99 : st 1584 = c99.1 := st_next 16 1568 c98.1 t98 c99.1 c99.2
set_option maxRecDepth 1000000 in
def c100 : {s : S3 // s = iterF 16 1584 c99.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t100 : st 1600 = c100.1 := st_next 16 1584 c99.1 t99 c100.1 c100.2
set_option maxRecDepth 1000000 in
def c101 : {s : S3 // s = iterF 16 1600 c100.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t101 : st 1616 = c101.1 := st_next 16 1600 c100.1 t100 c101.1 c101.2
set_option maxRecDepth 1000000 in
def c102 : {s : S3 // s = iterF 16 1616 c101.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t102 : st 1632 = c102.1 := st_next 16 1616 c101.1 t101 c102.1 c102.2
set_option maxRecDepth 1000000 in
def c103 : {s : S3 // s = iterF 16 1632 c102.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t103 : st 1648 = c103.1 := st_next 16 1632 c102.1 t102 c103.1 c103.2
set_option maxRecDepth 1000000 in
def c104 : {s : S3 // s = iterF 16 1648 c103.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t104 : st 1664 = c104.1 := st_next 16 1648 c103.1 t103 c104.1 c104.2
set_option maxRecDepth 1000000 in
def c105 : {s : S3 // s = iterF 16 1664 c104.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t105 : st 1680 = c105.1 := st_next 16 1664 c104.1 t104 c105.1 c105.2
set_option maxRecDepth 1000000 in
def c106 : {s : S3 // s = iterF 16 1680 c105.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t106 : st 1696 = c106.1 := st_next 16 1680 c105.1 t105 c106.1 c106.2
set_option maxRecDepth 1000000 in
def c107 : {s : S3 // s = iterF 16 1696 c106.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t107 : st 1712 = c107.1 := st_next 16 1696 c106.1 t106 c107.1 c107.2
set_option maxRecDepth 1000000 in
def c108 : {s : S3 // s = iterF 16 1712 c107.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t108 : st 1728 = c108.1 := st_next 16 1712 c107.1 t107 c108.1 c108.2
set_option maxRecDepth 1000000 in
def c109 : {s : S3 // s = iterF 16 1728 c108.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t109 : st 1744 = c109.1 := st_next 16 1728 c108.1 t108 c109.1 c109.2
set_option maxRecDepth 1000000 in
def c110 : {s : S3 // s = iterF 16 1744 c109.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t110 : st 1760 = c110.1 := st_next 16 1744 c109.1 t109 c110.1 c110.2
set_option maxRecDepth 1000000 in
def c111 : {s : S3 // s = iterF 16 1760 c110.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t111 : st 1776 = c111.1 := st_next 16 1760 c110.1 t110 c111.1 c111.2
set_option maxRecDepth 1000000 in
def c112 : {s : S3 // s = iterF 16 1776 c111.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t112 : st 1792 = c112.1 := st_next 16 1776 c111.1 t111 c112.1 c112.2
set_option maxRecDepth 1000000 in
def c113 : {s : S3 // s = iterF 16 1792 c112.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t113 : st 1808 = c113.1 := st_next 16 1792 c112.1 t112 c113.1 c113.2
set_option maxRecDepth 1000000 in
def c114 : {s : S3 // s = iterF 16 1808 c113.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t114 : st 1824 = c114.1 := st_next 16 1808 c113.1 t113 c114.1 c114.2
set_option maxRecDepth 1000000 in
def c115 : {s : S3 // s = iterF 16 1824 c114.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t115 : st 1840 = c115.1 := st_next 16 1824 c114.1 t114 c115.1 c115.2
set_option maxRecDepth 1000000 in
def c116 : {s : S3 // s = iterF 16 1840 c115.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t116 : st 1856 = c116.1 := st_next 16 1840 c115.1 t115 c116.1 c116.2
set_option maxRecDepth 1000000 in
def c117 : {s : S3 // s = iterF 16 1856 c116.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t117 : st 1872 = c117.1 := st_next 16 1856 c116.1 t116 c117.1 c117.2
set_option maxRecDepth 1000000 in
def c118 : {s : S3 // s = iterF 16 1872 c117.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t118 : st 1888 = c118.1 := st_next 16 1872 c117.1 t117 c118.1 c118.2
set_option maxRecDepth 1000000 in
def c119 : {s : S3 // s = iterF 16 1888 c118.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t119 : st 1904 = c119.1 := st_next 16 1888 c118.1 t118 c119.1 c119.2
set_option maxRecDepth 1000000 in
def c120 : {s : S3 // s = iterF 16 1904 c119.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t120 : st 1920 = c120.1 := st_next 16 1904 c119.1 t119 c120.1 c120.2
set_option maxRecDepth 1000000 in
def c121 : {s : S3 // s = iterF 16 1920 c120.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t121 : st 1936 = c121.1 := st_next 16 1920 c120.1 t120 c121.1 c121.2
set_option maxRecDepth 1000000 in
def c122 : {s : S3 // s = iterF 16 1936 c121.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t122 : st 1952 = c122.1 := st_next 16 1936 c121.1 t121 c122.1 c122.2
set_option maxRecDepth 1000000 in
def c123 : {s : S3 // s = iterF 16 1952 c122.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t123 : st 1968 = c123.1 := st_next 16 1952 c122.1 t122 c123.1 c123.2
set_option maxRecDepth 1000000 in
def c124 : {s : S3 // s = iterF 16 1968 c123.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t124 : st 1984 = c124.1 := st_next 16 1968 c123.1 t123 c124.1 c124.2
set_option maxRecDepth 1000000 in
def c125 : {s : S3 // s = iterF 16 1984 c124.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t125 : st 2000 = c125.1 := st_next 16 1984 c124.1 t124 c125.1 c125.2
set_option maxRecDepth 1000000 in
def c126 : {s : S3 // s = iterF 16 2000 c125.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t126 : st 2016 = c126.1 := st_next 16 2000 c125.1 t125 c126.1 c126.2
set_option maxRecDepth 1000000 in
def c127 : {s : S3 // s = iterF 16 2016 c126.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t127 : st 2032 = c127.1 := st_next 16 2016 c126.1 t126 c127.1 c127.2
set_option maxRecDepth 1000000 in
def c128 : {s : S3 // s = iterF 16 2032 c127.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t128 : st 2048 = c128.1 := st_next 16 2032 c127.1 t127 c128.1 c128.2
set_option maxRecDepth 1000000 in
def c129 : {s : S3 // s = iterF 16 2048 c128.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t129 : st 2064 = c129.1 := st_next 16 2048 c128.1 t128 c129.1 c129.2
set_option maxRecDepth 1000000 in
def c130 : {s : S3 // s = iterF 16 2064 c129.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t130 : st 2080 = c130.1 := st_next 16 2064 c129.1 t129 c130.1 c130.2
set_option maxRecDepth 1000000 in
def c131 : {s : S3 // s = iterF 16 2080 c130.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t131 : st 2096 = c131.1 := st_next 16 2080 c130.1 t130 c131.1 c131.2
set_option maxRecDepth 1000000 in
def c132 : {s : S3 // s = iterF 16 2096 c131.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t132 : st 2112 = c132.1 := st_next 16 2096 c131.1 t131 c132.1 c132.2
set_option maxRecDepth 1000000 in
def c133 : {s : S3 // s = iterF 16 2112 c132.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t133 : st 2128 = c133.1 := st_next 16 2112 c132.1 t132 c133.1 c133.2
set_option maxRecDepth 1000000 in
def c134 : {s : S3 // s = iterF 16 2128 c133.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t134 : st 2144 = c134.1 := st_next 16 2128 c133.1 t133 c134.1 c134.2
set_option maxRecDepth 1000000 in
def c135 : {s : S3 // s = iterF 16 2144 c134.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t135 : st 2160 = c135.1 := st_next 16 2144 c134.1 t134 c135.1 c135.2
set_option maxRecDepth 1000000 in
def c136 : {s : S3 // s = iterF 16 2160 c135.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t136 : st 2176 = c136.1 := st_next 16 2160 c135.1 t135 c136.1 c136.2
set_option maxRecDepth 1000000 in
def c137 : {s : S3 // s = iterF 16 2176 c136.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t137 : st 2192 = c137.1 := st_next 16 2176 c136.1 t136 c137.1 c137.2
set_option maxRecDepth 1000000 in
def c138 : {s : S3 // s = iterF 16 2192 c137.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t138 : st 2208 = c138.1 := st_next 16 2192 c137.1 t137 c138.1 c138.2
set_option maxRecDepth 1000000 in
def c139 : {s : S3 // s = iterF 16 2208 c138.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t139 : st 2224 = c139.1 := st_next 16 2208 c138.1 t138 c139.1 c139.2
set_option maxRecDepth 1000000 in
def c140 : {s : S3 // s = iterF 16 2224 c139.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t140 : st 2240 = c140.1 := st_next 16 2224 c139.1 t139 c140.1 c140.2
set_option maxRecDepth 1000000 in
def c141 : {s : S3 // s = iterF 16 2240 c140.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t141 : st 2256 = c141.1 := st_next 16 2240 c140.1 t140 c141.1 c141.2
set_option maxRecDepth 1000000 in
def c142 : {s : S3 // s = iterF 16 2256 c141.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t142 : st 2272 = c142.1 := st_next 16 2256 c141.1 t141 c142.1 c142.2
set_option maxRecDepth 1000000 in
def c143 : {s : S3 // s = iterF 16 2272 c142.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t143 : st 2288 = c143.1 := st_next 16 2272 c142.1 t142 c143.1 c143.2
set_option maxRecDepth 1000000 in
def c144 : {s : S3 // s = iterF 16 2288 c143.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t144 : st 2304 = c144.1 := st_next 16 2288 c143.1 t143 c144.1 c144.2
set_option maxRecDepth 1000000 in
def c145 : {s : S3 // s = iterF 16 2304 c144.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t145 : st 2320 = c145.1 := st_next 16 2304 c144.1 t144 c145.1 c145.2
set_option maxRecDepth 1000000 in
def c146 : {s : S3 // s = iterF 16 2320 c145.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t146 : st 2336 = c146.1 := st_next 16 2320 c145.1 t145 c146.1 c146.2
set_option maxRecDepth 1000000 in
def c147 : {s : S3 // s = iterF 16 2336 c146.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t147 : st 2352 = c147.1 := st_next 16 2336 c146.1 t146 c147.1 c147.2
set_option maxRecDepth 1000000 in
def c148 : {s : S3 // s = iterF 16 2352 c147.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t148 : st 2368 = c148.1 := st_next 16 2352 c147.1 t147 c148.1 c148.2
set_option maxRecDepth 1000000 in
def c149 : {s : S3 // s = iterF 16 2368 c148.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t149 : st 2384 = c149.1 := st_next 16 2368 c148.1 t148 c149.1 c149.2
set_option maxRecDepth 1000000 in
def c150 : {s : S3 // s = iterF 16 2384 c149.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t150 : st 2400 = c150.1 := st_next 16 2384 c149.1 t149 c150.1 c150.2
set_option maxRecDepth 1000000 in
def c151 : {s : S3 // s = iterF 16 2400 c150.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t151 : st 2416 = c151.1 := st_next 16 2400 c150.1 t150 c151.1 c151.2
set_option maxRecDepth 1000000 in
def c152 : {s : S3 // s = iterF 16 2416 c151.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t152 : st 2432 = c152.1 := st_next 16 2416 c151.1 t151 c152.1 c152.2
set_option maxRecDepth 1000000 in
def c153 : {s : S3 // s = iterF 16 2432 c152.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t153 : st 2448 = c153.1 := st_next 16 2432 c152.1 t152 c153.1 c153.2
set_option maxRecDepth 1000000 in
def c154 : {s : S3 // s = iterF 16 2448 c153.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t154 : st 2464 = c154.1 := st_next 16 2448 c153.1 t153 c154.1 c154.2
set_option maxRecDepth 1000000 in
def c155 : {s : S3 // s = iterF 16 2464 c154.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t155 : st 2480 = c155.1 := st_next 16 2464 c154.1 t154 c155.1 c155.2
set_option maxRecDepth 1000000 in
def c156 : {s : S3 // s = iterF 16 2480 c155.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t156 : st 2496 = c156.1 := st_next 16 2480 c155.1 t155 c156.1 c156.2
set_option maxRecDepth 1000000 in
def c157 : {s : S3 // s = iterF 16 2496 c156.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t157 : st 2512 = c157.1 := st_next 16 2496 c156.1 t156 c157.1 c157.2
set_option maxRecDepth 1000000 in
def c158 : {s : S3 // s = iterF 16 2512 c157.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t158 : st 2528 = c158.1 := st_next 16 2512 c157.1 t157 c158.1 c158.2
set_option maxRecDepth 1000000 in
def c159 : {s : S3 // s = iterF 16 2528 c158.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t159 : st 2544 = c159.1 := st_next 16 2528 c158.1 t158 c159.1 c159.2
set_option maxRecDepth 1000000 in
def c160 : {s : S3 // s = iterF 16 2544 c159.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t160 : st 2560 = c160.1 := st_next 16 2544 c159.1 t159 c160.1 c160.2
set_option maxRecDepth 1000000 in
def c161 : {s : S3 // s = iterF 16 2560 c160.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t161 : st 2576 = c161.1 := st_next 16 2560 c160.1 t160 c161.1 c161.2
set_option maxRecDepth 1000000 in
def c162 : {s : S3 // s = iterF 16 2576 c161.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t162 : st 2592 = c162.1 := st_next 16 2576 c161.1 t161 c162.1 c162.2
set_option maxRecDepth 1000000 in
def c163 : {s : S3 // s = iterF 16 2592 c162.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t163 : st 2608 = c163.1 := st_next 16 2592 c162.1 t162 c163.1 c163.2
set_option maxRecDepth 1000000 in
def c164 : {s : S3 // s = iterF 16 2608 c163.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t164 : st 2624 = c164.1 := st_next 16 2608 c163.1 t163 c164.1 c164.2
set_option maxRecDepth 1000000 in
def c165 : {s : S3 // s = iterF 16 2624 c164.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t165 : st 2640 = c165.1 := st_next 16 2624 c164.1 t164 c165.1 c165.2
set_option maxRecDepth 1000000 in
def c166 : {s : S3 // s = iterF 16 2640 c165.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t166 : st 2656 = c166.1 := st_next 16 2640 c165.1 t165 c166.1 c166.2
set_option maxRecDepth 1000000 in
def c167 : {s : S3 // s = iterF 16 2656 c166.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t167 : st 2672 = c167.1 := st_next 16 2656 c166.1 t166 c167.1 c167.2
set_option maxRecDepth 1000000 in
def c168 : {s : S3 // s = iterF 16 2672 c167.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t168 : st 2688 = c168.1 := st_next 16 2672 c167.1 t167 c168.1 c168.2
set_option maxRecDepth 1000000 in
def c169 : {s : S3 // s = iterF 16 2688 c168.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t169 : st 2704 = c169.1 := st_next 16 2688 c168.1 t168 c169.1 c169.2
set_option maxRecDepth 1000000 in
def c170 : {s : S3 // s = iterF 16 2704 c169.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t170 : st 2720 = c170.1 := st_next 16 2704 c169.1 t169 c170.1 c170.2
set_option maxRecDepth 1000000 in
def c171 : {s : S3 // s = iterF 16 2720 c170.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t171 : st 2736 = c171.1 := st_next 16 2720 c170.1 t170 c171.1 c171.2
set_option maxRecDepth 1000000 in
def c172 : {s : S3 // s = iterF 16 2736 c171.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t172 : st 2752 = c172.1 := st_next 16 2736 c171.1 t171 c172.1 c172.2
set_option maxRecDepth 1000000 in
def c173 : {s : S3 // s = iterF 16 2752 c172.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t173 : st 2768 = c173.1 := st_next 16 2752 c172.1 t172 c173.1 c173.2
set_option maxRecDepth 1000000 in
def c174 : {s : S3 // s = iterF 16 2768 c173.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t174 : st 2784 = c174.1 := st_next 16 2768 c173.1 t173 c174.1 c174.2
set_option maxRecDepth 1000000 in
def c175 : {s : S3 // s = iterF 16 2784 c174.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t175 : st 2800 = c175.1 := st_next 16 2784 c174.1 t174 c175.1 c175.2
set_option maxRecDepth 1000000 in
def c176 : {s : S3 // s = iterF 16 2800 c175.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t176 : st 2816 = c176.1 := st_next 16 2800 c175.1 t175 c176.1 c176.2
set_option maxRecDepth 1000000 in
def c177 : {s : S3 // s = iterF 16 2816 c176.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t177 : st 2832 = c177.1 := st_next 16 2816 c176.1 t176 c177.1 c177.2
set_option maxRecDepth 1000000 in
def c178 : {s : S3 // s = iterF 16 2832 c177.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t178 : st 2848 = c178.1 := st_next 16 2832 c177.1 t177 c178.1 c178.2
set_option maxRecDepth 1000000 in
def c179 : {s : S3 // s = iterF 16 2848 c178.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t179 : st 2864 = c179.1 := st_next 16 2848 c178.1 t178 c179.1 c179.2
set_option maxRecDepth 1000000 in
def c180 : {s : S3 // s = iterF 16 2864 c179.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t180 : st 2880 = c180.1 := st_next 16 2864 c179.1 t179 c180.1 c180.2
set_option maxRecDepth 1000000 in
def c181 : {s : S3 // s = iterF 16 2880 c180.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t181 : st 2896 = c181.1 := st_next 16 2880 c180.1 t180 c181.1 c181.2
set_option maxRecDepth 1000000 in
def c182 : {s : S3 // s = iterF 16 2896 c181.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t182 : st 2912 = c182.1 := st_next 16 2896 c181.1 t181 c182.1 c182.2
set_option maxRecDepth 1000000 in
def c183 : {s : S3 // s = iterF 16 2912 c182.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t183 : st 2928 = c183.1 := st_next 16 2912 c182.1 t182 c183.1 c183.2
set_option maxRecDepth 1000000 in
def c184 : {s : S3 // s = iterF 16 2928 c183.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t184 : st 2944 = c184.1 := st_next 16 2928 c183.1 t183 c184.1 c184.2
set_option maxRecDepth 1000000 in
def c185 : {s : S3 // s = iterF 16 2944 c184.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t185 : st 2960 = c185.1 := st_next 16 2944 c184.1 t184 c185.1 c185.2
set_option maxRecDepth 1000000 in
def c186 : {s : S3 // s = iterF 16 2960 c185.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t186 : st 2976 = c186.1 := st_next 16 2960 c185.1 t185 c186.1 c186.2
set_option maxRecDepth 1000000 in
def c187 : {s : S3 // s = iterF 16 2976 c186.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t187 : st 2992 = c187.1 := st_next 16 2976 c186.1 t186 c187.1 c187.2
set_option maxRecDepth 1000000 in
def c188 : {s : S3 // s = iterF 16 2992 c187.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t188 : st 3008 = c188.1 := st_next 16 2992 c187.1 t187 c188.1 c188.2
set_option maxRecDepth 1000000 in
def c189 : {s : S3 // s = iterF 16 3008 c188.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t189 : st 3024 = c189.1 := st_next 16 3008 c188.1 t188 c189.1 c189.2
set_option maxRecDepth 1000000 in
def c190 : {s : S3 // s = iterF 16 3024 c189.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t190 : st 3040 = c190.1 := st_next 16 3024 c189.1 t189 c190.1 c190.2
set_option maxRecDepth 1000000 in
def c191 : {s : S3 // s = iterF 16 3040 c190.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t191 : st 3056 = c191.1 := st_next 16 3040 c190.1 t190 c191.1 c191.2
set_option maxRecDepth 1000000 in
def c192 : {s : S3 // s = iterF 16 3056 c191.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t192 : st 3072 = c192.1 := st_next 16 3056 c191.1 t191 c192.1 c192.2
set_option maxRecDepth 1000000 in
def c193 : {s : S3 // s = iterF 16 3072 c192.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t193 : st 3088 = c193.1 := st_next 16 3072 c192.1 t192 c193.1 c193.2
set_option maxRecDepth 1000000 in
def c194 : {s : S3 // s = iterF 16 3088 c193.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t194 : st 3104 = c194.1 := st_next 16 3088 c193.1 t193 c194.1 c194.2
set_option maxRecDepth 1000000 in
def c195 : {s : S3 // s = iterF 16 3104 c194.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t195 : st 3120 = c195.1 := st_next 16 3104 c194.1 t194 c195.1 c195.2
set_option maxRecDepth 1000000 in
def c196 : {s : S3 // s = iterF 16 3120 c195.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t196 : st 3136 = c196.1 := st_next 16 3120 c195.1 t195 c196.1 c196.2
set_option maxRecDepth 1000000 in
def c197 : {s : S3 // s = iterF 16 3136 c196.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t197 : st 3152 = c197.1 := st_next 16 3136 c196.1 t196 c197.1 c197.2
set_option maxRecDepth 1000000 in
def c198 : {s : S3 // s = iterF 16 3152 c197.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t198 : st 3168 = c198.1 := st_next 16 3152 c197.1 t197 c198.1 c198.2
set_option maxRecDepth 1000000 in
def c199 : {s : S3 // s = iterF 16 3168 c198.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t199 : st 3184 = c199.1 := st_next 16 3168 c198.1 t198 c199.1 c199.2
set_option maxRecDepth 1000000 in
def c200 : {s : S3 // s = iterF 16 3184 c199.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t200 : st 3200 = c200.1 := st_next 16 3184 c199.1 t199 c200.1 c200.2
set_option maxRecDepth 1000000 in
def c201 : {s : S3 // s = iterF 16 3200 c200.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t201 : st 3216 = c201.1 := st_next 16 3200 c200.1 t200 c201.1 c201.2
set_option maxRecDepth 1000000 in
def c202 : {s : S3 // s = iterF 16 3216 c201.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t202 : st 3232 = c202.1 := st_next 16 3216 c201.1 t201 c202.1 c202.2
set_option maxRecDepth 1000000 in
def c203 : {s : S3 // s = iterF 16 3232 c202.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t203 : st 3248 = c203.1 := st_next 16 3232 c202.1 t202 c203.1 c203.2
set_option maxRecDepth 1000000 in
def c204 : {s : S3 // s = iterF 16 3248 c203.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t204 : st 3264 = c204.1 := st_next 16 3248 c203.1 t203 c204.1 c204.2
set_option maxRecDepth 1000000 in
def c205 : {s : S3 // s = iterF 16 3264 c204.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t205 : st 3280 = c205.1 := st_next 16 3264 c204.1 t204 c205.1 c205.2
set_option maxRecDepth 1000000 in
def c206 : {s : S3 // s = iterF 16 3280 c205.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t206 : st 3296 = c206.1 := st_next 16 3280 c205.1 t205 c206.1 c206.2
set_option maxRecDepth 1000000 in
def c207 : {s : S3 // s = iterF 16 3296 c206.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t207 : st 3312 = c207.1 := st_next 16 3296 c206.1 t206 c207.1 c207.2
set_option maxRecDepth 1000000 in
def c208 : {s : S3 // s = iterF 16 3312 c207.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t208 : st 3328 = c208.1 := st_next 16 3312 c207.1 t207 c208.1 c208.2
set_option maxRecDepth 1000000 in
def c209 : {s : S3 // s = iterF 16 3328 c208.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t209 : st 3344 = c209.1 := st_next 16 3328 c208.1 t208 c209.1 c209.2
set_option maxRecDepth 1000000 in
def c210 : {s : S3 // s = iterF 16 3344 c209.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t210 : st 3360 = c210.1 := st_next 16 3344 c209.1 t209 c210.1 c210.2
set_option maxRecDepth 1000000 in
def c211 : {s : S3 // s = iterF 16 3360 c210.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t211 : st 3376 = c211.1 := st_next 16 3360 c210.1 t210 c211.1 c211.2
set_option maxRecDepth 1000000 in
def c212 : {s : S3 // s = iterF 16 3376 c211.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t212 : st 3392 = c212.1 := st_next 16 3376 c211.1 t211 c212.1 c212.2
set_option maxRecDepth 1000000 in
def c213 : {s : S3 // s = iterF 16 3392 c212.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t213 : st 3408 = c213.1 := st_next 16 3392 c212.1 t212 c213.1 c213.2
set_option maxRecDepth 1000000 in
def c214 : {s : S3 // s = iterF 16 3408 c213.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t214 : st 3424 = c214.1 := st_next 16 3408 c213.1 t213 c214.1 c214.2
set_option maxRecDepth 1000000 in
def c215 : {s : S3 // s = iterF 16 3424 c214.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t215 : st 3440 = c215.1 := st_next 16 3424 c214.1 t214 c215.1 c215.2
set_option maxRecDepth 1000000 in
def c216 : {s : S3 // s = iterF 16 3440 c215.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t216 : st 3456 = c216.1 := st_next 16 3440 c215.1 t215 c216.1 c216.2
set_option maxRecDepth 1000000 in
def c217 : {s : S3 // s = iterF 16 3456 c216.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t217 : st 3472 = c217.1 := st_next 16 3456 c216.1 t216 c217.1 c217.2
set_option maxRecDepth 1000000 in
def c218 : {s : S3 // s = iterF 16 3472 c217.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t218 : st 3488 = c218.1 := st_next 16 3472 c217.1 t217 c218.1 c218.2
set_option maxRecDepth 1000000 in
def c219 : {s : S3 // s = iterF 16 3488 c218.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t219 : st 3504 = c219.1 := st_next 16 3488 c218.1 t218 c219.1 c219.2
set_option maxRecDepth 1000000 in
def c220 : {s : S3 // s = iterF 16 3504 c219.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t220 : st 3520 = c220.1 := st_next 16 3504 c219.1 t219 c220.1 c220.2
set_option maxRecDepth 1000000 in
def c221 : {s : S3 // s = iterF 16 3520 c220.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t221 : st 3536 = c221.1 := st_next 16 3520 c220.1 t220 c221.1 c221.2
set_option maxRecDepth 1000000 in
def c222 : {s : S3 // s = iterF 16 3536 c221.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t222 : st 3552 = c222.1 := st_next 16 3536 c221.1 t221 c222.1 c222.2
set_option maxRecDepth 1000000 in
def c223 : {s : S3 // s = iterF 16 3552 c222.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t223 : st 3568 = c223.1 := st_next 16 3552 c222.1 t222 c223.1 c223.2
set_option maxRecDepth 1000000 in
def c224 : {s : S3 // s = iterF 16 3568 c223.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t224 : st 3584 = c224.1 := st_next 16 3568 c223.1 t223 c224.1 c224.2
set_option maxRecDepth 1000000 in
def c225 : {s : S3 // s = iterF 16 3584 c224.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t225 : st 3600 = c225.1 := st_next 16 3584 c224.1 t224 c225.1 c225.2
set_option maxRecDepth 1000000 in
def c226 : {s : S3 // s = iterF 16 3600 c225.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t226 : st 3616 = c226.1 := st_next 16 3600 c225.1 t225 c226.1 c226.2
set_option maxRecDepth 1000000 in
def c227 : {s : S3 // s = iterF 16 3616 c226.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t227 : st 3632 = c227.1 := st_next 16 3616 c226.1 t226 c227.1 c227.2
set_option maxRecDepth 1000000 in
def c228 : {s : S3 // s = iterF 16 3632 c227.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t228 : st 3648 = c228.1 := st_next 16 3632 c227.1 t227 c228.1 c228.2
set_option maxRecDepth 1000000 in
def c229 : {s : S3 // s = iterF 16 3648 c228.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t229 : st 3664 = c229.1 := st_next 16 3648 c228.1 t228 c229.1 c229.2
set_option maxRecDepth 1000000 in
def c230 : {s : S3 // s = iterF 16 3664 c229.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t230 : st 3680 = c230.1 := st_next 16 3664 c229.1 t229 c230.1 c230.2
set_option maxRecDepth 1000000 in
def c231 : {s : S3 // s = iterF 16 3680 c230.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t231 : st 3696 = c231.1 := st_next 16 3680 c230.1 t230 c231.1 c231.2
set_option maxRecDepth 1000000 in
def c232 : {s : S3 // s = iterF 16 3696 c231.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t232 : st 3712 = c232.1 := st_next 16 3696 c231.1 t231 c232.1 c232.2
set_option maxRecDepth 1000000 in
def c233 : {s : S3 // s = iterF 16 3712 c232.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t233 : st 3728 = c233.1 := st_next 16 3712 c232.1 t232 c233.1 c233.2
set_option maxRecDepth 1000000 in
def c234 : {s : S3 // s = iterF 16 3728 c233.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t234 : st 3744 = c234.1 := st_next 16 3728 c233.1 t233 c234.1 c234.2
set_option maxRecDepth 1000000 in
def c235 : {s : S3 // s = iterF 16 3744 c234.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t235 : st 3760 = c235.1 := st_next 16 3744 c234.1 t234 c235.1 c235.2
set_option maxRecDepth 1000000 in
def c236 : {s : S3 // s = iterF 16 3760 c235.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t236 : st 3776 = c236.1 := st_next 16 3760 c235.1 t235 c236.1 c236.2
set_option maxRecDepth 1000000 in
def c237 : {s : S3 // s = iterF 16 3776 c236.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t237 : st 3792 = c237.1 := st_next 16 3776 c236.1 t236 c237.1 c237.2
set_option maxRecDepth 1000000 in
def c238 : {s : S3 // s = iterF 16 3792 c237.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t238 : st 3808 = c238.1 := st_next 16 3792 c237.1 t237 c238.1 c238.2
set_option maxRecDepth 1000000 in
def c239 : {s : S3 // s = iterF 16 3808 c238.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t239 : st 3824 = c239.1 := st_next 16 3808 c238.1 t238 c239.1 c239.2
set_option maxRecDepth 1000000 in
def c240 : {s : S3 // s = iterF 16 3824 c239.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t240 : st 3840 = c240.1 := st_next 16 3824 c239.1 t239 c240.1 c240.2
set_option maxRecDepth 1000000 in
def c241 : {s : S3 // s = iterF 16 3840 c240.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t241 : st 3856 = c241.1 := st_next 16 3840 c240.1 t240 c241.1 c241.2
set_option maxRecDepth 1000000 in
def c242 : {s : S3 // s = iterF 16 3856 c241.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t242 : st 3872 = c242.1 := st_next 16 3856 c241.1 t241 c242.1 c242.2
set_option maxRecDepth 1000000 in
def c243 : {s : S3 // s = iterF 16 3872 c242.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t243 : st 3888 = c243.1 := st_next 16 3872 c242.1 t242 c243.1 c243.2
set_option maxRecDepth 1000000 in
def c244 : {s : S3 // s = iterF 16 3888 c243.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t244 : st 3904 = c244.1 := st_next 16 3888 c243.1 t243 c244.1 c244.2
set_option maxRecDepth 1000000 in
def c245 : {s : S3 // s = iterF 16 3904 c244.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t245 : st 3920 = c245.1 := st_next 16 3904 c244.1 t244 c245.1 c245.2
set_option maxRecDepth 1000000 in
def k0 : chA 16 0 ini c9.1 ∧ chB 16 0 ini c3.1 ∧ chC 16 0 ini c6.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k1 : chA 16 16 c1.1 c10.1 ∧ chB 16 16 c1.1 c4.1 ∧ chC 16 16 c1.1 c7.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k2 : chA 16 32 c2.1 c11.1 ∧ chB 16 32 c2.1 c5.1 ∧ chC 16 32 c2.1 c8.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k3 : chA 16 48 c3.1 c12.1 ∧ chB 16 48 c3.1 c6.1 ∧ chC 16 48 c3.1 c9.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k4 : chA 16 64 c4.1 c13.1 ∧ chB 16 64 c4.1 c7.1 ∧ chC 16 64 c4.1 c10.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k5 : chA 16 80 c5.1 c14.1 ∧ chB 16 80 c5.1 c8.1 ∧ chC 16 80 c5.1 c11.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k6 : chA 16 96 c6.1 c15.1 ∧ chB 16 96 c6.1 c9.1 ∧ chC 16 96 c6.1 c12.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k7 : chA 16 112 c7.1 c16.1 ∧ chB 16 112 c7.1 c10.1 ∧ chC 16 112 c7.1 c13.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k8 : chA 16 128 c8.1 c17.1 ∧ chB 16 128 c8.1 c11.1 ∧ chC 16 128 c8.1 c14.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k9 : chA 16 144 c9.1 c18.1 ∧ chB 16 144 c9.1 c12.1 ∧ chC 16 144 c9.1 c15.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k10 : chA 16 160 c10.1 c19.1 ∧ chB 16 160 c10.1 c13.1 ∧ chC 16 160 c10.1 c16.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k11 : chA 16 176 c11.1 c20.1 ∧ chB 16 176 c11.1 c14.1 ∧ chC 16 176 c11.1 c17.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k12 : chA 16 192 c12.1 c21.1 ∧ chB 16 192 c12.1 c15.1 ∧ chC 16 192 c12.1 c18.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k13 : chA 16 208 c13.1 c22.1 ∧ chB 16 208 c13.1 c16.1 ∧ chC 16 208 c13.1 c19.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k14 : chA 16 224 c14.1 c23.1 ∧ chB 16 224 c14.1 c17.1 ∧ chC 16 224 c14.1 c20.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k15 : chA 16 240 c15.1 c24.1 ∧ chB 16 240 c15.1 c18.1 ∧ chC 16 240 c15.1 c21.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k16 : chA 16 256 c16.1 c25.1 ∧ chB 16 256 c16.1 c19.1 ∧ chC 16 256 c16.1 c22.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k17 : chA 16 272 c17.1 c26.1 ∧ chB 16 272 c17.1 c20.1 ∧ chC 16 272 c17.1 c23.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k18 : chA 16 288 c18.1 c27.1 ∧ chB 16 288 c18.1 c21.1 ∧ chC 16 288 c18.1 c24.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k19 : chA 16 304 c19.1 c28.1 ∧ chB 16 304 c19.1 c22.1 ∧ chC 16 304 c19.1 c25.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k20 : chA 16 320 c20.1 c29.1 ∧ chB 16 320 c20.1 c23.1 ∧ chC 16 320 c20.1 c26.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k21 : chA 16 336 c21.1 c30.1 ∧ chB 16 336 c21.1 c24.1 ∧ chC 16 336 c21.1 c27.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k22 : chA 16 352 c22.1 c31.1 ∧ chB 16 352 c22.1 c25.1 ∧ chC 16 352 c22.1 c28.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k23 : chA 16 368 c23.1 c32.1 ∧ chB 16 368 c23.1 c26.1 ∧ chC 16 368 c23.1 c29.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k24 : chA 16 384 c24.1 c33.1 ∧ chB 16 384 c24.1 c27.1 ∧ chC 16 384 c24.1 c30.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k25 : chA 16 400 c25.1 c34.1 ∧ chB 16 400 c25.1 c28.1 ∧ chC 16 400 c25.1 c31.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k26 : chA 16 416 c26.1 c35.1 ∧ chB 16 416 c26.1 c29.1 ∧ chC 16 416 c26.1 c32.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k27 : chA 16 432 c27.1 c36.1 ∧ chB 16 432 c27.1 c30.1 ∧ chC 16 432 c27.1 c33.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k28 : chA 16 448 c28.1 c37.1 ∧ chB 16 448 c28.1 c31.1 ∧ chC 16 448 c28.1 c34.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k29 : chA 16 464 c29.1 c38.1 ∧ chB 16 464 c29.1 c32.1 ∧ chC 16 464 c29.1 c35.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k30 : chA 16 480 c30.1 c39.1 ∧ chB 16 480 c30.1 c33.1 ∧ chC 16 480 c30.1 c36.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k31 : chA 16 496 c31.1 c40.1 ∧ chB 16 496 c31.1 c34.1 ∧ chC 16 496 c31.1 c37.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k32 : chA 16 512 c32.1 c41.1 ∧ chB 16 512 c32.1 c35.1 ∧ chC 16 512 c32.1 c38.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k33 : chA 16 528 c33.1 c42.1 ∧ chB 16 528 c33.1 c36.1 ∧ chC 16 528 c33.1 c39.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k34 : chA 16 544 c34.1 c43.1 ∧ chB 16 544 c34.1 c37.1 ∧ chC 16 544 c34.1 c40.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k35 : chA 16 560 c35.1 c44.1 ∧ chB 16 560 c35.1 c38.1 ∧ chC 16 560 c35.1 c41.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k36 : chA 16 576 c36.1 c45.1 ∧ chB 16 576 c36.1 c39.1 ∧ chC 16 576 c36.1 c42.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k37 : chA 16 592 c37.1 c46.1 ∧ chB 16 592 c37.1 c40.1 ∧ chC 16 592 c37.1 c43.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k38 : chA 16 608 c38.1 c47.1 ∧ chB 16 608 c38.1 c41.1 ∧ chC 16 608 c38.1 c44.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k39 : chA 16 624 c39.1 c48.1 ∧ chB 16 624 c39.1 c42.1 ∧ chC 16 624 c39.1 c45.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k40 : chA 16 640 c40.1 c49.1 ∧ chB 16 640 c40.1 c43.1 ∧ chC 16 640 c40.1 c46.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k41 : chA 16 656 c41.1 c50.1 ∧ chB 16 656 c41.1 c44.1 ∧ chC 16 656 c41.1 c47.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k42 : chA 16 672 c42.1 c51.1 ∧ chB 16 672 c42.1 c45.1 ∧ chC 16 672 c42.1 c48.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k43 : chA 16 688 c43.1 c52.1 ∧ chB 16 688 c43.1 c46.1 ∧ chC 16 688 c43.1 c49.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k44 : chA 16 704 c44.1 c53.1 ∧ chB 16 704 c44.1 c47.1 ∧ chC 16 704 c44.1 c50.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k45 : chA 16 720 c45.1 c54.1 ∧ chB 16 720 c45.1 c48.1 ∧ chC 16 720 c45.1 c51.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k46 : chA 16 736 c46.1 c55.1 ∧ chB 16 736 c46.1 c49.1 ∧ chC 16 736 c46.1 c52.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k47 : chA 16 752 c47.1 c56.1 ∧ chB 16 752 c47.1 c50.1 ∧ chC 16 752 c47.1 c53.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k48 : chA 16 768 c48.1 c57.1 ∧ chB 16 768 c48.1 c51.1 ∧ chC 16 768 c48.1 c54.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k49 : chA 16 784 c49.1 c58.1 ∧ chB 16 784 c49.1 c52.1 ∧ chC 16 784 c49.1 c55.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k50 : chA 16 800 c50.1 c59.1 ∧ chB 16 800 c50.1 c53.1 ∧ chC 16 800 c50.1 c56.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k51 : chA 16 816 c51.1 c60.1 ∧ chB 16 816 c51.1 c54.1 ∧ chC 16 816 c51.1 c57.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k52 : chA 16 832 c52.1 c61.1 ∧ chB 16 832 c52.1 c55.1 ∧ chC 16 832 c52.1 c58.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k53 : chA 16 848 c53.1 c62.1 ∧ chB 16 848 c53.1 c56.1 ∧ chC 16 848 c53.1 c59.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k54 : chA 16 864 c54.1 c63.1 ∧ chB 16 864 c54.1 c57.1 ∧ chC 16 864 c54.1 c60.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k55 : chA 16 880 c55.1 c64.1 ∧ chB 16 880 c55.1 c58.1 ∧ chC 16 880 c55.1 c61.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k56 : chA 16 896 c56.1 c65.1 ∧ chB 16 896 c56.1 c59.1 ∧ chC 16 896 c56.1 c62.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k57 : chA 16 912 c57.1 c66.1 ∧ chB 16 912 c57.1 c60.1 ∧ chC 16 912 c57.1 c63.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k58 : chA 16 928 c58.1 c67.1 ∧ chB 16 928 c58.1 c61.1 ∧ chC 16 928 c58.1 c64.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k59 : chA 16 944 c59.1 c68.1 ∧ chB 16 944 c59.1 c62.1 ∧ chC 16 944 c59.1 c65.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k60 : chA 16 960 c60.1 c69.1 ∧ chB 16 960 c60.1 c63.1 ∧ chC 16 960 c60.1 c66.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k61 : chA 16 976 c61.1 c70.1 ∧ chB 16 976 c61.1 c64.1 ∧ chC 16 976 c61.1 c67.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k62 : chA 16 992 c62.1 c71.1 ∧ chB 16 992 c62.1 c65.1 ∧ chC 16 992 c62.1 c68.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k63 : chA 16 1008 c63.1 c72.1 ∧ chB 16 1008 c63.1 c66.1 ∧ chC 16 1008 c63.1 c69.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k64 : chA 16 1024 c64.1 c73.1 ∧ chB 16 1024 c64.1 c67.1 ∧ chC 16 1024 c64.1 c70.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k65 : chA 16 1040 c65.1 c74.1 ∧ chB 16 1040 c65.1 c68.1 ∧ chC 16 1040 c65.1 c71.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k66 : chA 16 1056 c66.1 c75.1 ∧ chB 16 1056 c66.1 c69.1 ∧ chC 16 1056 c66.1 c72.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k67 : chA 16 1072 c67.1 c76.1 ∧ chB 16 1072 c67.1 c70.1 ∧ chC 16 1072 c67.1 c73.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k68 : chA 16 1088 c68.1 c77.1 ∧ chB 16 1088 c68.1 c71.1 ∧ chC 16 1088 c68.1 c74.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k69 : chA 16 1104 c69.1 c78.1 ∧ chB 16 1104 c69.1 c72.1 ∧ chC 16 1104 c69.1 c75.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k70 : chA 16 1120 c70.1 c79.1 ∧ chB 16 1120 c70.1 c73.1 ∧ chC 16 1120 c70.1 c76.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k71 : chA 16 1136 c71.1 c80.1 ∧ chB 16 1136 c71.1 c74.1 ∧ chC 16 1136 c71.1 c77.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k72 : chA 16 1152 c72.1 c81.1 ∧ chB 16 1152 c72.1 c75.1 ∧ chC 16 1152 c72.1 c78.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k73 : chA 16 1168 c73.1 c82.1 ∧ chB 16 1168 c73.1 c76.1 ∧ chC 16 1168 c73.1 c79.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k74 : chA 16 1184 c74.1 c83.1 ∧ chB 16 1184 c74.1 c77.1 ∧ chC 16 1184 c74.1 c80.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k75 : chA 16 1200 c75.1 c84.1 ∧ chB 16 1200 c75.1 c78.1 ∧ chC 16 1200 c75.1 c81.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k76 : chA 16 1216 c76.1 c85.1 ∧ chB 16 1216 c76.1 c79.1 ∧ chC 16 1216 c76.1 c82.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k77 : chA 16 1232 c77.1 c86.1 ∧ chB 16 1232 c77.1 c80.1 ∧ chC 16 1232 c77.1 c83.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k78 : chA 16 1248 c78.1 c87.1 ∧ chB 16 1248 c78.1 c81.1 ∧ chC 16 1248 c78.1 c84.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k79 : chA 16 1264 c79.1 c88.1 ∧ chB 16 1264 c79.1 c82.1 ∧ chC 16 1264 c79.1 c85.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k80 : chA 16 1280 c80.1 c89.1 ∧ chB 16 1280 c80.1 c83.1 ∧ chC 16 1280 c80.1 c86.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k81 : chA 16 1296 c81.1 c90.1 ∧ chB 16 1296 c81.1 c84.1 ∧ chC 16 1296 c81.1 c87.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k82 : chA 16 1312 c82.1 c91.1 ∧ chB 16 1312 c82.1 c85.1 ∧ chC 16 1312 c82.1 c88.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k83 : chA 16 1328 c83.1 c92.1 ∧ chB 16 1328 c83.1 c86.1 ∧ chC 16 1328 c83.1 c89.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k84 : chA 16 1344 c84.1 c93.1 ∧ chB 16 1344 c84.1 c87.1 ∧ chC 16 1344 c84.1 c90.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k85 : chA 16 1360 c85.1 c94.1 ∧ chB 16 1360 c85.1 c88.1 ∧ chC 16 1360 c85.1 c91.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k86 : chA 16 1376 c86.1 c95.1 ∧ chB 16 1376 c86.1 c89.1 ∧ chC 16 1376 c86.1 c92.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k87 : chA 16 1392 c87.1 c96.1 ∧ chB 16 1392 c87.1 c90.1 ∧ chC 16 1392 c87.1 c93.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k88 : chA 16 1408 c88.1 c97.1 ∧ chB 16 1408 c88.1 c91.1 ∧ chC 16 1408 c88.1 c94.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k89 : chA 16 1424 c89.1 c98.1 ∧ chB 16 1424 c89.1 c92.1 ∧ chC 16 1424 c89.1 c95.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k90 : chA 16 1440 c90.1 c99.1 ∧ chB 16 1440 c90.1 c93.1 ∧ chC 16 1440 c90.1 c96.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k91 : chA 16 1456 c91.1 c100.1 ∧ chB 16 1456 c91.1 c94.1 ∧ chC 16 1456 c91.1 c97.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k92 : chA 16 1472 c92.1 c101.1 ∧ chB 16 1472 c92.1 c95.1 ∧ chC 16 1472 c92.1 c98.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k93 : chA 16 1488 c93.1 c102.1 ∧ chB 16 1488 c93.1 c96.1 ∧ chC 16 1488 c93.1 c99.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k94 : chA 16 1504 c94.1 c103.1 ∧ chB 16 1504 c94.1 c97.1 ∧ chC 16 1504 c94.1 c100.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k95 : chA 16 1520 c95.1 c104.1 ∧ chB 16 1520 c95.1 c98.1 ∧ chC 16 1520 c95.1 c101.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k96 : chA 16 1536 c96.1 c105.1 ∧ chB 16 1536 c96.1 c99.1 ∧ chC 16 1536 c96.1 c102.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k97 : chA 16 1552 c97.1 c106.1 ∧ chB 16 1552 c97.1 c100.1 ∧ chC 16 1552 c97.1 c103.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k98 : chA 16 1568 c98.1 c107.1 ∧ chB 16 1568 c98.1 c101.1 ∧ chC 16 1568 c98.1 c104.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k99 : chA 16 1584 c99.1 c108.1 ∧ chB 16 1584 c99.1 c102.1 ∧ chC 16 1584 c99.1 c105.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k100 : chA 16 1600 c100.1 c109.1 ∧ chB 16 1600 c100.1 c103.1 ∧ chC 16 1600 c100.1 c106.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k101 : chA 16 1616 c101.1 c110.1 ∧ chB 16 1616 c101.1 c104.1 ∧ chC 16 1616 c101.1 c107.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k102 : chA 16 1632 c102.1 c111.1 ∧ chB 16 1632 c102.1 c105.1 ∧ chC 16 1632 c102.1 c108.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k103 : chA 16 1648 c103.1 c112.1 ∧ chB 16 1648 c103.1 c106.1 ∧ chC 16 1648 c103.1 c109.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k104 : chA 16 1664 c104.1 c113.1 ∧ chB 16 1664 c104.1 c107.1 ∧ chC 16 1664 c104.1 c110.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k105 : chA 16 1680 c105.1 c114.1 ∧ chB 16 1680 c105.1 c108.1 ∧ chC 16 1680 c105.1 c111.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k106 : chA 16 1696 c106.1 c115.1 ∧ chB 16 1696 c106.1 c109.1 ∧ chC 16 1696 c106.1 c112.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k107 : chA 16 1712 c107.1 c116.1 ∧ chB 16 1712 c107.1 c110.1 ∧ chC 16 1712 c107.1 c113.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k108 : chA 16 1728 c108.1 c117.1 ∧ chB 16 1728 c108.1 c111.1 ∧ chC 16 1728 c108.1 c114.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k109 : chA 16 1744 c109.1 c118.1 ∧ chB 16 1744 c109.1 c112.1 ∧ chC 16 1744 c109.1 c115.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k110 : chA 16 1760 c110.1 c119.1 ∧ chB 16 1760 c110.1 c113.1 ∧ chC 16 1760 c110.1 c116.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k111 : chA 16 1776 c111.1 c120.1 ∧ chB 16 1776 c111.1 c114.1 ∧ chC 16 1776 c111.1 c117.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k112 : chA 16 1792 c112.1 c121.1 ∧ chB 16 1792 c112.1 c115.1 ∧ chC 16 1792 c112.1 c118.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k113 : chA 16 1808 c113.1 c122.1 ∧ chB 16 1808 c113.1 c116.1 ∧ chC 16 1808 c113.1 c119.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k114 : chA 16 1824 c114.1 c123.1 ∧ chB 16 1824 c114.1 c117.1 ∧ chC 16 1824 c114.1 c120.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k115 : chA 16 1840 c115.1 c124.1 ∧ chB 16 1840 c115.1 c118.1 ∧ chC 16 1840 c115.1 c121.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k116 : chA 16 1856 c116.1 c125.1 ∧ chB 16 1856 c116.1 c119.1 ∧ chC 16 1856 c116.1 c122.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k117 : chA 16 1872 c117.1 c126.1 ∧ chB 16 1872 c117.1 c120.1 ∧ chC 16 1872 c117.1 c123.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k118 : chA 16 1888 c118.1 c127.1 ∧ chB 16 1888 c118.1 c121.1 ∧ chC 16 1888 c118.1 c124.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k119 : chA 16 1904 c119.1 c128.1 ∧ chB 16 1904 c119.1 c122.1 ∧ chC 16 1904 c119.1 c125.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k120 : chA 16 1920 c120.1 c129.1 ∧ chB 16 1920 c120.1 c123.1 ∧ chC 16 1920 c120.1 c126.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k121 : chA 16 1936 c121.1 c130.1 ∧ chB 16 1936 c121.1 c124.1 ∧ chC 16 1936 c121.1 c127.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k122 : chA 16 1952 c122.1 c131.1 ∧ chB 16 1952 c122.1 c125.1 ∧ chC 16 1952 c122.1 c128.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k123 : chA 16 1968 c123.1 c132.1 ∧ chB 16 1968 c123.1 c126.1 ∧ chC 16 1968 c123.1 c129.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k124 : chA 16 1984 c124.1 c133.1 ∧ chB 16 1984 c124.1 c127.1 ∧ chC 16 1984 c124.1 c130.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k125 : chA 16 2000 c125.1 c134.1 ∧ chB 16 2000 c125.1 c128.1 ∧ chC 16 2000 c125.1 c131.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k126 : chA 16 2016 c126.1 c135.1 ∧ chB 16 2016 c126.1 c129.1 ∧ chC 16 2016 c126.1 c132.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k127 : chA 16 2032 c127.1 c136.1 ∧ chB 16 2032 c127.1 c130.1 ∧ chC 16 2032 c127.1 c133.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k128 : chA 16 2048 c128.1 c137.1 ∧ chB 16 2048 c128.1 c131.1 ∧ chC 16 2048 c128.1 c134.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k129 : chA 16 2064 c129.1 c138.1 ∧ chB 16 2064 c129.1 c132.1 ∧ chC 16 2064 c129.1 c135.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k130 : chA 16 2080 c130.1 c139.1 ∧ chB 16 2080 c130.1 c133.1 ∧ chC 16 2080 c130.1 c136.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k131 : chA 16 2096 c131.1 c140.1 ∧ chB 16 2096 c131.1 c134.1 ∧ chC 16 2096 c131.1 c137.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k132 : chA 16 2112 c132.1 c141.1 ∧ chB 16 2112 c132.1 c135.1 ∧ chC 16 2112 c132.1 c138.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k133 : chA 16 2128 c133.1 c142.1 ∧ chB 16 2128 c133.1 c136.1 ∧ chC 16 2128 c133.1 c139.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k134 : chA 16 2144 c134.1 c143.1 ∧ chB 16 2144 c134.1 c137.1 ∧ chC 16 2144 c134.1 c140.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k135 : chA 16 2160 c135.1 c144.1 ∧ chB 16 2160 c135.1 c138.1 ∧ chC 16 2160 c135.1 c141.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k136 : chA 16 2176 c136.1 c145.1 ∧ chB 16 2176 c136.1 c139.1 ∧ chC 16 2176 c136.1 c142.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k137 : chA 16 2192 c137.1 c146.1 ∧ chB 16 2192 c137.1 c140.1 ∧ chC 16 2192 c137.1 c143.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k138 : chA 16 2208 c138.1 c147.1 ∧ chB 16 2208 c138.1 c141.1 ∧ chC 16 2208 c138.1 c144.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k139 : chA 16 2224 c139.1 c148.1 ∧ chB 16 2224 c139.1 c142.1 ∧ chC 16 2224 c139.1 c145.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k140 : chA 16 2240 c140.1 c149.1 ∧ chB 16 2240 c140.1 c143.1 ∧ chC 16 2240 c140.1 c146.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k141 : chA 16 2256 c141.1 c150.1 ∧ chB 16 2256 c141.1 c144.1 ∧ chC 16 2256 c141.1 c147.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k142 : chA 16 2272 c142.1 c151.1 ∧ chB 16 2272 c142.1 c145.1 ∧ chC 16 2272 c142.1 c148.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k143 : chA 16 2288 c143.1 c152.1 ∧ chB 16 2288 c143.1 c146.1 ∧ chC 16 2288 c143.1 c149.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k144 : chA 16 2304 c144.1 c153.1 ∧ chB 16 2304 c144.1 c147.1 ∧ chC 16 2304 c144.1 c150.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k145 : chA 16 2320 c145.1 c154.1 ∧ chB 16 2320 c145.1 c148.1 ∧ chC 16 2320 c145.1 c151.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k146 : chA 16 2336 c146.1 c155.1 ∧ chB 16 2336 c146.1 c149.1 ∧ chC 16 2336 c146.1 c152.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k147 : chA 16 2352 c147.1 c156.1 ∧ chB 16 2352 c147.1 c150.1 ∧ chC 16 2352 c147.1 c153.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k148 : chA 16 2368 c148.1 c157.1 ∧ chB 16 2368 c148.1 c151.1 ∧ chC 16 2368 c148.1 c154.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k149 : chA 16 2384 c149.1 c158.1 ∧ chB 16 2384 c149.1 c152.1 ∧ chC 16 2384 c149.1 c155.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k150 : chA 16 2400 c150.1 c159.1 ∧ chB 16 2400 c150.1 c153.1 ∧ chC 16 2400 c150.1 c156.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k151 : chA 16 2416 c151.1 c160.1 ∧ chB 16 2416 c151.1 c154.1 ∧ chC 16 2416 c151.1 c157.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k152 : chA 16 2432 c152.1 c161.1 ∧ chB 16 2432 c152.1 c155.1 ∧ chC 16 2432 c152.1 c158.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k153 : chA 16 2448 c153.1 c162.1 ∧ chB 16 2448 c153.1 c156.1 ∧ chC 16 2448 c153.1 c159.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k154 : chA 16 2464 c154.1 c163.1 ∧ chB 16 2464 c154.1 c157.1 ∧ chC 16 2464 c154.1 c160.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k155 : chA 16 2480 c155.1 c164.1 ∧ chB 16 2480 c155.1 c158.1 ∧ chC 16 2480 c155.1 c161.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k156 : chA 16 2496 c156.1 c165.1 ∧ chB 16 2496 c156.1 c159.1 ∧ chC 16 2496 c156.1 c162.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k157 : chA 16 2512 c157.1 c166.1 ∧ chB 16 2512 c157.1 c160.1 ∧ chC 16 2512 c157.1 c163.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k158 : chA 16 2528 c158.1 c167.1 ∧ chB 16 2528 c158.1 c161.1 ∧ chC 16 2528 c158.1 c164.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k159 : chA 16 2544 c159.1 c168.1 ∧ chB 16 2544 c159.1 c162.1 ∧ chC 16 2544 c159.1 c165.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k160 : chA 16 2560 c160.1 c169.1 ∧ chB 16 2560 c160.1 c163.1 ∧ chC 16 2560 c160.1 c166.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k161 : chA 16 2576 c161.1 c170.1 ∧ chB 16 2576 c161.1 c164.1 ∧ chC 16 2576 c161.1 c167.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k162 : chA 16 2592 c162.1 c171.1 ∧ chB 16 2592 c162.1 c165.1 ∧ chC 16 2592 c162.1 c168.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k163 : chA 16 2608 c163.1 c172.1 ∧ chB 16 2608 c163.1 c166.1 ∧ chC 16 2608 c163.1 c169.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k164 : chA 16 2624 c164.1 c173.1 ∧ chB 16 2624 c164.1 c167.1 ∧ chC 16 2624 c164.1 c170.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k165 : chA 16 2640 c165.1 c174.1 ∧ chB 16 2640 c165.1 c168.1 ∧ chC 16 2640 c165.1 c171.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k166 : chA 16 2656 c166.1 c175.1 ∧ chB 16 2656 c166.1 c169.1 ∧ chC 16 2656 c166.1 c172.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k167 : chA 16 2672 c167.1 c176.1 ∧ chB 16 2672 c167.1 c170.1 ∧ chC 16 2672 c167.1 c173.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k168 : chA 16 2688 c168.1 c177.1 ∧ chB 16 2688 c168.1 c171.1 ∧ chC 16 2688 c168.1 c174.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k169 : chA 16 2704 c169.1 c178.1 ∧ chB 16 2704 c169.1 c172.1 ∧ chC 16 2704 c169.1 c175.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k170 : chA 16 2720 c170.1 c179.1 ∧ chB 16 2720 c170.1 c173.1 ∧ chC 16 2720 c170.1 c176.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k171 : chA 16 2736 c171.1 c180.1 ∧ chB 16 2736 c171.1 c174.1 ∧ chC 16 2736 c171.1 c177.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k172 : chA 16 2752 c172.1 c181.1 ∧ chB 16 2752 c172.1 c175.1 ∧ chC 16 2752 c172.1 c178.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k173 : chA 16 2768 c173.1 c182.1 ∧ chB 16 2768 c173.1 c176.1 ∧ chC 16 2768 c173.1 c179.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k174 : chA 16 2784 c174.1 c183.1 ∧ chB 16 2784 c174.1 c177.1 ∧ chC 16 2784 c174.1 c180.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k175 : chA 16 2800 c175.1 c184.1 ∧ chB 16 2800 c175.1 c178.1 ∧ chC 16 2800 c175.1 c181.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k176 : chA 16 2816 c176.1 c185.1 ∧ chB 16 2816 c176.1 c179.1 ∧ chC 16 2816 c176.1 c182.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k177 : chA 16 2832 c177.1 c186.1 ∧ chB 16 2832 c177.1 c180.1 ∧ chC 16 2832 c177.1 c183.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k178 : chA 16 2848 c178.1 c187.1 ∧ chB 16 2848 c178.1 c181.1 ∧ chC 16 2848 c178.1 c184.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k179 : chA 16 2864 c179.1 c188.1 ∧ chB 16 2864 c179.1 c182.1 ∧ chC 16 2864 c179.1 c185.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k180 : chA 16 2880 c180.1 c189.1 ∧ chB 16 2880 c180.1 c183.1 ∧ chC 16 2880 c180.1 c186.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k181 : chA 16 2896 c181.1 c190.1 ∧ chB 16 2896 c181.1 c184.1 ∧ chC 16 2896 c181.1 c187.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k182 : chA 16 2912 c182.1 c191.1 ∧ chB 16 2912 c182.1 c185.1 ∧ chC 16 2912 c182.1 c188.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k183 : chA 16 2928 c183.1 c192.1 ∧ chB 16 2928 c183.1 c186.1 ∧ chC 16 2928 c183.1 c189.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k184 : chA 16 2944 c184.1 c193.1 ∧ chB 16 2944 c184.1 c187.1 ∧ chC 16 2944 c184.1 c190.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k185 : chA 16 2960 c185.1 c194.1 ∧ chB 16 2960 c185.1 c188.1 ∧ chC 16 2960 c185.1 c191.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k186 : chA 16 2976 c186.1 c195.1 ∧ chB 16 2976 c186.1 c189.1 ∧ chC 16 2976 c186.1 c192.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k187 : chA 16 2992 c187.1 c196.1 ∧ chB 16 2992 c187.1 c190.1 ∧ chC 16 2992 c187.1 c193.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k188 : chA 16 3008 c188.1 c197.1 ∧ chB 16 3008 c188.1 c191.1 ∧ chC 16 3008 c188.1 c194.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k189 : chA 16 3024 c189.1 c198.1 ∧ chB 16 3024 c189.1 c192.1 ∧ chC 16 3024 c189.1 c195.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k190 : chA 16 3040 c190.1 c199.1 ∧ chB 16 3040 c190.1 c193.1 ∧ chC 16 3040 c190.1 c196.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k191 : chA 16 3056 c191.1 c200.1 ∧ chB 16 3056 c191.1 c194.1 ∧ chC 16 3056 c191.1 c197.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k192 : chA 16 3072 c192.1 c201.1 ∧ chB 16 3072 c192.1 c195.1 ∧ chC 16 3072 c192.1 c198.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k193 : chA 16 3088 c193.1 c202.1 ∧ chB 16 3088 c193.1 c196.1 ∧ chC 16 3088 c193.1 c199.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k194 : chA 16 3104 c194.1 c203.1 ∧ chB 16 3104 c194.1 c197.1 ∧ chC 16 3104 c194.1 c200.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k195 : chA 16 3120 c195.1 c204.1 ∧ chB 16 3120 c195.1 c198.1 ∧ chC 16 3120 c195.1 c201.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k196 : chA 16 3136 c196.1 c205.1 ∧ chB 16 3136 c196.1 c199.1 ∧ chC 16 3136 c196.1 c202.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k197 : chA 16 3152 c197.1 c206.1 ∧ chB 16 3152 c197.1 c200.1 ∧ chC 16 3152 c197.1 c203.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k198 : chA 16 3168 c198.1 c207.1 ∧ chB 16 3168 c198.1 c201.1 ∧ chC 16 3168 c198.1 c204.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k199 : chA 16 3184 c199.1 c208.1 ∧ chB 16 3184 c199.1 c202.1 ∧ chC 16 3184 c199.1 c205.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k200 : chA 16 3200 c200.1 c209.1 ∧ chB 16 3200 c200.1 c203.1 ∧ chC 16 3200 c200.1 c206.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k201 : chA 16 3216 c201.1 c210.1 ∧ chB 16 3216 c201.1 c204.1 ∧ chC 16 3216 c201.1 c207.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k202 : chA 16 3232 c202.1 c211.1 ∧ chB 16 3232 c202.1 c205.1 ∧ chC 16 3232 c202.1 c208.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k203 : chA 16 3248 c203.1 c212.1 ∧ chB 16 3248 c203.1 c206.1 ∧ chC 16 3248 c203.1 c209.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k204 : chA 16 3264 c204.1 c213.1 ∧ chB 16 3264 c204.1 c207.1 ∧ chC 16 3264 c204.1 c210.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k205 : chA 16 3280 c205.1 c214.1 ∧ chB 16 3280 c205.1 c208.1 ∧ chC 16 3280 c205.1 c211.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k206 : chA 16 3296 c206.1 c215.1 ∧ chB 16 3296 c206.1 c209.1 ∧ chC 16 3296 c206.1 c212.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k207 : chA 16 3312 c207.1 c216.1 ∧ chB 16 3312 c207.1 c210.1 ∧ chC 16 3312 c207.1 c213.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k208 : chA 16 3328 c208.1 c217.1 ∧ chB 16 3328 c208.1 c211.1 ∧ chC 16 3328 c208.1 c214.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k209 : chA 16 3344 c209.1 c218.1 ∧ chB 16 3344 c209.1 c212.1 ∧ chC 16 3344 c209.1 c215.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k210 : chA 16 3360 c210.1 c219.1 ∧ chB 16 3360 c210.1 c213.1 ∧ chC 16 3360 c210.1 c216.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k211 : chA 16 3376 c211.1 c220.1 ∧ chB 16 3376 c211.1 c214.1 ∧ chC 16 3376 c211.1 c217.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k212 : chA 16 3392 c212.1 c221.1 ∧ chB 16 3392 c212.1 c215.1 ∧ chC 16 3392 c212.1 c218.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k213 : chA 16 3408 c213.1 c222.1 ∧ chB 16 3408 c213.1 c216.1 ∧ chC 16 3408 c213.1 c219.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k214 : chA 16 3424 c214.1 c223.1 ∧ chB 16 3424 c214.1 c217.1 ∧ chC 16 3424 c214.1 c220.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k215 : chA 16 3440 c215.1 c224.1 ∧ chB 16 3440 c215.1 c218.1 ∧ chC 16 3440 c215.1 c221.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k216 : chA 16 3456 c216.1 c225.1 ∧ chB 16 3456 c216.1 c219.1 ∧ chC 16 3456 c216.1 c222.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k217 : chA 16 3472 c217.1 c226.1 ∧ chB 16 3472 c217.1 c220.1 ∧ chC 16 3472 c217.1 c223.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k218 : chA 16 3488 c218.1 c227.1 ∧ chB 16 3488 c218.1 c221.1 ∧ chC 16 3488 c218.1 c224.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k219 : chA 16 3504 c219.1 c228.1 ∧ chB 16 3504 c219.1 c222.1 ∧ chC 16 3504 c219.1 c225.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k220 : chA 16 3520 c220.1 c229.1 ∧ chB 16 3520 c220.1 c223.1 ∧ chC 16 3520 c220.1 c226.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k221 : chA 16 3536 c221.1 c230.1 ∧ chB 16 3536 c221.1 c224.1 ∧ chC 16 3536 c221.1 c227.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k222 : chA 16 3552 c222.1 c231.1 ∧ chB 16 3552 c222.1 c225.1 ∧ chC 16 3552 c222.1 c228.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k223 : chA 16 3568 c223.1 c232.1 ∧ chB 16 3568 c223.1 c226.1 ∧ chC 16 3568 c223.1 c229.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k224 : chA 16 3584 c224.1 c233.1 ∧ chB 16 3584 c224.1 c227.1 ∧ chC 16 3584 c224.1 c230.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k225 : chA 16 3600 c225.1 c234.1 ∧ chB 16 3600 c225.1 c228.1 ∧ chC 16 3600 c225.1 c231.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k226 : chA 16 3616 c226.1 c235.1 ∧ chB 16 3616 c226.1 c229.1 ∧ chC 16 3616 c226.1 c232.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k227 : chA 16 3632 c227.1 c236.1 ∧ chB 16 3632 c227.1 c230.1 ∧ chC 16 3632 c227.1 c233.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k228 : chA 16 3648 c228.1 c237.1 ∧ chB 16 3648 c228.1 c231.1 ∧ chC 16 3648 c228.1 c234.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k229 : chA 16 3664 c229.1 c238.1 ∧ chB 16 3664 c229.1 c232.1 ∧ chC 16 3664 c229.1 c235.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k230 : chA 16 3680 c230.1 c239.1 ∧ chB 16 3680 c230.1 c233.1 ∧ chC 16 3680 c230.1 c236.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k231 : chA 16 3696 c231.1 c240.1 ∧ chB 16 3696 c231.1 c234.1 ∧ chC 16 3696 c231.1 c237.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k232 : chA 16 3712 c232.1 c241.1 ∧ chB 16 3712 c232.1 c235.1 ∧ chC 16 3712 c232.1 c238.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k233 : chA 16 3728 c233.1 c242.1 ∧ chB 16 3728 c233.1 c236.1 ∧ chC 16 3728 c233.1 c239.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k234 : chA 16 3744 c234.1 c243.1 ∧ chB 16 3744 c234.1 c237.1 ∧ chC 16 3744 c234.1 c240.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k235 : chA 16 3760 c235.1 c244.1 ∧ chB 16 3760 c235.1 c238.1 ∧ chC 16 3760 c235.1 c241.1 := by
  unfold chA chB chC; decide +kernel
set_option maxRecDepth 1000000 in
def k236 : chA 16 3776 c236.1 c245.1 ∧ chB 16 3776 c236.1 c239.1 ∧ chC 16 3776 c236.1 c242.1 := by
  unfold chA chB chC; decide +kernel

lemma ok_all : ∀ n, 1 ≤ n → n < 3792 → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  have key : ∀ k < 237, 16 * k ≤ n → n < 16 * k + 16 → IdsQ n ∧ hok n (G n) = true := by
    intro k hk
    interval_cases k
    exacts [chunk_ids3 _ _ _ _ _ _ st_0 t3 t6 t9 k0.1 k0.2.1 k0.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t1 t4 t7 t10 k1.1 k1.2.1 k1.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t2 t5 t8 t11 k2.1 k2.2.1 k2.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t3 t6 t9 t12 k3.1 k3.2.1 k3.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t4 t7 t10 t13 k4.1 k4.2.1 k4.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t5 t8 t11 t14 k5.1 k5.2.1 k5.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t6 t9 t12 t15 k6.1 k6.2.1 k6.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t7 t10 t13 t16 k7.1 k7.2.1 k7.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t8 t11 t14 t17 k8.1 k8.2.1 k8.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t9 t12 t15 t18 k9.1 k9.2.1 k9.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t10 t13 t16 t19 k10.1 k10.2.1 k10.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t11 t14 t17 t20 k11.1 k11.2.1 k11.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t12 t15 t18 t21 k12.1 k12.2.1 k12.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t13 t16 t19 t22 k13.1 k13.2.1 k13.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t14 t17 t20 t23 k14.1 k14.2.1 k14.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t15 t18 t21 t24 k15.1 k15.2.1 k15.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t16 t19 t22 t25 k16.1 k16.2.1 k16.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t17 t20 t23 t26 k17.1 k17.2.1 k17.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t18 t21 t24 t27 k18.1 k18.2.1 k18.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t19 t22 t25 t28 k19.1 k19.2.1 k19.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t20 t23 t26 t29 k20.1 k20.2.1 k20.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t21 t24 t27 t30 k21.1 k21.2.1 k21.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t22 t25 t28 t31 k22.1 k22.2.1 k22.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t23 t26 t29 t32 k23.1 k23.2.1 k23.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t24 t27 t30 t33 k24.1 k24.2.1 k24.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t25 t28 t31 t34 k25.1 k25.2.1 k25.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t26 t29 t32 t35 k26.1 k26.2.1 k26.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t27 t30 t33 t36 k27.1 k27.2.1 k27.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t28 t31 t34 t37 k28.1 k28.2.1 k28.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t29 t32 t35 t38 k29.1 k29.2.1 k29.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t30 t33 t36 t39 k30.1 k30.2.1 k30.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t31 t34 t37 t40 k31.1 k31.2.1 k31.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t32 t35 t38 t41 k32.1 k32.2.1 k32.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t33 t36 t39 t42 k33.1 k33.2.1 k33.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t34 t37 t40 t43 k34.1 k34.2.1 k34.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t35 t38 t41 t44 k35.1 k35.2.1 k35.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t36 t39 t42 t45 k36.1 k36.2.1 k36.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t37 t40 t43 t46 k37.1 k37.2.1 k37.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t38 t41 t44 t47 k38.1 k38.2.1 k38.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t39 t42 t45 t48 k39.1 k39.2.1 k39.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t40 t43 t46 t49 k40.1 k40.2.1 k40.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t41 t44 t47 t50 k41.1 k41.2.1 k41.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t42 t45 t48 t51 k42.1 k42.2.1 k42.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t43 t46 t49 t52 k43.1 k43.2.1 k43.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t44 t47 t50 t53 k44.1 k44.2.1 k44.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t45 t48 t51 t54 k45.1 k45.2.1 k45.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t46 t49 t52 t55 k46.1 k46.2.1 k46.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t47 t50 t53 t56 k47.1 k47.2.1 k47.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t48 t51 t54 t57 k48.1 k48.2.1 k48.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t49 t52 t55 t58 k49.1 k49.2.1 k49.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t50 t53 t56 t59 k50.1 k50.2.1 k50.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t51 t54 t57 t60 k51.1 k51.2.1 k51.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t52 t55 t58 t61 k52.1 k52.2.1 k52.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t53 t56 t59 t62 k53.1 k53.2.1 k53.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t54 t57 t60 t63 k54.1 k54.2.1 k54.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t55 t58 t61 t64 k55.1 k55.2.1 k55.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t56 t59 t62 t65 k56.1 k56.2.1 k56.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t57 t60 t63 t66 k57.1 k57.2.1 k57.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t58 t61 t64 t67 k58.1 k58.2.1 k58.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t59 t62 t65 t68 k59.1 k59.2.1 k59.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t60 t63 t66 t69 k60.1 k60.2.1 k60.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t61 t64 t67 t70 k61.1 k61.2.1 k61.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t62 t65 t68 t71 k62.1 k62.2.1 k62.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t63 t66 t69 t72 k63.1 k63.2.1 k63.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t64 t67 t70 t73 k64.1 k64.2.1 k64.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t65 t68 t71 t74 k65.1 k65.2.1 k65.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t66 t69 t72 t75 k66.1 k66.2.1 k66.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t67 t70 t73 t76 k67.1 k67.2.1 k67.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t68 t71 t74 t77 k68.1 k68.2.1 k68.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t69 t72 t75 t78 k69.1 k69.2.1 k69.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t70 t73 t76 t79 k70.1 k70.2.1 k70.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t71 t74 t77 t80 k71.1 k71.2.1 k71.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t72 t75 t78 t81 k72.1 k72.2.1 k72.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t73 t76 t79 t82 k73.1 k73.2.1 k73.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t74 t77 t80 t83 k74.1 k74.2.1 k74.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t75 t78 t81 t84 k75.1 k75.2.1 k75.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t76 t79 t82 t85 k76.1 k76.2.1 k76.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t77 t80 t83 t86 k77.1 k77.2.1 k77.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t78 t81 t84 t87 k78.1 k78.2.1 k78.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t79 t82 t85 t88 k79.1 k79.2.1 k79.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t80 t83 t86 t89 k80.1 k80.2.1 k80.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t81 t84 t87 t90 k81.1 k81.2.1 k81.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t82 t85 t88 t91 k82.1 k82.2.1 k82.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t83 t86 t89 t92 k83.1 k83.2.1 k83.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t84 t87 t90 t93 k84.1 k84.2.1 k84.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t85 t88 t91 t94 k85.1 k85.2.1 k85.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t86 t89 t92 t95 k86.1 k86.2.1 k86.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t87 t90 t93 t96 k87.1 k87.2.1 k87.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t88 t91 t94 t97 k88.1 k88.2.1 k88.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t89 t92 t95 t98 k89.1 k89.2.1 k89.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t90 t93 t96 t99 k90.1 k90.2.1 k90.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t91 t94 t97 t100 k91.1 k91.2.1 k91.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t92 t95 t98 t101 k92.1 k92.2.1 k92.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t93 t96 t99 t102 k93.1 k93.2.1 k93.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t94 t97 t100 t103 k94.1 k94.2.1 k94.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t95 t98 t101 t104 k95.1 k95.2.1 k95.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t96 t99 t102 t105 k96.1 k96.2.1 k96.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t97 t100 t103 t106 k97.1 k97.2.1 k97.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t98 t101 t104 t107 k98.1 k98.2.1 k98.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t99 t102 t105 t108 k99.1 k99.2.1 k99.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t100 t103 t106 t109 k100.1 k100.2.1 k100.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t101 t104 t107 t110 k101.1 k101.2.1 k101.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t102 t105 t108 t111 k102.1 k102.2.1 k102.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t103 t106 t109 t112 k103.1 k103.2.1 k103.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t104 t107 t110 t113 k104.1 k104.2.1 k104.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t105 t108 t111 t114 k105.1 k105.2.1 k105.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t106 t109 t112 t115 k106.1 k106.2.1 k106.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t107 t110 t113 t116 k107.1 k107.2.1 k107.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t108 t111 t114 t117 k108.1 k108.2.1 k108.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t109 t112 t115 t118 k109.1 k109.2.1 k109.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t110 t113 t116 t119 k110.1 k110.2.1 k110.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t111 t114 t117 t120 k111.1 k111.2.1 k111.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t112 t115 t118 t121 k112.1 k112.2.1 k112.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t113 t116 t119 t122 k113.1 k113.2.1 k113.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t114 t117 t120 t123 k114.1 k114.2.1 k114.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t115 t118 t121 t124 k115.1 k115.2.1 k115.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t116 t119 t122 t125 k116.1 k116.2.1 k116.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t117 t120 t123 t126 k117.1 k117.2.1 k117.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t118 t121 t124 t127 k118.1 k118.2.1 k118.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t119 t122 t125 t128 k119.1 k119.2.1 k119.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t120 t123 t126 t129 k120.1 k120.2.1 k120.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t121 t124 t127 t130 k121.1 k121.2.1 k121.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t122 t125 t128 t131 k122.1 k122.2.1 k122.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t123 t126 t129 t132 k123.1 k123.2.1 k123.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t124 t127 t130 t133 k124.1 k124.2.1 k124.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t125 t128 t131 t134 k125.1 k125.2.1 k125.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t126 t129 t132 t135 k126.1 k126.2.1 k126.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t127 t130 t133 t136 k127.1 k127.2.1 k127.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t128 t131 t134 t137 k128.1 k128.2.1 k128.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t129 t132 t135 t138 k129.1 k129.2.1 k129.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t130 t133 t136 t139 k130.1 k130.2.1 k130.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t131 t134 t137 t140 k131.1 k131.2.1 k131.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t132 t135 t138 t141 k132.1 k132.2.1 k132.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t133 t136 t139 t142 k133.1 k133.2.1 k133.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t134 t137 t140 t143 k134.1 k134.2.1 k134.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t135 t138 t141 t144 k135.1 k135.2.1 k135.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t136 t139 t142 t145 k136.1 k136.2.1 k136.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t137 t140 t143 t146 k137.1 k137.2.1 k137.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t138 t141 t144 t147 k138.1 k138.2.1 k138.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t139 t142 t145 t148 k139.1 k139.2.1 k139.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t140 t143 t146 t149 k140.1 k140.2.1 k140.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t141 t144 t147 t150 k141.1 k141.2.1 k141.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t142 t145 t148 t151 k142.1 k142.2.1 k142.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t143 t146 t149 t152 k143.1 k143.2.1 k143.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t144 t147 t150 t153 k144.1 k144.2.1 k144.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t145 t148 t151 t154 k145.1 k145.2.1 k145.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t146 t149 t152 t155 k146.1 k146.2.1 k146.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t147 t150 t153 t156 k147.1 k147.2.1 k147.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t148 t151 t154 t157 k148.1 k148.2.1 k148.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t149 t152 t155 t158 k149.1 k149.2.1 k149.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t150 t153 t156 t159 k150.1 k150.2.1 k150.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t151 t154 t157 t160 k151.1 k151.2.1 k151.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t152 t155 t158 t161 k152.1 k152.2.1 k152.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t153 t156 t159 t162 k153.1 k153.2.1 k153.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t154 t157 t160 t163 k154.1 k154.2.1 k154.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t155 t158 t161 t164 k155.1 k155.2.1 k155.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t156 t159 t162 t165 k156.1 k156.2.1 k156.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t157 t160 t163 t166 k157.1 k157.2.1 k157.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t158 t161 t164 t167 k158.1 k158.2.1 k158.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t159 t162 t165 t168 k159.1 k159.2.1 k159.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t160 t163 t166 t169 k160.1 k160.2.1 k160.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t161 t164 t167 t170 k161.1 k161.2.1 k161.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t162 t165 t168 t171 k162.1 k162.2.1 k162.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t163 t166 t169 t172 k163.1 k163.2.1 k163.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t164 t167 t170 t173 k164.1 k164.2.1 k164.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t165 t168 t171 t174 k165.1 k165.2.1 k165.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t166 t169 t172 t175 k166.1 k166.2.1 k166.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t167 t170 t173 t176 k167.1 k167.2.1 k167.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t168 t171 t174 t177 k168.1 k168.2.1 k168.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t169 t172 t175 t178 k169.1 k169.2.1 k169.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t170 t173 t176 t179 k170.1 k170.2.1 k170.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t171 t174 t177 t180 k171.1 k171.2.1 k171.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t172 t175 t178 t181 k172.1 k172.2.1 k172.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t173 t176 t179 t182 k173.1 k173.2.1 k173.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t174 t177 t180 t183 k174.1 k174.2.1 k174.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t175 t178 t181 t184 k175.1 k175.2.1 k175.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t176 t179 t182 t185 k176.1 k176.2.1 k176.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t177 t180 t183 t186 k177.1 k177.2.1 k177.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t178 t181 t184 t187 k178.1 k178.2.1 k178.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t179 t182 t185 t188 k179.1 k179.2.1 k179.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t180 t183 t186 t189 k180.1 k180.2.1 k180.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t181 t184 t187 t190 k181.1 k181.2.1 k181.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t182 t185 t188 t191 k182.1 k182.2.1 k182.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t183 t186 t189 t192 k183.1 k183.2.1 k183.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t184 t187 t190 t193 k184.1 k184.2.1 k184.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t185 t188 t191 t194 k185.1 k185.2.1 k185.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t186 t189 t192 t195 k186.1 k186.2.1 k186.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t187 t190 t193 t196 k187.1 k187.2.1 k187.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t188 t191 t194 t197 k188.1 k188.2.1 k188.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t189 t192 t195 t198 k189.1 k189.2.1 k189.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t190 t193 t196 t199 k190.1 k190.2.1 k190.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t191 t194 t197 t200 k191.1 k191.2.1 k191.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t192 t195 t198 t201 k192.1 k192.2.1 k192.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t193 t196 t199 t202 k193.1 k193.2.1 k193.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t194 t197 t200 t203 k194.1 k194.2.1 k194.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t195 t198 t201 t204 k195.1 k195.2.1 k195.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t196 t199 t202 t205 k196.1 k196.2.1 k196.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t197 t200 t203 t206 k197.1 k197.2.1 k197.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t198 t201 t204 t207 k198.1 k198.2.1 k198.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t199 t202 t205 t208 k199.1 k199.2.1 k199.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t200 t203 t206 t209 k200.1 k200.2.1 k200.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t201 t204 t207 t210 k201.1 k201.2.1 k201.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t202 t205 t208 t211 k202.1 k202.2.1 k202.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t203 t206 t209 t212 k203.1 k203.2.1 k203.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t204 t207 t210 t213 k204.1 k204.2.1 k204.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t205 t208 t211 t214 k205.1 k205.2.1 k205.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t206 t209 t212 t215 k206.1 k206.2.1 k206.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t207 t210 t213 t216 k207.1 k207.2.1 k207.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t208 t211 t214 t217 k208.1 k208.2.1 k208.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t209 t212 t215 t218 k209.1 k209.2.1 k209.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t210 t213 t216 t219 k210.1 k210.2.1 k210.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t211 t214 t217 t220 k211.1 k211.2.1 k211.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t212 t215 t218 t221 k212.1 k212.2.1 k212.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t213 t216 t219 t222 k213.1 k213.2.1 k213.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t214 t217 t220 t223 k214.1 k214.2.1 k214.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t215 t218 t221 t224 k215.1 k215.2.1 k215.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t216 t219 t222 t225 k216.1 k216.2.1 k216.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t217 t220 t223 t226 k217.1 k217.2.1 k217.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t218 t221 t224 t227 k218.1 k218.2.1 k218.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t219 t222 t225 t228 k219.1 k219.2.1 k219.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t220 t223 t226 t229 k220.1 k220.2.1 k220.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t221 t224 t227 t230 k221.1 k221.2.1 k221.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t222 t225 t228 t231 k222.1 k222.2.1 k222.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t223 t226 t229 t232 k223.1 k223.2.1 k223.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t224 t227 t230 t233 k224.1 k224.2.1 k224.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t225 t228 t231 t234 k225.1 k225.2.1 k225.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t226 t229 t232 t235 k226.1 k226.2.1 k226.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t227 t230 t233 t236 k227.1 k227.2.1 k227.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t228 t231 t234 t237 k228.1 k228.2.1 k228.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t229 t232 t235 t238 k229.1 k229.2.1 k229.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t230 t233 t236 t239 k230.1 k230.2.1 k230.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t231 t234 t237 t240 k231.1 k231.2.1 k231.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t232 t235 t238 t241 k232.1 k232.2.1 k232.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t233 t236 t239 t242 k233.1 k233.2.1 k233.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t234 t237 t240 t243 k234.1 k234.2.1 k234.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t235 t238 t241 t244 k235.1 k235.2.1 k235.2.2 n h1, chunk_ids3 _ _ _ _ _ _ t236 t239 t242 t245 k236.1 k236.2.1 k236.2.2 n h1]
  exact key (n / 16) (by omega) (by omega) (by omega)

set_option maxRecDepth 1000000 in
def w219_4 : {s : S3 // s = iterF 4 3504 c219.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw219_4 : st 3508 = w219_4.1 := st_next 4 3504 c219.1 t219 w219_4.1 w219_4.2
set_option maxRecDepth 1000000 in
def w219_8 : {s : S3 // s = iterF 8 3504 c219.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw219_8 : st 3512 = w219_8.1 := st_next 8 3504 c219.1 t219 w219_8.1 w219_8.2
set_option maxRecDepth 1000000 in
def w219_12 : {s : S3 // s = iterF 12 3504 c219.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw219_12 : st 3516 = w219_12.1 := st_next 12 3504 c219.1 t219 w219_12.1 w219_12.2
set_option maxRecDepth 1000000 in
def w220_4 : {s : S3 // s = iterF 4 3520 c220.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw220_4 : st 3524 = w220_4.1 := st_next 4 3520 c220.1 t220 w220_4.1 w220_4.2
set_option maxRecDepth 1000000 in
def w220_8 : {s : S3 // s = iterF 8 3520 c220.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw220_8 : st 3528 = w220_8.1 := st_next 8 3520 c220.1 t220 w220_8.1 w220_8.2
set_option maxRecDepth 1000000 in
def w220_12 : {s : S3 // s = iterF 12 3520 c220.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw220_12 : st 3532 = w220_12.1 := st_next 12 3520 c220.1 t220 w220_12.1 w220_12.2
set_option maxRecDepth 1000000 in
def w221_4 : {s : S3 // s = iterF 4 3536 c221.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw221_4 : st 3540 = w221_4.1 := st_next 4 3536 c221.1 t221 w221_4.1 w221_4.2
set_option maxRecDepth 1000000 in
def w221_8 : {s : S3 // s = iterF 8 3536 c221.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw221_8 : st 3544 = w221_8.1 := st_next 8 3536 c221.1 t221 w221_8.1 w221_8.2
set_option maxRecDepth 1000000 in
def w221_12 : {s : S3 // s = iterF 12 3536 c221.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw221_12 : st 3548 = w221_12.1 := st_next 12 3536 c221.1 t221 w221_12.1 w221_12.2
set_option maxRecDepth 1000000 in
def w222_4 : {s : S3 // s = iterF 4 3552 c222.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw222_4 : st 3556 = w222_4.1 := st_next 4 3552 c222.1 t222 w222_4.1 w222_4.2
set_option maxRecDepth 1000000 in
def w222_8 : {s : S3 // s = iterF 8 3552 c222.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw222_8 : st 3560 = w222_8.1 := st_next 8 3552 c222.1 t222 w222_8.1 w222_8.2
set_option maxRecDepth 1000000 in
def w222_12 : {s : S3 // s = iterF 12 3552 c222.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw222_12 : st 3564 = w222_12.1 := st_next 12 3552 c222.1 t222 w222_12.1 w222_12.2
set_option maxRecDepth 1000000 in
def w223_4 : {s : S3 // s = iterF 4 3568 c223.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw223_4 : st 3572 = w223_4.1 := st_next 4 3568 c223.1 t223 w223_4.1 w223_4.2
set_option maxRecDepth 1000000 in
def w223_8 : {s : S3 // s = iterF 8 3568 c223.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw223_8 : st 3576 = w223_8.1 := st_next 8 3568 c223.1 t223 w223_8.1 w223_8.2
set_option maxRecDepth 1000000 in
def w223_12 : {s : S3 // s = iterF 12 3568 c223.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw223_12 : st 3580 = w223_12.1 := st_next 12 3568 c223.1 t223 w223_12.1 w223_12.2
set_option maxRecDepth 1000000 in
def w224_4 : {s : S3 // s = iterF 4 3584 c224.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw224_4 : st 3588 = w224_4.1 := st_next 4 3584 c224.1 t224 w224_4.1 w224_4.2
set_option maxRecDepth 1000000 in
def w224_8 : {s : S3 // s = iterF 8 3584 c224.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw224_8 : st 3592 = w224_8.1 := st_next 8 3584 c224.1 t224 w224_8.1 w224_8.2
set_option maxRecDepth 1000000 in
def w224_12 : {s : S3 // s = iterF 12 3584 c224.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw224_12 : st 3596 = w224_12.1 := st_next 12 3584 c224.1 t224 w224_12.1 w224_12.2
set_option maxRecDepth 1000000 in
def w225_4 : {s : S3 // s = iterF 4 3600 c225.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw225_4 : st 3604 = w225_4.1 := st_next 4 3600 c225.1 t225 w225_4.1 w225_4.2
set_option maxRecDepth 1000000 in
def w225_8 : {s : S3 // s = iterF 8 3600 c225.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw225_8 : st 3608 = w225_8.1 := st_next 8 3600 c225.1 t225 w225_8.1 w225_8.2
set_option maxRecDepth 1000000 in
def w225_12 : {s : S3 // s = iterF 12 3600 c225.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw225_12 : st 3612 = w225_12.1 := st_next 12 3600 c225.1 t225 w225_12.1 w225_12.2
set_option maxRecDepth 1000000 in
def w226_4 : {s : S3 // s = iterF 4 3616 c226.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw226_4 : st 3620 = w226_4.1 := st_next 4 3616 c226.1 t226 w226_4.1 w226_4.2
set_option maxRecDepth 1000000 in
def w226_8 : {s : S3 // s = iterF 8 3616 c226.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw226_8 : st 3624 = w226_8.1 := st_next 8 3616 c226.1 t226 w226_8.1 w226_8.2
set_option maxRecDepth 1000000 in
def w226_12 : {s : S3 // s = iterF 12 3616 c226.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw226_12 : st 3628 = w226_12.1 := st_next 12 3616 c226.1 t226 w226_12.1 w226_12.2
set_option maxRecDepth 1000000 in
def w227_4 : {s : S3 // s = iterF 4 3632 c227.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw227_4 : st 3636 = w227_4.1 := st_next 4 3632 c227.1 t227 w227_4.1 w227_4.2
set_option maxRecDepth 1000000 in
def w227_8 : {s : S3 // s = iterF 8 3632 c227.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw227_8 : st 3640 = w227_8.1 := st_next 8 3632 c227.1 t227 w227_8.1 w227_8.2
set_option maxRecDepth 1000000 in
def w227_12 : {s : S3 // s = iterF 12 3632 c227.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw227_12 : st 3644 = w227_12.1 := st_next 12 3632 c227.1 t227 w227_12.1 w227_12.2
set_option maxRecDepth 1000000 in
def w228_4 : {s : S3 // s = iterF 4 3648 c228.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw228_4 : st 3652 = w228_4.1 := st_next 4 3648 c228.1 t228 w228_4.1 w228_4.2
set_option maxRecDepth 1000000 in
def w228_8 : {s : S3 // s = iterF 8 3648 c228.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw228_8 : st 3656 = w228_8.1 := st_next 8 3648 c228.1 t228 w228_8.1 w228_8.2
set_option maxRecDepth 1000000 in
def w228_12 : {s : S3 // s = iterF 12 3648 c228.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw228_12 : st 3660 = w228_12.1 := st_next 12 3648 c228.1 t228 w228_12.1 w228_12.2
set_option maxRecDepth 1000000 in
def w229_4 : {s : S3 // s = iterF 4 3664 c229.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw229_4 : st 3668 = w229_4.1 := st_next 4 3664 c229.1 t229 w229_4.1 w229_4.2
set_option maxRecDepth 1000000 in
def w229_8 : {s : S3 // s = iterF 8 3664 c229.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw229_8 : st 3672 = w229_8.1 := st_next 8 3664 c229.1 t229 w229_8.1 w229_8.2
set_option maxRecDepth 1000000 in
def w229_12 : {s : S3 // s = iterF 12 3664 c229.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw229_12 : st 3676 = w229_12.1 := st_next 12 3664 c229.1 t229 w229_12.1 w229_12.2
set_option maxRecDepth 1000000 in
def w230_4 : {s : S3 // s = iterF 4 3680 c230.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw230_4 : st 3684 = w230_4.1 := st_next 4 3680 c230.1 t230 w230_4.1 w230_4.2
set_option maxRecDepth 1000000 in
def w230_8 : {s : S3 // s = iterF 8 3680 c230.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw230_8 : st 3688 = w230_8.1 := st_next 8 3680 c230.1 t230 w230_8.1 w230_8.2
set_option maxRecDepth 1000000 in
def w230_12 : {s : S3 // s = iterF 12 3680 c230.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw230_12 : st 3692 = w230_12.1 := st_next 12 3680 c230.1 t230 w230_12.1 w230_12.2
set_option maxRecDepth 1000000 in
def w231_4 : {s : S3 // s = iterF 4 3696 c231.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw231_4 : st 3700 = w231_4.1 := st_next 4 3696 c231.1 t231 w231_4.1 w231_4.2
set_option maxRecDepth 1000000 in
def w231_8 : {s : S3 // s = iterF 8 3696 c231.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw231_8 : st 3704 = w231_8.1 := st_next 8 3696 c231.1 t231 w231_8.1 w231_8.2
set_option maxRecDepth 1000000 in
def w231_12 : {s : S3 // s = iterF 12 3696 c231.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw231_12 : st 3708 = w231_12.1 := st_next 12 3696 c231.1 t231 w231_12.1 w231_12.2
set_option maxRecDepth 1000000 in
def w232_4 : {s : S3 // s = iterF 4 3712 c232.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw232_4 : st 3716 = w232_4.1 := st_next 4 3712 c232.1 t232 w232_4.1 w232_4.2
set_option maxRecDepth 1000000 in
def w232_8 : {s : S3 // s = iterF 8 3712 c232.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw232_8 : st 3720 = w232_8.1 := st_next 8 3712 c232.1 t232 w232_8.1 w232_8.2
set_option maxRecDepth 1000000 in
def w232_12 : {s : S3 // s = iterF 12 3712 c232.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw232_12 : st 3724 = w232_12.1 := st_next 12 3712 c232.1 t232 w232_12.1 w232_12.2
set_option maxRecDepth 1000000 in
def w233_4 : {s : S3 // s = iterF 4 3728 c233.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw233_4 : st 3732 = w233_4.1 := st_next 4 3728 c233.1 t233 w233_4.1 w233_4.2
set_option maxRecDepth 1000000 in
def w233_8 : {s : S3 // s = iterF 8 3728 c233.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw233_8 : st 3736 = w233_8.1 := st_next 8 3728 c233.1 t233 w233_8.1 w233_8.2
set_option maxRecDepth 1000000 in
def w233_12 : {s : S3 // s = iterF 12 3728 c233.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw233_12 : st 3740 = w233_12.1 := st_next 12 3728 c233.1 t233 w233_12.1 w233_12.2
set_option maxRecDepth 1000000 in
def w234_4 : {s : S3 // s = iterF 4 3744 c234.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw234_4 : st 3748 = w234_4.1 := st_next 4 3744 c234.1 t234 w234_4.1 w234_4.2
set_option maxRecDepth 1000000 in
def w234_8 : {s : S3 // s = iterF 8 3744 c234.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw234_8 : st 3752 = w234_8.1 := st_next 8 3744 c234.1 t234 w234_8.1 w234_8.2
set_option maxRecDepth 1000000 in
def w234_12 : {s : S3 // s = iterF 12 3744 c234.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw234_12 : st 3756 = w234_12.1 := st_next 12 3744 c234.1 t234 w234_12.1 w234_12.2
set_option maxRecDepth 1000000 in
def w235_4 : {s : S3 // s = iterF 4 3760 c235.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw235_4 : st 3764 = w235_4.1 := st_next 4 3760 c235.1 t235 w235_4.1 w235_4.2
set_option maxRecDepth 1000000 in
def w235_8 : {s : S3 // s = iterF 8 3760 c235.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw235_8 : st 3768 = w235_8.1 := st_next 8 3760 c235.1 t235 w235_8.1 w235_8.2
set_option maxRecDepth 1000000 in
def w235_12 : {s : S3 // s = iterF 12 3760 c235.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw235_12 : st 3772 = w235_12.1 := st_next 12 3760 c235.1 t235 w235_12.1 w235_12.2
set_option maxRecDepth 1000000 in
def w236_4 : {s : S3 // s = iterF 4 3776 c236.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw236_4 : st 3780 = w236_4.1 := st_next 4 3776 c236.1 t236 w236_4.1 w236_4.2
set_option maxRecDepth 1000000 in
def w236_8 : {s : S3 // s = iterF 8 3776 c236.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw236_8 : st 3784 = w236_8.1 := st_next 8 3776 c236.1 t236 w236_8.1 w236_8.2
set_option maxRecDepth 1000000 in
def w236_12 : {s : S3 // s = iterF 12 3776 c236.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw236_12 : st 3788 = w236_12.1 := st_next 12 3776 c236.1 t236 w236_12.1 w236_12.2
set_option maxRecDepth 1000000 in
def w237_4 : {s : S3 // s = iterF 4 3792 c237.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma tw237_4 : st 3796 = w237_4.1 := st_next 4 3792 c237.1 t237 w237_4.1 w237_4.2
set_option maxRecDepth 1000000 in
def u4_1 : {n : ℕ // n = difr 0 3504 3508 c219.1 w219_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_1 : u4_1.1 = u4_1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_2 : {n : ℕ // n = u4_1.1 ||| difr 0 3512 3516 w219_8.1 w219_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_2 : u4_2.1 = u4_2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_3 : {n : ℕ // n = u4_2.1 ||| difr 0 3520 3524 c220.1 w220_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_3 : u4_3.1 = u4_3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_4 : {n : ℕ // n = u4_3.1 ||| difr 0 3528 3532 w220_8.1 w220_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_4 : u4_4.1 = u4_4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_5 : {n : ℕ // n = u4_4.1 ||| difr 0 3536 3540 c221.1 w221_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_5 : u4_5.1 = u4_5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_6 : {n : ℕ // n = u4_5.1 ||| difr 0 3544 3548 w221_8.1 w221_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_6 : u4_6.1 = u4_6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_7 : {n : ℕ // n = u4_6.1 ||| difr 0 3552 3556 c222.1 w222_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_7 : u4_7.1 = u4_7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_8 : {n : ℕ // n = u4_7.1 ||| difr 0 3560 3564 w222_8.1 w222_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_8 : u4_8.1 = u4_8.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_9 : {n : ℕ // n = u4_8.1 ||| difr 0 3568 3572 c223.1 w223_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_9 : u4_9.1 = u4_9.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_10 : {n : ℕ // n = u4_9.1 ||| difr 0 3576 3580 w223_8.1 w223_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_10 : u4_10.1 = u4_10.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_11 : {n : ℕ // n = u4_10.1 ||| difr 0 3584 3588 c224.1 w224_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_11 : u4_11.1 = u4_11.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_12 : {n : ℕ // n = u4_11.1 ||| difr 0 3592 3596 w224_8.1 w224_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_12 : u4_12.1 = u4_12.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_13 : {n : ℕ // n = u4_12.1 ||| difr 0 3600 3604 c225.1 w225_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_13 : u4_13.1 = u4_13.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_14 : {n : ℕ // n = u4_13.1 ||| difr 0 3608 3612 w225_8.1 w225_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_14 : u4_14.1 = u4_14.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_15 : {n : ℕ // n = u4_14.1 ||| difr 0 3616 3620 c226.1 w226_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_15 : u4_15.1 = u4_15.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_16 : {n : ℕ // n = u4_15.1 ||| difr 0 3624 3628 w226_8.1 w226_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_16 : u4_16.1 = u4_16.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_17 : {n : ℕ // n = u4_16.1 ||| difr 0 3632 3636 c227.1 w227_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_17 : u4_17.1 = u4_17.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_18 : {n : ℕ // n = u4_17.1 ||| difr 0 3640 3644 w227_8.1 w227_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_18 : u4_18.1 = u4_18.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_19 : {n : ℕ // n = u4_18.1 ||| difr 0 3648 3652 c228.1 w228_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_19 : u4_19.1 = u4_19.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_20 : {n : ℕ // n = u4_19.1 ||| difr 0 3656 3660 w228_8.1 w228_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_20 : u4_20.1 = u4_20.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_21 : {n : ℕ // n = u4_20.1 ||| difr 0 3664 3668 c229.1 w229_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_21 : u4_21.1 = u4_21.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_22 : {n : ℕ // n = u4_21.1 ||| difr 0 3672 3676 w229_8.1 w229_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_22 : u4_22.1 = u4_22.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_23 : {n : ℕ // n = u4_22.1 ||| difr 0 3680 3684 c230.1 w230_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_23 : u4_23.1 = u4_23.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_24 : {n : ℕ // n = u4_23.1 ||| difr 0 3688 3692 w230_8.1 w230_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_24 : u4_24.1 = u4_24.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_25 : {n : ℕ // n = u4_24.1 ||| difr 0 3696 3700 c231.1 w231_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_25 : u4_25.1 = u4_25.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_26 : {n : ℕ // n = u4_25.1 ||| difr 0 3704 3708 w231_8.1 w231_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_26 : u4_26.1 = u4_26.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_27 : {n : ℕ // n = u4_26.1 ||| difr 0 3712 3716 c232.1 w232_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_27 : u4_27.1 = u4_27.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_28 : {n : ℕ // n = u4_27.1 ||| difr 0 3720 3724 w232_8.1 w232_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_28 : u4_28.1 = u4_28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_29 : {n : ℕ // n = u4_28.1 ||| difr 0 3728 3732 c233.1 w233_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_29 : u4_29.1 = u4_29.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_30 : {n : ℕ // n = u4_29.1 ||| difr 0 3736 3740 w233_8.1 w233_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_30 : u4_30.1 = u4_30.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_31 : {n : ℕ // n = u4_30.1 ||| difr 0 3744 3748 c234.1 w234_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_31 : u4_31.1 = u4_31.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_32 : {n : ℕ // n = u4_31.1 ||| difr 0 3752 3756 w234_8.1 w234_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_32 : u4_32.1 = u4_32.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_33 : {n : ℕ // n = u4_32.1 ||| difr 0 3760 3764 c235.1 w235_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_33 : u4_33.1 = u4_33.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_34 : {n : ℕ // n = u4_33.1 ||| difr 0 3768 3772 w235_8.1 w235_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_34 : u4_34.1 = u4_34.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_35 : {n : ℕ // n = u4_34.1 ||| difr 0 3776 3780 c236.1 w236_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_35 : u4_35.1 = u4_35.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_36 : {n : ℕ // n = u4_35.1 ||| difr 0 3784 3788 w236_8.1 w236_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_36 : u4_36.1 = u4_36.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u4_37 : {n : ℕ // n = u4_36.1 ||| difr 0 3792 3796 c237.1 w237_4.1 1} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu4_37 : u4_37.1 = u4_37.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def mG4 : {n : ℕ // n = mTR.1 ^^^ (u4_37.1 &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def mN4 : {n : ℕ // n = mTR.1 ^^^ (readersF (mTR.1 ^^^ mG4.1) &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def p4_0 : perch 8 0 3504 3508 c219.1 w219_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_1 : perch 8 0 3512 3516 w219_8.1 w219_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_2 : perch 8 0 3520 3524 c220.1 w220_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_3 : perch 8 0 3528 3532 w220_8.1 w220_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_4 : perch 8 0 3536 3540 c221.1 w221_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_5 : perch 8 0 3544 3548 w221_8.1 w221_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_6 : perch 8 0 3552 3556 c222.1 w222_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_7 : perch 8 0 3560 3564 w222_8.1 w222_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_8 : perch 8 0 3568 3572 c223.1 w223_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_9 : perch 8 0 3576 3580 w223_8.1 w223_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_10 : perch 8 0 3584 3588 c224.1 w224_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_11 : perch 8 0 3592 3596 w224_8.1 w224_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_12 : perch 8 0 3600 3604 c225.1 w225_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_13 : perch 8 0 3608 3612 w225_8.1 w225_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_14 : perch 8 0 3616 3620 c226.1 w226_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_15 : perch 8 0 3624 3628 w226_8.1 w226_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_16 : perch 8 0 3632 3636 c227.1 w227_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_17 : perch 8 0 3640 3644 w227_8.1 w227_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_18 : perch 8 0 3648 3652 c228.1 w228_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_19 : perch 8 0 3656 3660 w228_8.1 w228_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_20 : perch 8 0 3664 3668 c229.1 w229_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_21 : perch 8 0 3672 3676 w229_8.1 w229_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_22 : perch 8 0 3680 3684 c230.1 w230_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_23 : perch 8 0 3688 3692 w230_8.1 w230_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_24 : perch 8 0 3696 3700 c231.1 w231_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_25 : perch 8 0 3704 3708 w231_8.1 w231_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_26 : perch 8 0 3712 3716 c232.1 w232_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_27 : perch 8 0 3720 3724 w232_8.1 w232_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_28 : perch 8 0 3728 3732 c233.1 w233_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_29 : perch 8 0 3736 3740 w233_8.1 w233_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_30 : perch 8 0 3744 3748 c234.1 w234_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_31 : perch 8 0 3752 3756 w234_8.1 w234_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_32 : perch 8 0 3760 3764 c235.1 w235_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_33 : perch 8 0 3768 3772 w235_8.1 w235_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_34 : perch 8 0 3776 3780 c236.1 w236_4.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_35 : perch 8 0 3784 3788 w236_8.1 w236_12.1 mG4.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p4_36 : perch 1 0 3792 3796 c237.1 w237_4.1 mG4.1 := by
  unfold perch; decide +kernel
lemma perG4 : ∀ k, k < 289 → (G (3504 + k) ^^^ G (3504 + (k + 4))) &&& mG4.1 = 0 := by
  intro k hk
  by_cases c0 : k < 8
  · exact per_step 3504 4 _ 8 0 3504 3508 0 _ _ t219 tw219_4 p4_0 rfl rfl k (Nat.zero_le k) c0
  have g0 : 8 ≤ k := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : k < 16
  · exact per_step 3504 4 _ 8 0 3512 3516 8 _ _ tw219_8 tw219_12 p4_1 rfl rfl k (g0) c1
  have g1 : 16 ≤ k := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : k < 24
  · exact per_step 3504 4 _ 8 0 3520 3524 16 _ _ t220 tw220_4 p4_2 rfl rfl k (g1) c2
  have g2 : 24 ≤ k := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : k < 32
  · exact per_step 3504 4 _ 8 0 3528 3532 24 _ _ tw220_8 tw220_12 p4_3 rfl rfl k (g2) c3
  have g3 : 32 ≤ k := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : k < 40
  · exact per_step 3504 4 _ 8 0 3536 3540 32 _ _ t221 tw221_4 p4_4 rfl rfl k (g3) c4
  have g4 : 40 ≤ k := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : k < 48
  · exact per_step 3504 4 _ 8 0 3544 3548 40 _ _ tw221_8 tw221_12 p4_5 rfl rfl k (g4) c5
  have g5 : 48 ≤ k := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : k < 56
  · exact per_step 3504 4 _ 8 0 3552 3556 48 _ _ t222 tw222_4 p4_6 rfl rfl k (g5) c6
  have g6 : 56 ≤ k := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : k < 64
  · exact per_step 3504 4 _ 8 0 3560 3564 56 _ _ tw222_8 tw222_12 p4_7 rfl rfl k (g6) c7
  have g7 : 64 ≤ k := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : k < 72
  · exact per_step 3504 4 _ 8 0 3568 3572 64 _ _ t223 tw223_4 p4_8 rfl rfl k (g7) c8
  have g8 : 72 ≤ k := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : k < 80
  · exact per_step 3504 4 _ 8 0 3576 3580 72 _ _ tw223_8 tw223_12 p4_9 rfl rfl k (g8) c9
  have g9 : 80 ≤ k := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : k < 88
  · exact per_step 3504 4 _ 8 0 3584 3588 80 _ _ t224 tw224_4 p4_10 rfl rfl k (g9) c10
  have g10 : 88 ≤ k := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : k < 96
  · exact per_step 3504 4 _ 8 0 3592 3596 88 _ _ tw224_8 tw224_12 p4_11 rfl rfl k (g10) c11
  have g11 : 96 ≤ k := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : k < 104
  · exact per_step 3504 4 _ 8 0 3600 3604 96 _ _ t225 tw225_4 p4_12 rfl rfl k (g11) c12
  have g12 : 104 ≤ k := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : k < 112
  · exact per_step 3504 4 _ 8 0 3608 3612 104 _ _ tw225_8 tw225_12 p4_13 rfl rfl k (g12) c13
  have g13 : 112 ≤ k := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : k < 120
  · exact per_step 3504 4 _ 8 0 3616 3620 112 _ _ t226 tw226_4 p4_14 rfl rfl k (g13) c14
  have g14 : 120 ≤ k := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : k < 128
  · exact per_step 3504 4 _ 8 0 3624 3628 120 _ _ tw226_8 tw226_12 p4_15 rfl rfl k (g14) c15
  have g15 : 128 ≤ k := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : k < 136
  · exact per_step 3504 4 _ 8 0 3632 3636 128 _ _ t227 tw227_4 p4_16 rfl rfl k (g15) c16
  have g16 : 136 ≤ k := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : k < 144
  · exact per_step 3504 4 _ 8 0 3640 3644 136 _ _ tw227_8 tw227_12 p4_17 rfl rfl k (g16) c17
  have g17 : 144 ≤ k := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : k < 152
  · exact per_step 3504 4 _ 8 0 3648 3652 144 _ _ t228 tw228_4 p4_18 rfl rfl k (g17) c18
  have g18 : 152 ≤ k := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : k < 160
  · exact per_step 3504 4 _ 8 0 3656 3660 152 _ _ tw228_8 tw228_12 p4_19 rfl rfl k (g18) c19
  have g19 : 160 ≤ k := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : k < 168
  · exact per_step 3504 4 _ 8 0 3664 3668 160 _ _ t229 tw229_4 p4_20 rfl rfl k (g19) c20
  have g20 : 168 ≤ k := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : k < 176
  · exact per_step 3504 4 _ 8 0 3672 3676 168 _ _ tw229_8 tw229_12 p4_21 rfl rfl k (g20) c21
  have g21 : 176 ≤ k := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : k < 184
  · exact per_step 3504 4 _ 8 0 3680 3684 176 _ _ t230 tw230_4 p4_22 rfl rfl k (g21) c22
  have g22 : 184 ≤ k := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : k < 192
  · exact per_step 3504 4 _ 8 0 3688 3692 184 _ _ tw230_8 tw230_12 p4_23 rfl rfl k (g22) c23
  have g23 : 192 ≤ k := Nat.le_of_not_lt c23
  clear c23 g22
  by_cases c24 : k < 200
  · exact per_step 3504 4 _ 8 0 3696 3700 192 _ _ t231 tw231_4 p4_24 rfl rfl k (g23) c24
  have g24 : 200 ≤ k := Nat.le_of_not_lt c24
  clear c24 g23
  by_cases c25 : k < 208
  · exact per_step 3504 4 _ 8 0 3704 3708 200 _ _ tw231_8 tw231_12 p4_25 rfl rfl k (g24) c25
  have g25 : 208 ≤ k := Nat.le_of_not_lt c25
  clear c25 g24
  by_cases c26 : k < 216
  · exact per_step 3504 4 _ 8 0 3712 3716 208 _ _ t232 tw232_4 p4_26 rfl rfl k (g25) c26
  have g26 : 216 ≤ k := Nat.le_of_not_lt c26
  clear c26 g25
  by_cases c27 : k < 224
  · exact per_step 3504 4 _ 8 0 3720 3724 216 _ _ tw232_8 tw232_12 p4_27 rfl rfl k (g26) c27
  have g27 : 224 ≤ k := Nat.le_of_not_lt c27
  clear c27 g26
  by_cases c28 : k < 232
  · exact per_step 3504 4 _ 8 0 3728 3732 224 _ _ t233 tw233_4 p4_28 rfl rfl k (g27) c28
  have g28 : 232 ≤ k := Nat.le_of_not_lt c28
  clear c28 g27
  by_cases c29 : k < 240
  · exact per_step 3504 4 _ 8 0 3736 3740 232 _ _ tw233_8 tw233_12 p4_29 rfl rfl k (g28) c29
  have g29 : 240 ≤ k := Nat.le_of_not_lt c29
  clear c29 g28
  by_cases c30 : k < 248
  · exact per_step 3504 4 _ 8 0 3744 3748 240 _ _ t234 tw234_4 p4_30 rfl rfl k (g29) c30
  have g30 : 248 ≤ k := Nat.le_of_not_lt c30
  clear c30 g29
  by_cases c31 : k < 256
  · exact per_step 3504 4 _ 8 0 3752 3756 248 _ _ tw234_8 tw234_12 p4_31 rfl rfl k (g30) c31
  have g31 : 256 ≤ k := Nat.le_of_not_lt c31
  clear c31 g30
  by_cases c32 : k < 264
  · exact per_step 3504 4 _ 8 0 3760 3764 256 _ _ t235 tw235_4 p4_32 rfl rfl k (g31) c32
  have g32 : 264 ≤ k := Nat.le_of_not_lt c32
  clear c32 g31
  by_cases c33 : k < 272
  · exact per_step 3504 4 _ 8 0 3768 3772 264 _ _ tw235_8 tw235_12 p4_33 rfl rfl k (g32) c33
  have g33 : 272 ≤ k := Nat.le_of_not_lt c33
  clear c33 g32
  by_cases c34 : k < 280
  · exact per_step 3504 4 _ 8 0 3776 3780 272 _ _ t236 tw236_4 p4_34 rfl rfl k (g33) c34
  have g34 : 280 ≤ k := Nat.le_of_not_lt c34
  clear c34 g33
  by_cases c35 : k < 288
  · exact per_step 3504 4 _ 8 0 3784 3788 280 _ _ tw236_8 tw236_12 p4_35 rfl rfl k (g34) c35
  have g35 : 288 ≤ k := Nat.le_of_not_lt c35
  clear c35 g34
  exact per_step 3504 4 _ 1 0 3792 3796 288 _ _ t237 tw237_4 p4_36 rfl rfl k (g35) hk

set_option maxRecDepth 1000000 in
def u144_1 : {n : ℕ // n = difr 0 3504 3648 c219.1 c228.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_1 : u144_1.1 = u144_1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_2 : {n : ℕ // n = u144_1.1 ||| difr 0 3512 3656 w219_8.1 w228_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_2 : u144_2.1 = u144_2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_3 : {n : ℕ // n = u144_2.1 ||| difr 0 3520 3664 c220.1 c229.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_3 : u144_3.1 = u144_3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_4 : {n : ℕ // n = u144_3.1 ||| difr 0 3528 3672 w220_8.1 w229_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_4 : u144_4.1 = u144_4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_5 : {n : ℕ // n = u144_4.1 ||| difr 0 3536 3680 c221.1 c230.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_5 : u144_5.1 = u144_5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_6 : {n : ℕ // n = u144_5.1 ||| difr 0 3544 3688 w221_8.1 w230_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_6 : u144_6.1 = u144_6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_7 : {n : ℕ // n = u144_6.1 ||| difr 0 3552 3696 c222.1 c231.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_7 : u144_7.1 = u144_7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_8 : {n : ℕ // n = u144_7.1 ||| difr 0 3560 3704 w222_8.1 w231_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_8 : u144_8.1 = u144_8.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_9 : {n : ℕ // n = u144_8.1 ||| difr 0 3568 3712 c223.1 c232.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_9 : u144_9.1 = u144_9.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_10 : {n : ℕ // n = u144_9.1 ||| difr 0 3576 3720 w223_8.1 w232_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_10 : u144_10.1 = u144_10.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_11 : {n : ℕ // n = u144_10.1 ||| difr 0 3584 3728 c224.1 c233.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_11 : u144_11.1 = u144_11.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_12 : {n : ℕ // n = u144_11.1 ||| difr 0 3592 3736 w224_8.1 w233_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_12 : u144_12.1 = u144_12.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_13 : {n : ℕ // n = u144_12.1 ||| difr 0 3600 3744 c225.1 c234.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_13 : u144_13.1 = u144_13.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_14 : {n : ℕ // n = u144_13.1 ||| difr 0 3608 3752 w225_8.1 w234_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_14 : u144_14.1 = u144_14.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_15 : {n : ℕ // n = u144_14.1 ||| difr 0 3616 3760 c226.1 c235.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_15 : u144_15.1 = u144_15.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_16 : {n : ℕ // n = u144_15.1 ||| difr 0 3624 3768 w226_8.1 w235_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_16 : u144_16.1 = u144_16.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_17 : {n : ℕ // n = u144_16.1 ||| difr 0 3632 3776 c227.1 c236.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_17 : u144_17.1 = u144_17.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_18 : {n : ℕ // n = u144_17.1 ||| difr 0 3640 3784 w227_8.1 w236_8.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_18 : u144_18.1 = u144_18.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u144_19 : {n : ℕ // n = u144_18.1 ||| difr 0 3648 3792 c228.1 c237.1 5} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu144_19 : u144_19.1 = u144_19.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def mG144 : {n : ℕ // n = mTR.1 ^^^ (u144_19.1 &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def mN144 : {n : ℕ // n = mTR.1 ^^^ (readersF (mTR.1 ^^^ mG144.1) &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def p144_0 : perch 8 0 3504 3648 c219.1 c228.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_1 : perch 8 0 3512 3656 w219_8.1 w228_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_2 : perch 8 0 3520 3664 c220.1 c229.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_3 : perch 8 0 3528 3672 w220_8.1 w229_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_4 : perch 8 0 3536 3680 c221.1 c230.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_5 : perch 8 0 3544 3688 w221_8.1 w230_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_6 : perch 8 0 3552 3696 c222.1 c231.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_7 : perch 8 0 3560 3704 w222_8.1 w231_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_8 : perch 8 0 3568 3712 c223.1 c232.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_9 : perch 8 0 3576 3720 w223_8.1 w232_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_10 : perch 8 0 3584 3728 c224.1 c233.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_11 : perch 8 0 3592 3736 w224_8.1 w233_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_12 : perch 8 0 3600 3744 c225.1 c234.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_13 : perch 8 0 3608 3752 w225_8.1 w234_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_14 : perch 8 0 3616 3760 c226.1 c235.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_15 : perch 8 0 3624 3768 w226_8.1 w235_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_16 : perch 8 0 3632 3776 c227.1 c236.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_17 : perch 8 0 3640 3784 w227_8.1 w236_8.1 mG144.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p144_18 : perch 5 0 3648 3792 c228.1 c237.1 mG144.1 := by
  unfold perch; decide +kernel
lemma perG144 : ∀ k, k < 149 → (G (3504 + k) ^^^ G (3504 + (k + 144))) &&& mG144.1 = 0 := by
  intro k hk
  by_cases c0 : k < 8
  · exact per_step 3504 144 _ 8 0 3504 3648 0 _ _ t219 t228 p144_0 rfl rfl k (Nat.zero_le k) c0
  have g0 : 8 ≤ k := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : k < 16
  · exact per_step 3504 144 _ 8 0 3512 3656 8 _ _ tw219_8 tw228_8 p144_1 rfl rfl k (g0) c1
  have g1 : 16 ≤ k := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : k < 24
  · exact per_step 3504 144 _ 8 0 3520 3664 16 _ _ t220 t229 p144_2 rfl rfl k (g1) c2
  have g2 : 24 ≤ k := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : k < 32
  · exact per_step 3504 144 _ 8 0 3528 3672 24 _ _ tw220_8 tw229_8 p144_3 rfl rfl k (g2) c3
  have g3 : 32 ≤ k := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : k < 40
  · exact per_step 3504 144 _ 8 0 3536 3680 32 _ _ t221 t230 p144_4 rfl rfl k (g3) c4
  have g4 : 40 ≤ k := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : k < 48
  · exact per_step 3504 144 _ 8 0 3544 3688 40 _ _ tw221_8 tw230_8 p144_5 rfl rfl k (g4) c5
  have g5 : 48 ≤ k := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : k < 56
  · exact per_step 3504 144 _ 8 0 3552 3696 48 _ _ t222 t231 p144_6 rfl rfl k (g5) c6
  have g6 : 56 ≤ k := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : k < 64
  · exact per_step 3504 144 _ 8 0 3560 3704 56 _ _ tw222_8 tw231_8 p144_7 rfl rfl k (g6) c7
  have g7 : 64 ≤ k := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : k < 72
  · exact per_step 3504 144 _ 8 0 3568 3712 64 _ _ t223 t232 p144_8 rfl rfl k (g7) c8
  have g8 : 72 ≤ k := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : k < 80
  · exact per_step 3504 144 _ 8 0 3576 3720 72 _ _ tw223_8 tw232_8 p144_9 rfl rfl k (g8) c9
  have g9 : 80 ≤ k := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : k < 88
  · exact per_step 3504 144 _ 8 0 3584 3728 80 _ _ t224 t233 p144_10 rfl rfl k (g9) c10
  have g10 : 88 ≤ k := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : k < 96
  · exact per_step 3504 144 _ 8 0 3592 3736 88 _ _ tw224_8 tw233_8 p144_11 rfl rfl k (g10) c11
  have g11 : 96 ≤ k := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : k < 104
  · exact per_step 3504 144 _ 8 0 3600 3744 96 _ _ t225 t234 p144_12 rfl rfl k (g11) c12
  have g12 : 104 ≤ k := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : k < 112
  · exact per_step 3504 144 _ 8 0 3608 3752 104 _ _ tw225_8 tw234_8 p144_13 rfl rfl k (g12) c13
  have g13 : 112 ≤ k := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : k < 120
  · exact per_step 3504 144 _ 8 0 3616 3760 112 _ _ t226 t235 p144_14 rfl rfl k (g13) c14
  have g14 : 120 ≤ k := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : k < 128
  · exact per_step 3504 144 _ 8 0 3624 3768 120 _ _ tw226_8 tw235_8 p144_15 rfl rfl k (g14) c15
  have g15 : 128 ≤ k := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : k < 136
  · exact per_step 3504 144 _ 8 0 3632 3776 128 _ _ t227 t236 p144_16 rfl rfl k (g15) c16
  have g16 : 136 ≤ k := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : k < 144
  · exact per_step 3504 144 _ 8 0 3640 3784 136 _ _ tw227_8 tw236_8 p144_17 rfl rfl k (g16) c17
  have g17 : 144 ≤ k := Nat.le_of_not_lt c17
  clear c17 g16
  exact per_step 3504 144 _ 5 0 3648 3792 144 _ _ t228 t237 p144_18 rfl rfl k (g17) hk

set_option maxRecDepth 1000000 in
def u100_1 : {n : ℕ // n = difr 0 3504 3604 c219.1 w225_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_1 : u100_1.1 = u100_1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_2 : {n : ℕ // n = u100_1.1 ||| difr 0 3512 3612 w219_8.1 w225_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_2 : u100_2.1 = u100_2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_3 : {n : ℕ // n = u100_2.1 ||| difr 0 3520 3620 c220.1 w226_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_3 : u100_3.1 = u100_3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_4 : {n : ℕ // n = u100_3.1 ||| difr 0 3528 3628 w220_8.1 w226_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_4 : u100_4.1 = u100_4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_5 : {n : ℕ // n = u100_4.1 ||| difr 0 3536 3636 c221.1 w227_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_5 : u100_5.1 = u100_5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_6 : {n : ℕ // n = u100_5.1 ||| difr 0 3544 3644 w221_8.1 w227_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_6 : u100_6.1 = u100_6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_7 : {n : ℕ // n = u100_6.1 ||| difr 0 3552 3652 c222.1 w228_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_7 : u100_7.1 = u100_7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_8 : {n : ℕ // n = u100_7.1 ||| difr 0 3560 3660 w222_8.1 w228_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_8 : u100_8.1 = u100_8.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_9 : {n : ℕ // n = u100_8.1 ||| difr 0 3568 3668 c223.1 w229_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_9 : u100_9.1 = u100_9.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_10 : {n : ℕ // n = u100_9.1 ||| difr 0 3576 3676 w223_8.1 w229_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_10 : u100_10.1 = u100_10.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_11 : {n : ℕ // n = u100_10.1 ||| difr 0 3584 3684 c224.1 w230_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_11 : u100_11.1 = u100_11.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_12 : {n : ℕ // n = u100_11.1 ||| difr 0 3592 3692 w224_8.1 w230_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_12 : u100_12.1 = u100_12.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_13 : {n : ℕ // n = u100_12.1 ||| difr 0 3600 3700 c225.1 w231_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_13 : u100_13.1 = u100_13.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_14 : {n : ℕ // n = u100_13.1 ||| difr 0 3608 3708 w225_8.1 w231_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_14 : u100_14.1 = u100_14.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_15 : {n : ℕ // n = u100_14.1 ||| difr 0 3616 3716 c226.1 w232_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_15 : u100_15.1 = u100_15.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_16 : {n : ℕ // n = u100_15.1 ||| difr 0 3624 3724 w226_8.1 w232_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_16 : u100_16.1 = u100_16.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_17 : {n : ℕ // n = u100_16.1 ||| difr 0 3632 3732 c227.1 w233_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_17 : u100_17.1 = u100_17.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_18 : {n : ℕ // n = u100_17.1 ||| difr 0 3640 3740 w227_8.1 w233_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_18 : u100_18.1 = u100_18.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_19 : {n : ℕ // n = u100_18.1 ||| difr 0 3648 3748 c228.1 w234_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_19 : u100_19.1 = u100_19.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_20 : {n : ℕ // n = u100_19.1 ||| difr 0 3656 3756 w228_8.1 w234_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_20 : u100_20.1 = u100_20.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_21 : {n : ℕ // n = u100_20.1 ||| difr 0 3664 3764 c229.1 w235_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_21 : u100_21.1 = u100_21.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_22 : {n : ℕ // n = u100_21.1 ||| difr 0 3672 3772 w229_8.1 w235_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_22 : u100_22.1 = u100_22.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_23 : {n : ℕ // n = u100_22.1 ||| difr 0 3680 3780 c230.1 w236_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_23 : u100_23.1 = u100_23.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_24 : {n : ℕ // n = u100_23.1 ||| difr 0 3688 3788 w230_8.1 w236_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_24 : u100_24.1 = u100_24.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u100_25 : {n : ℕ // n = u100_24.1 ||| difr 0 3696 3796 c231.1 w237_4.1 1} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu100_25 : u100_25.1 = u100_25.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def mG100 : {n : ℕ // n = mTR.1 ^^^ (u100_25.1 &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def mN100 : {n : ℕ // n = mTR.1 ^^^ (readersF (mTR.1 ^^^ mG100.1) &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def p100_0 : perch 8 0 3504 3604 c219.1 w225_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_1 : perch 8 0 3512 3612 w219_8.1 w225_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_2 : perch 8 0 3520 3620 c220.1 w226_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_3 : perch 8 0 3528 3628 w220_8.1 w226_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_4 : perch 8 0 3536 3636 c221.1 w227_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_5 : perch 8 0 3544 3644 w221_8.1 w227_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_6 : perch 8 0 3552 3652 c222.1 w228_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_7 : perch 8 0 3560 3660 w222_8.1 w228_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_8 : perch 8 0 3568 3668 c223.1 w229_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_9 : perch 8 0 3576 3676 w223_8.1 w229_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_10 : perch 8 0 3584 3684 c224.1 w230_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_11 : perch 8 0 3592 3692 w224_8.1 w230_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_12 : perch 8 0 3600 3700 c225.1 w231_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_13 : perch 8 0 3608 3708 w225_8.1 w231_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_14 : perch 8 0 3616 3716 c226.1 w232_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_15 : perch 8 0 3624 3724 w226_8.1 w232_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_16 : perch 8 0 3632 3732 c227.1 w233_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_17 : perch 8 0 3640 3740 w227_8.1 w233_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_18 : perch 8 0 3648 3748 c228.1 w234_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_19 : perch 8 0 3656 3756 w228_8.1 w234_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_20 : perch 8 0 3664 3764 c229.1 w235_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_21 : perch 8 0 3672 3772 w229_8.1 w235_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_22 : perch 8 0 3680 3780 c230.1 w236_4.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_23 : perch 8 0 3688 3788 w230_8.1 w236_12.1 mG100.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p100_24 : perch 1 0 3696 3796 c231.1 w237_4.1 mG100.1 := by
  unfold perch; decide +kernel
lemma perG100 : ∀ k, k < 193 → (G (3504 + k) ^^^ G (3504 + (k + 100))) &&& mG100.1 = 0 := by
  intro k hk
  by_cases c0 : k < 8
  · exact per_step 3504 100 _ 8 0 3504 3604 0 _ _ t219 tw225_4 p100_0 rfl rfl k (Nat.zero_le k) c0
  have g0 : 8 ≤ k := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : k < 16
  · exact per_step 3504 100 _ 8 0 3512 3612 8 _ _ tw219_8 tw225_12 p100_1 rfl rfl k (g0) c1
  have g1 : 16 ≤ k := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : k < 24
  · exact per_step 3504 100 _ 8 0 3520 3620 16 _ _ t220 tw226_4 p100_2 rfl rfl k (g1) c2
  have g2 : 24 ≤ k := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : k < 32
  · exact per_step 3504 100 _ 8 0 3528 3628 24 _ _ tw220_8 tw226_12 p100_3 rfl rfl k (g2) c3
  have g3 : 32 ≤ k := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : k < 40
  · exact per_step 3504 100 _ 8 0 3536 3636 32 _ _ t221 tw227_4 p100_4 rfl rfl k (g3) c4
  have g4 : 40 ≤ k := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : k < 48
  · exact per_step 3504 100 _ 8 0 3544 3644 40 _ _ tw221_8 tw227_12 p100_5 rfl rfl k (g4) c5
  have g5 : 48 ≤ k := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : k < 56
  · exact per_step 3504 100 _ 8 0 3552 3652 48 _ _ t222 tw228_4 p100_6 rfl rfl k (g5) c6
  have g6 : 56 ≤ k := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : k < 64
  · exact per_step 3504 100 _ 8 0 3560 3660 56 _ _ tw222_8 tw228_12 p100_7 rfl rfl k (g6) c7
  have g7 : 64 ≤ k := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : k < 72
  · exact per_step 3504 100 _ 8 0 3568 3668 64 _ _ t223 tw229_4 p100_8 rfl rfl k (g7) c8
  have g8 : 72 ≤ k := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : k < 80
  · exact per_step 3504 100 _ 8 0 3576 3676 72 _ _ tw223_8 tw229_12 p100_9 rfl rfl k (g8) c9
  have g9 : 80 ≤ k := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : k < 88
  · exact per_step 3504 100 _ 8 0 3584 3684 80 _ _ t224 tw230_4 p100_10 rfl rfl k (g9) c10
  have g10 : 88 ≤ k := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : k < 96
  · exact per_step 3504 100 _ 8 0 3592 3692 88 _ _ tw224_8 tw230_12 p100_11 rfl rfl k (g10) c11
  have g11 : 96 ≤ k := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : k < 104
  · exact per_step 3504 100 _ 8 0 3600 3700 96 _ _ t225 tw231_4 p100_12 rfl rfl k (g11) c12
  have g12 : 104 ≤ k := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : k < 112
  · exact per_step 3504 100 _ 8 0 3608 3708 104 _ _ tw225_8 tw231_12 p100_13 rfl rfl k (g12) c13
  have g13 : 112 ≤ k := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : k < 120
  · exact per_step 3504 100 _ 8 0 3616 3716 112 _ _ t226 tw232_4 p100_14 rfl rfl k (g13) c14
  have g14 : 120 ≤ k := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : k < 128
  · exact per_step 3504 100 _ 8 0 3624 3724 120 _ _ tw226_8 tw232_12 p100_15 rfl rfl k (g14) c15
  have g15 : 128 ≤ k := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : k < 136
  · exact per_step 3504 100 _ 8 0 3632 3732 128 _ _ t227 tw233_4 p100_16 rfl rfl k (g15) c16
  have g16 : 136 ≤ k := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : k < 144
  · exact per_step 3504 100 _ 8 0 3640 3740 136 _ _ tw227_8 tw233_12 p100_17 rfl rfl k (g16) c17
  have g17 : 144 ≤ k := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : k < 152
  · exact per_step 3504 100 _ 8 0 3648 3748 144 _ _ t228 tw234_4 p100_18 rfl rfl k (g17) c18
  have g18 : 152 ≤ k := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : k < 160
  · exact per_step 3504 100 _ 8 0 3656 3756 152 _ _ tw228_8 tw234_12 p100_19 rfl rfl k (g18) c19
  have g19 : 160 ≤ k := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : k < 168
  · exact per_step 3504 100 _ 8 0 3664 3764 160 _ _ t229 tw235_4 p100_20 rfl rfl k (g19) c20
  have g20 : 168 ≤ k := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : k < 176
  · exact per_step 3504 100 _ 8 0 3672 3772 168 _ _ tw229_8 tw235_12 p100_21 rfl rfl k (g20) c21
  have g21 : 176 ≤ k := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : k < 184
  · exact per_step 3504 100 _ 8 0 3680 3780 176 _ _ t230 tw236_4 p100_22 rfl rfl k (g21) c22
  have g22 : 184 ≤ k := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : k < 192
  · exact per_step 3504 100 _ 8 0 3688 3788 184 _ _ tw230_8 tw236_12 p100_23 rfl rfl k (g22) c23
  have g23 : 192 ≤ k := Nat.le_of_not_lt c23
  clear c23 g22
  exact per_step 3504 100 _ 1 0 3696 3796 192 _ _ t231 tw237_4 p100_24 rfl rfl k (g23) hk

set_option maxRecDepth 1000000 in
def u28_1 : {n : ℕ // n = difr 0 3504 3532 c219.1 w220_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_1 : u28_1.1 = u28_1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_2 : {n : ℕ // n = u28_1.1 ||| difr 0 3512 3540 w219_8.1 w221_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_2 : u28_2.1 = u28_2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_3 : {n : ℕ // n = u28_2.1 ||| difr 0 3520 3548 c220.1 w221_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_3 : u28_3.1 = u28_3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_4 : {n : ℕ // n = u28_3.1 ||| difr 0 3528 3556 w220_8.1 w222_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_4 : u28_4.1 = u28_4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_5 : {n : ℕ // n = u28_4.1 ||| difr 0 3536 3564 c221.1 w222_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_5 : u28_5.1 = u28_5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_6 : {n : ℕ // n = u28_5.1 ||| difr 0 3544 3572 w221_8.1 w223_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_6 : u28_6.1 = u28_6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_7 : {n : ℕ // n = u28_6.1 ||| difr 0 3552 3580 c222.1 w223_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_7 : u28_7.1 = u28_7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_8 : {n : ℕ // n = u28_7.1 ||| difr 0 3560 3588 w222_8.1 w224_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_8 : u28_8.1 = u28_8.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_9 : {n : ℕ // n = u28_8.1 ||| difr 0 3568 3596 c223.1 w224_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_9 : u28_9.1 = u28_9.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_10 : {n : ℕ // n = u28_9.1 ||| difr 0 3576 3604 w223_8.1 w225_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_10 : u28_10.1 = u28_10.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_11 : {n : ℕ // n = u28_10.1 ||| difr 0 3584 3612 c224.1 w225_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_11 : u28_11.1 = u28_11.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_12 : {n : ℕ // n = u28_11.1 ||| difr 0 3592 3620 w224_8.1 w226_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_12 : u28_12.1 = u28_12.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_13 : {n : ℕ // n = u28_12.1 ||| difr 0 3600 3628 c225.1 w226_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_13 : u28_13.1 = u28_13.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_14 : {n : ℕ // n = u28_13.1 ||| difr 0 3608 3636 w225_8.1 w227_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_14 : u28_14.1 = u28_14.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_15 : {n : ℕ // n = u28_14.1 ||| difr 0 3616 3644 c226.1 w227_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_15 : u28_15.1 = u28_15.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_16 : {n : ℕ // n = u28_15.1 ||| difr 0 3624 3652 w226_8.1 w228_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_16 : u28_16.1 = u28_16.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_17 : {n : ℕ // n = u28_16.1 ||| difr 0 3632 3660 c227.1 w228_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_17 : u28_17.1 = u28_17.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_18 : {n : ℕ // n = u28_17.1 ||| difr 0 3640 3668 w227_8.1 w229_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_18 : u28_18.1 = u28_18.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_19 : {n : ℕ // n = u28_18.1 ||| difr 0 3648 3676 c228.1 w229_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_19 : u28_19.1 = u28_19.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_20 : {n : ℕ // n = u28_19.1 ||| difr 0 3656 3684 w228_8.1 w230_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_20 : u28_20.1 = u28_20.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_21 : {n : ℕ // n = u28_20.1 ||| difr 0 3664 3692 c229.1 w230_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_21 : u28_21.1 = u28_21.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_22 : {n : ℕ // n = u28_21.1 ||| difr 0 3672 3700 w229_8.1 w231_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_22 : u28_22.1 = u28_22.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_23 : {n : ℕ // n = u28_22.1 ||| difr 0 3680 3708 c230.1 w231_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_23 : u28_23.1 = u28_23.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_24 : {n : ℕ // n = u28_23.1 ||| difr 0 3688 3716 w230_8.1 w232_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_24 : u28_24.1 = u28_24.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_25 : {n : ℕ // n = u28_24.1 ||| difr 0 3696 3724 c231.1 w232_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_25 : u28_25.1 = u28_25.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_26 : {n : ℕ // n = u28_25.1 ||| difr 0 3704 3732 w231_8.1 w233_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_26 : u28_26.1 = u28_26.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_27 : {n : ℕ // n = u28_26.1 ||| difr 0 3712 3740 c232.1 w233_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_27 : u28_27.1 = u28_27.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_28 : {n : ℕ // n = u28_27.1 ||| difr 0 3720 3748 w232_8.1 w234_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_28 : u28_28.1 = u28_28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_29 : {n : ℕ // n = u28_28.1 ||| difr 0 3728 3756 c233.1 w234_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_29 : u28_29.1 = u28_29.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_30 : {n : ℕ // n = u28_29.1 ||| difr 0 3736 3764 w233_8.1 w235_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_30 : u28_30.1 = u28_30.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_31 : {n : ℕ // n = u28_30.1 ||| difr 0 3744 3772 c234.1 w235_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_31 : u28_31.1 = u28_31.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_32 : {n : ℕ // n = u28_31.1 ||| difr 0 3752 3780 w234_8.1 w236_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_32 : u28_32.1 = u28_32.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_33 : {n : ℕ // n = u28_32.1 ||| difr 0 3760 3788 c235.1 w236_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_33 : u28_33.1 = u28_33.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u28_34 : {n : ℕ // n = u28_33.1 ||| difr 0 3768 3796 w235_8.1 w237_4.1 1} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu28_34 : u28_34.1 = u28_34.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def mG28 : {n : ℕ // n = mTR.1 ^^^ (u28_34.1 &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def mN28 : {n : ℕ // n = mTR.1 ^^^ (readersF (mTR.1 ^^^ mG28.1) &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def p28_0 : perch 8 0 3504 3532 c219.1 w220_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_1 : perch 8 0 3512 3540 w219_8.1 w221_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_2 : perch 8 0 3520 3548 c220.1 w221_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_3 : perch 8 0 3528 3556 w220_8.1 w222_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_4 : perch 8 0 3536 3564 c221.1 w222_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_5 : perch 8 0 3544 3572 w221_8.1 w223_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_6 : perch 8 0 3552 3580 c222.1 w223_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_7 : perch 8 0 3560 3588 w222_8.1 w224_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_8 : perch 8 0 3568 3596 c223.1 w224_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_9 : perch 8 0 3576 3604 w223_8.1 w225_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_10 : perch 8 0 3584 3612 c224.1 w225_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_11 : perch 8 0 3592 3620 w224_8.1 w226_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_12 : perch 8 0 3600 3628 c225.1 w226_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_13 : perch 8 0 3608 3636 w225_8.1 w227_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_14 : perch 8 0 3616 3644 c226.1 w227_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_15 : perch 8 0 3624 3652 w226_8.1 w228_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_16 : perch 8 0 3632 3660 c227.1 w228_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_17 : perch 8 0 3640 3668 w227_8.1 w229_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_18 : perch 8 0 3648 3676 c228.1 w229_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_19 : perch 8 0 3656 3684 w228_8.1 w230_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_20 : perch 8 0 3664 3692 c229.1 w230_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_21 : perch 8 0 3672 3700 w229_8.1 w231_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_22 : perch 8 0 3680 3708 c230.1 w231_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_23 : perch 8 0 3688 3716 w230_8.1 w232_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_24 : perch 8 0 3696 3724 c231.1 w232_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_25 : perch 8 0 3704 3732 w231_8.1 w233_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_26 : perch 8 0 3712 3740 c232.1 w233_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_27 : perch 8 0 3720 3748 w232_8.1 w234_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_28 : perch 8 0 3728 3756 c233.1 w234_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_29 : perch 8 0 3736 3764 w233_8.1 w235_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_30 : perch 8 0 3744 3772 c234.1 w235_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_31 : perch 8 0 3752 3780 w234_8.1 w236_4.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_32 : perch 8 0 3760 3788 c235.1 w236_12.1 mG28.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p28_33 : perch 1 0 3768 3796 w235_8.1 w237_4.1 mG28.1 := by
  unfold perch; decide +kernel
lemma perG28 : ∀ k, k < 265 → (G (3504 + k) ^^^ G (3504 + (k + 28))) &&& mG28.1 = 0 := by
  intro k hk
  by_cases c0 : k < 8
  · exact per_step 3504 28 _ 8 0 3504 3532 0 _ _ t219 tw220_12 p28_0 rfl rfl k (Nat.zero_le k) c0
  have g0 : 8 ≤ k := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : k < 16
  · exact per_step 3504 28 _ 8 0 3512 3540 8 _ _ tw219_8 tw221_4 p28_1 rfl rfl k (g0) c1
  have g1 : 16 ≤ k := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : k < 24
  · exact per_step 3504 28 _ 8 0 3520 3548 16 _ _ t220 tw221_12 p28_2 rfl rfl k (g1) c2
  have g2 : 24 ≤ k := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : k < 32
  · exact per_step 3504 28 _ 8 0 3528 3556 24 _ _ tw220_8 tw222_4 p28_3 rfl rfl k (g2) c3
  have g3 : 32 ≤ k := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : k < 40
  · exact per_step 3504 28 _ 8 0 3536 3564 32 _ _ t221 tw222_12 p28_4 rfl rfl k (g3) c4
  have g4 : 40 ≤ k := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : k < 48
  · exact per_step 3504 28 _ 8 0 3544 3572 40 _ _ tw221_8 tw223_4 p28_5 rfl rfl k (g4) c5
  have g5 : 48 ≤ k := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : k < 56
  · exact per_step 3504 28 _ 8 0 3552 3580 48 _ _ t222 tw223_12 p28_6 rfl rfl k (g5) c6
  have g6 : 56 ≤ k := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : k < 64
  · exact per_step 3504 28 _ 8 0 3560 3588 56 _ _ tw222_8 tw224_4 p28_7 rfl rfl k (g6) c7
  have g7 : 64 ≤ k := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : k < 72
  · exact per_step 3504 28 _ 8 0 3568 3596 64 _ _ t223 tw224_12 p28_8 rfl rfl k (g7) c8
  have g8 : 72 ≤ k := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : k < 80
  · exact per_step 3504 28 _ 8 0 3576 3604 72 _ _ tw223_8 tw225_4 p28_9 rfl rfl k (g8) c9
  have g9 : 80 ≤ k := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : k < 88
  · exact per_step 3504 28 _ 8 0 3584 3612 80 _ _ t224 tw225_12 p28_10 rfl rfl k (g9) c10
  have g10 : 88 ≤ k := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : k < 96
  · exact per_step 3504 28 _ 8 0 3592 3620 88 _ _ tw224_8 tw226_4 p28_11 rfl rfl k (g10) c11
  have g11 : 96 ≤ k := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : k < 104
  · exact per_step 3504 28 _ 8 0 3600 3628 96 _ _ t225 tw226_12 p28_12 rfl rfl k (g11) c12
  have g12 : 104 ≤ k := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : k < 112
  · exact per_step 3504 28 _ 8 0 3608 3636 104 _ _ tw225_8 tw227_4 p28_13 rfl rfl k (g12) c13
  have g13 : 112 ≤ k := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : k < 120
  · exact per_step 3504 28 _ 8 0 3616 3644 112 _ _ t226 tw227_12 p28_14 rfl rfl k (g13) c14
  have g14 : 120 ≤ k := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : k < 128
  · exact per_step 3504 28 _ 8 0 3624 3652 120 _ _ tw226_8 tw228_4 p28_15 rfl rfl k (g14) c15
  have g15 : 128 ≤ k := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : k < 136
  · exact per_step 3504 28 _ 8 0 3632 3660 128 _ _ t227 tw228_12 p28_16 rfl rfl k (g15) c16
  have g16 : 136 ≤ k := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : k < 144
  · exact per_step 3504 28 _ 8 0 3640 3668 136 _ _ tw227_8 tw229_4 p28_17 rfl rfl k (g16) c17
  have g17 : 144 ≤ k := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : k < 152
  · exact per_step 3504 28 _ 8 0 3648 3676 144 _ _ t228 tw229_12 p28_18 rfl rfl k (g17) c18
  have g18 : 152 ≤ k := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : k < 160
  · exact per_step 3504 28 _ 8 0 3656 3684 152 _ _ tw228_8 tw230_4 p28_19 rfl rfl k (g18) c19
  have g19 : 160 ≤ k := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : k < 168
  · exact per_step 3504 28 _ 8 0 3664 3692 160 _ _ t229 tw230_12 p28_20 rfl rfl k (g19) c20
  have g20 : 168 ≤ k := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : k < 176
  · exact per_step 3504 28 _ 8 0 3672 3700 168 _ _ tw229_8 tw231_4 p28_21 rfl rfl k (g20) c21
  have g21 : 176 ≤ k := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : k < 184
  · exact per_step 3504 28 _ 8 0 3680 3708 176 _ _ t230 tw231_12 p28_22 rfl rfl k (g21) c22
  have g22 : 184 ≤ k := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : k < 192
  · exact per_step 3504 28 _ 8 0 3688 3716 184 _ _ tw230_8 tw232_4 p28_23 rfl rfl k (g22) c23
  have g23 : 192 ≤ k := Nat.le_of_not_lt c23
  clear c23 g22
  by_cases c24 : k < 200
  · exact per_step 3504 28 _ 8 0 3696 3724 192 _ _ t231 tw232_12 p28_24 rfl rfl k (g23) c24
  have g24 : 200 ≤ k := Nat.le_of_not_lt c24
  clear c24 g23
  by_cases c25 : k < 208
  · exact per_step 3504 28 _ 8 0 3704 3732 200 _ _ tw231_8 tw233_4 p28_25 rfl rfl k (g24) c25
  have g25 : 208 ≤ k := Nat.le_of_not_lt c25
  clear c25 g24
  by_cases c26 : k < 216
  · exact per_step 3504 28 _ 8 0 3712 3740 208 _ _ t232 tw233_12 p28_26 rfl rfl k (g25) c26
  have g26 : 216 ≤ k := Nat.le_of_not_lt c26
  clear c26 g25
  by_cases c27 : k < 224
  · exact per_step 3504 28 _ 8 0 3720 3748 216 _ _ tw232_8 tw234_4 p28_27 rfl rfl k (g26) c27
  have g27 : 224 ≤ k := Nat.le_of_not_lt c27
  clear c27 g26
  by_cases c28 : k < 232
  · exact per_step 3504 28 _ 8 0 3728 3756 224 _ _ t233 tw234_12 p28_28 rfl rfl k (g27) c28
  have g28 : 232 ≤ k := Nat.le_of_not_lt c28
  clear c28 g27
  by_cases c29 : k < 240
  · exact per_step 3504 28 _ 8 0 3736 3764 232 _ _ tw233_8 tw235_4 p28_29 rfl rfl k (g28) c29
  have g29 : 240 ≤ k := Nat.le_of_not_lt c29
  clear c29 g28
  by_cases c30 : k < 248
  · exact per_step 3504 28 _ 8 0 3744 3772 240 _ _ t234 tw235_12 p28_30 rfl rfl k (g29) c30
  have g30 : 248 ≤ k := Nat.le_of_not_lt c30
  clear c30 g29
  by_cases c31 : k < 256
  · exact per_step 3504 28 _ 8 0 3752 3780 248 _ _ tw234_8 tw236_4 p28_31 rfl rfl k (g30) c31
  have g31 : 256 ≤ k := Nat.le_of_not_lt c31
  clear c31 g30
  by_cases c32 : k < 264
  · exact per_step 3504 28 _ 8 0 3760 3788 256 _ _ t235 tw236_12 p28_32 rfl rfl k (g31) c32
  have g32 : 264 ≤ k := Nat.le_of_not_lt c32
  clear c32 g31
  exact per_step 3504 28 _ 1 0 3768 3796 264 _ _ tw235_8 tw237_4 p28_33 rfl rfl k (g32) hk

set_option maxRecDepth 1000000 in
def u44_1 : {n : ℕ // n = difr 0 3504 3548 c219.1 w221_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_1 : u44_1.1 = u44_1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_2 : {n : ℕ // n = u44_1.1 ||| difr 0 3512 3556 w219_8.1 w222_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_2 : u44_2.1 = u44_2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_3 : {n : ℕ // n = u44_2.1 ||| difr 0 3520 3564 c220.1 w222_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_3 : u44_3.1 = u44_3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_4 : {n : ℕ // n = u44_3.1 ||| difr 0 3528 3572 w220_8.1 w223_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_4 : u44_4.1 = u44_4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_5 : {n : ℕ // n = u44_4.1 ||| difr 0 3536 3580 c221.1 w223_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_5 : u44_5.1 = u44_5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_6 : {n : ℕ // n = u44_5.1 ||| difr 0 3544 3588 w221_8.1 w224_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_6 : u44_6.1 = u44_6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_7 : {n : ℕ // n = u44_6.1 ||| difr 0 3552 3596 c222.1 w224_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_7 : u44_7.1 = u44_7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_8 : {n : ℕ // n = u44_7.1 ||| difr 0 3560 3604 w222_8.1 w225_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_8 : u44_8.1 = u44_8.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_9 : {n : ℕ // n = u44_8.1 ||| difr 0 3568 3612 c223.1 w225_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_9 : u44_9.1 = u44_9.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_10 : {n : ℕ // n = u44_9.1 ||| difr 0 3576 3620 w223_8.1 w226_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_10 : u44_10.1 = u44_10.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_11 : {n : ℕ // n = u44_10.1 ||| difr 0 3584 3628 c224.1 w226_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_11 : u44_11.1 = u44_11.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_12 : {n : ℕ // n = u44_11.1 ||| difr 0 3592 3636 w224_8.1 w227_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_12 : u44_12.1 = u44_12.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_13 : {n : ℕ // n = u44_12.1 ||| difr 0 3600 3644 c225.1 w227_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_13 : u44_13.1 = u44_13.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_14 : {n : ℕ // n = u44_13.1 ||| difr 0 3608 3652 w225_8.1 w228_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_14 : u44_14.1 = u44_14.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_15 : {n : ℕ // n = u44_14.1 ||| difr 0 3616 3660 c226.1 w228_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_15 : u44_15.1 = u44_15.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_16 : {n : ℕ // n = u44_15.1 ||| difr 0 3624 3668 w226_8.1 w229_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_16 : u44_16.1 = u44_16.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_17 : {n : ℕ // n = u44_16.1 ||| difr 0 3632 3676 c227.1 w229_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_17 : u44_17.1 = u44_17.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_18 : {n : ℕ // n = u44_17.1 ||| difr 0 3640 3684 w227_8.1 w230_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_18 : u44_18.1 = u44_18.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_19 : {n : ℕ // n = u44_18.1 ||| difr 0 3648 3692 c228.1 w230_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_19 : u44_19.1 = u44_19.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_20 : {n : ℕ // n = u44_19.1 ||| difr 0 3656 3700 w228_8.1 w231_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_20 : u44_20.1 = u44_20.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_21 : {n : ℕ // n = u44_20.1 ||| difr 0 3664 3708 c229.1 w231_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_21 : u44_21.1 = u44_21.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_22 : {n : ℕ // n = u44_21.1 ||| difr 0 3672 3716 w229_8.1 w232_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_22 : u44_22.1 = u44_22.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_23 : {n : ℕ // n = u44_22.1 ||| difr 0 3680 3724 c230.1 w232_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_23 : u44_23.1 = u44_23.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_24 : {n : ℕ // n = u44_23.1 ||| difr 0 3688 3732 w230_8.1 w233_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_24 : u44_24.1 = u44_24.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_25 : {n : ℕ // n = u44_24.1 ||| difr 0 3696 3740 c231.1 w233_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_25 : u44_25.1 = u44_25.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_26 : {n : ℕ // n = u44_25.1 ||| difr 0 3704 3748 w231_8.1 w234_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_26 : u44_26.1 = u44_26.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_27 : {n : ℕ // n = u44_26.1 ||| difr 0 3712 3756 c232.1 w234_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_27 : u44_27.1 = u44_27.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_28 : {n : ℕ // n = u44_27.1 ||| difr 0 3720 3764 w232_8.1 w235_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_28 : u44_28.1 = u44_28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_29 : {n : ℕ // n = u44_28.1 ||| difr 0 3728 3772 c233.1 w235_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_29 : u44_29.1 = u44_29.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_30 : {n : ℕ // n = u44_29.1 ||| difr 0 3736 3780 w233_8.1 w236_4.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_30 : u44_30.1 = u44_30.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_31 : {n : ℕ // n = u44_30.1 ||| difr 0 3744 3788 c234.1 w236_12.1 8} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_31 : u44_31.1 = u44_31.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def u44_32 : {n : ℕ // n = u44_31.1 ||| difr 0 3752 3796 w234_8.1 w237_4.1 1} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def bu44_32 : u44_32.1 = u44_32.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def mG44 : {n : ℕ // n = mTR.1 ^^^ (u44_32.1 &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def mN44 : {n : ℕ // n = mTR.1 ^^^ (readersF (mTR.1 ^^^ mG44.1) &&& mTR.1)} := ⟨_, by conv => rhs; whnf⟩
set_option maxRecDepth 1000000 in
def p44_0 : perch 8 0 3504 3548 c219.1 w221_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_1 : perch 8 0 3512 3556 w219_8.1 w222_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_2 : perch 8 0 3520 3564 c220.1 w222_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_3 : perch 8 0 3528 3572 w220_8.1 w223_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_4 : perch 8 0 3536 3580 c221.1 w223_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_5 : perch 8 0 3544 3588 w221_8.1 w224_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_6 : perch 8 0 3552 3596 c222.1 w224_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_7 : perch 8 0 3560 3604 w222_8.1 w225_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_8 : perch 8 0 3568 3612 c223.1 w225_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_9 : perch 8 0 3576 3620 w223_8.1 w226_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_10 : perch 8 0 3584 3628 c224.1 w226_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_11 : perch 8 0 3592 3636 w224_8.1 w227_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_12 : perch 8 0 3600 3644 c225.1 w227_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_13 : perch 8 0 3608 3652 w225_8.1 w228_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_14 : perch 8 0 3616 3660 c226.1 w228_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_15 : perch 8 0 3624 3668 w226_8.1 w229_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_16 : perch 8 0 3632 3676 c227.1 w229_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_17 : perch 8 0 3640 3684 w227_8.1 w230_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_18 : perch 8 0 3648 3692 c228.1 w230_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_19 : perch 8 0 3656 3700 w228_8.1 w231_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_20 : perch 8 0 3664 3708 c229.1 w231_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_21 : perch 8 0 3672 3716 w229_8.1 w232_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_22 : perch 8 0 3680 3724 c230.1 w232_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_23 : perch 8 0 3688 3732 w230_8.1 w233_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_24 : perch 8 0 3696 3740 c231.1 w233_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_25 : perch 8 0 3704 3748 w231_8.1 w234_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_26 : perch 8 0 3712 3756 c232.1 w234_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_27 : perch 8 0 3720 3764 w232_8.1 w235_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_28 : perch 8 0 3728 3772 c233.1 w235_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_29 : perch 8 0 3736 3780 w233_8.1 w236_4.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_30 : perch 8 0 3744 3788 c234.1 w236_12.1 mG44.1 := by
  unfold perch; decide +kernel
set_option maxRecDepth 1000000 in
def p44_31 : perch 1 0 3752 3796 w234_8.1 w237_4.1 mG44.1 := by
  unfold perch; decide +kernel
lemma perG44 : ∀ k, k < 249 → (G (3504 + k) ^^^ G (3504 + (k + 44))) &&& mG44.1 = 0 := by
  intro k hk
  by_cases c0 : k < 8
  · exact per_step 3504 44 _ 8 0 3504 3548 0 _ _ t219 tw221_12 p44_0 rfl rfl k (Nat.zero_le k) c0
  have g0 : 8 ≤ k := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : k < 16
  · exact per_step 3504 44 _ 8 0 3512 3556 8 _ _ tw219_8 tw222_4 p44_1 rfl rfl k (g0) c1
  have g1 : 16 ≤ k := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : k < 24
  · exact per_step 3504 44 _ 8 0 3520 3564 16 _ _ t220 tw222_12 p44_2 rfl rfl k (g1) c2
  have g2 : 24 ≤ k := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : k < 32
  · exact per_step 3504 44 _ 8 0 3528 3572 24 _ _ tw220_8 tw223_4 p44_3 rfl rfl k (g2) c3
  have g3 : 32 ≤ k := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : k < 40
  · exact per_step 3504 44 _ 8 0 3536 3580 32 _ _ t221 tw223_12 p44_4 rfl rfl k (g3) c4
  have g4 : 40 ≤ k := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : k < 48
  · exact per_step 3504 44 _ 8 0 3544 3588 40 _ _ tw221_8 tw224_4 p44_5 rfl rfl k (g4) c5
  have g5 : 48 ≤ k := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : k < 56
  · exact per_step 3504 44 _ 8 0 3552 3596 48 _ _ t222 tw224_12 p44_6 rfl rfl k (g5) c6
  have g6 : 56 ≤ k := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : k < 64
  · exact per_step 3504 44 _ 8 0 3560 3604 56 _ _ tw222_8 tw225_4 p44_7 rfl rfl k (g6) c7
  have g7 : 64 ≤ k := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : k < 72
  · exact per_step 3504 44 _ 8 0 3568 3612 64 _ _ t223 tw225_12 p44_8 rfl rfl k (g7) c8
  have g8 : 72 ≤ k := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : k < 80
  · exact per_step 3504 44 _ 8 0 3576 3620 72 _ _ tw223_8 tw226_4 p44_9 rfl rfl k (g8) c9
  have g9 : 80 ≤ k := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : k < 88
  · exact per_step 3504 44 _ 8 0 3584 3628 80 _ _ t224 tw226_12 p44_10 rfl rfl k (g9) c10
  have g10 : 88 ≤ k := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : k < 96
  · exact per_step 3504 44 _ 8 0 3592 3636 88 _ _ tw224_8 tw227_4 p44_11 rfl rfl k (g10) c11
  have g11 : 96 ≤ k := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : k < 104
  · exact per_step 3504 44 _ 8 0 3600 3644 96 _ _ t225 tw227_12 p44_12 rfl rfl k (g11) c12
  have g12 : 104 ≤ k := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : k < 112
  · exact per_step 3504 44 _ 8 0 3608 3652 104 _ _ tw225_8 tw228_4 p44_13 rfl rfl k (g12) c13
  have g13 : 112 ≤ k := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : k < 120
  · exact per_step 3504 44 _ 8 0 3616 3660 112 _ _ t226 tw228_12 p44_14 rfl rfl k (g13) c14
  have g14 : 120 ≤ k := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : k < 128
  · exact per_step 3504 44 _ 8 0 3624 3668 120 _ _ tw226_8 tw229_4 p44_15 rfl rfl k (g14) c15
  have g15 : 128 ≤ k := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : k < 136
  · exact per_step 3504 44 _ 8 0 3632 3676 128 _ _ t227 tw229_12 p44_16 rfl rfl k (g15) c16
  have g16 : 136 ≤ k := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : k < 144
  · exact per_step 3504 44 _ 8 0 3640 3684 136 _ _ tw227_8 tw230_4 p44_17 rfl rfl k (g16) c17
  have g17 : 144 ≤ k := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : k < 152
  · exact per_step 3504 44 _ 8 0 3648 3692 144 _ _ t228 tw230_12 p44_18 rfl rfl k (g17) c18
  have g18 : 152 ≤ k := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : k < 160
  · exact per_step 3504 44 _ 8 0 3656 3700 152 _ _ tw228_8 tw231_4 p44_19 rfl rfl k (g18) c19
  have g19 : 160 ≤ k := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : k < 168
  · exact per_step 3504 44 _ 8 0 3664 3708 160 _ _ t229 tw231_12 p44_20 rfl rfl k (g19) c20
  have g20 : 168 ≤ k := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : k < 176
  · exact per_step 3504 44 _ 8 0 3672 3716 168 _ _ tw229_8 tw232_4 p44_21 rfl rfl k (g20) c21
  have g21 : 176 ≤ k := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : k < 184
  · exact per_step 3504 44 _ 8 0 3680 3724 176 _ _ t230 tw232_12 p44_22 rfl rfl k (g21) c22
  have g22 : 184 ≤ k := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : k < 192
  · exact per_step 3504 44 _ 8 0 3688 3732 184 _ _ tw230_8 tw233_4 p44_23 rfl rfl k (g22) c23
  have g23 : 192 ≤ k := Nat.le_of_not_lt c23
  clear c23 g22
  by_cases c24 : k < 200
  · exact per_step 3504 44 _ 8 0 3696 3740 192 _ _ t231 tw233_12 p44_24 rfl rfl k (g23) c24
  have g24 : 200 ≤ k := Nat.le_of_not_lt c24
  clear c24 g23
  by_cases c25 : k < 208
  · exact per_step 3504 44 _ 8 0 3704 3748 200 _ _ tw231_8 tw234_4 p44_25 rfl rfl k (g24) c25
  have g25 : 208 ≤ k := Nat.le_of_not_lt c25
  clear c25 g24
  by_cases c26 : k < 216
  · exact per_step 3504 44 _ 8 0 3712 3756 208 _ _ t232 tw234_12 p44_26 rfl rfl k (g25) c26
  have g26 : 216 ≤ k := Nat.le_of_not_lt c26
  clear c26 g25
  by_cases c27 : k < 224
  · exact per_step 3504 44 _ 8 0 3720 3764 216 _ _ tw232_8 tw235_4 p44_27 rfl rfl k (g26) c27
  have g27 : 224 ≤ k := Nat.le_of_not_lt c27
  clear c27 g26
  by_cases c28 : k < 232
  · exact per_step 3504 44 _ 8 0 3728 3772 224 _ _ t233 tw235_12 p44_28 rfl rfl k (g27) c28
  have g28 : 232 ≤ k := Nat.le_of_not_lt c28
  clear c28 g27
  by_cases c29 : k < 240
  · exact per_step 3504 44 _ 8 0 3736 3780 232 _ _ tw233_8 tw236_4 p44_29 rfl rfl k (g28) c29
  have g29 : 240 ≤ k := Nat.le_of_not_lt c29
  clear c29 g28
  by_cases c30 : k < 248
  · exact per_step 3504 44 _ 8 0 3744 3788 240 _ _ t234 tw236_12 p44_30 rfl rfl k (g29) c30
  have g30 : 248 ≤ k := Nat.le_of_not_lt c30
  clear c30 g29
  exact per_step 3504 44 _ 1 0 3752 3796 248 _ _ tw234_8 tw237_4 p44_31 rfl rfl k (g30) hk

set_option maxRecDepth 1000000 in
def f_sup4 : mG4.1 &&& mTR.1 = mG4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_sup144 : mG144.1 &&& mTR.1 = mG144.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_sup100 : mG100.1 &&& mTR.1 = mG100.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_sup28 : mG28.1 &&& mTR.1 = mG28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_sup44 : mG44.1 &&& mTR.1 = mG44.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_cov : mG4.1 ||| mG144.1 ||| mG100.1 ||| mG28.1 ||| mG44.1 = mTR.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_rd4 : mN4.1 &&& readersF (mTR.1 ^^^ mG4.1) = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_rd144 : mN144.1 &&& readersF (mTR.1 ^^^ mG144.1) = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_rd100 : mN100.1 &&& readersF (mTR.1 ^^^ mG100.1) = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_rd28 : mN28.1 &&& readersF (mTR.1 ^^^ mG28.1) = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_rd44 : mN44.1 &&& readersF (mTR.1 ^^^ mG44.1) = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x1 : (mG144.1 &&& mG100.1) &&& mG4.1 = mG144.1 &&& mG100.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x2 : (mG144.1 &&& mG28.1) &&& mG4.1 = mG144.1 &&& mG28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x3 : (mG144.1 &&& mG44.1) &&& mG4.1 = mG144.1 &&& mG44.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x4 : (mG100.1 &&& mG28.1) &&& mG4.1 = mG100.1 &&& mG28.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x5 : (mG100.1 &&& mG44.1) &&& mG4.1 = mG100.1 &&& mG44.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_x6 : (mG28.1 &&& mG44.1) &&& mG4.1 = mG28.1 &&& mG44.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_covN : mN4.1 ||| mN144.1 ||| mN100.1 ||| mN28.1 ||| mN44.1 = mTR.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idA : rowp (mTR.1 ^^^ mG144.1) 1300 0 1301 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idB : rowp (mTR.1 ^^^ mG144.1) 1156 0 429 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idC : rowp (mTR.1 ^^^ mG144.1) 1252 381 872 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idD380 : segp (mTR.1 ^^^ mG144.1) 1157 380 144 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idD381 : segp (mTR.1 ^^^ mG144.1) 1157 381 144 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idD428 : segp (mTR.1 ^^^ mG144.1) 1157 428 144 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_idD429 : segp (mTR.1 ^^^ mG144.1) 1157 429 144 = 0 := by decide +kernel
set_option maxRecDepth 1000000 in
def f_hc1 : mG4.1.testBit 9116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
def f_hc2 : mG4.1.testBit 10419 = true := by decide +kernel
set_option maxRecDepth 1000000 in
def f_hc3 : mG4.1.testBit 14325 = true := by decide +kernel
set_option maxRecDepth 1000000 in
def f_hc4 : mG4.1.testBit 15628 = true := by decide +kernel

/-- the certificate, from its fields stated with the materialised masks -/
def mkCert (TB : ℕ) (s0 : S3) (tr : ℕ) (htr : tr = trif 1301) (G4 G144 G100 G28 G44 N4 N144 N100 N28 N44 : ℕ)
    (sup4 : G4 &&& tr = G4)
    (sup144 : G144 &&& tr = G144)
    (sup100 : G100 &&& tr = G100)
    (sup28 : G28 &&& tr = G28)
    (sup44 : G44 &&& tr = G44)
    (per4 : ∀ k, k < 289 → ((iter3 k TB s0).g ^^^ (iter3 (k + 4) TB s0).g) &&& G4 = 0)
    (per144 : ∀ k, k < 149 → ((iter3 k TB s0).g ^^^ (iter3 (k + 144) TB s0).g) &&& G144 = 0)
    (per100 : ∀ k, k < 193 → ((iter3 k TB s0).g ^^^ (iter3 (k + 100) TB s0).g) &&& G100 = 0)
    (per28 : ∀ k, k < 265 → ((iter3 k TB s0).g ^^^ (iter3 (k + 28) TB s0).g) &&& G28 = 0)
    (per44 : ∀ k, k < 249 → ((iter3 k TB s0).g ^^^ (iter3 (k + 44) TB s0).g) &&& G44 = 0)
    (cov : G4 ||| G144 ||| G100 ||| G28 ||| G44 = tr)
    (rd4 : N4 &&& readersF (tr ^^^ G4) = 0)
    (rd144 : N144 &&& readersF (tr ^^^ G144) = 0)
    (rd100 : N100 &&& readersF (tr ^^^ G100) = 0)
    (rd28 : N28 &&& readersF (tr ^^^ G28) = 0)
    (rd44 : N44 &&& readersF (tr ^^^ G44) = 0)
    (x1 : (G144 &&& G100) &&& G4 = G144 &&& G100)
    (x2 : (G144 &&& G28) &&& G4 = G144 &&& G28)
    (x3 : (G144 &&& G44) &&& G4 = G144 &&& G44)
    (x4 : (G100 &&& G28) &&& G4 = G100 &&& G28)
    (x5 : (G100 &&& G44) &&& G4 = G100 &&& G44)
    (x6 : (G28 &&& G44) &&& G4 = G28 &&& G44)
    (covN : N4 ||| N144 ||| N100 ||| N28 ||| N44 = tr)
    (idA : rowp (tr ^^^ G144) 1300 0 1301 = 0)
    (idB : rowp (tr ^^^ G144) 1156 0 429 = 0)
    (idC : rowp (tr ^^^ G144) 1252 381 872 = 0)
    (idD380 : segp (tr ^^^ G144) 1157 380 144 = 0)
    (idD381 : segp (tr ^^^ G144) 1157 381 144 = 0)
    (idD428 : segp (tr ^^^ G144) 1157 428 144 = 0)
    (idD429 : segp (tr ^^^ G144) 1157 429 144 = 0)
    (hc1 : G4.testBit 9116 = true)
    (hc2 : G4.testBit 10419 = true)
    (hc3 : G4.testBit 14325 = true)
    (hc4 : G4.testBit 15628 = true) : Cert TB s0 := by
  have rd4r : N4 &&& readers (tr ^^^ G4) = 0 := by
    rw [← readersF_eq]
    exact rd4
  have rd144r : N144 &&& readers (tr ^^^ G144) = 0 := by
    rw [← readersF_eq]
    exact rd144
  have rd100r : N100 &&& readers (tr ^^^ G100) = 0 := by
    rw [← readersF_eq]
    exact rd100
  have rd28r : N28 &&& readers (tr ^^^ G28) = 0 := by
    rw [← readersF_eq]
    exact rd28
  have rd44r : N44 &&& readers (tr ^^^ G44) = 0 := by
    rw [← readersF_eq]
    exact rd44
  exact ⟨G4, G144, G100, G28, G44, N4, N144, N100, N28, N44, cvt (P := fun t => G4 &&& t = G4) htr sup4, cvt (P := fun t => G144 &&& t = G144) htr sup144, cvt (P := fun t => G100 &&& t = G100) htr sup100, cvt (P := fun t => G28 &&& t = G28) htr sup28, cvt (P := fun t => G44 &&& t = G44) htr sup44, per4, per144, per100, per28, per44, cvt (P := fun t => G4 ||| G144 ||| G100 ||| G28 ||| G44 = t) htr cov, cvt (P := fun t => N4 &&& readers (t ^^^ G4) = 0) htr rd4r, cvt (P := fun t => N144 &&& readers (t ^^^ G144) = 0) htr rd144r, cvt (P := fun t => N100 &&& readers (t ^^^ G100) = 0) htr rd100r, cvt (P := fun t => N28 &&& readers (t ^^^ G28) = 0) htr rd28r, cvt (P := fun t => N44 &&& readers (t ^^^ G44) = 0) htr rd44r, x1, x2, x3, x4, x5, x6, cvt (P := fun t => N4 ||| N144 ||| N100 ||| N28 ||| N44 = t) htr covN, cvt (P := fun t => rowp (t ^^^ G144) 1300 0 1301 = 0) htr idA, cvt (P := fun t => rowp (t ^^^ G144) 1156 0 429 = 0) htr idB, cvt (P := fun t => rowp (t ^^^ G144) 1252 381 872 = 0) htr idC, cvt (P := fun t => segp (t ^^^ G144) 1157 380 144 = 0) htr idD380, cvt (P := fun t => segp (t ^^^ G144) 1157 381 144 = 0) htr idD381, cvt (P := fun t => segp (t ^^^ G144) 1157 428 144 = 0) htr idD428, cvt (P := fun t => segp (t ^^^ G144) 1157 429 144 = 0) htr idD429, hc1, hc2, hc3, hc4⟩

set_option maxRecDepth 1000000 in
def certC : Cert 3504 c219.1 :=
  mkCert 3504 c219.1 mTR.1 mTR.2 mG4.1 mG144.1 mG100.1 mG28.1 mG44.1 mN4.1 mN144.1 mN100.1 mN28.1 mN44.1 f_sup4 f_sup144 f_sup100 f_sup28 f_sup44 (per_of_G 3504 c219.1 t219 4 289 mG4.1 perG4) (per_of_G 3504 c219.1 t219 144 149 mG144.1 perG144) (per_of_G 3504 c219.1 t219 100 193 mG100.1 perG100) (per_of_G 3504 c219.1 t219 28 265 mG28.1 perG28) (per_of_G 3504 c219.1 t219 44 249 mG44.1 perG44) f_cov f_rd4 f_rd144 f_rd100 f_rd28 f_rd44 f_x1 f_x2 f_x3 f_x4 f_x5 f_x6 f_covN f_idA f_idB f_idC f_idD380 f_idD381 f_idD428 f_idD429 f_hc1 f_hc2 f_hc3 f_hc4

/-- H1, H2, H3 of the reduction for every `t ≥ 30`. -/
def H123_all :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :=
  H123_cert 3504 c219.1 (by norm_num) t219 certC
    (fun n h1 h2 => (ok_all n h1 (by omega)).1)
    (fun T hT => by
      by_cases h0 : T = 0
      · rw [h0]
        unfold hok
        rw [decide_eq_true (show (0 : ℕ) < 30 by norm_num), Bool.true_or]
      · exact (ok_all T (by omega) (by omega)).2)

end A282985ED

theorem OMA.solution : OMA.R_oeis_a282987_R1.H1 := by
  have hc := A282985ED.H123_all
  have A1 := A282985Aux.axisH1_of_corner hc.1 hc.2.1 hc.2.2
  have A2 := A282985Aux.axisH2_of_mid (A282985Aux.axisH2mid_of_corner hc.1 hc.2.1 hc.2.2)
  intro t ht
  refine ⟨fun j hj => A1 t ht j hj, fun j hj1 hj2 => ?_⟩
  have h := A2 t ht (j - 4) (by omega) (by omega)
  have e : ((j - 4 : ℕ) : ℤ) + 4 = (j : ℤ) := by omega
  rw [e] at h
  exact h
