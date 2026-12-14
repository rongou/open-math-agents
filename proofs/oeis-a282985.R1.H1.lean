import OMAReductions.R_oeis_a282985_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a282985.lean (author @mw079, PR 139305)
-- Everything up to the final theorem is copied verbatim from that merged root proof; its theorem
-- A282985ED.H123_all proves H1, H2 and H3 of reduction oeis-a282985.R1. (proverF2v for @YevhenDiachenko0)

namespace A282985Aux
open OMA.S_oeis_a282985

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

lemma rb_formula : ∀ c l r u d : Bool,
    ((c && ((((l ^^ r) ^^ (u ^^ d)) ^^ (((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d))))) || ((l && r) && (u && d)))) ^^
      (true ^^ (c || ((((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d)))) || ((l && r) && (u && d)))))) = rb c l r u d := by
  decide

lemma stepG_testBit (g k : ℕ) (h1 : 161 ≤ k) (h2 : k < 25921) :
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

lemma sim_spec : ∀ (t i j : ℕ), t ≤ i → i + t < 161 → t ≤ j → j + t < 161 →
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

lemma cell_zero_off (a b : ℤ) (h : out 0 a b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [out] at h

/-- The background is ON from step 1 on. -/
lemma bg_on : ∀ (t : ℕ) (i j : ℤ), out (t + 1) i j → cell 541 (t + 1) i j = true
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
lemma tip_check : ∀ i < 25, ∀ j < 25, j ≤ i + 12 → 12 ≤ i + j →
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

/-- The number formed by the last 25 digits of the axis word at step `q + 24`. -/
def tl (q : ℕ) : ℤ :=
  ∑ x ∈ Finset.range 25, (if cell 541 (q + 24) ((q + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (24 - x) else 0)

lemma a_tail (q : ℕ) : ∃ c : ℤ, a (q + 24) = (10 : ℤ) ^ 25 * c + tl q := by
  have e : a (q + 24) = (∑ k ∈ Finset.range q,
      (if cell 541 (q + 24) (k : ℤ) 0 then (10 : ℤ) ^ (q + 24 - k) else 0)) + tl q := by
    unfold a tl
    rw [show q + 24 + 1 = q + 25 by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x < 25 := Finset.mem_range.mp hx
    rw [show q + 24 - (q + x) = 24 - x by omega]
  have hd : (10 : ℤ) ^ 25 ∣ ∑ k ∈ Finset.range q,
      (if cell 541 (q + 24) (k : ℤ) 0 then (10 : ℤ) ^ (q + 24 - k) else 0) := by
    apply Finset.dvd_sum
    intro k hk
    have hk' : k < q := Finset.mem_range.mp hk
    split_ifs
    · exact pow_dvd_pow 10 (by omega)
    · exact dvd_zero _
  obtain ⟨c, hc⟩ := hd
  exact ⟨c, by rw [e, hc]⟩

lemma tl_period (q : ℕ) (hq : 9 ≤ q) : tl (q + 4) = tl q := by
  unfold tl
  apply Finset.sum_congr rfl
  intro x hx
  have hc : cell 541 (q + 4 + 24) ((q + 4 + x : ℕ) : ℤ) 0 = cell 541 (q + 24) ((q + x : ℕ) : ℤ) 0 := by
    have h := axis_tip (q + 24) ((q + x : ℕ) : ℤ) (by omega) (by push_cast; omega)
    have k1 : q + 4 + 24 = q + 24 + 4 := by omega
    have k2 : ((q + 4 + x : ℕ) : ℤ) = ((q + x : ℕ) : ℤ) + 4 := by push_cast; ring
    rw [k1, k2]
    exact h
  rw [hc]

/-- Unconditional consequence for the sequence itself: `a (n + 4) ≡ a n (mod 10 ^ 25)` for `n ≥ 33`
(the last 25 digits have period 4). -/
theorem a_congr (n : ℕ) (hn : 33 ≤ n) : (10 : ℤ) ^ 25 ∣ a (n + 4) - a n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 24 := ⟨n - 24, by omega⟩
  obtain ⟨c1, h1⟩ := a_tail (q + 4)
  obtain ⟨c2, h2⟩ := a_tail q
  have k3 : q + 24 + 4 = q + 4 + 24 := by omega
  rw [k3, h1, h2, tl_period q (by omega)]
  exact ⟨c1 - c2, by ring⟩

/-! ### Reduction of the generating-function conjunct to the recurrence
(the power-series bookkeeping follows the pattern of `gf_claim` in open-math-agents/proofs/oeis-a279698.lean) -/

/-- The axis word of step `n`, read from the packed simulator: sum over `k < m` of the digit at `x = k`. -/
def digsN (g n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => digsN g n k + (if g.testBit (12960 + k) then 10 ^ (n - k) else 0)

lemma a_eq_aux (n : ℕ) (hn : n ≤ 40) : ∀ m : ℕ, m ≤ n + 1 →
    (∑ k ∈ Finset.range m, if cell 541 n (k : ℤ) 0 then (10 : ℤ) ^ (n - k) else 0) = ((digsN (sim n) n m : ℕ) : ℤ)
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
lemma aN_0 : digsN (sim 0) 0 (0 + 1) = 1 := by decide +kernel
lemma a_val_0 : a 0 = 1 := by
  rw [a_eq 0 (by norm_num), aN_0]; norm_num
lemma aN_1 : digsN (sim 1) 1 (1 + 1) = 1 := by decide +kernel
lemma a_val_1 : a 1 = 1 := by
  rw [a_eq 1 (by norm_num), aN_1]; norm_num
lemma aN_2 : digsN (sim 2) 2 (2 + 1) = 1 := by decide +kernel
lemma a_val_2 : a 2 = 1 := by
  rw [a_eq 2 (by norm_num), aN_2]; norm_num
lemma aN_3 : digsN (sim 3) 3 (3 + 1) = 1001 := by decide +kernel
lemma a_val_3 : a 3 = 1001 := by
  rw [a_eq 3 (by norm_num), aN_3]; norm_num
lemma aN_4 : digsN (sim 4) 4 (4 + 1) = 1001 := by decide +kernel
lemma a_val_4 : a 4 = 1001 := by
  rw [a_eq 4 (by norm_num), aN_4]; norm_num
lemma aN_5 : digsN (sim 5) 5 (5 + 1) = 1001 := by decide +kernel
lemma a_val_5 : a 5 = 1001 := by
  rw [a_eq 5 (by norm_num), aN_5]; norm_num
lemma aN_6 : digsN (sim 6) 6 (6 + 1) = 1101001 := by decide +kernel
lemma a_val_6 : a 6 = 1101001 := by
  rw [a_eq 6 (by norm_num), aN_6]; norm_num
lemma aN_7 : digsN (sim 7) 7 (7 + 1) = 10001001 := by decide +kernel
lemma a_val_7 : a 7 = 10001001 := by
  rw [a_eq 7 (by norm_num), aN_7]; norm_num
lemma aN_8 : digsN (sim 8) 8 (8 + 1) = 1101001 := by decide +kernel
lemma a_val_8 : a 8 = 1101001 := by
  rw [a_eq 8 (by norm_num), aN_8]; norm_num
lemma aN_9 : digsN (sim 9) 9 (9 + 1) = 1100001001 := by decide +kernel
lemma a_val_9 : a 9 = 1100001001 := by
  rw [a_eq 9 (by norm_num), aN_9]; norm_num
lemma aN_10 : digsN (sim 10) 10 (10 + 1) = 10111101001 := by decide +kernel
lemma a_val_10 : a 10 = 10111101001 := by
  rw [a_eq 10 (by norm_num), aN_10]; norm_num
lemma aN_11 : digsN (sim 11) 11 (11 + 1) = 11110001001 := by decide +kernel
lemma a_val_11 : a 11 = 11110001001 := by
  rw [a_eq 11 (by norm_num), aN_11]; norm_num
lemma aN_12 : digsN (sim 12) 12 (12 + 1) = 10001101001 := by decide +kernel
lemma a_val_12 : a 12 = 10001101001 := by
  rw [a_eq 12 (by norm_num), aN_12]; norm_num
lemma aN_13 : digsN (sim 13) 13 (13 + 1) = 10011100001001 := by decide +kernel
lemma a_val_13 : a 13 = 10011100001001 := by
  rw [a_eq 13 (by norm_num), aN_13]; norm_num
lemma aN_14 : digsN (sim 14) 14 (14 + 1) = 10010111101001 := by decide +kernel
lemma a_val_14 : a 14 = 10010111101001 := by
  rw [a_eq 14 (by norm_num), aN_14]; norm_num
lemma aN_15 : digsN (sim 15) 15 (15 + 1) = 10011110001001 := by decide +kernel
lemma a_val_15 : a 15 = 10011110001001 := by
  rw [a_eq 15 (by norm_num), aN_15]; norm_num
lemma aN_16 : digsN (sim 16) 16 (16 + 1) = 11001010001101001 := by decide +kernel
lemma a_val_16 : a 16 = 11001010001101001 := by
  rw [a_eq 16 (by norm_num), aN_16]; norm_num
lemma aN_17 : digsN (sim 17) 17 (17 + 1) = 100101011100001001 := by decide +kernel
lemma a_val_17 : a 17 = 100101011100001001 := by
  rw [a_eq 17 (by norm_num), aN_17]; norm_num
lemma aN_18 : digsN (sim 18) 18 (18 + 1) = 10000010111101001 := by decide +kernel
lemma a_val_18 : a 18 = 10000010111101001 := by
  rw [a_eq 18 (by norm_num), aN_18]; norm_num
lemma aN_19 : digsN (sim 19) 19 (19 + 1) = 11011110011110001001 := by decide +kernel
lemma a_val_19 : a 19 = 11011110011110001001 := by
  rw [a_eq 19 (by norm_num), aN_19]; norm_num
lemma aN_20 : digsN (sim 20) 20 (20 + 1) = 100010001010001101001 := by decide +kernel
lemma a_val_20 : a 20 = 100010001010001101001 := by
  rw [a_eq 20 (by norm_num), aN_20]; norm_num
lemma aN_21 : digsN (sim 21) 21 (21 + 1) = 10011101011100001001 := by decide +kernel
lemma a_val_21 : a 21 = 10011101011100001001 := by
  rw [a_eq 21 (by norm_num), aN_21]; norm_num
lemma aN_22 : digsN (sim 22) 22 (22 + 1) = 11001010000010111101001 := by decide +kernel
lemma a_val_22 : a 22 = 11001010000010111101001 := by
  rw [a_eq 22 (by norm_num), aN_22]; norm_num
lemma aN_23 : digsN (sim 23) 23 (23 + 1) = 100001001110011110001001 := by decide +kernel
lemma a_val_23 : a 23 = 100001001110011110001001 := by
  rw [a_eq 23 (by norm_num), aN_23]; norm_num
lemma aN_24 : digsN (sim 24) 24 (24 + 1) = 11001000001010001101001 := by decide +kernel
lemma a_val_24 : a 24 = 11001000001010001101001 := by
  rw [a_eq 24 (by norm_num), aN_24]; norm_num
lemma aN_25 : digsN (sim 25) 25 (25 + 1) = 11001100111101011100001001 := by decide +kernel
lemma a_val_25 : a 25 = 11001100111101011100001001 := by
  rw [a_eq 25 (by norm_num), aN_25]; norm_num
lemma aN_26 : digsN (sim 26) 26 (26 + 1) = 101100110110000010111101001 := by decide +kernel
lemma a_val_26 : a 26 = 101100110110000010111101001 := by
  rw [a_eq 26 (by norm_num), aN_26]; norm_num
lemma aN_27 : digsN (sim 27) 27 (27 + 1) = 100110010001110011110001001 := by decide +kernel
lemma a_val_27 : a 27 = 100110010001110011110001001 := by
  rw [a_eq 27 (by norm_num), aN_27]; norm_num
lemma aN_28 : digsN (sim 28) 28 (28 + 1) = 110011011000001010001101001 := by decide +kernel
lemma a_val_28 : a 28 = 110011011000001010001101001 := by
  rw [a_eq 28 (by norm_num), aN_28]; norm_num
lemma aN_29 : digsN (sim 29) 29 (29 + 1) = 110011001001111101011100001001 := by decide +kernel
lemma a_val_29 : a 29 = 110011001001111101011100001001 := by
  rw [a_eq 29 (by norm_num), aN_29]; norm_num
lemma aN_30 : digsN (sim 30) 30 (30 + 1) = 1011001101101110000010111101001 := by decide +kernel
lemma a_val_30 : a 30 = 1011001101101110000010111101001 := by
  rw [a_eq 30 (by norm_num), aN_30]; norm_num
lemma aN_31 : digsN (sim 31) 31 (31 + 1) = 1001100100101001110011110001001 := by decide +kernel
lemma a_val_31 : a 31 = 1001100100101001110011110001001 := by
  rw [a_eq 31 (by norm_num), aN_31]; norm_num
lemma aN_32 : digsN (sim 32) 32 (32 + 1) = 1100110110101000001010001101001 := by decide +kernel
lemma a_val_32 : a 32 = 1100110110101000001010001101001 := by
  rw [a_eq 32 (by norm_num), aN_32]; norm_num
lemma aN_33 : digsN (sim 33) 33 (33 + 1) = 1100110010010001111101011100001001 := by decide +kernel
lemma a_val_33 : a 33 = 1100110010010001111101011100001001 := by
  rw [a_eq 33 (by norm_num), aN_33]; norm_num
lemma aN_34 : digsN (sim 34) 34 (34 + 1) = 10110011011011101110000010111101001 := by decide +kernel
lemma a_val_34 : a 34 = 10110011011011101110000010111101001 := by
  rw [a_eq 34 (by norm_num), aN_34]; norm_num
lemma aN_35 : digsN (sim 35) 35 (35 + 1) = 10011001001010101001110011110001001 := by decide +kernel
lemma a_val_35 : a 35 = 10011001001010101001110011110001001 := by
  rw [a_eq 35 (by norm_num), aN_35]; norm_num
lemma aN_36 : digsN (sim 36) 36 (36 + 1) = 11001101101010101000001010001101001 := by decide +kernel
lemma a_val_36 : a 36 = 11001101101010101000001010001101001 := by
  rw [a_eq 36 (by norm_num), aN_36]; norm_num
lemma aN_37 : digsN (sim 37) 37 (37 + 1) = 11001100100100010001111101011100001001 := by decide +kernel
lemma a_val_37 : a 37 = 11001100100100010001111101011100001001 := by
  rw [a_eq 37 (by norm_num), aN_37]; norm_num

open PowerSeries in
set_option maxHeartbeats 4000000 in
lemma gf_claim (hrec : ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      -1000000000000000000000 * X ^ 33 - 910000000000000000000 * X ^ 32 + 899900091000000000000000000 * X ^ 31 + 8909991000000000000000000 * X ^ 30 - 10901099000000000000000000 * X ^ 29 + 990110000000000000000000 * X ^ 28 - 899889891000000000000000000 * X ^ 27 - 8920890900000000000000000 * X ^ 26 + 10901980100000000000000000 * X ^ 25 - 989089010000000000000000 * X ^ 24 - 10121010000000000000000 * X ^ 23 + 10901100000000000000000 * X ^ 22 - 990999000000000000000 * X ^ 21 - 10011000000000000000 * X ^ 20 + 10911100000000000000 * X ^ 19 - 90010000000000000 * X ^ 18 - 9000000000000 * X ^ 17 + 10901000000000000 * X ^ 16 - 101000000000000 * X ^ 15 - 91100000000000 * X ^ 14 - 990000000000 * X ^ 13 - 1000000000 * X ^ 12 - 88900000000 * X ^ 11 - 900000000 * X ^ 10 + 1090000000 * X ^ 9 - 8900000 * X ^ 8 - 10000 * X ^ 7 + 1091000 * X ^ 6 - 9000 * X ^ 5 - 9000 * X ^ 4 + 1001 * X ^ 3 + X ^ 2 + X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * (s * X ^ 0) + C (-10001 : ℤ) * (s * X ^ 4) + C (10000 : ℤ) * (s * X ^ 8) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1000000000000000000000 * X ^ 33 - 910000000000000000000 * X ^ 32 + 899900091000000000000000000 * X ^ 31 + 8909991000000000000000000 * X ^ 30 - 10901099000000000000000000 * X ^ 29 + 990110000000000000000000 * X ^ 28 - 899889891000000000000000000 * X ^ 27 - 8920890900000000000000000 * X ^ 26 + 10901980100000000000000000 * X ^ 25 - 989089010000000000000000 * X ^ 24 - 10121010000000000000000 * X ^ 23 + 10901100000000000000000 * X ^ 22 - 990999000000000000000 * X ^ 21 - 10011000000000000000 * X ^ 20 + 10911100000000000000 * X ^ 19 - 90010000000000000 * X ^ 18 - 9000000000000 * X ^ 17 + 10901000000000000 * X ^ 16 - 101000000000000 * X ^ 15 - 91100000000000 * X ^ 14 - 990000000000 * X ^ 13 - 1000000000 * X ^ 12 - 88900000000 * X ^ 11 - 900000000 * X ^ 10 + 1090000000 * X ^ 9 - 8900000 * X ^ 8 - 10000 * X ^ 7 + 1091000 * X ^ 6 - 9000 * X ^ 5 - 9000 * X ^ 4 + 1001 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (1001 : ℤ) * X ^ 3 + C (-9000 : ℤ) * X ^ 4 + C (-9000 : ℤ) * X ^ 5 + C (1091000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (-8900000 : ℤ) * X ^ 8 + C (1090000000 : ℤ) * X ^ 9 + C (-900000000 : ℤ) * X ^ 10 + C (-88900000000 : ℤ) * X ^ 11 + C (-1000000000 : ℤ) * X ^ 12 + C (-990000000000 : ℤ) * X ^ 13 + C (-91100000000000 : ℤ) * X ^ 14 + C (-101000000000000 : ℤ) * X ^ 15 + C (10901000000000000 : ℤ) * X ^ 16 + C (-9000000000000 : ℤ) * X ^ 17 + C (-90010000000000000 : ℤ) * X ^ 18 + C (10911100000000000000 : ℤ) * X ^ 19 + C (-10011000000000000000 : ℤ) * X ^ 20 + C (-990999000000000000000 : ℤ) * X ^ 21 + C (10901100000000000000000 : ℤ) * X ^ 22 + C (-10121010000000000000000 : ℤ) * X ^ 23 + C (-989089010000000000000000 : ℤ) * X ^ 24 + C (10901980100000000000000000 : ℤ) * X ^ 25 + C (-8920890900000000000000000 : ℤ) * X ^ 26 + C (-899889891000000000000000000 : ℤ) * X ^ 27 + C (990110000000000000000000 : ℤ) * X ^ 28 + C (-10901099000000000000000000 : ℤ) * X ^ 29 + C (8909991000000000000000000 : ℤ) * X ^ 30 + C (899900091000000000000000000 : ℤ) * X ^ 31 + C (-910000000000000000000 : ℤ) * X ^ 32 + C (-1000000000000000000000 : ℤ) * X ^ 33 := by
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
theorem main_of_rec (hrec : ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8)) :
    type_of% @OMA.S_oeis_a282985.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast hrec n hn
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (gf_claim hrec)
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat,
      PowerSeries.map_X, map_series] using h

/-- The two axis identities reported (unproved) for the sibling A282984, stated for the right half-axis. -/
def AxisH1 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0
def AxisH2 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0

def Sd (m t : ℕ) : ℤ := ∑ k ∈ Finset.range m, if cell 541 t (k : ℤ) 0 then (10 : ℤ) ^ (t - k) else 0
def Bd (t : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (t - 9), if cell 541 t ((10 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t - (10 + x)) else 0

lemma shiftS (H1 : AxisH1) (m t : ℕ) (hm : m ≤ 14) (ht : 30 ≤ t) : Sd m (t + 4) = 10000 * Sd m t := by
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
    a (t + 4) = 10000 * Sd 14 t + Bd t := by
  have h14 := shiftS H1 14 t (le_refl _) ht
  have e : a (t + 4) = Sd 14 (t + 4) + ∑ x ∈ Finset.range (t - 9),
      (if cell 541 (t + 4) ((14 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t + 4 - (14 + x)) else 0) := by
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
    ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8) := by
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
theorem main_of_axis (H1 : AxisH1) (H2 : AxisH2) : type_of% @OMA.S_oeis_a282985.main :=
  main_of_rec (rec_of_axis H1 H2)


/-- `AxisH2` restricted to the part of the axis that the front theorem `axis_tip` does not cover. -/
def AxisH2mid : Prop := ∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0

lemma h2_small : ∀ s < 3, ∀ x < 33, 10 ≤ x → x ≤ s + 30 →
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
theorem main_of_mid (H1 : AxisH1) (H2 : AxisH2mid) : type_of% @OMA.S_oeis_a282985.main :=
  main_of_axis H1 (axisH2_of_mid H2)

/-! ### Reduction of the axis identities to three corner conditions -/

lemma rb_lr : ∀ c l r u d : Bool, rb c l r u d = rb c r l u d := by decide
lemma rb_ud : ∀ c l r u d : Bool, rb c l r u d = rb c l r d u := by decide
lemma rb_sw : ∀ c l r u d : Bool, rb c l r u d = rb c u d l r := by decide

lemma cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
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

lemma cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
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

lemma cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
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

lemma r1_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : r1 a = r1 b := by
  have h1 : ¬ a < 8 := by omega
  have h2 : ¬ b < 8 := by omega
  unfold r1
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

lemma q0_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : q0 a = q0 b := by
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

lemma L0z : ∀ r < 4, rb (P0 r 0) (P0 r 1) (P0 r 1) (P1 r 0) (P1 r 0) = P0 ((r + 1) % 4) 0 := by
  decide +kernel
lemma L1z : ∀ r < 4, rb (P1 r 0) (P1 r 1) (P1 r 1) (P0 r 2) (P0 r 0) = P1 ((r + 1) % 4) 0 := by
  decide +kernel
lemma L1o : ∀ r < 4, rb (P1 r 1) (P1 r 2) (P1 r 0) (P1 r 2) (P0 r 1) = P1 ((r + 1) % 4) 1 := by
  decide +kernel
lemma L0 : ∀ r < 4, ∀ x < 18, 1 ≤ x →
    rb (P0 r x) (P0 r (x + 1)) (P0 r (x - 1)) (P1 r x) (P1 r x) = P0 ((r + 1) % 4) x := by
  decide +kernel
lemma L1a : ∀ r < 4, ∀ x < 18, 8 ≤ x →
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) (p2 r) (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
lemma L1b : ∀ r < 4, ∀ x < 8, 2 ≤ x → ∀ u : Bool,
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) u (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
lemma L2a : ∀ r < 4, ∀ x < 18, 12 ≤ x →
    rb (p2 r) (p2 r) (p2 r) (p3 r) (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L2b : ∀ r < 4, ∀ x < 11, 9 ≤ x → ∀ u : Bool,
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L2c : ∀ r < 4, ∀ x < 12, 11 ≤ x → ∀ u : Bool, (r % 2 = 1 → u = false) →
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma L2d : ∀ r < 4, ∀ l u : Bool, (r % 2 = 1 → ¬ (l = true ∧ u = true)) →
    rb (p2 r) (p2 r) l u (P1 r 8) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L3a : ∀ r < 4, ∀ u : Bool, rb (p3 r) (p3 r) (p3 r) u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
lemma L3b : ∀ r < 4, ∀ l u : Bool, (r % 2 = 0 → (l = true ∨ u = true)) → (r % 2 = 1 → l = false) →
    rb (p3 r) (p3 r) l u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
lemma P0_small : ∀ r < 4, ∀ x < 12, 10 ≤ x → P0 r (x + 4) = P0 r x := by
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
lemma band_check : ∀ s < 4, ∀ d < 3,
    ((sim (s + 34)).testBit (80 * 161 + (s + 13 + d + 80)) = P0 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (81 * 161 + (s + 13 + d + 80)) = P1 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (82 * 161 + (s + 13 + d + 80)) = p2 ((s + 34) % 4) ∧
     (sim (s + 34)).testBit (83 * 161 + (s + 13 + d + 80)) = p3 ((s + 34) % 4)) := by
  decide +kernel

lemma inv_check : ∀ x < 14,
    ((sim 34).testBit (80 * 161 + (x + 80)) = P0 (34 % 4) x ∧
     (sim 34).testBit (81 * 161 + (x + 80)) = P1 (34 % 4) x ∧
     (8 ≤ x → (sim 34).testBit (82 * 161 + (x + 80)) = p2 (34 % 4)) ∧
     (12 ≤ x → (sim 34).testBit (83 * 161 + (x + 80)) = p3 (34 % 4))) := by
  decide +kernel

lemma h1_small : ∀ s < 4, ∀ k < 14,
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
    type_of% @OMA.S_oeis_a282985.main :=
  main_of_mid (axisH1_of_corner hi hii hiii) (axisH2mid_of_corner hi hii hiii)

end A282985Aux


namespace A282985ED
open OMA.S_oeis_a282985 A282985Aux

/-! ### The three-claim induction (NOTES.md of oeis-a282985-corner, section 11)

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

/-- The corner conditions H1, H2, H3 of the reduction `oeis-a282985.R1` for all `t ≥ 30`, from the table. -/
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

theorem corner_drv (Q : ℕ → ℤ → ℤ → Bool)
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

lemma col0f_spec : ∀ (n y x : ℕ), x < 1302 → (col0f n).testBit (y * 1302 + x) = decide (y < n ∧ x = 0)
  | 0, y, x, _ => by simp [col0f]
  | n + 1, y, x, hx => by
      show (col0f n ||| 1 <<< (n * 1302)).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, col0f_spec n y x hx, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

lemma trif_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
    (trif n).testBit (y * 1302 + x) = decide (y < n ∧ x ≤ y)
  | 0, y, x, _, _ => by simp [trif]
  | n + 1, y, x, hn, hx => by
      show (trif n ||| ((1 <<< (n + 1) - 1) <<< (n * 1302))).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, trif_spec n y x (by omega) hx, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

lemma sdf_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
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

lemma core_testBit (gm i : ℕ) (hi : i < 1695204) :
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


lemma gs_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (g ||| (s <<< 1693902)).testBit (y * 1302 + x) =
      (g.testBit (y * 1302 + x) || (decide (y = 1301) && s.testBit x)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : y = 1301
  · rw [h, show (1301 * 1302 + x - 1693902) = x by omega,
      decide_eq_true (show 1301 * 1302 + x ≥ 1693902 by omega)]
    simp
  · rw [decide_eq_false (show ¬ (y * 1302 + x ≥ 1693902) by omega), decide_eq_false h]
    simp

lemma gmf_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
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
lemma G_supp : ∀ (T y x : ℕ), x < 1302 → (G T).testBit (y * 1302 + x) = true → y ≤ 1300 ∧ x ≤ y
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

lemma RE_spec : ∀ (t j b : ℕ), j < 144 → b < 429 →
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

lemma RD_spec : ∀ (t j b : ℕ), j < 96 → b < 872 →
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


lemma gm_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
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

lemma supN_bit (T c : ℕ) (hc : c ≤ 1300) : (supN T (st T)).testBit c =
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

lemma oct (T a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300) :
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
theorem Q_q0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → Q 0 x y = decide (x = 0 ∧ y = 0) := by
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

lemma rowp_eq (g g' r r' c0 c0' w : ℕ) (h : rowp g r c0 w = rowp g' r' c0' w) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = g'.testBit (r' * 1302 + c0' + j) := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at h2
  exact h2

lemma segp_eq (g g' r0 r0' c c' K : ℕ) (h : segp g r0 c K = segp g' r0' c' K) (k : ℕ) (hk : k < K) :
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

lemma IdsQ_of_idok (n : ℕ) (h : idok (G n) (G (n + 48)) (G (n + 96)) (G (n + 144)) = true) : IdsQ n := by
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
lemma comps (g s a b : ℕ) (hz : ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → g.testBit (y * 1302 + x) = false)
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


lemma hok_spec (T : ℕ) (h : hok T (G T) = true) (h30 : 30 ≤ T) :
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

lemma sbad_bit (X c : ℕ) (hc : c ≤ 1300) :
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

lemma readers_bit (X a b : ℕ)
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

lemma qn_tri (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : qn (trif 1301) a b = true := by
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

lemma xor_good (Gc a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) (h : qn (trif 1301 ^^^ Gc) a b = false) :
    qn Gc a b = true := by
  rw [qn_xor, qn_tri a b ha hb] at h
  revert h
  generalize qn Gc a b = p
  cases p <;> decide

lemma xor_supp (Gc : ℕ) (hsup : Gc &&& trif 1301 = Gc) :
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

lemma gd144 (A B C D a b : ℕ) (h : qn B a b = true) : mf A B C D a b ∣ 144 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · rw [if_neg h1, if_pos h]

lemma gd100 (A B C D a b : ℕ) (x1 : (B &&& C) &&& A = B &&& C) (h : qn C a b = true) :
    mf A B C D a b ∣ 100 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x1 (by rw [qn_and, h2, h]; rfl)) h1
    · rw [if_neg h1, if_neg h2, if_pos h]

lemma gd28 (A B C D a b : ℕ) (x2 : (B &&& D) &&& A = B &&& D) (x4 : (C &&& D) &&& A = C &&& D)
    (h : qn D a b = true) : mf A B C D a b ∣ 28 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x2 (by rw [qn_and, h2, h]; rfl)) h1
    · by_cases h3 : qn C a b = true
      · exact absurd (sub_qn _ _ a b x4 (by rw [qn_and, h3, h]; rfl)) h1
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]

lemma gd44 (A B C D E a b : ℕ) (x3 : (B &&& E) &&& A = B &&& E) (x5 : (C &&& E) &&& A = C &&& E)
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


lemma cert_hW {TB : ℕ} {s0 : S3} (hs : st TB = s0) (C : Cert TB s0) :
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

lemma rowp_zero (g r c0 w : ℕ) (h : rowp g r c0 w = 0) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = false := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
    Nat.zero_testBit] at h2
  exact h2

lemma segp_zero (g r0 c K : ℕ) (h : segp g r0 c K = 0) (k : ℕ) (hk : k < K) :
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


lemma chunk_ids3 (d t : ℕ) (s0 s1 s2 s3 : S3) (h0 : st t = s0) (h1 : st (t + 48) = s1) (h2 : st (t + 96) = s2)
    (h3 : st (t + 144) = s3) (hk : chA d t s0 s3 ∧ chB d t s0 s1 ∧ chC d t s0 s2) :
    ∀ n, 1 ≤ n → t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n hn1 hn2 hn3
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj : j < d := by omega
  have ha' := hk.1 j hj
  have hb' := hk.2.1 j hj
  have hc' := hk.2.2 j hj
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

def nx (d t : ℕ) (c : {s : S3 // st t = s}) {s : S3}
    (h : s = iterF d t c.1 := by set_option maxRecDepth 1000000 in conv => rhs; whnf; congr <;> whnf) :
    {s : S3 // st (t + d) = s} := ⟨s, st_next d t c.1 c.2 s h⟩

def ev (n : ℕ) {m : ℕ} (h : m = n := by set_option maxRecDepth 1000000 in conv => rhs; whnf) : {m // m = n} := ⟨m, h⟩

def c0 : {s : S3 // st 0 = s} := ⟨ini, st_0⟩

def c1 := nx 16 0 c0
def c2 := nx 16 16 c1
def c3 := nx 16 32 c2
def c4 := nx 16 48 c3
def c5 := nx 16 64 c4
def c6 := nx 16 80 c5
def c7 := nx 16 96 c6
def c8 := nx 16 112 c7
def c9 := nx 16 128 c8
def c10 := nx 16 144 c9
def c11 := nx 16 160 c10
def c12 := nx 16 176 c11
def c13 := nx 16 192 c12
def c14 := nx 16 208 c13
def c15 := nx 16 224 c14
def c16 := nx 16 240 c15
def c17 := nx 16 256 c16
def c18 := nx 16 272 c17
def c19 := nx 16 288 c18
def c20 := nx 16 304 c19
def c21 := nx 16 320 c20
def c22 := nx 16 336 c21
def c23 := nx 16 352 c22
def c24 := nx 16 368 c23
def c25 := nx 16 384 c24
def c26 := nx 16 400 c25
def c27 := nx 16 416 c26
def c28 := nx 16 432 c27
def c29 := nx 16 448 c28
def c30 := nx 16 464 c29
def c31 := nx 16 480 c30
def c32 := nx 16 496 c31
def c33 := nx 16 512 c32
def c34 := nx 16 528 c33
def c35 := nx 16 544 c34
def c36 := nx 16 560 c35
def c37 := nx 16 576 c36
def c38 := nx 16 592 c37
def c39 := nx 16 608 c38
def c40 := nx 16 624 c39
def c41 := nx 16 640 c40
def c42 := nx 16 656 c41
def c43 := nx 16 672 c42
def c44 := nx 16 688 c43
def c45 := nx 16 704 c44
def c46 := nx 16 720 c45
def c47 := nx 16 736 c46
def c48 := nx 16 752 c47
def c49 := nx 16 768 c48
def c50 := nx 16 784 c49
def c51 := nx 16 800 c50
def c52 := nx 16 816 c51
def c53 := nx 16 832 c52
def c54 := nx 16 848 c53
def c55 := nx 16 864 c54
def c56 := nx 16 880 c55
def c57 := nx 16 896 c56
def c58 := nx 16 912 c57
def c59 := nx 16 928 c58
def c60 := nx 16 944 c59
def c61 := nx 16 960 c60
def c62 := nx 16 976 c61
def c63 := nx 16 992 c62
def c64 := nx 16 1008 c63
def c65 := nx 16 1024 c64
def c66 := nx 16 1040 c65
def c67 := nx 16 1056 c66
def c68 := nx 16 1072 c67
def c69 := nx 16 1088 c68
def c70 := nx 16 1104 c69
def c71 := nx 16 1120 c70
def c72 := nx 16 1136 c71
def c73 := nx 16 1152 c72
def c74 := nx 16 1168 c73
def c75 := nx 16 1184 c74
def c76 := nx 16 1200 c75
def c77 := nx 16 1216 c76
def c78 := nx 16 1232 c77
def c79 := nx 16 1248 c78
def c80 := nx 16 1264 c79
def c81 := nx 16 1280 c80
def c82 := nx 16 1296 c81
def c83 := nx 16 1312 c82
def c84 := nx 16 1328 c83
def c85 := nx 16 1344 c84
def c86 := nx 16 1360 c85
def c87 := nx 16 1376 c86
def c88 := nx 16 1392 c87
def c89 := nx 16 1408 c88
def c90 := nx 16 1424 c89
def c91 := nx 16 1440 c90
def c92 := nx 16 1456 c91
def c93 := nx 16 1472 c92
def c94 := nx 16 1488 c93
def c95 := nx 16 1504 c94
def c96 := nx 16 1520 c95
def c97 := nx 16 1536 c96
def c98 := nx 16 1552 c97
def c99 := nx 16 1568 c98
def c100 := nx 16 1584 c99
def c101 := nx 16 1600 c100
def c102 := nx 16 1616 c101
def c103 := nx 16 1632 c102
def c104 := nx 16 1648 c103
def c105 := nx 16 1664 c104
def c106 := nx 16 1680 c105
def c107 := nx 16 1696 c106
def c108 := nx 16 1712 c107
def c109 := nx 16 1728 c108
def c110 := nx 16 1744 c109
def c111 := nx 16 1760 c110
def c112 := nx 16 1776 c111
def c113 := nx 16 1792 c112
def c114 := nx 16 1808 c113
def c115 := nx 16 1824 c114
def c116 := nx 16 1840 c115
def c117 := nx 16 1856 c116
def c118 := nx 16 1872 c117
def c119 := nx 16 1888 c118
def c120 := nx 16 1904 c119
def c121 := nx 16 1920 c120
def c122 := nx 16 1936 c121
def c123 := nx 16 1952 c122
def c124 := nx 16 1968 c123
def c125 := nx 16 1984 c124
def c126 := nx 16 2000 c125
def c127 := nx 16 2016 c126
def c128 := nx 16 2032 c127
def c129 := nx 16 2048 c128
def c130 := nx 16 2064 c129
def c131 := nx 16 2080 c130
def c132 := nx 16 2096 c131
def c133 := nx 16 2112 c132
def c134 := nx 16 2128 c133
def c135 := nx 16 2144 c134
def c136 := nx 16 2160 c135
def c137 := nx 16 2176 c136
def c138 := nx 16 2192 c137
def c139 := nx 16 2208 c138
def c140 := nx 16 2224 c139
def c141 := nx 16 2240 c140
def c142 := nx 16 2256 c141
def c143 := nx 16 2272 c142
def c144 := nx 16 2288 c143
def c145 := nx 16 2304 c144
def c146 := nx 16 2320 c145
def c147 := nx 16 2336 c146
def c148 := nx 16 2352 c147
def c149 := nx 16 2368 c148
def c150 := nx 16 2384 c149
def c151 := nx 16 2400 c150
def c152 := nx 16 2416 c151
def c153 := nx 16 2432 c152
def c154 := nx 16 2448 c153
def c155 := nx 16 2464 c154
def c156 := nx 16 2480 c155
def c157 := nx 16 2496 c156
def c158 := nx 16 2512 c157
def c159 := nx 16 2528 c158
def c160 := nx 16 2544 c159
def c161 := nx 16 2560 c160
def c162 := nx 16 2576 c161
def c163 := nx 16 2592 c162
def c164 := nx 16 2608 c163
def c165 := nx 16 2624 c164
def c166 := nx 16 2640 c165
def c167 := nx 16 2656 c166
def c168 := nx 16 2672 c167
def c169 := nx 16 2688 c168
def c170 := nx 16 2704 c169
def c171 := nx 16 2720 c170
def c172 := nx 16 2736 c171
def c173 := nx 16 2752 c172
def c174 := nx 16 2768 c173
def c175 := nx 16 2784 c174
def c176 := nx 16 2800 c175
def c177 := nx 16 2816 c176
def c178 := nx 16 2832 c177
def c179 := nx 16 2848 c178
def c180 := nx 16 2864 c179
def c181 := nx 16 2880 c180
def c182 := nx 16 2896 c181
def c183 := nx 16 2912 c182
def c184 := nx 16 2928 c183
def c185 := nx 16 2944 c184
def c186 := nx 16 2960 c185
def c187 := nx 16 2976 c186
def c188 := nx 16 2992 c187
def c189 := nx 16 3008 c188
def c190 := nx 16 3024 c189
def c191 := nx 16 3040 c190
def c192 := nx 16 3056 c191
def c193 := nx 16 3072 c192
def c194 := nx 16 3088 c193
def c195 := nx 16 3104 c194
def c196 := nx 16 3120 c195
def c197 := nx 16 3136 c196
def c198 := nx 16 3152 c197
def c199 := nx 16 3168 c198
def c200 := nx 16 3184 c199
def c201 := nx 16 3200 c200
def c202 := nx 16 3216 c201
def c203 := nx 16 3232 c202
def c204 := nx 16 3248 c203
def c205 := nx 16 3264 c204
def c206 := nx 16 3280 c205
def c207 := nx 16 3296 c206
def c208 := nx 16 3312 c207
def c209 := nx 16 3328 c208
def c210 := nx 16 3344 c209
def c211 := nx 16 3360 c210
def c212 := nx 16 3376 c211
def c213 := nx 16 3392 c212
def c214 := nx 16 3408 c213
def c215 := nx 16 3424 c214
def c216 := nx 16 3440 c215
def c217 := nx 16 3456 c216
def c218 := nx 16 3472 c217
def c219 := nx 16 3488 c218
def c220 := nx 16 3504 c219
def c221 := nx 16 3520 c220
def c222 := nx 16 3536 c221
def c223 := nx 16 3552 c222
def c224 := nx 16 3568 c223
def c225 := nx 16 3584 c224
def c226 := nx 16 3600 c225
def c227 := nx 16 3616 c226
def c228 := nx 16 3632 c227
def c229 := nx 16 3648 c228
def c230 := nx 16 3664 c229
def c231 := nx 16 3680 c230
def c232 := nx 16 3696 c231
def c233 := nx 16 3712 c232
def c234 := nx 16 3728 c233
def c235 := nx 16 3744 c234
def c236 := nx 16 3760 c235
def c237 := nx 16 3776 c236
def c238 := nx 16 3792 c237
def c239 := nx 16 3808 c238
def c240 := nx 16 3824 c239
def c241 := nx 16 3840 c240
def c242 := nx 16 3856 c241
def c243 := nx 16 3872 c242
def c244 := nx 16 3888 c243
def c245 := nx 16 3904 c244
def chK {t : ℕ} (s0 : {s : S3 // st t = s}) (s1 : {s : S3 // st (t + 48) = s}) (s2 : {s : S3 // st (t + 96) = s})
    (s3 : {s : S3 // st (t + 144) = s}) : Prop := chA 16 t s0.1 s3.1 ∧ chB 16 t s0.1 s1.1 ∧ chC 16 t s0.1 s2.1

lemma ck {t : ℕ} {s0 : {s : S3 // st t = s}} {s1 : {s : S3 // st (t + 48) = s}} {s2 : {s : S3 // st (t + 96) = s}}
    {s3 : {s : S3 // st (t + 144) = s}} (k : chK s0 s1 s2 s3) :
    ∀ n, 1 ≤ n → t ≤ n → n < t + 16 → IdsQ n ∧ hok n (G n) = true :=
  chunk_ids3 16 t _ _ _ _ s0.2 s1.2 s2.2 s3.2 k

lemma pp {TB c M d r k0 tA tB : ℕ} {sA : {s : S3 // st tA = s}} {sB : {s : S3 // st tB = s}}
    (h : perch d r tA tB sA.1 sB.1 M) (k : ℕ) (eA : tA = TB + k0 := by rfl) (eB : tB + r = TB + k0 + c := by rfl) :
    k0 ≤ k → k < k0 + d → (G (TB + k) ^^^ G (TB + (k + c))) &&& M = 0 :=
  per_step TB c M d r tA tB k0 _ _ sA.2 sB.2 h eA eB k

def k0 : chK c0 c3 c6 c9 := by
  unfold chK chA chB chC; decide +kernel
def k1 : chK c1 c4 c7 c10 := by
  unfold chK chA chB chC; decide +kernel
def k2 : chK c2 c5 c8 c11 := by
  unfold chK chA chB chC; decide +kernel
def k3 : chK c3 c6 c9 c12 := by
  unfold chK chA chB chC; decide +kernel
def k4 : chK c4 c7 c10 c13 := by
  unfold chK chA chB chC; decide +kernel
def k5 : chK c5 c8 c11 c14 := by
  unfold chK chA chB chC; decide +kernel
def k6 : chK c6 c9 c12 c15 := by
  unfold chK chA chB chC; decide +kernel
def k7 : chK c7 c10 c13 c16 := by
  unfold chK chA chB chC; decide +kernel
def k8 : chK c8 c11 c14 c17 := by
  unfold chK chA chB chC; decide +kernel
def k9 : chK c9 c12 c15 c18 := by
  unfold chK chA chB chC; decide +kernel
def k10 : chK c10 c13 c16 c19 := by
  unfold chK chA chB chC; decide +kernel
def k11 : chK c11 c14 c17 c20 := by
  unfold chK chA chB chC; decide +kernel
def k12 : chK c12 c15 c18 c21 := by
  unfold chK chA chB chC; decide +kernel
def k13 : chK c13 c16 c19 c22 := by
  unfold chK chA chB chC; decide +kernel
def k14 : chK c14 c17 c20 c23 := by
  unfold chK chA chB chC; decide +kernel
def k15 : chK c15 c18 c21 c24 := by
  unfold chK chA chB chC; decide +kernel
def k16 : chK c16 c19 c22 c25 := by
  unfold chK chA chB chC; decide +kernel
def k17 : chK c17 c20 c23 c26 := by
  unfold chK chA chB chC; decide +kernel
def k18 : chK c18 c21 c24 c27 := by
  unfold chK chA chB chC; decide +kernel
def k19 : chK c19 c22 c25 c28 := by
  unfold chK chA chB chC; decide +kernel
def k20 : chK c20 c23 c26 c29 := by
  unfold chK chA chB chC; decide +kernel
def k21 : chK c21 c24 c27 c30 := by
  unfold chK chA chB chC; decide +kernel
def k22 : chK c22 c25 c28 c31 := by
  unfold chK chA chB chC; decide +kernel
def k23 : chK c23 c26 c29 c32 := by
  unfold chK chA chB chC; decide +kernel
def k24 : chK c24 c27 c30 c33 := by
  unfold chK chA chB chC; decide +kernel
def k25 : chK c25 c28 c31 c34 := by
  unfold chK chA chB chC; decide +kernel
def k26 : chK c26 c29 c32 c35 := by
  unfold chK chA chB chC; decide +kernel
def k27 : chK c27 c30 c33 c36 := by
  unfold chK chA chB chC; decide +kernel
def k28 : chK c28 c31 c34 c37 := by
  unfold chK chA chB chC; decide +kernel
def k29 : chK c29 c32 c35 c38 := by
  unfold chK chA chB chC; decide +kernel
def k30 : chK c30 c33 c36 c39 := by
  unfold chK chA chB chC; decide +kernel
def k31 : chK c31 c34 c37 c40 := by
  unfold chK chA chB chC; decide +kernel
def k32 : chK c32 c35 c38 c41 := by
  unfold chK chA chB chC; decide +kernel
def k33 : chK c33 c36 c39 c42 := by
  unfold chK chA chB chC; decide +kernel
def k34 : chK c34 c37 c40 c43 := by
  unfold chK chA chB chC; decide +kernel
def k35 : chK c35 c38 c41 c44 := by
  unfold chK chA chB chC; decide +kernel
def k36 : chK c36 c39 c42 c45 := by
  unfold chK chA chB chC; decide +kernel
def k37 : chK c37 c40 c43 c46 := by
  unfold chK chA chB chC; decide +kernel
def k38 : chK c38 c41 c44 c47 := by
  unfold chK chA chB chC; decide +kernel
def k39 : chK c39 c42 c45 c48 := by
  unfold chK chA chB chC; decide +kernel
def k40 : chK c40 c43 c46 c49 := by
  unfold chK chA chB chC; decide +kernel
def k41 : chK c41 c44 c47 c50 := by
  unfold chK chA chB chC; decide +kernel
def k42 : chK c42 c45 c48 c51 := by
  unfold chK chA chB chC; decide +kernel
def k43 : chK c43 c46 c49 c52 := by
  unfold chK chA chB chC; decide +kernel
def k44 : chK c44 c47 c50 c53 := by
  unfold chK chA chB chC; decide +kernel
def k45 : chK c45 c48 c51 c54 := by
  unfold chK chA chB chC; decide +kernel
def k46 : chK c46 c49 c52 c55 := by
  unfold chK chA chB chC; decide +kernel
def k47 : chK c47 c50 c53 c56 := by
  unfold chK chA chB chC; decide +kernel
def k48 : chK c48 c51 c54 c57 := by
  unfold chK chA chB chC; decide +kernel
def k49 : chK c49 c52 c55 c58 := by
  unfold chK chA chB chC; decide +kernel
def k50 : chK c50 c53 c56 c59 := by
  unfold chK chA chB chC; decide +kernel
def k51 : chK c51 c54 c57 c60 := by
  unfold chK chA chB chC; decide +kernel
def k52 : chK c52 c55 c58 c61 := by
  unfold chK chA chB chC; decide +kernel
def k53 : chK c53 c56 c59 c62 := by
  unfold chK chA chB chC; decide +kernel
def k54 : chK c54 c57 c60 c63 := by
  unfold chK chA chB chC; decide +kernel
def k55 : chK c55 c58 c61 c64 := by
  unfold chK chA chB chC; decide +kernel
def k56 : chK c56 c59 c62 c65 := by
  unfold chK chA chB chC; decide +kernel
def k57 : chK c57 c60 c63 c66 := by
  unfold chK chA chB chC; decide +kernel
def k58 : chK c58 c61 c64 c67 := by
  unfold chK chA chB chC; decide +kernel
def k59 : chK c59 c62 c65 c68 := by
  unfold chK chA chB chC; decide +kernel
def k60 : chK c60 c63 c66 c69 := by
  unfold chK chA chB chC; decide +kernel
def k61 : chK c61 c64 c67 c70 := by
  unfold chK chA chB chC; decide +kernel
def k62 : chK c62 c65 c68 c71 := by
  unfold chK chA chB chC; decide +kernel
def k63 : chK c63 c66 c69 c72 := by
  unfold chK chA chB chC; decide +kernel
def k64 : chK c64 c67 c70 c73 := by
  unfold chK chA chB chC; decide +kernel
def k65 : chK c65 c68 c71 c74 := by
  unfold chK chA chB chC; decide +kernel
def k66 : chK c66 c69 c72 c75 := by
  unfold chK chA chB chC; decide +kernel
def k67 : chK c67 c70 c73 c76 := by
  unfold chK chA chB chC; decide +kernel
def k68 : chK c68 c71 c74 c77 := by
  unfold chK chA chB chC; decide +kernel
def k69 : chK c69 c72 c75 c78 := by
  unfold chK chA chB chC; decide +kernel
def k70 : chK c70 c73 c76 c79 := by
  unfold chK chA chB chC; decide +kernel
def k71 : chK c71 c74 c77 c80 := by
  unfold chK chA chB chC; decide +kernel
def k72 : chK c72 c75 c78 c81 := by
  unfold chK chA chB chC; decide +kernel
def k73 : chK c73 c76 c79 c82 := by
  unfold chK chA chB chC; decide +kernel
def k74 : chK c74 c77 c80 c83 := by
  unfold chK chA chB chC; decide +kernel
def k75 : chK c75 c78 c81 c84 := by
  unfold chK chA chB chC; decide +kernel
def k76 : chK c76 c79 c82 c85 := by
  unfold chK chA chB chC; decide +kernel
def k77 : chK c77 c80 c83 c86 := by
  unfold chK chA chB chC; decide +kernel
def k78 : chK c78 c81 c84 c87 := by
  unfold chK chA chB chC; decide +kernel
def k79 : chK c79 c82 c85 c88 := by
  unfold chK chA chB chC; decide +kernel
def k80 : chK c80 c83 c86 c89 := by
  unfold chK chA chB chC; decide +kernel
def k81 : chK c81 c84 c87 c90 := by
  unfold chK chA chB chC; decide +kernel
def k82 : chK c82 c85 c88 c91 := by
  unfold chK chA chB chC; decide +kernel
def k83 : chK c83 c86 c89 c92 := by
  unfold chK chA chB chC; decide +kernel
def k84 : chK c84 c87 c90 c93 := by
  unfold chK chA chB chC; decide +kernel
def k85 : chK c85 c88 c91 c94 := by
  unfold chK chA chB chC; decide +kernel
def k86 : chK c86 c89 c92 c95 := by
  unfold chK chA chB chC; decide +kernel
def k87 : chK c87 c90 c93 c96 := by
  unfold chK chA chB chC; decide +kernel
def k88 : chK c88 c91 c94 c97 := by
  unfold chK chA chB chC; decide +kernel
def k89 : chK c89 c92 c95 c98 := by
  unfold chK chA chB chC; decide +kernel
def k90 : chK c90 c93 c96 c99 := by
  unfold chK chA chB chC; decide +kernel
def k91 : chK c91 c94 c97 c100 := by
  unfold chK chA chB chC; decide +kernel
def k92 : chK c92 c95 c98 c101 := by
  unfold chK chA chB chC; decide +kernel
def k93 : chK c93 c96 c99 c102 := by
  unfold chK chA chB chC; decide +kernel
def k94 : chK c94 c97 c100 c103 := by
  unfold chK chA chB chC; decide +kernel
def k95 : chK c95 c98 c101 c104 := by
  unfold chK chA chB chC; decide +kernel
def k96 : chK c96 c99 c102 c105 := by
  unfold chK chA chB chC; decide +kernel
def k97 : chK c97 c100 c103 c106 := by
  unfold chK chA chB chC; decide +kernel
def k98 : chK c98 c101 c104 c107 := by
  unfold chK chA chB chC; decide +kernel
def k99 : chK c99 c102 c105 c108 := by
  unfold chK chA chB chC; decide +kernel
def k100 : chK c100 c103 c106 c109 := by
  unfold chK chA chB chC; decide +kernel
def k101 : chK c101 c104 c107 c110 := by
  unfold chK chA chB chC; decide +kernel
def k102 : chK c102 c105 c108 c111 := by
  unfold chK chA chB chC; decide +kernel
def k103 : chK c103 c106 c109 c112 := by
  unfold chK chA chB chC; decide +kernel
def k104 : chK c104 c107 c110 c113 := by
  unfold chK chA chB chC; decide +kernel
def k105 : chK c105 c108 c111 c114 := by
  unfold chK chA chB chC; decide +kernel
def k106 : chK c106 c109 c112 c115 := by
  unfold chK chA chB chC; decide +kernel
def k107 : chK c107 c110 c113 c116 := by
  unfold chK chA chB chC; decide +kernel
def k108 : chK c108 c111 c114 c117 := by
  unfold chK chA chB chC; decide +kernel
def k109 : chK c109 c112 c115 c118 := by
  unfold chK chA chB chC; decide +kernel
def k110 : chK c110 c113 c116 c119 := by
  unfold chK chA chB chC; decide +kernel
def k111 : chK c111 c114 c117 c120 := by
  unfold chK chA chB chC; decide +kernel
def k112 : chK c112 c115 c118 c121 := by
  unfold chK chA chB chC; decide +kernel
def k113 : chK c113 c116 c119 c122 := by
  unfold chK chA chB chC; decide +kernel
def k114 : chK c114 c117 c120 c123 := by
  unfold chK chA chB chC; decide +kernel
def k115 : chK c115 c118 c121 c124 := by
  unfold chK chA chB chC; decide +kernel
def k116 : chK c116 c119 c122 c125 := by
  unfold chK chA chB chC; decide +kernel
def k117 : chK c117 c120 c123 c126 := by
  unfold chK chA chB chC; decide +kernel
def k118 : chK c118 c121 c124 c127 := by
  unfold chK chA chB chC; decide +kernel
def k119 : chK c119 c122 c125 c128 := by
  unfold chK chA chB chC; decide +kernel
def k120 : chK c120 c123 c126 c129 := by
  unfold chK chA chB chC; decide +kernel
def k121 : chK c121 c124 c127 c130 := by
  unfold chK chA chB chC; decide +kernel
def k122 : chK c122 c125 c128 c131 := by
  unfold chK chA chB chC; decide +kernel
def k123 : chK c123 c126 c129 c132 := by
  unfold chK chA chB chC; decide +kernel
def k124 : chK c124 c127 c130 c133 := by
  unfold chK chA chB chC; decide +kernel
def k125 : chK c125 c128 c131 c134 := by
  unfold chK chA chB chC; decide +kernel
def k126 : chK c126 c129 c132 c135 := by
  unfold chK chA chB chC; decide +kernel
def k127 : chK c127 c130 c133 c136 := by
  unfold chK chA chB chC; decide +kernel
def k128 : chK c128 c131 c134 c137 := by
  unfold chK chA chB chC; decide +kernel
def k129 : chK c129 c132 c135 c138 := by
  unfold chK chA chB chC; decide +kernel
def k130 : chK c130 c133 c136 c139 := by
  unfold chK chA chB chC; decide +kernel
def k131 : chK c131 c134 c137 c140 := by
  unfold chK chA chB chC; decide +kernel
def k132 : chK c132 c135 c138 c141 := by
  unfold chK chA chB chC; decide +kernel
def k133 : chK c133 c136 c139 c142 := by
  unfold chK chA chB chC; decide +kernel
def k134 : chK c134 c137 c140 c143 := by
  unfold chK chA chB chC; decide +kernel
def k135 : chK c135 c138 c141 c144 := by
  unfold chK chA chB chC; decide +kernel
def k136 : chK c136 c139 c142 c145 := by
  unfold chK chA chB chC; decide +kernel
def k137 : chK c137 c140 c143 c146 := by
  unfold chK chA chB chC; decide +kernel
def k138 : chK c138 c141 c144 c147 := by
  unfold chK chA chB chC; decide +kernel
def k139 : chK c139 c142 c145 c148 := by
  unfold chK chA chB chC; decide +kernel
def k140 : chK c140 c143 c146 c149 := by
  unfold chK chA chB chC; decide +kernel
def k141 : chK c141 c144 c147 c150 := by
  unfold chK chA chB chC; decide +kernel
def k142 : chK c142 c145 c148 c151 := by
  unfold chK chA chB chC; decide +kernel
def k143 : chK c143 c146 c149 c152 := by
  unfold chK chA chB chC; decide +kernel
def k144 : chK c144 c147 c150 c153 := by
  unfold chK chA chB chC; decide +kernel
def k145 : chK c145 c148 c151 c154 := by
  unfold chK chA chB chC; decide +kernel
def k146 : chK c146 c149 c152 c155 := by
  unfold chK chA chB chC; decide +kernel
def k147 : chK c147 c150 c153 c156 := by
  unfold chK chA chB chC; decide +kernel
def k148 : chK c148 c151 c154 c157 := by
  unfold chK chA chB chC; decide +kernel
def k149 : chK c149 c152 c155 c158 := by
  unfold chK chA chB chC; decide +kernel
def k150 : chK c150 c153 c156 c159 := by
  unfold chK chA chB chC; decide +kernel
def k151 : chK c151 c154 c157 c160 := by
  unfold chK chA chB chC; decide +kernel
def k152 : chK c152 c155 c158 c161 := by
  unfold chK chA chB chC; decide +kernel
def k153 : chK c153 c156 c159 c162 := by
  unfold chK chA chB chC; decide +kernel
def k154 : chK c154 c157 c160 c163 := by
  unfold chK chA chB chC; decide +kernel
def k155 : chK c155 c158 c161 c164 := by
  unfold chK chA chB chC; decide +kernel
def k156 : chK c156 c159 c162 c165 := by
  unfold chK chA chB chC; decide +kernel
def k157 : chK c157 c160 c163 c166 := by
  unfold chK chA chB chC; decide +kernel
def k158 : chK c158 c161 c164 c167 := by
  unfold chK chA chB chC; decide +kernel
def k159 : chK c159 c162 c165 c168 := by
  unfold chK chA chB chC; decide +kernel
def k160 : chK c160 c163 c166 c169 := by
  unfold chK chA chB chC; decide +kernel
def k161 : chK c161 c164 c167 c170 := by
  unfold chK chA chB chC; decide +kernel
def k162 : chK c162 c165 c168 c171 := by
  unfold chK chA chB chC; decide +kernel
def k163 : chK c163 c166 c169 c172 := by
  unfold chK chA chB chC; decide +kernel
def k164 : chK c164 c167 c170 c173 := by
  unfold chK chA chB chC; decide +kernel
def k165 : chK c165 c168 c171 c174 := by
  unfold chK chA chB chC; decide +kernel
def k166 : chK c166 c169 c172 c175 := by
  unfold chK chA chB chC; decide +kernel
def k167 : chK c167 c170 c173 c176 := by
  unfold chK chA chB chC; decide +kernel
def k168 : chK c168 c171 c174 c177 := by
  unfold chK chA chB chC; decide +kernel
def k169 : chK c169 c172 c175 c178 := by
  unfold chK chA chB chC; decide +kernel
def k170 : chK c170 c173 c176 c179 := by
  unfold chK chA chB chC; decide +kernel
def k171 : chK c171 c174 c177 c180 := by
  unfold chK chA chB chC; decide +kernel
def k172 : chK c172 c175 c178 c181 := by
  unfold chK chA chB chC; decide +kernel
def k173 : chK c173 c176 c179 c182 := by
  unfold chK chA chB chC; decide +kernel
def k174 : chK c174 c177 c180 c183 := by
  unfold chK chA chB chC; decide +kernel
def k175 : chK c175 c178 c181 c184 := by
  unfold chK chA chB chC; decide +kernel
def k176 : chK c176 c179 c182 c185 := by
  unfold chK chA chB chC; decide +kernel
def k177 : chK c177 c180 c183 c186 := by
  unfold chK chA chB chC; decide +kernel
def k178 : chK c178 c181 c184 c187 := by
  unfold chK chA chB chC; decide +kernel
def k179 : chK c179 c182 c185 c188 := by
  unfold chK chA chB chC; decide +kernel
def k180 : chK c180 c183 c186 c189 := by
  unfold chK chA chB chC; decide +kernel
def k181 : chK c181 c184 c187 c190 := by
  unfold chK chA chB chC; decide +kernel
def k182 : chK c182 c185 c188 c191 := by
  unfold chK chA chB chC; decide +kernel
def k183 : chK c183 c186 c189 c192 := by
  unfold chK chA chB chC; decide +kernel
def k184 : chK c184 c187 c190 c193 := by
  unfold chK chA chB chC; decide +kernel
def k185 : chK c185 c188 c191 c194 := by
  unfold chK chA chB chC; decide +kernel
def k186 : chK c186 c189 c192 c195 := by
  unfold chK chA chB chC; decide +kernel
def k187 : chK c187 c190 c193 c196 := by
  unfold chK chA chB chC; decide +kernel
def k188 : chK c188 c191 c194 c197 := by
  unfold chK chA chB chC; decide +kernel
def k189 : chK c189 c192 c195 c198 := by
  unfold chK chA chB chC; decide +kernel
def k190 : chK c190 c193 c196 c199 := by
  unfold chK chA chB chC; decide +kernel
def k191 : chK c191 c194 c197 c200 := by
  unfold chK chA chB chC; decide +kernel
def k192 : chK c192 c195 c198 c201 := by
  unfold chK chA chB chC; decide +kernel
def k193 : chK c193 c196 c199 c202 := by
  unfold chK chA chB chC; decide +kernel
def k194 : chK c194 c197 c200 c203 := by
  unfold chK chA chB chC; decide +kernel
def k195 : chK c195 c198 c201 c204 := by
  unfold chK chA chB chC; decide +kernel
def k196 : chK c196 c199 c202 c205 := by
  unfold chK chA chB chC; decide +kernel
def k197 : chK c197 c200 c203 c206 := by
  unfold chK chA chB chC; decide +kernel
def k198 : chK c198 c201 c204 c207 := by
  unfold chK chA chB chC; decide +kernel
def k199 : chK c199 c202 c205 c208 := by
  unfold chK chA chB chC; decide +kernel
def k200 : chK c200 c203 c206 c209 := by
  unfold chK chA chB chC; decide +kernel
def k201 : chK c201 c204 c207 c210 := by
  unfold chK chA chB chC; decide +kernel
def k202 : chK c202 c205 c208 c211 := by
  unfold chK chA chB chC; decide +kernel
def k203 : chK c203 c206 c209 c212 := by
  unfold chK chA chB chC; decide +kernel
def k204 : chK c204 c207 c210 c213 := by
  unfold chK chA chB chC; decide +kernel
def k205 : chK c205 c208 c211 c214 := by
  unfold chK chA chB chC; decide +kernel
def k206 : chK c206 c209 c212 c215 := by
  unfold chK chA chB chC; decide +kernel
def k207 : chK c207 c210 c213 c216 := by
  unfold chK chA chB chC; decide +kernel
def k208 : chK c208 c211 c214 c217 := by
  unfold chK chA chB chC; decide +kernel
def k209 : chK c209 c212 c215 c218 := by
  unfold chK chA chB chC; decide +kernel
def k210 : chK c210 c213 c216 c219 := by
  unfold chK chA chB chC; decide +kernel
def k211 : chK c211 c214 c217 c220 := by
  unfold chK chA chB chC; decide +kernel
def k212 : chK c212 c215 c218 c221 := by
  unfold chK chA chB chC; decide +kernel
def k213 : chK c213 c216 c219 c222 := by
  unfold chK chA chB chC; decide +kernel
def k214 : chK c214 c217 c220 c223 := by
  unfold chK chA chB chC; decide +kernel
def k215 : chK c215 c218 c221 c224 := by
  unfold chK chA chB chC; decide +kernel
def k216 : chK c216 c219 c222 c225 := by
  unfold chK chA chB chC; decide +kernel
def k217 : chK c217 c220 c223 c226 := by
  unfold chK chA chB chC; decide +kernel
def k218 : chK c218 c221 c224 c227 := by
  unfold chK chA chB chC; decide +kernel
def k219 : chK c219 c222 c225 c228 := by
  unfold chK chA chB chC; decide +kernel
def k220 : chK c220 c223 c226 c229 := by
  unfold chK chA chB chC; decide +kernel
def k221 : chK c221 c224 c227 c230 := by
  unfold chK chA chB chC; decide +kernel
def k222 : chK c222 c225 c228 c231 := by
  unfold chK chA chB chC; decide +kernel
def k223 : chK c223 c226 c229 c232 := by
  unfold chK chA chB chC; decide +kernel
def k224 : chK c224 c227 c230 c233 := by
  unfold chK chA chB chC; decide +kernel
def k225 : chK c225 c228 c231 c234 := by
  unfold chK chA chB chC; decide +kernel
def k226 : chK c226 c229 c232 c235 := by
  unfold chK chA chB chC; decide +kernel
def k227 : chK c227 c230 c233 c236 := by
  unfold chK chA chB chC; decide +kernel
def k228 : chK c228 c231 c234 c237 := by
  unfold chK chA chB chC; decide +kernel
def k229 : chK c229 c232 c235 c238 := by
  unfold chK chA chB chC; decide +kernel
def k230 : chK c230 c233 c236 c239 := by
  unfold chK chA chB chC; decide +kernel
def k231 : chK c231 c234 c237 c240 := by
  unfold chK chA chB chC; decide +kernel
def k232 : chK c232 c235 c238 c241 := by
  unfold chK chA chB chC; decide +kernel
def k233 : chK c233 c236 c239 c242 := by
  unfold chK chA chB chC; decide +kernel
def k234 : chK c234 c237 c240 c243 := by
  unfold chK chA chB chC; decide +kernel
def k235 : chK c235 c238 c241 c244 := by
  unfold chK chA chB chC; decide +kernel
def k236 : chK c236 c239 c242 c245 := by
  unfold chK chA chB chC; decide +kernel

lemma ok_all : ∀ n, 1 ≤ n → n < 3792 → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  obtain ⟨k, hk, g1, g2⟩ : ∃ k < 237, 16 * k ≤ n ∧ n < 16 * k + 16 := ⟨n / 16, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases k
  exacts [ck k0 n h1, ck k1 n h1, ck k2 n h1, ck k3 n h1, ck k4 n h1, ck k5 n h1, ck k6 n h1, ck k7 n h1, ck k8 n h1, ck k9 n h1, ck k10 n h1, ck k11 n h1, ck k12 n h1, ck k13 n h1, ck k14 n h1, ck k15 n h1, ck k16 n h1, ck k17 n h1, ck k18 n h1, ck k19 n h1, ck k20 n h1, ck k21 n h1, ck k22 n h1, ck k23 n h1, ck k24 n h1, ck k25 n h1, ck k26 n h1, ck k27 n h1, ck k28 n h1, ck k29 n h1, ck k30 n h1, ck k31 n h1, ck k32 n h1, ck k33 n h1, ck k34 n h1, ck k35 n h1, ck k36 n h1, ck k37 n h1, ck k38 n h1, ck k39 n h1, ck k40 n h1, ck k41 n h1, ck k42 n h1, ck k43 n h1, ck k44 n h1, ck k45 n h1, ck k46 n h1, ck k47 n h1, ck k48 n h1, ck k49 n h1, ck k50 n h1, ck k51 n h1, ck k52 n h1, ck k53 n h1, ck k54 n h1, ck k55 n h1, ck k56 n h1, ck k57 n h1, ck k58 n h1, ck k59 n h1, ck k60 n h1, ck k61 n h1, ck k62 n h1, ck k63 n h1, ck k64 n h1, ck k65 n h1, ck k66 n h1, ck k67 n h1, ck k68 n h1, ck k69 n h1, ck k70 n h1, ck k71 n h1, ck k72 n h1, ck k73 n h1, ck k74 n h1, ck k75 n h1, ck k76 n h1, ck k77 n h1, ck k78 n h1, ck k79 n h1, ck k80 n h1, ck k81 n h1, ck k82 n h1, ck k83 n h1, ck k84 n h1, ck k85 n h1, ck k86 n h1, ck k87 n h1, ck k88 n h1, ck k89 n h1, ck k90 n h1, ck k91 n h1, ck k92 n h1, ck k93 n h1, ck k94 n h1, ck k95 n h1, ck k96 n h1, ck k97 n h1, ck k98 n h1, ck k99 n h1, ck k100 n h1, ck k101 n h1, ck k102 n h1, ck k103 n h1, ck k104 n h1, ck k105 n h1, ck k106 n h1, ck k107 n h1, ck k108 n h1, ck k109 n h1, ck k110 n h1, ck k111 n h1, ck k112 n h1, ck k113 n h1, ck k114 n h1, ck k115 n h1, ck k116 n h1, ck k117 n h1, ck k118 n h1, ck k119 n h1, ck k120 n h1, ck k121 n h1, ck k122 n h1, ck k123 n h1, ck k124 n h1, ck k125 n h1, ck k126 n h1, ck k127 n h1, ck k128 n h1, ck k129 n h1, ck k130 n h1, ck k131 n h1, ck k132 n h1, ck k133 n h1, ck k134 n h1, ck k135 n h1, ck k136 n h1, ck k137 n h1, ck k138 n h1, ck k139 n h1, ck k140 n h1, ck k141 n h1, ck k142 n h1, ck k143 n h1, ck k144 n h1, ck k145 n h1, ck k146 n h1, ck k147 n h1, ck k148 n h1, ck k149 n h1, ck k150 n h1, ck k151 n h1, ck k152 n h1, ck k153 n h1, ck k154 n h1, ck k155 n h1, ck k156 n h1, ck k157 n h1, ck k158 n h1, ck k159 n h1, ck k160 n h1, ck k161 n h1, ck k162 n h1, ck k163 n h1, ck k164 n h1, ck k165 n h1, ck k166 n h1, ck k167 n h1, ck k168 n h1, ck k169 n h1, ck k170 n h1, ck k171 n h1, ck k172 n h1, ck k173 n h1, ck k174 n h1, ck k175 n h1, ck k176 n h1, ck k177 n h1, ck k178 n h1, ck k179 n h1, ck k180 n h1, ck k181 n h1, ck k182 n h1, ck k183 n h1, ck k184 n h1, ck k185 n h1, ck k186 n h1, ck k187 n h1, ck k188 n h1, ck k189 n h1, ck k190 n h1, ck k191 n h1, ck k192 n h1, ck k193 n h1, ck k194 n h1, ck k195 n h1, ck k196 n h1, ck k197 n h1, ck k198 n h1, ck k199 n h1, ck k200 n h1, ck k201 n h1, ck k202 n h1, ck k203 n h1, ck k204 n h1, ck k205 n h1, ck k206 n h1, ck k207 n h1, ck k208 n h1, ck k209 n h1, ck k210 n h1, ck k211 n h1, ck k212 n h1, ck k213 n h1, ck k214 n h1, ck k215 n h1, ck k216 n h1, ck k217 n h1, ck k218 n h1, ck k219 n h1, ck k220 n h1, ck k221 n h1, ck k222 n h1, ck k223 n h1, ck k224 n h1, ck k225 n h1, ck k226 n h1, ck k227 n h1, ck k228 n h1, ck k229 n h1, ck k230 n h1, ck k231 n h1, ck k232 n h1, ck k233 n h1, ck k234 n h1, ck k235 n h1, ck k236 n h1]

def w219_4 := nx 4 3504 c219
def w219_8 := nx 8 3504 c219
def w219_12 := nx 12 3504 c219
def w220_4 := nx 4 3520 c220
def w220_8 := nx 8 3520 c220
def w220_12 := nx 12 3520 c220
def w221_4 := nx 4 3536 c221
def w221_8 := nx 8 3536 c221
def w221_12 := nx 12 3536 c221
def w222_4 := nx 4 3552 c222
def w222_8 := nx 8 3552 c222
def w222_12 := nx 12 3552 c222
def w223_4 := nx 4 3568 c223
def w223_8 := nx 8 3568 c223
def w223_12 := nx 12 3568 c223
def w224_4 := nx 4 3584 c224
def w224_8 := nx 8 3584 c224
def w224_12 := nx 12 3584 c224
def w225_4 := nx 4 3600 c225
def w225_8 := nx 8 3600 c225
def w225_12 := nx 12 3600 c225
def w226_4 := nx 4 3616 c226
def w226_8 := nx 8 3616 c226
def w226_12 := nx 12 3616 c226
def w227_4 := nx 4 3632 c227
def w227_8 := nx 8 3632 c227
def w227_12 := nx 12 3632 c227
def w228_4 := nx 4 3648 c228
def w228_8 := nx 8 3648 c228
def w228_12 := nx 12 3648 c228
def w229_4 := nx 4 3664 c229
def w229_8 := nx 8 3664 c229
def w229_12 := nx 12 3664 c229
def w230_4 := nx 4 3680 c230
def w230_8 := nx 8 3680 c230
def w230_12 := nx 12 3680 c230
def w231_4 := nx 4 3696 c231
def w231_8 := nx 8 3696 c231
def w231_12 := nx 12 3696 c231
def w232_4 := nx 4 3712 c232
def w232_8 := nx 8 3712 c232
def w232_12 := nx 12 3712 c232
def w233_4 := nx 4 3728 c233
def w233_8 := nx 8 3728 c233
def w233_12 := nx 12 3728 c233
def w234_4 := nx 4 3744 c234
def w234_8 := nx 8 3744 c234
def w234_12 := nx 12 3744 c234
def w235_4 := nx 4 3760 c235
def w235_8 := nx 8 3760 c235
def w235_12 := nx 12 3760 c235
def w236_4 := nx 4 3776 c236
def w236_8 := nx 8 3776 c236
def w236_12 := nx 12 3776 c236
def w237_4 := nx 4 3792 c237
def u4_1 := ev (difr 0 3504 3508 c219.1 w219_4.1 8)
def u4_2 := ev (u4_1.1 ||| difr 0 3512 3516 w219_8.1 w219_12.1 8)
def u4_3 := ev (u4_2.1 ||| difr 0 3520 3524 c220.1 w220_4.1 8)
def u4_4 := ev (u4_3.1 ||| difr 0 3528 3532 w220_8.1 w220_12.1 8)
def u4_5 := ev (u4_4.1 ||| difr 0 3536 3540 c221.1 w221_4.1 8)
def u4_6 := ev (u4_5.1 ||| difr 0 3544 3548 w221_8.1 w221_12.1 8)
def u4_7 := ev (u4_6.1 ||| difr 0 3552 3556 c222.1 w222_4.1 8)
def u4_8 := ev (u4_7.1 ||| difr 0 3560 3564 w222_8.1 w222_12.1 8)
def u4_9 := ev (u4_8.1 ||| difr 0 3568 3572 c223.1 w223_4.1 8)
def u4_10 := ev (u4_9.1 ||| difr 0 3576 3580 w223_8.1 w223_12.1 8)
def u4_11 := ev (u4_10.1 ||| difr 0 3584 3588 c224.1 w224_4.1 8)
def u4_12 := ev (u4_11.1 ||| difr 0 3592 3596 w224_8.1 w224_12.1 8)
def u4_13 := ev (u4_12.1 ||| difr 0 3600 3604 c225.1 w225_4.1 8)
def u4_14 := ev (u4_13.1 ||| difr 0 3608 3612 w225_8.1 w225_12.1 8)
def u4_15 := ev (u4_14.1 ||| difr 0 3616 3620 c226.1 w226_4.1 8)
def u4_16 := ev (u4_15.1 ||| difr 0 3624 3628 w226_8.1 w226_12.1 8)
def u4_17 := ev (u4_16.1 ||| difr 0 3632 3636 c227.1 w227_4.1 8)
def u4_18 := ev (u4_17.1 ||| difr 0 3640 3644 w227_8.1 w227_12.1 8)
def u4_19 := ev (u4_18.1 ||| difr 0 3648 3652 c228.1 w228_4.1 8)
def u4_20 := ev (u4_19.1 ||| difr 0 3656 3660 w228_8.1 w228_12.1 8)
def u4_21 := ev (u4_20.1 ||| difr 0 3664 3668 c229.1 w229_4.1 8)
def u4_22 := ev (u4_21.1 ||| difr 0 3672 3676 w229_8.1 w229_12.1 8)
def u4_23 := ev (u4_22.1 ||| difr 0 3680 3684 c230.1 w230_4.1 8)
def u4_24 := ev (u4_23.1 ||| difr 0 3688 3692 w230_8.1 w230_12.1 8)
def u4_25 := ev (u4_24.1 ||| difr 0 3696 3700 c231.1 w231_4.1 8)
def u4_26 := ev (u4_25.1 ||| difr 0 3704 3708 w231_8.1 w231_12.1 8)
def u4_27 := ev (u4_26.1 ||| difr 0 3712 3716 c232.1 w232_4.1 8)
def u4_28 := ev (u4_27.1 ||| difr 0 3720 3724 w232_8.1 w232_12.1 8)
def u4_29 := ev (u4_28.1 ||| difr 0 3728 3732 c233.1 w233_4.1 8)
def u4_30 := ev (u4_29.1 ||| difr 0 3736 3740 w233_8.1 w233_12.1 8)
def u4_31 := ev (u4_30.1 ||| difr 0 3744 3748 c234.1 w234_4.1 8)
def u4_32 := ev (u4_31.1 ||| difr 0 3752 3756 w234_8.1 w234_12.1 8)
def u4_33 := ev (u4_32.1 ||| difr 0 3760 3764 c235.1 w235_4.1 8)
def u4_34 := ev (u4_33.1 ||| difr 0 3768 3772 w235_8.1 w235_12.1 8)
def u4_35 := ev (u4_34.1 ||| difr 0 3776 3780 c236.1 w236_4.1 8)
def u4_36 := ev (u4_35.1 ||| difr 0 3784 3788 w236_8.1 w236_12.1 8)
def u4_37 := ev (u4_36.1 ||| difr 0 3792 3796 c237.1 w237_4.1 1)
def mG4 := ev (mTR.1 ^^^ (u4_37.1 &&& mTR.1))
def mN4 := ev (mTR.1 ^^^ (readersF (mTR.1 ^^^ mG4.1) &&& mTR.1))
def p4_0 : perch 8 0 3504 3508 c219.1 w219_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_1 : perch 8 0 3512 3516 w219_8.1 w219_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_2 : perch 8 0 3520 3524 c220.1 w220_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_3 : perch 8 0 3528 3532 w220_8.1 w220_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_4 : perch 8 0 3536 3540 c221.1 w221_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_5 : perch 8 0 3544 3548 w221_8.1 w221_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_6 : perch 8 0 3552 3556 c222.1 w222_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_7 : perch 8 0 3560 3564 w222_8.1 w222_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_8 : perch 8 0 3568 3572 c223.1 w223_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_9 : perch 8 0 3576 3580 w223_8.1 w223_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_10 : perch 8 0 3584 3588 c224.1 w224_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_11 : perch 8 0 3592 3596 w224_8.1 w224_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_12 : perch 8 0 3600 3604 c225.1 w225_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_13 : perch 8 0 3608 3612 w225_8.1 w225_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_14 : perch 8 0 3616 3620 c226.1 w226_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_15 : perch 8 0 3624 3628 w226_8.1 w226_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_16 : perch 8 0 3632 3636 c227.1 w227_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_17 : perch 8 0 3640 3644 w227_8.1 w227_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_18 : perch 8 0 3648 3652 c228.1 w228_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_19 : perch 8 0 3656 3660 w228_8.1 w228_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_20 : perch 8 0 3664 3668 c229.1 w229_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_21 : perch 8 0 3672 3676 w229_8.1 w229_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_22 : perch 8 0 3680 3684 c230.1 w230_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_23 : perch 8 0 3688 3692 w230_8.1 w230_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_24 : perch 8 0 3696 3700 c231.1 w231_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_25 : perch 8 0 3704 3708 w231_8.1 w231_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_26 : perch 8 0 3712 3716 c232.1 w232_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_27 : perch 8 0 3720 3724 w232_8.1 w232_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_28 : perch 8 0 3728 3732 c233.1 w233_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_29 : perch 8 0 3736 3740 w233_8.1 w233_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_30 : perch 8 0 3744 3748 c234.1 w234_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_31 : perch 8 0 3752 3756 w234_8.1 w234_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_32 : perch 8 0 3760 3764 c235.1 w235_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_33 : perch 8 0 3768 3772 w235_8.1 w235_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_34 : perch 8 0 3776 3780 c236.1 w236_4.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_35 : perch 8 0 3784 3788 w236_8.1 w236_12.1 mG4.1 := by
  unfold perch; decide +kernel
def p4_36 : perch 1 0 3792 3796 c237.1 w237_4.1 mG4.1 := by
  unfold perch; decide +kernel
lemma perG4 : ∀ k, k < 289 → (G (3504 + k) ^^^ G (3504 + (k + 4))) &&& mG4.1 = 0 := by
  intro k hk
  obtain ⟨j, hj, g1, g2⟩ : ∃ j < 37, 8 * j ≤ k ∧ k < 8 * j + 8 := ⟨k / 8, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases j
  exacts [pp p4_0 k, pp p4_1 k, pp p4_2 k, pp p4_3 k, pp p4_4 k, pp p4_5 k, pp p4_6 k, pp p4_7 k, pp p4_8 k, pp p4_9 k, pp p4_10 k, pp p4_11 k, pp p4_12 k, pp p4_13 k, pp p4_14 k, pp p4_15 k, pp p4_16 k, pp p4_17 k, pp p4_18 k, pp p4_19 k, pp p4_20 k, pp p4_21 k, pp p4_22 k, pp p4_23 k, pp p4_24 k, pp p4_25 k, pp p4_26 k, pp p4_27 k, pp p4_28 k, pp p4_29 k, pp p4_30 k, pp p4_31 k, pp p4_32 k, pp p4_33 k, pp p4_34 k, pp p4_35 k, fun h _ => pp p4_36 k (eA := by rfl) (eB := by rfl) h hk]

def u144_1 := ev (difr 0 3504 3648 c219.1 c228.1 8)
def u144_2 := ev (u144_1.1 ||| difr 0 3512 3656 w219_8.1 w228_8.1 8)
def u144_3 := ev (u144_2.1 ||| difr 0 3520 3664 c220.1 c229.1 8)
def u144_4 := ev (u144_3.1 ||| difr 0 3528 3672 w220_8.1 w229_8.1 8)
def u144_5 := ev (u144_4.1 ||| difr 0 3536 3680 c221.1 c230.1 8)
def u144_6 := ev (u144_5.1 ||| difr 0 3544 3688 w221_8.1 w230_8.1 8)
def u144_7 := ev (u144_6.1 ||| difr 0 3552 3696 c222.1 c231.1 8)
def u144_8 := ev (u144_7.1 ||| difr 0 3560 3704 w222_8.1 w231_8.1 8)
def u144_9 := ev (u144_8.1 ||| difr 0 3568 3712 c223.1 c232.1 8)
def u144_10 := ev (u144_9.1 ||| difr 0 3576 3720 w223_8.1 w232_8.1 8)
def u144_11 := ev (u144_10.1 ||| difr 0 3584 3728 c224.1 c233.1 8)
def u144_12 := ev (u144_11.1 ||| difr 0 3592 3736 w224_8.1 w233_8.1 8)
def u144_13 := ev (u144_12.1 ||| difr 0 3600 3744 c225.1 c234.1 8)
def u144_14 := ev (u144_13.1 ||| difr 0 3608 3752 w225_8.1 w234_8.1 8)
def u144_15 := ev (u144_14.1 ||| difr 0 3616 3760 c226.1 c235.1 8)
def u144_16 := ev (u144_15.1 ||| difr 0 3624 3768 w226_8.1 w235_8.1 8)
def u144_17 := ev (u144_16.1 ||| difr 0 3632 3776 c227.1 c236.1 8)
def u144_18 := ev (u144_17.1 ||| difr 0 3640 3784 w227_8.1 w236_8.1 8)
def u144_19 := ev (u144_18.1 ||| difr 0 3648 3792 c228.1 c237.1 5)
def mG144 := ev (mTR.1 ^^^ (u144_19.1 &&& mTR.1))
def mN144 := ev (mTR.1 ^^^ (readersF (mTR.1 ^^^ mG144.1) &&& mTR.1))
def p144_0 : perch 8 0 3504 3648 c219.1 c228.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_1 : perch 8 0 3512 3656 w219_8.1 w228_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_2 : perch 8 0 3520 3664 c220.1 c229.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_3 : perch 8 0 3528 3672 w220_8.1 w229_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_4 : perch 8 0 3536 3680 c221.1 c230.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_5 : perch 8 0 3544 3688 w221_8.1 w230_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_6 : perch 8 0 3552 3696 c222.1 c231.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_7 : perch 8 0 3560 3704 w222_8.1 w231_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_8 : perch 8 0 3568 3712 c223.1 c232.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_9 : perch 8 0 3576 3720 w223_8.1 w232_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_10 : perch 8 0 3584 3728 c224.1 c233.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_11 : perch 8 0 3592 3736 w224_8.1 w233_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_12 : perch 8 0 3600 3744 c225.1 c234.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_13 : perch 8 0 3608 3752 w225_8.1 w234_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_14 : perch 8 0 3616 3760 c226.1 c235.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_15 : perch 8 0 3624 3768 w226_8.1 w235_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_16 : perch 8 0 3632 3776 c227.1 c236.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_17 : perch 8 0 3640 3784 w227_8.1 w236_8.1 mG144.1 := by
  unfold perch; decide +kernel
def p144_18 : perch 5 0 3648 3792 c228.1 c237.1 mG144.1 := by
  unfold perch; decide +kernel
lemma perG144 : ∀ k, k < 149 → (G (3504 + k) ^^^ G (3504 + (k + 144))) &&& mG144.1 = 0 := by
  intro k hk
  obtain ⟨j, hj, g1, g2⟩ : ∃ j < 19, 8 * j ≤ k ∧ k < 8 * j + 8 := ⟨k / 8, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases j
  exacts [pp p144_0 k, pp p144_1 k, pp p144_2 k, pp p144_3 k, pp p144_4 k, pp p144_5 k, pp p144_6 k, pp p144_7 k, pp p144_8 k, pp p144_9 k, pp p144_10 k, pp p144_11 k, pp p144_12 k, pp p144_13 k, pp p144_14 k, pp p144_15 k, pp p144_16 k, pp p144_17 k, fun h _ => pp p144_18 k (eA := by rfl) (eB := by rfl) h hk]

def u100_1 := ev (difr 0 3504 3604 c219.1 w225_4.1 8)
def u100_2 := ev (u100_1.1 ||| difr 0 3512 3612 w219_8.1 w225_12.1 8)
def u100_3 := ev (u100_2.1 ||| difr 0 3520 3620 c220.1 w226_4.1 8)
def u100_4 := ev (u100_3.1 ||| difr 0 3528 3628 w220_8.1 w226_12.1 8)
def u100_5 := ev (u100_4.1 ||| difr 0 3536 3636 c221.1 w227_4.1 8)
def u100_6 := ev (u100_5.1 ||| difr 0 3544 3644 w221_8.1 w227_12.1 8)
def u100_7 := ev (u100_6.1 ||| difr 0 3552 3652 c222.1 w228_4.1 8)
def u100_8 := ev (u100_7.1 ||| difr 0 3560 3660 w222_8.1 w228_12.1 8)
def u100_9 := ev (u100_8.1 ||| difr 0 3568 3668 c223.1 w229_4.1 8)
def u100_10 := ev (u100_9.1 ||| difr 0 3576 3676 w223_8.1 w229_12.1 8)
def u100_11 := ev (u100_10.1 ||| difr 0 3584 3684 c224.1 w230_4.1 8)
def u100_12 := ev (u100_11.1 ||| difr 0 3592 3692 w224_8.1 w230_12.1 8)
def u100_13 := ev (u100_12.1 ||| difr 0 3600 3700 c225.1 w231_4.1 8)
def u100_14 := ev (u100_13.1 ||| difr 0 3608 3708 w225_8.1 w231_12.1 8)
def u100_15 := ev (u100_14.1 ||| difr 0 3616 3716 c226.1 w232_4.1 8)
def u100_16 := ev (u100_15.1 ||| difr 0 3624 3724 w226_8.1 w232_12.1 8)
def u100_17 := ev (u100_16.1 ||| difr 0 3632 3732 c227.1 w233_4.1 8)
def u100_18 := ev (u100_17.1 ||| difr 0 3640 3740 w227_8.1 w233_12.1 8)
def u100_19 := ev (u100_18.1 ||| difr 0 3648 3748 c228.1 w234_4.1 8)
def u100_20 := ev (u100_19.1 ||| difr 0 3656 3756 w228_8.1 w234_12.1 8)
def u100_21 := ev (u100_20.1 ||| difr 0 3664 3764 c229.1 w235_4.1 8)
def u100_22 := ev (u100_21.1 ||| difr 0 3672 3772 w229_8.1 w235_12.1 8)
def u100_23 := ev (u100_22.1 ||| difr 0 3680 3780 c230.1 w236_4.1 8)
def u100_24 := ev (u100_23.1 ||| difr 0 3688 3788 w230_8.1 w236_12.1 8)
def u100_25 := ev (u100_24.1 ||| difr 0 3696 3796 c231.1 w237_4.1 1)
def mG100 := ev (mTR.1 ^^^ (u100_25.1 &&& mTR.1))
def mN100 := ev (mTR.1 ^^^ (readersF (mTR.1 ^^^ mG100.1) &&& mTR.1))
def p100_0 : perch 8 0 3504 3604 c219.1 w225_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_1 : perch 8 0 3512 3612 w219_8.1 w225_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_2 : perch 8 0 3520 3620 c220.1 w226_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_3 : perch 8 0 3528 3628 w220_8.1 w226_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_4 : perch 8 0 3536 3636 c221.1 w227_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_5 : perch 8 0 3544 3644 w221_8.1 w227_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_6 : perch 8 0 3552 3652 c222.1 w228_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_7 : perch 8 0 3560 3660 w222_8.1 w228_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_8 : perch 8 0 3568 3668 c223.1 w229_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_9 : perch 8 0 3576 3676 w223_8.1 w229_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_10 : perch 8 0 3584 3684 c224.1 w230_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_11 : perch 8 0 3592 3692 w224_8.1 w230_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_12 : perch 8 0 3600 3700 c225.1 w231_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_13 : perch 8 0 3608 3708 w225_8.1 w231_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_14 : perch 8 0 3616 3716 c226.1 w232_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_15 : perch 8 0 3624 3724 w226_8.1 w232_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_16 : perch 8 0 3632 3732 c227.1 w233_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_17 : perch 8 0 3640 3740 w227_8.1 w233_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_18 : perch 8 0 3648 3748 c228.1 w234_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_19 : perch 8 0 3656 3756 w228_8.1 w234_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_20 : perch 8 0 3664 3764 c229.1 w235_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_21 : perch 8 0 3672 3772 w229_8.1 w235_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_22 : perch 8 0 3680 3780 c230.1 w236_4.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_23 : perch 8 0 3688 3788 w230_8.1 w236_12.1 mG100.1 := by
  unfold perch; decide +kernel
def p100_24 : perch 1 0 3696 3796 c231.1 w237_4.1 mG100.1 := by
  unfold perch; decide +kernel
lemma perG100 : ∀ k, k < 193 → (G (3504 + k) ^^^ G (3504 + (k + 100))) &&& mG100.1 = 0 := by
  intro k hk
  obtain ⟨j, hj, g1, g2⟩ : ∃ j < 25, 8 * j ≤ k ∧ k < 8 * j + 8 := ⟨k / 8, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases j
  exacts [pp p100_0 k, pp p100_1 k, pp p100_2 k, pp p100_3 k, pp p100_4 k, pp p100_5 k, pp p100_6 k, pp p100_7 k, pp p100_8 k, pp p100_9 k, pp p100_10 k, pp p100_11 k, pp p100_12 k, pp p100_13 k, pp p100_14 k, pp p100_15 k, pp p100_16 k, pp p100_17 k, pp p100_18 k, pp p100_19 k, pp p100_20 k, pp p100_21 k, pp p100_22 k, pp p100_23 k, fun h _ => pp p100_24 k (eA := by rfl) (eB := by rfl) h hk]

def u28_1 := ev (difr 0 3504 3532 c219.1 w220_12.1 8)
def u28_2 := ev (u28_1.1 ||| difr 0 3512 3540 w219_8.1 w221_4.1 8)
def u28_3 := ev (u28_2.1 ||| difr 0 3520 3548 c220.1 w221_12.1 8)
def u28_4 := ev (u28_3.1 ||| difr 0 3528 3556 w220_8.1 w222_4.1 8)
def u28_5 := ev (u28_4.1 ||| difr 0 3536 3564 c221.1 w222_12.1 8)
def u28_6 := ev (u28_5.1 ||| difr 0 3544 3572 w221_8.1 w223_4.1 8)
def u28_7 := ev (u28_6.1 ||| difr 0 3552 3580 c222.1 w223_12.1 8)
def u28_8 := ev (u28_7.1 ||| difr 0 3560 3588 w222_8.1 w224_4.1 8)
def u28_9 := ev (u28_8.1 ||| difr 0 3568 3596 c223.1 w224_12.1 8)
def u28_10 := ev (u28_9.1 ||| difr 0 3576 3604 w223_8.1 w225_4.1 8)
def u28_11 := ev (u28_10.1 ||| difr 0 3584 3612 c224.1 w225_12.1 8)
def u28_12 := ev (u28_11.1 ||| difr 0 3592 3620 w224_8.1 w226_4.1 8)
def u28_13 := ev (u28_12.1 ||| difr 0 3600 3628 c225.1 w226_12.1 8)
def u28_14 := ev (u28_13.1 ||| difr 0 3608 3636 w225_8.1 w227_4.1 8)
def u28_15 := ev (u28_14.1 ||| difr 0 3616 3644 c226.1 w227_12.1 8)
def u28_16 := ev (u28_15.1 ||| difr 0 3624 3652 w226_8.1 w228_4.1 8)
def u28_17 := ev (u28_16.1 ||| difr 0 3632 3660 c227.1 w228_12.1 8)
def u28_18 := ev (u28_17.1 ||| difr 0 3640 3668 w227_8.1 w229_4.1 8)
def u28_19 := ev (u28_18.1 ||| difr 0 3648 3676 c228.1 w229_12.1 8)
def u28_20 := ev (u28_19.1 ||| difr 0 3656 3684 w228_8.1 w230_4.1 8)
def u28_21 := ev (u28_20.1 ||| difr 0 3664 3692 c229.1 w230_12.1 8)
def u28_22 := ev (u28_21.1 ||| difr 0 3672 3700 w229_8.1 w231_4.1 8)
def u28_23 := ev (u28_22.1 ||| difr 0 3680 3708 c230.1 w231_12.1 8)
def u28_24 := ev (u28_23.1 ||| difr 0 3688 3716 w230_8.1 w232_4.1 8)
def u28_25 := ev (u28_24.1 ||| difr 0 3696 3724 c231.1 w232_12.1 8)
def u28_26 := ev (u28_25.1 ||| difr 0 3704 3732 w231_8.1 w233_4.1 8)
def u28_27 := ev (u28_26.1 ||| difr 0 3712 3740 c232.1 w233_12.1 8)
def u28_28 := ev (u28_27.1 ||| difr 0 3720 3748 w232_8.1 w234_4.1 8)
def u28_29 := ev (u28_28.1 ||| difr 0 3728 3756 c233.1 w234_12.1 8)
def u28_30 := ev (u28_29.1 ||| difr 0 3736 3764 w233_8.1 w235_4.1 8)
def u28_31 := ev (u28_30.1 ||| difr 0 3744 3772 c234.1 w235_12.1 8)
def u28_32 := ev (u28_31.1 ||| difr 0 3752 3780 w234_8.1 w236_4.1 8)
def u28_33 := ev (u28_32.1 ||| difr 0 3760 3788 c235.1 w236_12.1 8)
def u28_34 := ev (u28_33.1 ||| difr 0 3768 3796 w235_8.1 w237_4.1 1)
def mG28 := ev (mTR.1 ^^^ (u28_34.1 &&& mTR.1))
def mN28 := ev (mTR.1 ^^^ (readersF (mTR.1 ^^^ mG28.1) &&& mTR.1))
def p28_0 : perch 8 0 3504 3532 c219.1 w220_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_1 : perch 8 0 3512 3540 w219_8.1 w221_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_2 : perch 8 0 3520 3548 c220.1 w221_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_3 : perch 8 0 3528 3556 w220_8.1 w222_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_4 : perch 8 0 3536 3564 c221.1 w222_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_5 : perch 8 0 3544 3572 w221_8.1 w223_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_6 : perch 8 0 3552 3580 c222.1 w223_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_7 : perch 8 0 3560 3588 w222_8.1 w224_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_8 : perch 8 0 3568 3596 c223.1 w224_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_9 : perch 8 0 3576 3604 w223_8.1 w225_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_10 : perch 8 0 3584 3612 c224.1 w225_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_11 : perch 8 0 3592 3620 w224_8.1 w226_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_12 : perch 8 0 3600 3628 c225.1 w226_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_13 : perch 8 0 3608 3636 w225_8.1 w227_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_14 : perch 8 0 3616 3644 c226.1 w227_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_15 : perch 8 0 3624 3652 w226_8.1 w228_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_16 : perch 8 0 3632 3660 c227.1 w228_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_17 : perch 8 0 3640 3668 w227_8.1 w229_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_18 : perch 8 0 3648 3676 c228.1 w229_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_19 : perch 8 0 3656 3684 w228_8.1 w230_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_20 : perch 8 0 3664 3692 c229.1 w230_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_21 : perch 8 0 3672 3700 w229_8.1 w231_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_22 : perch 8 0 3680 3708 c230.1 w231_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_23 : perch 8 0 3688 3716 w230_8.1 w232_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_24 : perch 8 0 3696 3724 c231.1 w232_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_25 : perch 8 0 3704 3732 w231_8.1 w233_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_26 : perch 8 0 3712 3740 c232.1 w233_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_27 : perch 8 0 3720 3748 w232_8.1 w234_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_28 : perch 8 0 3728 3756 c233.1 w234_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_29 : perch 8 0 3736 3764 w233_8.1 w235_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_30 : perch 8 0 3744 3772 c234.1 w235_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_31 : perch 8 0 3752 3780 w234_8.1 w236_4.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_32 : perch 8 0 3760 3788 c235.1 w236_12.1 mG28.1 := by
  unfold perch; decide +kernel
def p28_33 : perch 1 0 3768 3796 w235_8.1 w237_4.1 mG28.1 := by
  unfold perch; decide +kernel
lemma perG28 : ∀ k, k < 265 → (G (3504 + k) ^^^ G (3504 + (k + 28))) &&& mG28.1 = 0 := by
  intro k hk
  obtain ⟨j, hj, g1, g2⟩ : ∃ j < 34, 8 * j ≤ k ∧ k < 8 * j + 8 := ⟨k / 8, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases j
  exacts [pp p28_0 k, pp p28_1 k, pp p28_2 k, pp p28_3 k, pp p28_4 k, pp p28_5 k, pp p28_6 k, pp p28_7 k, pp p28_8 k, pp p28_9 k, pp p28_10 k, pp p28_11 k, pp p28_12 k, pp p28_13 k, pp p28_14 k, pp p28_15 k, pp p28_16 k, pp p28_17 k, pp p28_18 k, pp p28_19 k, pp p28_20 k, pp p28_21 k, pp p28_22 k, pp p28_23 k, pp p28_24 k, pp p28_25 k, pp p28_26 k, pp p28_27 k, pp p28_28 k, pp p28_29 k, pp p28_30 k, pp p28_31 k, pp p28_32 k, fun h _ => pp p28_33 k (eA := by rfl) (eB := by rfl) h hk]

def u44_1 := ev (difr 0 3504 3548 c219.1 w221_12.1 8)
def u44_2 := ev (u44_1.1 ||| difr 0 3512 3556 w219_8.1 w222_4.1 8)
def u44_3 := ev (u44_2.1 ||| difr 0 3520 3564 c220.1 w222_12.1 8)
def u44_4 := ev (u44_3.1 ||| difr 0 3528 3572 w220_8.1 w223_4.1 8)
def u44_5 := ev (u44_4.1 ||| difr 0 3536 3580 c221.1 w223_12.1 8)
def u44_6 := ev (u44_5.1 ||| difr 0 3544 3588 w221_8.1 w224_4.1 8)
def u44_7 := ev (u44_6.1 ||| difr 0 3552 3596 c222.1 w224_12.1 8)
def u44_8 := ev (u44_7.1 ||| difr 0 3560 3604 w222_8.1 w225_4.1 8)
def u44_9 := ev (u44_8.1 ||| difr 0 3568 3612 c223.1 w225_12.1 8)
def u44_10 := ev (u44_9.1 ||| difr 0 3576 3620 w223_8.1 w226_4.1 8)
def u44_11 := ev (u44_10.1 ||| difr 0 3584 3628 c224.1 w226_12.1 8)
def u44_12 := ev (u44_11.1 ||| difr 0 3592 3636 w224_8.1 w227_4.1 8)
def u44_13 := ev (u44_12.1 ||| difr 0 3600 3644 c225.1 w227_12.1 8)
def u44_14 := ev (u44_13.1 ||| difr 0 3608 3652 w225_8.1 w228_4.1 8)
def u44_15 := ev (u44_14.1 ||| difr 0 3616 3660 c226.1 w228_12.1 8)
def u44_16 := ev (u44_15.1 ||| difr 0 3624 3668 w226_8.1 w229_4.1 8)
def u44_17 := ev (u44_16.1 ||| difr 0 3632 3676 c227.1 w229_12.1 8)
def u44_18 := ev (u44_17.1 ||| difr 0 3640 3684 w227_8.1 w230_4.1 8)
def u44_19 := ev (u44_18.1 ||| difr 0 3648 3692 c228.1 w230_12.1 8)
def u44_20 := ev (u44_19.1 ||| difr 0 3656 3700 w228_8.1 w231_4.1 8)
def u44_21 := ev (u44_20.1 ||| difr 0 3664 3708 c229.1 w231_12.1 8)
def u44_22 := ev (u44_21.1 ||| difr 0 3672 3716 w229_8.1 w232_4.1 8)
def u44_23 := ev (u44_22.1 ||| difr 0 3680 3724 c230.1 w232_12.1 8)
def u44_24 := ev (u44_23.1 ||| difr 0 3688 3732 w230_8.1 w233_4.1 8)
def u44_25 := ev (u44_24.1 ||| difr 0 3696 3740 c231.1 w233_12.1 8)
def u44_26 := ev (u44_25.1 ||| difr 0 3704 3748 w231_8.1 w234_4.1 8)
def u44_27 := ev (u44_26.1 ||| difr 0 3712 3756 c232.1 w234_12.1 8)
def u44_28 := ev (u44_27.1 ||| difr 0 3720 3764 w232_8.1 w235_4.1 8)
def u44_29 := ev (u44_28.1 ||| difr 0 3728 3772 c233.1 w235_12.1 8)
def u44_30 := ev (u44_29.1 ||| difr 0 3736 3780 w233_8.1 w236_4.1 8)
def u44_31 := ev (u44_30.1 ||| difr 0 3744 3788 c234.1 w236_12.1 8)
def u44_32 := ev (u44_31.1 ||| difr 0 3752 3796 w234_8.1 w237_4.1 1)
def mG44 := ev (mTR.1 ^^^ (u44_32.1 &&& mTR.1))
def mN44 := ev (mTR.1 ^^^ (readersF (mTR.1 ^^^ mG44.1) &&& mTR.1))
def p44_0 : perch 8 0 3504 3548 c219.1 w221_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_1 : perch 8 0 3512 3556 w219_8.1 w222_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_2 : perch 8 0 3520 3564 c220.1 w222_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_3 : perch 8 0 3528 3572 w220_8.1 w223_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_4 : perch 8 0 3536 3580 c221.1 w223_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_5 : perch 8 0 3544 3588 w221_8.1 w224_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_6 : perch 8 0 3552 3596 c222.1 w224_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_7 : perch 8 0 3560 3604 w222_8.1 w225_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_8 : perch 8 0 3568 3612 c223.1 w225_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_9 : perch 8 0 3576 3620 w223_8.1 w226_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_10 : perch 8 0 3584 3628 c224.1 w226_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_11 : perch 8 0 3592 3636 w224_8.1 w227_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_12 : perch 8 0 3600 3644 c225.1 w227_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_13 : perch 8 0 3608 3652 w225_8.1 w228_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_14 : perch 8 0 3616 3660 c226.1 w228_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_15 : perch 8 0 3624 3668 w226_8.1 w229_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_16 : perch 8 0 3632 3676 c227.1 w229_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_17 : perch 8 0 3640 3684 w227_8.1 w230_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_18 : perch 8 0 3648 3692 c228.1 w230_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_19 : perch 8 0 3656 3700 w228_8.1 w231_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_20 : perch 8 0 3664 3708 c229.1 w231_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_21 : perch 8 0 3672 3716 w229_8.1 w232_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_22 : perch 8 0 3680 3724 c230.1 w232_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_23 : perch 8 0 3688 3732 w230_8.1 w233_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_24 : perch 8 0 3696 3740 c231.1 w233_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_25 : perch 8 0 3704 3748 w231_8.1 w234_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_26 : perch 8 0 3712 3756 c232.1 w234_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_27 : perch 8 0 3720 3764 w232_8.1 w235_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_28 : perch 8 0 3728 3772 c233.1 w235_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_29 : perch 8 0 3736 3780 w233_8.1 w236_4.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_30 : perch 8 0 3744 3788 c234.1 w236_12.1 mG44.1 := by
  unfold perch; decide +kernel
def p44_31 : perch 1 0 3752 3796 w234_8.1 w237_4.1 mG44.1 := by
  unfold perch; decide +kernel
lemma perG44 : ∀ k, k < 249 → (G (3504 + k) ^^^ G (3504 + (k + 44))) &&& mG44.1 = 0 := by
  intro k hk
  obtain ⟨j, hj, g1, g2⟩ : ∃ j < 32, 8 * j ≤ k ∧ k < 8 * j + 8 := ⟨k / 8, by omega, by omega, by omega⟩
  revert g1 g2
  interval_cases j
  exacts [pp p44_0 k, pp p44_1 k, pp p44_2 k, pp p44_3 k, pp p44_4 k, pp p44_5 k, pp p44_6 k, pp p44_7 k, pp p44_8 k, pp p44_9 k, pp p44_10 k, pp p44_11 k, pp p44_12 k, pp p44_13 k, pp p44_14 k, pp p44_15 k, pp p44_16 k, pp p44_17 k, pp p44_18 k, pp p44_19 k, pp p44_20 k, pp p44_21 k, pp p44_22 k, pp p44_23 k, pp p44_24 k, pp p44_25 k, pp p44_26 k, pp p44_27 k, pp p44_28 k, pp p44_29 k, pp p44_30 k, fun h _ => pp p44_31 k (eA := by rfl) (eB := by rfl) h hk]

def f_sup4 : mG4.1 &&& mTR.1 = mG4.1 := by decide +kernel
def f_sup144 : mG144.1 &&& mTR.1 = mG144.1 := by decide +kernel
def f_sup100 : mG100.1 &&& mTR.1 = mG100.1 := by decide +kernel
def f_sup28 : mG28.1 &&& mTR.1 = mG28.1 := by decide +kernel
def f_sup44 : mG44.1 &&& mTR.1 = mG44.1 := by decide +kernel
def f_cov : mG4.1 ||| mG144.1 ||| mG100.1 ||| mG28.1 ||| mG44.1 = mTR.1 := by decide +kernel
def f_rd4 : mN4.1 &&& readersF (mTR.1 ^^^ mG4.1) = 0 := by decide +kernel
def f_rd144 : mN144.1 &&& readersF (mTR.1 ^^^ mG144.1) = 0 := by decide +kernel
def f_rd100 : mN100.1 &&& readersF (mTR.1 ^^^ mG100.1) = 0 := by decide +kernel
def f_rd28 : mN28.1 &&& readersF (mTR.1 ^^^ mG28.1) = 0 := by decide +kernel
def f_rd44 : mN44.1 &&& readersF (mTR.1 ^^^ mG44.1) = 0 := by decide +kernel
def f_x1 : (mG144.1 &&& mG100.1) &&& mG4.1 = mG144.1 &&& mG100.1 := by decide +kernel
def f_x2 : (mG144.1 &&& mG28.1) &&& mG4.1 = mG144.1 &&& mG28.1 := by decide +kernel
def f_x3 : (mG144.1 &&& mG44.1) &&& mG4.1 = mG144.1 &&& mG44.1 := by decide +kernel
def f_x4 : (mG100.1 &&& mG28.1) &&& mG4.1 = mG100.1 &&& mG28.1 := by decide +kernel
def f_x5 : (mG100.1 &&& mG44.1) &&& mG4.1 = mG100.1 &&& mG44.1 := by decide +kernel
def f_x6 : (mG28.1 &&& mG44.1) &&& mG4.1 = mG28.1 &&& mG44.1 := by decide +kernel
def f_covN : mN4.1 ||| mN144.1 ||| mN100.1 ||| mN28.1 ||| mN44.1 = mTR.1 := by decide +kernel
def f_idA : rowp (mTR.1 ^^^ mG144.1) 1300 0 1301 = 0 := by decide +kernel
def f_idB : rowp (mTR.1 ^^^ mG144.1) 1156 0 429 = 0 := by decide +kernel
def f_idC : rowp (mTR.1 ^^^ mG144.1) 1252 381 872 = 0 := by decide +kernel
def f_idD380 : segp (mTR.1 ^^^ mG144.1) 1157 380 144 = 0 := by decide +kernel
def f_idD381 : segp (mTR.1 ^^^ mG144.1) 1157 381 144 = 0 := by decide +kernel
def f_idD428 : segp (mTR.1 ^^^ mG144.1) 1157 428 144 = 0 := by decide +kernel
def f_idD429 : segp (mTR.1 ^^^ mG144.1) 1157 429 144 = 0 := by decide +kernel
def f_hc1 : mG4.1.testBit 9116 = true := by decide +kernel
def f_hc2 : mG4.1.testBit 10419 = true := by decide +kernel
def f_hc3 : mG4.1.testBit 14325 = true := by decide +kernel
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

def certC : Cert 3504 c219.1 :=
  mkCert 3504 c219.1 mTR.1 mTR.2 mG4.1 mG144.1 mG100.1 mG28.1 mG44.1 mN4.1 mN144.1 mN100.1 mN28.1 mN44.1 f_sup4 f_sup144 f_sup100 f_sup28 f_sup44 (per_of_G 3504 c219.1 c219.2 4 289 mG4.1 perG4) (per_of_G 3504 c219.1 c219.2 144 149 mG144.1 perG144) (per_of_G 3504 c219.1 c219.2 100 193 mG100.1 perG100) (per_of_G 3504 c219.1 c219.2 28 265 mG28.1 perG28) (per_of_G 3504 c219.1 c219.2 44 249 mG44.1 perG44) f_cov f_rd4 f_rd144 f_rd100 f_rd28 f_rd44 f_x1 f_x2 f_x3 f_x4 f_x5 f_x6 f_covN f_idA f_idB f_idC f_idD380 f_idD381 f_idD428 f_idD429 f_hc1 f_hc2 f_hc3 f_hc4

/-- H1, H2, H3 of the reduction for every `t ≥ 30`. -/
theorem H123_all :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :=
  H123_cert 3504 c219.1 (by norm_num) c219.2 certC
    (fun n h1 h2 => (ok_all n h1 (by omega)).1)
    (fun T hT => by
      by_cases h0 : T = 0
      · rw [h0]
        unfold hok
        rw [decide_eq_true (show (0 : ℕ) < 30 by norm_num), Bool.true_or]
      · exact (ok_all T (by omega) (by omega)).2)

end A282985ED

theorem OMA.solution : OMA.R_oeis_a282985_R1.H1 :=
  A282985ED.H123_all.1
