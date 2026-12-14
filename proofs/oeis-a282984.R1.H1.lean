import OMAReductions.R_oeis_a282984_R1
import Mathlib


namespace A282985Aux
open OMA.S_oeis_a282984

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

/-! ### The digit sums: values, recurrence and generating function -/

/-- The left-edge word is the mirror image of the right half-axis word. -/
lemma a_rev (n : ℕ) : a n = ∑ j ∈ Finset.range (n + 1), if cell 541 n (j : ℤ) 0 then (10 : ℤ) ^ j else 0 := by
  have h := Finset.sum_range_reflect
    (fun j : ℕ => if cell 541 n ((j : ℤ) - n) 0 then (10 : ℤ) ^ (n - j) else 0) (n + 1)
  unfold a
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have e : ((n + 1 - 1 - j : ℕ) : ℤ) - (n : ℤ) = -(j : ℤ) := by omega
  have e2 : n - (n + 1 - 1 - j) = j := by omega
  show (if cell 541 n (((n + 1 - 1 - j : ℕ) : ℤ) - (n : ℤ)) 0 then (10 : ℤ) ^ (n - (n + 1 - 1 - j)) else 0) = _
  rw [e, e2, cell_neg_x]

/-- The axis word of step `n`, read from the packed simulator: sum over `k < m` of the digit at `x = k`. -/
def digsN (g n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => digsN g n k + (if g.testBit (12960 + k) then 10 ^ k else 0)

lemma a_eq_aux (n : ℕ) (hn : n ≤ 40) : ∀ m : ℕ, m ≤ n + 1 →
    (∑ k ∈ Finset.range m, if cell 541 n (k : ℤ) 0 then (10 : ℤ) ^ k else 0) = ((digsN (sim n) n m : ℕ) : ℤ)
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

lemma a_eq (n : ℕ) (hn : n ≤ 40) : a n = ((digsN (sim n) n (n + 1) : ℕ) : ℤ) := by
  rw [a_rev]
  exact a_eq_aux n hn (n + 1) (le_refl _)
lemma aN_0 : digsN (sim 0) 0 (0 + 1) = 1 := by decide +kernel
lemma a_val_0 : a 0 = 1 := by
  rw [a_eq 0 (by norm_num), aN_0]; norm_num
lemma aN_1 : digsN (sim 1) 1 (1 + 1) = 10 := by decide +kernel
lemma a_val_1 : a 1 = 10 := by
  rw [a_eq 1 (by norm_num), aN_1]; norm_num
lemma aN_2 : digsN (sim 2) 2 (2 + 1) = 100 := by decide +kernel
lemma a_val_2 : a 2 = 100 := by
  rw [a_eq 2 (by norm_num), aN_2]; norm_num
lemma aN_3 : digsN (sim 3) 3 (3 + 1) = 1001 := by decide +kernel
lemma a_val_3 : a 3 = 1001 := by
  rw [a_eq 3 (by norm_num), aN_3]; norm_num
lemma aN_4 : digsN (sim 4) 4 (4 + 1) = 10010 := by decide +kernel
lemma a_val_4 : a 4 = 10010 := by
  rw [a_eq 4 (by norm_num), aN_4]; norm_num
lemma aN_5 : digsN (sim 5) 5 (5 + 1) = 100100 := by decide +kernel
lemma a_val_5 : a 5 = 100100 := by
  rw [a_eq 5 (by norm_num), aN_5]; norm_num
lemma aN_6 : digsN (sim 6) 6 (6 + 1) = 1001011 := by decide +kernel
lemma a_val_6 : a 6 = 1001011 := by
  rw [a_eq 6 (by norm_num), aN_6]; norm_num
lemma aN_7 : digsN (sim 7) 7 (7 + 1) = 10010001 := by decide +kernel
lemma a_val_7 : a 7 = 10010001 := by
  rw [a_eq 7 (by norm_num), aN_7]; norm_num
lemma aN_8 : digsN (sim 8) 8 (8 + 1) = 100101100 := by decide +kernel
lemma a_val_8 : a 8 = 100101100 := by
  rw [a_eq 8 (by norm_num), aN_8]; norm_num
lemma aN_9 : digsN (sim 9) 9 (9 + 1) = 1001000011 := by decide +kernel
lemma a_val_9 : a 9 = 1001000011 := by
  rw [a_eq 9 (by norm_num), aN_9]; norm_num
lemma aN_10 : digsN (sim 10) 10 (10 + 1) = 10010111101 := by decide +kernel
lemma a_val_10 : a 10 = 10010111101 := by
  rw [a_eq 10 (by norm_num), aN_10]; norm_num
lemma aN_11 : digsN (sim 11) 11 (11 + 1) = 100100011110 := by decide +kernel
lemma a_val_11 : a 11 = 100100011110 := by
  rw [a_eq 11 (by norm_num), aN_11]; norm_num
lemma aN_12 : digsN (sim 12) 12 (12 + 1) = 1001011000100 := by decide +kernel
lemma a_val_12 : a 12 = 1001011000100 := by
  rw [a_eq 12 (by norm_num), aN_12]; norm_num
lemma aN_13 : digsN (sim 13) 13 (13 + 1) = 10010000111001 := by decide +kernel
lemma a_val_13 : a 13 = 10010000111001 := by
  rw [a_eq 13 (by norm_num), aN_13]; norm_num
lemma aN_14 : digsN (sim 14) 14 (14 + 1) = 100101111010010 := by decide +kernel
lemma a_val_14 : a 14 = 100101111010010 := by
  rw [a_eq 14 (by norm_num), aN_14]; norm_num
lemma aN_15 : digsN (sim 15) 15 (15 + 1) = 1001000111100100 := by decide +kernel
lemma a_val_15 : a 15 = 1001000111100100 := by
  rw [a_eq 15 (by norm_num), aN_15]; norm_num
lemma aN_16 : digsN (sim 16) 16 (16 + 1) = 10010110001010011 := by decide +kernel
lemma a_val_16 : a 16 = 10010110001010011 := by
  rw [a_eq 16 (by norm_num), aN_16]; norm_num
lemma aN_17 : digsN (sim 17) 17 (17 + 1) = 100100001110101001 := by decide +kernel
lemma a_val_17 : a 17 = 100100001110101001 := by
  rw [a_eq 17 (by norm_num), aN_17]; norm_num
lemma aN_18 : digsN (sim 18) 18 (18 + 1) = 1001011110100000100 := by decide +kernel
lemma a_val_18 : a 18 = 1001011110100000100 := by
  rw [a_eq 18 (by norm_num), aN_18]; norm_num
lemma aN_19 : digsN (sim 19) 19 (19 + 1) = 10010001111001111011 := by decide +kernel
lemma a_val_19 : a 19 = 10010001111001111011 := by
  rw [a_eq 19 (by norm_num), aN_19]; norm_num
lemma aN_20 : digsN (sim 20) 20 (20 + 1) = 100101100010100010001 := by decide +kernel
lemma a_val_20 : a 20 = 100101100010100010001 := by
  rw [a_eq 20 (by norm_num), aN_20]; norm_num
lemma aN_21 : digsN (sim 21) 21 (21 + 1) = 1001000011101011100100 := by decide +kernel
lemma a_val_21 : a 21 = 1001000011101011100100 := by
  rw [a_eq 21 (by norm_num), aN_21]; norm_num
lemma aN_22 : digsN (sim 22) 22 (22 + 1) = 10010111101000001010011 := by decide +kernel
lemma a_val_22 : a 22 = 10010111101000001010011 := by
  rw [a_eq 22 (by norm_num), aN_22]; norm_num
lemma aN_23 : digsN (sim 23) 23 (23 + 1) = 100100011110011100100001 := by decide +kernel
lemma a_val_23 : a 23 = 100100011110011100100001 := by
  rw [a_eq 23 (by norm_num), aN_23]; norm_num
lemma aN_24 : digsN (sim 24) 24 (24 + 1) = 1001011000101000001001100 := by decide +kernel
lemma a_val_24 : a 24 = 1001011000101000001001100 := by
  rw [a_eq 24 (by norm_num), aN_24]; norm_num
lemma aN_25 : digsN (sim 25) 25 (25 + 1) = 10010000111010111100110011 := by decide +kernel
lemma a_val_25 : a 25 = 10010000111010111100110011 := by
  rw [a_eq 25 (by norm_num), aN_25]; norm_num
lemma aN_26 : digsN (sim 26) 26 (26 + 1) = 100101111010000011011001101 := by decide +kernel
lemma a_val_26 : a 26 = 100101111010000011011001101 := by
  rw [a_eq 26 (by norm_num), aN_26]; norm_num
lemma aN_27 : digsN (sim 27) 27 (27 + 1) = 1001000111100111000100110010 := by decide +kernel
lemma a_val_27 : a 27 = 1001000111100111000100110010 := by
  rw [a_eq 27 (by norm_num), aN_27]; norm_num
lemma aN_28 : digsN (sim 28) 28 (28 + 1) = 10010110001010000011011001100 := by decide +kernel
lemma a_val_28 : a 28 = 10010110001010000011011001100 := by
  rw [a_eq 28 (by norm_num), aN_28]; norm_num
lemma aN_29 : digsN (sim 29) 29 (29 + 1) = 100100001110101111100100110011 := by decide +kernel
lemma a_val_29 : a 29 = 100100001110101111100100110011 := by
  rw [a_eq 29 (by norm_num), aN_29]; norm_num
lemma aN_30 : digsN (sim 30) 30 (30 + 1) = 1001011110100000111011011001101 := by decide +kernel
lemma a_val_30 : a 30 = 1001011110100000111011011001101 := by
  rw [a_eq 30 (by norm_num), aN_30]; norm_num
lemma aN_31 : digsN (sim 31) 31 (31 + 1) = 10010001111001110010100100110010 := by decide +kernel
lemma a_val_31 : a 31 = 10010001111001110010100100110010 := by
  rw [a_eq 31 (by norm_num), aN_31]; norm_num
lemma aN_32 : digsN (sim 32) 32 (32 + 1) = 100101100010100000101011011001100 := by decide +kernel
lemma a_val_32 : a 32 = 100101100010100000101011011001100 := by
  rw [a_eq 32 (by norm_num), aN_32]; norm_num
lemma aN_33 : digsN (sim 33) 33 (33 + 1) = 1001000011101011111000100100110011 := by decide +kernel
lemma a_val_33 : a 33 = 1001000011101011111000100100110011 := by
  rw [a_eq 33 (by norm_num), aN_33]; norm_num
lemma aN_34 : digsN (sim 34) 34 (34 + 1) = 10010111101000001110111011011001101 := by decide +kernel
lemma a_val_34 : a 34 = 10010111101000001110111011011001101 := by
  rw [a_eq 34 (by norm_num), aN_34]; norm_num
lemma aN_35 : digsN (sim 35) 35 (35 + 1) = 100100011110011100101010100100110010 := by decide +kernel
lemma a_val_35 : a 35 = 100100011110011100101010100100110010 := by
  rw [a_eq 35 (by norm_num), aN_35]; norm_num
lemma aN_36 : digsN (sim 36) 36 (36 + 1) = 1001011000101000001010101011011001100 := by decide +kernel
lemma a_val_36 : a 36 = 1001011000101000001010101011011001100 := by
  rw [a_eq 36 (by norm_num), aN_36]; norm_num
lemma aN_37 : digsN (sim 37) 37 (37 + 1) = 10010000111010111110001000100100110011 := by decide +kernel
lemma a_val_37 : a 37 = 10010000111010111110001000100100110011 := by
  rw [a_eq 37 (by norm_num), aN_37]; norm_num

open PowerSeries in
set_option maxHeartbeats 4000000 in
lemma gf_claim (hrec : ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      -1000000000000 * X ^ 33 - 9100000000000 * X ^ 32 + 9099899910000 * X ^ 31 + 900089100000 * X ^ 30 + 98900890000 * X ^ 29 + 1099010000 * X ^ 28 - 889889991 * X ^ 27 + 910881090 * X ^ 26 + 98019911 * X ^ 25 - 98908901 * X ^ 24 - 10121010 * X ^ 23 + 109911 * X ^ 22 + 999099 * X ^ 21 - 110010 * X ^ 20 + 110911 * X ^ 19 - 99910 * X ^ 18 + 90000 * X ^ 17 + 9911 * X ^ 16 - 1010 * X ^ 15 - 1091 * X ^ 14 + 990 * X ^ 13 - 1000 * X ^ 12 + 1109 * X ^ 11 + 90 * X ^ 10 - 89 * X ^ 9 + 1090 * X ^ 8 - 1000 * X ^ 7 + 911 * X ^ 6 + 90 * X ^ 5 + 9 * X ^ 4 + 1001 * X ^ 3 + 100 * X ^ 2 + 10 * X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * (s * X ^ 0) + C (-10001 : ℤ) * (s * X ^ 4) + C (10000 : ℤ) * (s * X ^ 8) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1000000000000 * X ^ 33 - 9100000000000 * X ^ 32 + 9099899910000 * X ^ 31 + 900089100000 * X ^ 30 + 98900890000 * X ^ 29 + 1099010000 * X ^ 28 - 889889991 * X ^ 27 + 910881090 * X ^ 26 + 98019911 * X ^ 25 - 98908901 * X ^ 24 - 10121010 * X ^ 23 + 109911 * X ^ 22 + 999099 * X ^ 21 - 110010 * X ^ 20 + 110911 * X ^ 19 - 99910 * X ^ 18 + 90000 * X ^ 17 + 9911 * X ^ 16 - 1010 * X ^ 15 - 1091 * X ^ 14 + 990 * X ^ 13 - 1000 * X ^ 12 + 1109 * X ^ 11 + 90 * X ^ 10 - 89 * X ^ 9 + 1090 * X ^ 8 - 1000 * X ^ 7 + 911 * X ^ 6 + 90 * X ^ 5 + 9 * X ^ 4 + 1001 * X ^ 3 + 100 * X ^ 2 + 10 * X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (100 : ℤ) * X ^ 2 + C (1001 : ℤ) * X ^ 3 + C (9 : ℤ) * X ^ 4 + C (90 : ℤ) * X ^ 5 + C (911 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 7 + C (1090 : ℤ) * X ^ 8 + C (-89 : ℤ) * X ^ 9 + C (90 : ℤ) * X ^ 10 + C (1109 : ℤ) * X ^ 11 + C (-1000 : ℤ) * X ^ 12 + C (990 : ℤ) * X ^ 13 + C (-1091 : ℤ) * X ^ 14 + C (-1010 : ℤ) * X ^ 15 + C (9911 : ℤ) * X ^ 16 + C (90000 : ℤ) * X ^ 17 + C (-99910 : ℤ) * X ^ 18 + C (110911 : ℤ) * X ^ 19 + C (-110010 : ℤ) * X ^ 20 + C (999099 : ℤ) * X ^ 21 + C (109911 : ℤ) * X ^ 22 + C (-10121010 : ℤ) * X ^ 23 + C (-98908901 : ℤ) * X ^ 24 + C (98019911 : ℤ) * X ^ 25 + C (910881090 : ℤ) * X ^ 26 + C (-889889991 : ℤ) * X ^ 27 + C (1099010000 : ℤ) * X ^ 28 + C (98900890000 : ℤ) * X ^ 29 + C (900089100000 : ℤ) * X ^ 30 + C (9099899910000 : ℤ) * X ^ 31 + C (-9100000000000 : ℤ) * X ^ 32 + C (-1000000000000 : ℤ) * X ^ 33 := by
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
    type_of% @OMA.S_oeis_a282984.main := by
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

def Sd (m t : ℕ) : ℤ := ∑ k ∈ Finset.range m, if cell 541 t (k : ℤ) 0 then (10 : ℤ) ^ k else 0
def Bd (t : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (t - 9), if cell 541 t ((10 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (10 + x) else 0

lemma shiftS (H1 : AxisH1) (m t : ℕ) (hm : m ≤ 14) (ht : 30 ≤ t) : Sd m (t + 4) = Sd m t := by
  unfold Sd
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m := Finset.mem_range.mp hk
  rw [H1 t ht k (by omega)]

lemma split_a (t : ℕ) (ht : 9 ≤ t) : a t = Sd 10 t + Bd t := by
  rw [a_rev]
  unfold Sd Bd
  rw [show t + 1 = 10 + (t - 9) by omega, Finset.sum_range_add]

lemma split_a4 (H1 : AxisH1) (H2 : AxisH2) (t : ℕ) (ht : 30 ≤ t) :
    a (t + 4) = Sd 14 t + 10000 * Bd t := by
  have h14 := shiftS H1 14 t (le_refl _) ht
  have e : a (t + 4) = Sd 14 (t + 4) + ∑ x ∈ Finset.range (t - 9),
      (if cell 541 (t + 4) ((14 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (14 + x) else 0) := by
    rw [a_rev]
    unfold Sd
    rw [show t + 4 + 1 = 14 + (t - 9) by omega, Finset.sum_range_add]
  rw [e, h14]
  congr 1
  unfold Bd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x < t - 9 := Finset.mem_range.mp hx
  have h2 := H2 t ht (10 + x) (by omega) (by omega)
  have e1 : ((14 + x : ℕ) : ℤ) = ((10 + x : ℕ) : ℤ) + 4 := by push_cast; ring
  rw [e1, h2]
  split_ifs
  · rw [show 14 + x = (10 + x) + 4 by omega, pow_add]; ring
  · simp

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
theorem main_of_axis (H1 : AxisH1) (H2 : AxisH2) : type_of% @OMA.S_oeis_a282984.main :=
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
theorem main_of_mid (H1 : AxisH1) (H2 : AxisH2mid) : type_of% @OMA.S_oeis_a282984.main :=
  main_of_axis H1 (axisH2_of_mid H2)

/-! ### Reduction of the axis identities to three corner conditions -/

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
    type_of% @OMA.S_oeis_a282984.main :=
  main_of_mid (axisH1_of_corner hi hii hiii) (axisH2mid_of_corner hi hii hiii)

end A282985Aux


namespace A282985ED
open OMA.S_oeis_a282984

/-- Boolean form of the local rule 541. -/
def rb (c l r u d : Bool) : Bool :=
  Nat.testBit 541 (c.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    rb (cell 541 t i j) (cell 541 t (i + 1) j) (cell 541 t (i - 1) j) (cell 541 t i (j + 1))
      (cell 541 t i (j - 1)) := rfl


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


/-! ### The three-claim induction (NOTES.md of oeis-a282984-corner, section 11)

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

/-- The corner conditions H1, H2, H3 of the reduction `oeis-a282984.R1` for all `t ≥ 30`, from the table. -/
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
def ka0 : chA 16 0 ini c9.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb0 : chB 16 0 ini c3.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc0 : chC 16 0 ini c6.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka1 : chA 16 16 c1.1 c10.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb1 : chB 16 16 c1.1 c4.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc1 : chC 16 16 c1.1 c7.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka2 : chA 16 32 c2.1 c11.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb2 : chB 16 32 c2.1 c5.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc2 : chC 16 32 c2.1 c8.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka3 : chA 16 48 c3.1 c12.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb3 : chB 16 48 c3.1 c6.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc3 : chC 16 48 c3.1 c9.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka4 : chA 16 64 c4.1 c13.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb4 : chB 16 64 c4.1 c7.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc4 : chC 16 64 c4.1 c10.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka5 : chA 16 80 c5.1 c14.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb5 : chB 16 80 c5.1 c8.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc5 : chC 16 80 c5.1 c11.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka6 : chA 16 96 c6.1 c15.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb6 : chB 16 96 c6.1 c9.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc6 : chC 16 96 c6.1 c12.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka7 : chA 16 112 c7.1 c16.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb7 : chB 16 112 c7.1 c10.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc7 : chC 16 112 c7.1 c13.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka8 : chA 16 128 c8.1 c17.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb8 : chB 16 128 c8.1 c11.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc8 : chC 16 128 c8.1 c14.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka9 : chA 16 144 c9.1 c18.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb9 : chB 16 144 c9.1 c12.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc9 : chC 16 144 c9.1 c15.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka10 : chA 16 160 c10.1 c19.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb10 : chB 16 160 c10.1 c13.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc10 : chC 16 160 c10.1 c16.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka11 : chA 16 176 c11.1 c20.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb11 : chB 16 176 c11.1 c14.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc11 : chC 16 176 c11.1 c17.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka12 : chA 16 192 c12.1 c21.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb12 : chB 16 192 c12.1 c15.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc12 : chC 16 192 c12.1 c18.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka13 : chA 16 208 c13.1 c22.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb13 : chB 16 208 c13.1 c16.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc13 : chC 16 208 c13.1 c19.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka14 : chA 16 224 c14.1 c23.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb14 : chB 16 224 c14.1 c17.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc14 : chC 16 224 c14.1 c20.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka15 : chA 16 240 c15.1 c24.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb15 : chB 16 240 c15.1 c18.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc15 : chC 16 240 c15.1 c21.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka16 : chA 16 256 c16.1 c25.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb16 : chB 16 256 c16.1 c19.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc16 : chC 16 256 c16.1 c22.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka17 : chA 16 272 c17.1 c26.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb17 : chB 16 272 c17.1 c20.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc17 : chC 16 272 c17.1 c23.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka18 : chA 16 288 c18.1 c27.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb18 : chB 16 288 c18.1 c21.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc18 : chC 16 288 c18.1 c24.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka19 : chA 16 304 c19.1 c28.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb19 : chB 16 304 c19.1 c22.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc19 : chC 16 304 c19.1 c25.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka20 : chA 16 320 c20.1 c29.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb20 : chB 16 320 c20.1 c23.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc20 : chC 16 320 c20.1 c26.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka21 : chA 16 336 c21.1 c30.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb21 : chB 16 336 c21.1 c24.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc21 : chC 16 336 c21.1 c27.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka22 : chA 16 352 c22.1 c31.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb22 : chB 16 352 c22.1 c25.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc22 : chC 16 352 c22.1 c28.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka23 : chA 16 368 c23.1 c32.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb23 : chB 16 368 c23.1 c26.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc23 : chC 16 368 c23.1 c29.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka24 : chA 16 384 c24.1 c33.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb24 : chB 16 384 c24.1 c27.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc24 : chC 16 384 c24.1 c30.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka25 : chA 16 400 c25.1 c34.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb25 : chB 16 400 c25.1 c28.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc25 : chC 16 400 c25.1 c31.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka26 : chA 16 416 c26.1 c35.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb26 : chB 16 416 c26.1 c29.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc26 : chC 16 416 c26.1 c32.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka27 : chA 16 432 c27.1 c36.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb27 : chB 16 432 c27.1 c30.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc27 : chC 16 432 c27.1 c33.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka28 : chA 16 448 c28.1 c37.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb28 : chB 16 448 c28.1 c31.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc28 : chC 16 448 c28.1 c34.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka29 : chA 16 464 c29.1 c38.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb29 : chB 16 464 c29.1 c32.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc29 : chC 16 464 c29.1 c35.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka30 : chA 16 480 c30.1 c39.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb30 : chB 16 480 c30.1 c33.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc30 : chC 16 480 c30.1 c36.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka31 : chA 16 496 c31.1 c40.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb31 : chB 16 496 c31.1 c34.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc31 : chC 16 496 c31.1 c37.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka32 : chA 16 512 c32.1 c41.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb32 : chB 16 512 c32.1 c35.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc32 : chC 16 512 c32.1 c38.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka33 : chA 16 528 c33.1 c42.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb33 : chB 16 528 c33.1 c36.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc33 : chC 16 528 c33.1 c39.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka34 : chA 16 544 c34.1 c43.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb34 : chB 16 544 c34.1 c37.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc34 : chC 16 544 c34.1 c40.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka35 : chA 16 560 c35.1 c44.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb35 : chB 16 560 c35.1 c38.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc35 : chC 16 560 c35.1 c41.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka36 : chA 16 576 c36.1 c45.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb36 : chB 16 576 c36.1 c39.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc36 : chC 16 576 c36.1 c42.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka37 : chA 16 592 c37.1 c46.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb37 : chB 16 592 c37.1 c40.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc37 : chC 16 592 c37.1 c43.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka38 : chA 16 608 c38.1 c47.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb38 : chB 16 608 c38.1 c41.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc38 : chC 16 608 c38.1 c44.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka39 : chA 16 624 c39.1 c48.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb39 : chB 16 624 c39.1 c42.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc39 : chC 16 624 c39.1 c45.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka40 : chA 16 640 c40.1 c49.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb40 : chB 16 640 c40.1 c43.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc40 : chC 16 640 c40.1 c46.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka41 : chA 16 656 c41.1 c50.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb41 : chB 16 656 c41.1 c44.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc41 : chC 16 656 c41.1 c47.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka42 : chA 16 672 c42.1 c51.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb42 : chB 16 672 c42.1 c45.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc42 : chC 16 672 c42.1 c48.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka43 : chA 16 688 c43.1 c52.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb43 : chB 16 688 c43.1 c46.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc43 : chC 16 688 c43.1 c49.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka44 : chA 16 704 c44.1 c53.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb44 : chB 16 704 c44.1 c47.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc44 : chC 16 704 c44.1 c50.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka45 : chA 16 720 c45.1 c54.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb45 : chB 16 720 c45.1 c48.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc45 : chC 16 720 c45.1 c51.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka46 : chA 16 736 c46.1 c55.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb46 : chB 16 736 c46.1 c49.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc46 : chC 16 736 c46.1 c52.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka47 : chA 16 752 c47.1 c56.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb47 : chB 16 752 c47.1 c50.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc47 : chC 16 752 c47.1 c53.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka48 : chA 16 768 c48.1 c57.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb48 : chB 16 768 c48.1 c51.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc48 : chC 16 768 c48.1 c54.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka49 : chA 16 784 c49.1 c58.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb49 : chB 16 784 c49.1 c52.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc49 : chC 16 784 c49.1 c55.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka50 : chA 16 800 c50.1 c59.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb50 : chB 16 800 c50.1 c53.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc50 : chC 16 800 c50.1 c56.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka51 : chA 16 816 c51.1 c60.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb51 : chB 16 816 c51.1 c54.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc51 : chC 16 816 c51.1 c57.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka52 : chA 16 832 c52.1 c61.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb52 : chB 16 832 c52.1 c55.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc52 : chC 16 832 c52.1 c58.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka53 : chA 16 848 c53.1 c62.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb53 : chB 16 848 c53.1 c56.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc53 : chC 16 848 c53.1 c59.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka54 : chA 16 864 c54.1 c63.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb54 : chB 16 864 c54.1 c57.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc54 : chC 16 864 c54.1 c60.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka55 : chA 16 880 c55.1 c64.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb55 : chB 16 880 c55.1 c58.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc55 : chC 16 880 c55.1 c61.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka56 : chA 16 896 c56.1 c65.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb56 : chB 16 896 c56.1 c59.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc56 : chC 16 896 c56.1 c62.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka57 : chA 16 912 c57.1 c66.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb57 : chB 16 912 c57.1 c60.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc57 : chC 16 912 c57.1 c63.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka58 : chA 16 928 c58.1 c67.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb58 : chB 16 928 c58.1 c61.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc58 : chC 16 928 c58.1 c64.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka59 : chA 16 944 c59.1 c68.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb59 : chB 16 944 c59.1 c62.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc59 : chC 16 944 c59.1 c65.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka60 : chA 16 960 c60.1 c69.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb60 : chB 16 960 c60.1 c63.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc60 : chC 16 960 c60.1 c66.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka61 : chA 16 976 c61.1 c70.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb61 : chB 16 976 c61.1 c64.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc61 : chC 16 976 c61.1 c67.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka62 : chA 16 992 c62.1 c71.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb62 : chB 16 992 c62.1 c65.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc62 : chC 16 992 c62.1 c68.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka63 : chA 16 1008 c63.1 c72.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb63 : chB 16 1008 c63.1 c66.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc63 : chC 16 1008 c63.1 c69.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka64 : chA 16 1024 c64.1 c73.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb64 : chB 16 1024 c64.1 c67.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc64 : chC 16 1024 c64.1 c70.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka65 : chA 16 1040 c65.1 c74.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb65 : chB 16 1040 c65.1 c68.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc65 : chC 16 1040 c65.1 c71.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka66 : chA 16 1056 c66.1 c75.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb66 : chB 16 1056 c66.1 c69.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc66 : chC 16 1056 c66.1 c72.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka67 : chA 16 1072 c67.1 c76.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb67 : chB 16 1072 c67.1 c70.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc67 : chC 16 1072 c67.1 c73.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka68 : chA 16 1088 c68.1 c77.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb68 : chB 16 1088 c68.1 c71.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc68 : chC 16 1088 c68.1 c74.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka69 : chA 16 1104 c69.1 c78.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb69 : chB 16 1104 c69.1 c72.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc69 : chC 16 1104 c69.1 c75.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka70 : chA 16 1120 c70.1 c79.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb70 : chB 16 1120 c70.1 c73.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc70 : chC 16 1120 c70.1 c76.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka71 : chA 16 1136 c71.1 c80.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb71 : chB 16 1136 c71.1 c74.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc71 : chC 16 1136 c71.1 c77.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka72 : chA 16 1152 c72.1 c81.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb72 : chB 16 1152 c72.1 c75.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc72 : chC 16 1152 c72.1 c78.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka73 : chA 16 1168 c73.1 c82.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb73 : chB 16 1168 c73.1 c76.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc73 : chC 16 1168 c73.1 c79.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka74 : chA 16 1184 c74.1 c83.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb74 : chB 16 1184 c74.1 c77.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc74 : chC 16 1184 c74.1 c80.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka75 : chA 16 1200 c75.1 c84.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb75 : chB 16 1200 c75.1 c78.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc75 : chC 16 1200 c75.1 c81.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka76 : chA 16 1216 c76.1 c85.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb76 : chB 16 1216 c76.1 c79.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc76 : chC 16 1216 c76.1 c82.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka77 : chA 16 1232 c77.1 c86.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb77 : chB 16 1232 c77.1 c80.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc77 : chC 16 1232 c77.1 c83.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka78 : chA 16 1248 c78.1 c87.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb78 : chB 16 1248 c78.1 c81.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc78 : chC 16 1248 c78.1 c84.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka79 : chA 16 1264 c79.1 c88.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb79 : chB 16 1264 c79.1 c82.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc79 : chC 16 1264 c79.1 c85.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka80 : chA 16 1280 c80.1 c89.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb80 : chB 16 1280 c80.1 c83.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc80 : chC 16 1280 c80.1 c86.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka81 : chA 16 1296 c81.1 c90.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb81 : chB 16 1296 c81.1 c84.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc81 : chC 16 1296 c81.1 c87.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka82 : chA 16 1312 c82.1 c91.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb82 : chB 16 1312 c82.1 c85.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc82 : chC 16 1312 c82.1 c88.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka83 : chA 16 1328 c83.1 c92.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb83 : chB 16 1328 c83.1 c86.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc83 : chC 16 1328 c83.1 c89.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka84 : chA 16 1344 c84.1 c93.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb84 : chB 16 1344 c84.1 c87.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc84 : chC 16 1344 c84.1 c90.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka85 : chA 16 1360 c85.1 c94.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb85 : chB 16 1360 c85.1 c88.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc85 : chC 16 1360 c85.1 c91.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka86 : chA 16 1376 c86.1 c95.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb86 : chB 16 1376 c86.1 c89.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc86 : chC 16 1376 c86.1 c92.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka87 : chA 16 1392 c87.1 c96.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb87 : chB 16 1392 c87.1 c90.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc87 : chC 16 1392 c87.1 c93.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka88 : chA 16 1408 c88.1 c97.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb88 : chB 16 1408 c88.1 c91.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc88 : chC 16 1408 c88.1 c94.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka89 : chA 16 1424 c89.1 c98.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb89 : chB 16 1424 c89.1 c92.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc89 : chC 16 1424 c89.1 c95.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka90 : chA 16 1440 c90.1 c99.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb90 : chB 16 1440 c90.1 c93.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc90 : chC 16 1440 c90.1 c96.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka91 : chA 16 1456 c91.1 c100.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb91 : chB 16 1456 c91.1 c94.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc91 : chC 16 1456 c91.1 c97.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka92 : chA 16 1472 c92.1 c101.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb92 : chB 16 1472 c92.1 c95.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc92 : chC 16 1472 c92.1 c98.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka93 : chA 16 1488 c93.1 c102.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb93 : chB 16 1488 c93.1 c96.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc93 : chC 16 1488 c93.1 c99.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka94 : chA 16 1504 c94.1 c103.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb94 : chB 16 1504 c94.1 c97.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc94 : chC 16 1504 c94.1 c100.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka95 : chA 16 1520 c95.1 c104.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb95 : chB 16 1520 c95.1 c98.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc95 : chC 16 1520 c95.1 c101.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka96 : chA 16 1536 c96.1 c105.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb96 : chB 16 1536 c96.1 c99.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc96 : chC 16 1536 c96.1 c102.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka97 : chA 16 1552 c97.1 c106.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb97 : chB 16 1552 c97.1 c100.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc97 : chC 16 1552 c97.1 c103.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka98 : chA 16 1568 c98.1 c107.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb98 : chB 16 1568 c98.1 c101.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc98 : chC 16 1568 c98.1 c104.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka99 : chA 16 1584 c99.1 c108.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb99 : chB 16 1584 c99.1 c102.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc99 : chC 16 1584 c99.1 c105.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka100 : chA 16 1600 c100.1 c109.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb100 : chB 16 1600 c100.1 c103.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc100 : chC 16 1600 c100.1 c106.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka101 : chA 16 1616 c101.1 c110.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb101 : chB 16 1616 c101.1 c104.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc101 : chC 16 1616 c101.1 c107.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka102 : chA 16 1632 c102.1 c111.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb102 : chB 16 1632 c102.1 c105.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc102 : chC 16 1632 c102.1 c108.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka103 : chA 16 1648 c103.1 c112.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb103 : chB 16 1648 c103.1 c106.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc103 : chC 16 1648 c103.1 c109.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka104 : chA 16 1664 c104.1 c113.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb104 : chB 16 1664 c104.1 c107.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc104 : chC 16 1664 c104.1 c110.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka105 : chA 16 1680 c105.1 c114.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb105 : chB 16 1680 c105.1 c108.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc105 : chC 16 1680 c105.1 c111.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka106 : chA 16 1696 c106.1 c115.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb106 : chB 16 1696 c106.1 c109.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc106 : chC 16 1696 c106.1 c112.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka107 : chA 16 1712 c107.1 c116.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb107 : chB 16 1712 c107.1 c110.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc107 : chC 16 1712 c107.1 c113.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka108 : chA 16 1728 c108.1 c117.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb108 : chB 16 1728 c108.1 c111.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc108 : chC 16 1728 c108.1 c114.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka109 : chA 16 1744 c109.1 c118.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb109 : chB 16 1744 c109.1 c112.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc109 : chC 16 1744 c109.1 c115.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka110 : chA 16 1760 c110.1 c119.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb110 : chB 16 1760 c110.1 c113.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc110 : chC 16 1760 c110.1 c116.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka111 : chA 16 1776 c111.1 c120.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb111 : chB 16 1776 c111.1 c114.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc111 : chC 16 1776 c111.1 c117.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka112 : chA 16 1792 c112.1 c121.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb112 : chB 16 1792 c112.1 c115.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc112 : chC 16 1792 c112.1 c118.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka113 : chA 16 1808 c113.1 c122.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb113 : chB 16 1808 c113.1 c116.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc113 : chC 16 1808 c113.1 c119.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka114 : chA 16 1824 c114.1 c123.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb114 : chB 16 1824 c114.1 c117.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc114 : chC 16 1824 c114.1 c120.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka115 : chA 16 1840 c115.1 c124.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb115 : chB 16 1840 c115.1 c118.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc115 : chC 16 1840 c115.1 c121.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka116 : chA 16 1856 c116.1 c125.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb116 : chB 16 1856 c116.1 c119.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc116 : chC 16 1856 c116.1 c122.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka117 : chA 16 1872 c117.1 c126.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb117 : chB 16 1872 c117.1 c120.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc117 : chC 16 1872 c117.1 c123.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka118 : chA 16 1888 c118.1 c127.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb118 : chB 16 1888 c118.1 c121.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc118 : chC 16 1888 c118.1 c124.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka119 : chA 16 1904 c119.1 c128.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb119 : chB 16 1904 c119.1 c122.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc119 : chC 16 1904 c119.1 c125.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka120 : chA 16 1920 c120.1 c129.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb120 : chB 16 1920 c120.1 c123.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc120 : chC 16 1920 c120.1 c126.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka121 : chA 16 1936 c121.1 c130.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb121 : chB 16 1936 c121.1 c124.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc121 : chC 16 1936 c121.1 c127.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka122 : chA 16 1952 c122.1 c131.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb122 : chB 16 1952 c122.1 c125.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc122 : chC 16 1952 c122.1 c128.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka123 : chA 16 1968 c123.1 c132.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb123 : chB 16 1968 c123.1 c126.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc123 : chC 16 1968 c123.1 c129.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka124 : chA 16 1984 c124.1 c133.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb124 : chB 16 1984 c124.1 c127.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc124 : chC 16 1984 c124.1 c130.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka125 : chA 16 2000 c125.1 c134.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb125 : chB 16 2000 c125.1 c128.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc125 : chC 16 2000 c125.1 c131.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka126 : chA 16 2016 c126.1 c135.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb126 : chB 16 2016 c126.1 c129.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc126 : chC 16 2016 c126.1 c132.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka127 : chA 16 2032 c127.1 c136.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb127 : chB 16 2032 c127.1 c130.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc127 : chC 16 2032 c127.1 c133.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka128 : chA 16 2048 c128.1 c137.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb128 : chB 16 2048 c128.1 c131.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc128 : chC 16 2048 c128.1 c134.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka129 : chA 16 2064 c129.1 c138.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb129 : chB 16 2064 c129.1 c132.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc129 : chC 16 2064 c129.1 c135.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka130 : chA 16 2080 c130.1 c139.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb130 : chB 16 2080 c130.1 c133.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc130 : chC 16 2080 c130.1 c136.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka131 : chA 16 2096 c131.1 c140.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb131 : chB 16 2096 c131.1 c134.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc131 : chC 16 2096 c131.1 c137.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka132 : chA 16 2112 c132.1 c141.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb132 : chB 16 2112 c132.1 c135.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc132 : chC 16 2112 c132.1 c138.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka133 : chA 16 2128 c133.1 c142.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb133 : chB 16 2128 c133.1 c136.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc133 : chC 16 2128 c133.1 c139.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka134 : chA 16 2144 c134.1 c143.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb134 : chB 16 2144 c134.1 c137.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc134 : chC 16 2144 c134.1 c140.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka135 : chA 16 2160 c135.1 c144.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb135 : chB 16 2160 c135.1 c138.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc135 : chC 16 2160 c135.1 c141.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka136 : chA 16 2176 c136.1 c145.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb136 : chB 16 2176 c136.1 c139.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc136 : chC 16 2176 c136.1 c142.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka137 : chA 16 2192 c137.1 c146.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb137 : chB 16 2192 c137.1 c140.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc137 : chC 16 2192 c137.1 c143.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka138 : chA 16 2208 c138.1 c147.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb138 : chB 16 2208 c138.1 c141.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc138 : chC 16 2208 c138.1 c144.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka139 : chA 16 2224 c139.1 c148.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb139 : chB 16 2224 c139.1 c142.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc139 : chC 16 2224 c139.1 c145.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka140 : chA 16 2240 c140.1 c149.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb140 : chB 16 2240 c140.1 c143.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc140 : chC 16 2240 c140.1 c146.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka141 : chA 16 2256 c141.1 c150.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb141 : chB 16 2256 c141.1 c144.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc141 : chC 16 2256 c141.1 c147.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka142 : chA 16 2272 c142.1 c151.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb142 : chB 16 2272 c142.1 c145.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc142 : chC 16 2272 c142.1 c148.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka143 : chA 16 2288 c143.1 c152.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb143 : chB 16 2288 c143.1 c146.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc143 : chC 16 2288 c143.1 c149.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka144 : chA 16 2304 c144.1 c153.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb144 : chB 16 2304 c144.1 c147.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc144 : chC 16 2304 c144.1 c150.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka145 : chA 16 2320 c145.1 c154.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb145 : chB 16 2320 c145.1 c148.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc145 : chC 16 2320 c145.1 c151.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka146 : chA 16 2336 c146.1 c155.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb146 : chB 16 2336 c146.1 c149.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc146 : chC 16 2336 c146.1 c152.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka147 : chA 16 2352 c147.1 c156.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb147 : chB 16 2352 c147.1 c150.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc147 : chC 16 2352 c147.1 c153.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka148 : chA 16 2368 c148.1 c157.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb148 : chB 16 2368 c148.1 c151.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc148 : chC 16 2368 c148.1 c154.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka149 : chA 16 2384 c149.1 c158.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb149 : chB 16 2384 c149.1 c152.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc149 : chC 16 2384 c149.1 c155.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka150 : chA 16 2400 c150.1 c159.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb150 : chB 16 2400 c150.1 c153.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc150 : chC 16 2400 c150.1 c156.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka151 : chA 16 2416 c151.1 c160.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb151 : chB 16 2416 c151.1 c154.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc151 : chC 16 2416 c151.1 c157.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka152 : chA 16 2432 c152.1 c161.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb152 : chB 16 2432 c152.1 c155.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc152 : chC 16 2432 c152.1 c158.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka153 : chA 16 2448 c153.1 c162.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb153 : chB 16 2448 c153.1 c156.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc153 : chC 16 2448 c153.1 c159.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka154 : chA 16 2464 c154.1 c163.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb154 : chB 16 2464 c154.1 c157.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc154 : chC 16 2464 c154.1 c160.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka155 : chA 16 2480 c155.1 c164.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb155 : chB 16 2480 c155.1 c158.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc155 : chC 16 2480 c155.1 c161.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka156 : chA 16 2496 c156.1 c165.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb156 : chB 16 2496 c156.1 c159.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc156 : chC 16 2496 c156.1 c162.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka157 : chA 16 2512 c157.1 c166.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb157 : chB 16 2512 c157.1 c160.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc157 : chC 16 2512 c157.1 c163.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka158 : chA 16 2528 c158.1 c167.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb158 : chB 16 2528 c158.1 c161.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc158 : chC 16 2528 c158.1 c164.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka159 : chA 16 2544 c159.1 c168.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb159 : chB 16 2544 c159.1 c162.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc159 : chC 16 2544 c159.1 c165.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka160 : chA 16 2560 c160.1 c169.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb160 : chB 16 2560 c160.1 c163.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc160 : chC 16 2560 c160.1 c166.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka161 : chA 16 2576 c161.1 c170.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb161 : chB 16 2576 c161.1 c164.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc161 : chC 16 2576 c161.1 c167.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka162 : chA 16 2592 c162.1 c171.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb162 : chB 16 2592 c162.1 c165.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc162 : chC 16 2592 c162.1 c168.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka163 : chA 16 2608 c163.1 c172.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb163 : chB 16 2608 c163.1 c166.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc163 : chC 16 2608 c163.1 c169.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka164 : chA 16 2624 c164.1 c173.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb164 : chB 16 2624 c164.1 c167.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc164 : chC 16 2624 c164.1 c170.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka165 : chA 16 2640 c165.1 c174.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb165 : chB 16 2640 c165.1 c168.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc165 : chC 16 2640 c165.1 c171.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka166 : chA 16 2656 c166.1 c175.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb166 : chB 16 2656 c166.1 c169.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc166 : chC 16 2656 c166.1 c172.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka167 : chA 16 2672 c167.1 c176.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb167 : chB 16 2672 c167.1 c170.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc167 : chC 16 2672 c167.1 c173.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka168 : chA 16 2688 c168.1 c177.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb168 : chB 16 2688 c168.1 c171.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc168 : chC 16 2688 c168.1 c174.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka169 : chA 16 2704 c169.1 c178.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb169 : chB 16 2704 c169.1 c172.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc169 : chC 16 2704 c169.1 c175.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka170 : chA 16 2720 c170.1 c179.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb170 : chB 16 2720 c170.1 c173.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc170 : chC 16 2720 c170.1 c176.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka171 : chA 16 2736 c171.1 c180.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb171 : chB 16 2736 c171.1 c174.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc171 : chC 16 2736 c171.1 c177.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka172 : chA 16 2752 c172.1 c181.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb172 : chB 16 2752 c172.1 c175.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc172 : chC 16 2752 c172.1 c178.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka173 : chA 16 2768 c173.1 c182.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb173 : chB 16 2768 c173.1 c176.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc173 : chC 16 2768 c173.1 c179.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka174 : chA 16 2784 c174.1 c183.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb174 : chB 16 2784 c174.1 c177.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc174 : chC 16 2784 c174.1 c180.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka175 : chA 16 2800 c175.1 c184.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb175 : chB 16 2800 c175.1 c178.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc175 : chC 16 2800 c175.1 c181.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka176 : chA 16 2816 c176.1 c185.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb176 : chB 16 2816 c176.1 c179.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc176 : chC 16 2816 c176.1 c182.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka177 : chA 16 2832 c177.1 c186.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb177 : chB 16 2832 c177.1 c180.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc177 : chC 16 2832 c177.1 c183.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka178 : chA 16 2848 c178.1 c187.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb178 : chB 16 2848 c178.1 c181.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc178 : chC 16 2848 c178.1 c184.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka179 : chA 16 2864 c179.1 c188.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb179 : chB 16 2864 c179.1 c182.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc179 : chC 16 2864 c179.1 c185.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka180 : chA 16 2880 c180.1 c189.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb180 : chB 16 2880 c180.1 c183.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc180 : chC 16 2880 c180.1 c186.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka181 : chA 16 2896 c181.1 c190.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb181 : chB 16 2896 c181.1 c184.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc181 : chC 16 2896 c181.1 c187.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka182 : chA 16 2912 c182.1 c191.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb182 : chB 16 2912 c182.1 c185.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc182 : chC 16 2912 c182.1 c188.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka183 : chA 16 2928 c183.1 c192.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb183 : chB 16 2928 c183.1 c186.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc183 : chC 16 2928 c183.1 c189.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka184 : chA 16 2944 c184.1 c193.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb184 : chB 16 2944 c184.1 c187.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc184 : chC 16 2944 c184.1 c190.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka185 : chA 16 2960 c185.1 c194.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb185 : chB 16 2960 c185.1 c188.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc185 : chC 16 2960 c185.1 c191.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka186 : chA 16 2976 c186.1 c195.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb186 : chB 16 2976 c186.1 c189.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc186 : chC 16 2976 c186.1 c192.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka187 : chA 16 2992 c187.1 c196.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb187 : chB 16 2992 c187.1 c190.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc187 : chC 16 2992 c187.1 c193.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka188 : chA 16 3008 c188.1 c197.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb188 : chB 16 3008 c188.1 c191.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc188 : chC 16 3008 c188.1 c194.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka189 : chA 16 3024 c189.1 c198.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb189 : chB 16 3024 c189.1 c192.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc189 : chC 16 3024 c189.1 c195.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka190 : chA 16 3040 c190.1 c199.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb190 : chB 16 3040 c190.1 c193.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc190 : chC 16 3040 c190.1 c196.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka191 : chA 16 3056 c191.1 c200.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb191 : chB 16 3056 c191.1 c194.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc191 : chC 16 3056 c191.1 c197.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka192 : chA 16 3072 c192.1 c201.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb192 : chB 16 3072 c192.1 c195.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc192 : chC 16 3072 c192.1 c198.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka193 : chA 16 3088 c193.1 c202.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb193 : chB 16 3088 c193.1 c196.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc193 : chC 16 3088 c193.1 c199.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka194 : chA 16 3104 c194.1 c203.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb194 : chB 16 3104 c194.1 c197.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc194 : chC 16 3104 c194.1 c200.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka195 : chA 16 3120 c195.1 c204.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb195 : chB 16 3120 c195.1 c198.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc195 : chC 16 3120 c195.1 c201.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka196 : chA 16 3136 c196.1 c205.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb196 : chB 16 3136 c196.1 c199.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc196 : chC 16 3136 c196.1 c202.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka197 : chA 16 3152 c197.1 c206.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb197 : chB 16 3152 c197.1 c200.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc197 : chC 16 3152 c197.1 c203.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka198 : chA 16 3168 c198.1 c207.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb198 : chB 16 3168 c198.1 c201.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc198 : chC 16 3168 c198.1 c204.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka199 : chA 16 3184 c199.1 c208.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb199 : chB 16 3184 c199.1 c202.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc199 : chC 16 3184 c199.1 c205.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka200 : chA 16 3200 c200.1 c209.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb200 : chB 16 3200 c200.1 c203.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc200 : chC 16 3200 c200.1 c206.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka201 : chA 16 3216 c201.1 c210.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb201 : chB 16 3216 c201.1 c204.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc201 : chC 16 3216 c201.1 c207.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka202 : chA 16 3232 c202.1 c211.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb202 : chB 16 3232 c202.1 c205.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc202 : chC 16 3232 c202.1 c208.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka203 : chA 16 3248 c203.1 c212.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb203 : chB 16 3248 c203.1 c206.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc203 : chC 16 3248 c203.1 c209.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka204 : chA 16 3264 c204.1 c213.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb204 : chB 16 3264 c204.1 c207.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc204 : chC 16 3264 c204.1 c210.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka205 : chA 16 3280 c205.1 c214.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb205 : chB 16 3280 c205.1 c208.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc205 : chC 16 3280 c205.1 c211.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka206 : chA 16 3296 c206.1 c215.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb206 : chB 16 3296 c206.1 c209.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc206 : chC 16 3296 c206.1 c212.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka207 : chA 16 3312 c207.1 c216.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb207 : chB 16 3312 c207.1 c210.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc207 : chC 16 3312 c207.1 c213.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka208 : chA 16 3328 c208.1 c217.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb208 : chB 16 3328 c208.1 c211.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc208 : chC 16 3328 c208.1 c214.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka209 : chA 16 3344 c209.1 c218.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb209 : chB 16 3344 c209.1 c212.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc209 : chC 16 3344 c209.1 c215.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka210 : chA 16 3360 c210.1 c219.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb210 : chB 16 3360 c210.1 c213.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc210 : chC 16 3360 c210.1 c216.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka211 : chA 16 3376 c211.1 c220.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb211 : chB 16 3376 c211.1 c214.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc211 : chC 16 3376 c211.1 c217.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka212 : chA 16 3392 c212.1 c221.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb212 : chB 16 3392 c212.1 c215.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc212 : chC 16 3392 c212.1 c218.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka213 : chA 16 3408 c213.1 c222.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb213 : chB 16 3408 c213.1 c216.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc213 : chC 16 3408 c213.1 c219.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka214 : chA 16 3424 c214.1 c223.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb214 : chB 16 3424 c214.1 c217.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc214 : chC 16 3424 c214.1 c220.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka215 : chA 16 3440 c215.1 c224.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb215 : chB 16 3440 c215.1 c218.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc215 : chC 16 3440 c215.1 c221.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka216 : chA 16 3456 c216.1 c225.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb216 : chB 16 3456 c216.1 c219.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc216 : chC 16 3456 c216.1 c222.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka217 : chA 16 3472 c217.1 c226.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb217 : chB 16 3472 c217.1 c220.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc217 : chC 16 3472 c217.1 c223.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka218 : chA 16 3488 c218.1 c227.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb218 : chB 16 3488 c218.1 c221.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc218 : chC 16 3488 c218.1 c224.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka219 : chA 16 3504 c219.1 c228.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb219 : chB 16 3504 c219.1 c222.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc219 : chC 16 3504 c219.1 c225.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka220 : chA 16 3520 c220.1 c229.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb220 : chB 16 3520 c220.1 c223.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc220 : chC 16 3520 c220.1 c226.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka221 : chA 16 3536 c221.1 c230.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb221 : chB 16 3536 c221.1 c224.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc221 : chC 16 3536 c221.1 c227.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka222 : chA 16 3552 c222.1 c231.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb222 : chB 16 3552 c222.1 c225.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc222 : chC 16 3552 c222.1 c228.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka223 : chA 16 3568 c223.1 c232.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb223 : chB 16 3568 c223.1 c226.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc223 : chC 16 3568 c223.1 c229.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka224 : chA 16 3584 c224.1 c233.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb224 : chB 16 3584 c224.1 c227.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc224 : chC 16 3584 c224.1 c230.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka225 : chA 16 3600 c225.1 c234.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb225 : chB 16 3600 c225.1 c228.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc225 : chC 16 3600 c225.1 c231.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka226 : chA 16 3616 c226.1 c235.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb226 : chB 16 3616 c226.1 c229.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc226 : chC 16 3616 c226.1 c232.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka227 : chA 16 3632 c227.1 c236.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb227 : chB 16 3632 c227.1 c230.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc227 : chC 16 3632 c227.1 c233.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka228 : chA 16 3648 c228.1 c237.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb228 : chB 16 3648 c228.1 c231.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc228 : chC 16 3648 c228.1 c234.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka229 : chA 16 3664 c229.1 c238.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb229 : chB 16 3664 c229.1 c232.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc229 : chC 16 3664 c229.1 c235.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka230 : chA 16 3680 c230.1 c239.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb230 : chB 16 3680 c230.1 c233.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc230 : chC 16 3680 c230.1 c236.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka231 : chA 16 3696 c231.1 c240.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb231 : chB 16 3696 c231.1 c234.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc231 : chC 16 3696 c231.1 c237.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka232 : chA 16 3712 c232.1 c241.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb232 : chB 16 3712 c232.1 c235.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc232 : chC 16 3712 c232.1 c238.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka233 : chA 16 3728 c233.1 c242.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb233 : chB 16 3728 c233.1 c236.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc233 : chC 16 3728 c233.1 c239.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka234 : chA 16 3744 c234.1 c243.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb234 : chB 16 3744 c234.1 c237.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc234 : chC 16 3744 c234.1 c240.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka235 : chA 16 3760 c235.1 c244.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb235 : chB 16 3760 c235.1 c238.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc235 : chC 16 3760 c235.1 c241.1 := by
  unfold chC; decide +kernel
set_option maxRecDepth 1000000 in
def ka236 : chA 16 3776 c236.1 c245.1 := by
  unfold chA; decide +kernel
set_option maxRecDepth 1000000 in
def kb236 : chB 16 3776 c236.1 c239.1 := by
  unfold chB; decide +kernel
set_option maxRecDepth 1000000 in
def kc236 : chC 16 3776 c236.1 c242.1 := by
  unfold chC; decide +kernel

lemma ok_all : ∀ n, 1 ≤ n → n < 3792 → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  by_cases c0 : n < 16
  · exact chunk_ids3 16 0 _ _ _ _ st_0 t3 t6 t9 ka0 kb0 kc0 n h1 (Nat.zero_le n) c0
  have g0 : 16 ≤ n := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : n < 32
  · exact chunk_ids3 16 16 _ _ _ _ t1 t4 t7 t10 ka1 kb1 kc1 n h1 (g0) c1
  have g1 : 32 ≤ n := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : n < 48
  · exact chunk_ids3 16 32 _ _ _ _ t2 t5 t8 t11 ka2 kb2 kc2 n h1 (g1) c2
  have g2 : 48 ≤ n := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : n < 64
  · exact chunk_ids3 16 48 _ _ _ _ t3 t6 t9 t12 ka3 kb3 kc3 n h1 (g2) c3
  have g3 : 64 ≤ n := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : n < 80
  · exact chunk_ids3 16 64 _ _ _ _ t4 t7 t10 t13 ka4 kb4 kc4 n h1 (g3) c4
  have g4 : 80 ≤ n := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : n < 96
  · exact chunk_ids3 16 80 _ _ _ _ t5 t8 t11 t14 ka5 kb5 kc5 n h1 (g4) c5
  have g5 : 96 ≤ n := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : n < 112
  · exact chunk_ids3 16 96 _ _ _ _ t6 t9 t12 t15 ka6 kb6 kc6 n h1 (g5) c6
  have g6 : 112 ≤ n := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : n < 128
  · exact chunk_ids3 16 112 _ _ _ _ t7 t10 t13 t16 ka7 kb7 kc7 n h1 (g6) c7
  have g7 : 128 ≤ n := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : n < 144
  · exact chunk_ids3 16 128 _ _ _ _ t8 t11 t14 t17 ka8 kb8 kc8 n h1 (g7) c8
  have g8 : 144 ≤ n := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : n < 160
  · exact chunk_ids3 16 144 _ _ _ _ t9 t12 t15 t18 ka9 kb9 kc9 n h1 (g8) c9
  have g9 : 160 ≤ n := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : n < 176
  · exact chunk_ids3 16 160 _ _ _ _ t10 t13 t16 t19 ka10 kb10 kc10 n h1 (g9) c10
  have g10 : 176 ≤ n := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : n < 192
  · exact chunk_ids3 16 176 _ _ _ _ t11 t14 t17 t20 ka11 kb11 kc11 n h1 (g10) c11
  have g11 : 192 ≤ n := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : n < 208
  · exact chunk_ids3 16 192 _ _ _ _ t12 t15 t18 t21 ka12 kb12 kc12 n h1 (g11) c12
  have g12 : 208 ≤ n := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : n < 224
  · exact chunk_ids3 16 208 _ _ _ _ t13 t16 t19 t22 ka13 kb13 kc13 n h1 (g12) c13
  have g13 : 224 ≤ n := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : n < 240
  · exact chunk_ids3 16 224 _ _ _ _ t14 t17 t20 t23 ka14 kb14 kc14 n h1 (g13) c14
  have g14 : 240 ≤ n := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : n < 256
  · exact chunk_ids3 16 240 _ _ _ _ t15 t18 t21 t24 ka15 kb15 kc15 n h1 (g14) c15
  have g15 : 256 ≤ n := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : n < 272
  · exact chunk_ids3 16 256 _ _ _ _ t16 t19 t22 t25 ka16 kb16 kc16 n h1 (g15) c16
  have g16 : 272 ≤ n := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : n < 288
  · exact chunk_ids3 16 272 _ _ _ _ t17 t20 t23 t26 ka17 kb17 kc17 n h1 (g16) c17
  have g17 : 288 ≤ n := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : n < 304
  · exact chunk_ids3 16 288 _ _ _ _ t18 t21 t24 t27 ka18 kb18 kc18 n h1 (g17) c18
  have g18 : 304 ≤ n := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : n < 320
  · exact chunk_ids3 16 304 _ _ _ _ t19 t22 t25 t28 ka19 kb19 kc19 n h1 (g18) c19
  have g19 : 320 ≤ n := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : n < 336
  · exact chunk_ids3 16 320 _ _ _ _ t20 t23 t26 t29 ka20 kb20 kc20 n h1 (g19) c20
  have g20 : 336 ≤ n := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : n < 352
  · exact chunk_ids3 16 336 _ _ _ _ t21 t24 t27 t30 ka21 kb21 kc21 n h1 (g20) c21
  have g21 : 352 ≤ n := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : n < 368
  · exact chunk_ids3 16 352 _ _ _ _ t22 t25 t28 t31 ka22 kb22 kc22 n h1 (g21) c22
  have g22 : 368 ≤ n := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : n < 384
  · exact chunk_ids3 16 368 _ _ _ _ t23 t26 t29 t32 ka23 kb23 kc23 n h1 (g22) c23
  have g23 : 384 ≤ n := Nat.le_of_not_lt c23
  clear c23 g22
  by_cases c24 : n < 400
  · exact chunk_ids3 16 384 _ _ _ _ t24 t27 t30 t33 ka24 kb24 kc24 n h1 (g23) c24
  have g24 : 400 ≤ n := Nat.le_of_not_lt c24
  clear c24 g23
  by_cases c25 : n < 416
  · exact chunk_ids3 16 400 _ _ _ _ t25 t28 t31 t34 ka25 kb25 kc25 n h1 (g24) c25
  have g25 : 416 ≤ n := Nat.le_of_not_lt c25
  clear c25 g24
  by_cases c26 : n < 432
  · exact chunk_ids3 16 416 _ _ _ _ t26 t29 t32 t35 ka26 kb26 kc26 n h1 (g25) c26
  have g26 : 432 ≤ n := Nat.le_of_not_lt c26
  clear c26 g25
  by_cases c27 : n < 448
  · exact chunk_ids3 16 432 _ _ _ _ t27 t30 t33 t36 ka27 kb27 kc27 n h1 (g26) c27
  have g27 : 448 ≤ n := Nat.le_of_not_lt c27
  clear c27 g26
  by_cases c28 : n < 464
  · exact chunk_ids3 16 448 _ _ _ _ t28 t31 t34 t37 ka28 kb28 kc28 n h1 (g27) c28
  have g28 : 464 ≤ n := Nat.le_of_not_lt c28
  clear c28 g27
  by_cases c29 : n < 480
  · exact chunk_ids3 16 464 _ _ _ _ t29 t32 t35 t38 ka29 kb29 kc29 n h1 (g28) c29
  have g29 : 480 ≤ n := Nat.le_of_not_lt c29
  clear c29 g28
  by_cases c30 : n < 496
  · exact chunk_ids3 16 480 _ _ _ _ t30 t33 t36 t39 ka30 kb30 kc30 n h1 (g29) c30
  have g30 : 496 ≤ n := Nat.le_of_not_lt c30
  clear c30 g29
  by_cases c31 : n < 512
  · exact chunk_ids3 16 496 _ _ _ _ t31 t34 t37 t40 ka31 kb31 kc31 n h1 (g30) c31
  have g31 : 512 ≤ n := Nat.le_of_not_lt c31
  clear c31 g30
  by_cases c32 : n < 528
  · exact chunk_ids3 16 512 _ _ _ _ t32 t35 t38 t41 ka32 kb32 kc32 n h1 (g31) c32
  have g32 : 528 ≤ n := Nat.le_of_not_lt c32
  clear c32 g31
  by_cases c33 : n < 544
  · exact chunk_ids3 16 528 _ _ _ _ t33 t36 t39 t42 ka33 kb33 kc33 n h1 (g32) c33
  have g33 : 544 ≤ n := Nat.le_of_not_lt c33
  clear c33 g32
  by_cases c34 : n < 560
  · exact chunk_ids3 16 544 _ _ _ _ t34 t37 t40 t43 ka34 kb34 kc34 n h1 (g33) c34
  have g34 : 560 ≤ n := Nat.le_of_not_lt c34
  clear c34 g33
  by_cases c35 : n < 576
  · exact chunk_ids3 16 560 _ _ _ _ t35 t38 t41 t44 ka35 kb35 kc35 n h1 (g34) c35
  have g35 : 576 ≤ n := Nat.le_of_not_lt c35
  clear c35 g34
  by_cases c36 : n < 592
  · exact chunk_ids3 16 576 _ _ _ _ t36 t39 t42 t45 ka36 kb36 kc36 n h1 (g35) c36
  have g36 : 592 ≤ n := Nat.le_of_not_lt c36
  clear c36 g35
  by_cases c37 : n < 608
  · exact chunk_ids3 16 592 _ _ _ _ t37 t40 t43 t46 ka37 kb37 kc37 n h1 (g36) c37
  have g37 : 608 ≤ n := Nat.le_of_not_lt c37
  clear c37 g36
  by_cases c38 : n < 624
  · exact chunk_ids3 16 608 _ _ _ _ t38 t41 t44 t47 ka38 kb38 kc38 n h1 (g37) c38
  have g38 : 624 ≤ n := Nat.le_of_not_lt c38
  clear c38 g37
  by_cases c39 : n < 640
  · exact chunk_ids3 16 624 _ _ _ _ t39 t42 t45 t48 ka39 kb39 kc39 n h1 (g38) c39
  have g39 : 640 ≤ n := Nat.le_of_not_lt c39
  clear c39 g38
  by_cases c40 : n < 656
  · exact chunk_ids3 16 640 _ _ _ _ t40 t43 t46 t49 ka40 kb40 kc40 n h1 (g39) c40
  have g40 : 656 ≤ n := Nat.le_of_not_lt c40
  clear c40 g39
  by_cases c41 : n < 672
  · exact chunk_ids3 16 656 _ _ _ _ t41 t44 t47 t50 ka41 kb41 kc41 n h1 (g40) c41
  have g41 : 672 ≤ n := Nat.le_of_not_lt c41
  clear c41 g40
  by_cases c42 : n < 688
  · exact chunk_ids3 16 672 _ _ _ _ t42 t45 t48 t51 ka42 kb42 kc42 n h1 (g41) c42
  have g42 : 688 ≤ n := Nat.le_of_not_lt c42
  clear c42 g41
  by_cases c43 : n < 704
  · exact chunk_ids3 16 688 _ _ _ _ t43 t46 t49 t52 ka43 kb43 kc43 n h1 (g42) c43
  have g43 : 704 ≤ n := Nat.le_of_not_lt c43
  clear c43 g42
  by_cases c44 : n < 720
  · exact chunk_ids3 16 704 _ _ _ _ t44 t47 t50 t53 ka44 kb44 kc44 n h1 (g43) c44
  have g44 : 720 ≤ n := Nat.le_of_not_lt c44
  clear c44 g43
  by_cases c45 : n < 736
  · exact chunk_ids3 16 720 _ _ _ _ t45 t48 t51 t54 ka45 kb45 kc45 n h1 (g44) c45
  have g45 : 736 ≤ n := Nat.le_of_not_lt c45
  clear c45 g44
  by_cases c46 : n < 752
  · exact chunk_ids3 16 736 _ _ _ _ t46 t49 t52 t55 ka46 kb46 kc46 n h1 (g45) c46
  have g46 : 752 ≤ n := Nat.le_of_not_lt c46
  clear c46 g45
  by_cases c47 : n < 768
  · exact chunk_ids3 16 752 _ _ _ _ t47 t50 t53 t56 ka47 kb47 kc47 n h1 (g46) c47
  have g47 : 768 ≤ n := Nat.le_of_not_lt c47
  clear c47 g46
  by_cases c48 : n < 784
  · exact chunk_ids3 16 768 _ _ _ _ t48 t51 t54 t57 ka48 kb48 kc48 n h1 (g47) c48
  have g48 : 784 ≤ n := Nat.le_of_not_lt c48
  clear c48 g47
  by_cases c49 : n < 800
  · exact chunk_ids3 16 784 _ _ _ _ t49 t52 t55 t58 ka49 kb49 kc49 n h1 (g48) c49
  have g49 : 800 ≤ n := Nat.le_of_not_lt c49
  clear c49 g48
  by_cases c50 : n < 816
  · exact chunk_ids3 16 800 _ _ _ _ t50 t53 t56 t59 ka50 kb50 kc50 n h1 (g49) c50
  have g50 : 816 ≤ n := Nat.le_of_not_lt c50
  clear c50 g49
  by_cases c51 : n < 832
  · exact chunk_ids3 16 816 _ _ _ _ t51 t54 t57 t60 ka51 kb51 kc51 n h1 (g50) c51
  have g51 : 832 ≤ n := Nat.le_of_not_lt c51
  clear c51 g50
  by_cases c52 : n < 848
  · exact chunk_ids3 16 832 _ _ _ _ t52 t55 t58 t61 ka52 kb52 kc52 n h1 (g51) c52
  have g52 : 848 ≤ n := Nat.le_of_not_lt c52
  clear c52 g51
  by_cases c53 : n < 864
  · exact chunk_ids3 16 848 _ _ _ _ t53 t56 t59 t62 ka53 kb53 kc53 n h1 (g52) c53
  have g53 : 864 ≤ n := Nat.le_of_not_lt c53
  clear c53 g52
  by_cases c54 : n < 880
  · exact chunk_ids3 16 864 _ _ _ _ t54 t57 t60 t63 ka54 kb54 kc54 n h1 (g53) c54
  have g54 : 880 ≤ n := Nat.le_of_not_lt c54
  clear c54 g53
  by_cases c55 : n < 896
  · exact chunk_ids3 16 880 _ _ _ _ t55 t58 t61 t64 ka55 kb55 kc55 n h1 (g54) c55
  have g55 : 896 ≤ n := Nat.le_of_not_lt c55
  clear c55 g54
  by_cases c56 : n < 912
  · exact chunk_ids3 16 896 _ _ _ _ t56 t59 t62 t65 ka56 kb56 kc56 n h1 (g55) c56
  have g56 : 912 ≤ n := Nat.le_of_not_lt c56
  clear c56 g55
  by_cases c57 : n < 928
  · exact chunk_ids3 16 912 _ _ _ _ t57 t60 t63 t66 ka57 kb57 kc57 n h1 (g56) c57
  have g57 : 928 ≤ n := Nat.le_of_not_lt c57
  clear c57 g56
  by_cases c58 : n < 944
  · exact chunk_ids3 16 928 _ _ _ _ t58 t61 t64 t67 ka58 kb58 kc58 n h1 (g57) c58
  have g58 : 944 ≤ n := Nat.le_of_not_lt c58
  clear c58 g57
  by_cases c59 : n < 960
  · exact chunk_ids3 16 944 _ _ _ _ t59 t62 t65 t68 ka59 kb59 kc59 n h1 (g58) c59
  have g59 : 960 ≤ n := Nat.le_of_not_lt c59
  clear c59 g58
  by_cases c60 : n < 976
  · exact chunk_ids3 16 960 _ _ _ _ t60 t63 t66 t69 ka60 kb60 kc60 n h1 (g59) c60
  have g60 : 976 ≤ n := Nat.le_of_not_lt c60
  clear c60 g59
  by_cases c61 : n < 992
  · exact chunk_ids3 16 976 _ _ _ _ t61 t64 t67 t70 ka61 kb61 kc61 n h1 (g60) c61
  have g61 : 992 ≤ n := Nat.le_of_not_lt c61
  clear c61 g60
  by_cases c62 : n < 1008
  · exact chunk_ids3 16 992 _ _ _ _ t62 t65 t68 t71 ka62 kb62 kc62 n h1 (g61) c62
  have g62 : 1008 ≤ n := Nat.le_of_not_lt c62
  clear c62 g61
  by_cases c63 : n < 1024
  · exact chunk_ids3 16 1008 _ _ _ _ t63 t66 t69 t72 ka63 kb63 kc63 n h1 (g62) c63
  have g63 : 1024 ≤ n := Nat.le_of_not_lt c63
  clear c63 g62
  by_cases c64 : n < 1040
  · exact chunk_ids3 16 1024 _ _ _ _ t64 t67 t70 t73 ka64 kb64 kc64 n h1 (g63) c64
  have g64 : 1040 ≤ n := Nat.le_of_not_lt c64
  clear c64 g63
  by_cases c65 : n < 1056
  · exact chunk_ids3 16 1040 _ _ _ _ t65 t68 t71 t74 ka65 kb65 kc65 n h1 (g64) c65
  have g65 : 1056 ≤ n := Nat.le_of_not_lt c65
  clear c65 g64
  by_cases c66 : n < 1072
  · exact chunk_ids3 16 1056 _ _ _ _ t66 t69 t72 t75 ka66 kb66 kc66 n h1 (g65) c66
  have g66 : 1072 ≤ n := Nat.le_of_not_lt c66
  clear c66 g65
  by_cases c67 : n < 1088
  · exact chunk_ids3 16 1072 _ _ _ _ t67 t70 t73 t76 ka67 kb67 kc67 n h1 (g66) c67
  have g67 : 1088 ≤ n := Nat.le_of_not_lt c67
  clear c67 g66
  by_cases c68 : n < 1104
  · exact chunk_ids3 16 1088 _ _ _ _ t68 t71 t74 t77 ka68 kb68 kc68 n h1 (g67) c68
  have g68 : 1104 ≤ n := Nat.le_of_not_lt c68
  clear c68 g67
  by_cases c69 : n < 1120
  · exact chunk_ids3 16 1104 _ _ _ _ t69 t72 t75 t78 ka69 kb69 kc69 n h1 (g68) c69
  have g69 : 1120 ≤ n := Nat.le_of_not_lt c69
  clear c69 g68
  by_cases c70 : n < 1136
  · exact chunk_ids3 16 1120 _ _ _ _ t70 t73 t76 t79 ka70 kb70 kc70 n h1 (g69) c70
  have g70 : 1136 ≤ n := Nat.le_of_not_lt c70
  clear c70 g69
  by_cases c71 : n < 1152
  · exact chunk_ids3 16 1136 _ _ _ _ t71 t74 t77 t80 ka71 kb71 kc71 n h1 (g70) c71
  have g71 : 1152 ≤ n := Nat.le_of_not_lt c71
  clear c71 g70
  by_cases c72 : n < 1168
  · exact chunk_ids3 16 1152 _ _ _ _ t72 t75 t78 t81 ka72 kb72 kc72 n h1 (g71) c72
  have g72 : 1168 ≤ n := Nat.le_of_not_lt c72
  clear c72 g71
  by_cases c73 : n < 1184
  · exact chunk_ids3 16 1168 _ _ _ _ t73 t76 t79 t82 ka73 kb73 kc73 n h1 (g72) c73
  have g73 : 1184 ≤ n := Nat.le_of_not_lt c73
  clear c73 g72
  by_cases c74 : n < 1200
  · exact chunk_ids3 16 1184 _ _ _ _ t74 t77 t80 t83 ka74 kb74 kc74 n h1 (g73) c74
  have g74 : 1200 ≤ n := Nat.le_of_not_lt c74
  clear c74 g73
  by_cases c75 : n < 1216
  · exact chunk_ids3 16 1200 _ _ _ _ t75 t78 t81 t84 ka75 kb75 kc75 n h1 (g74) c75
  have g75 : 1216 ≤ n := Nat.le_of_not_lt c75
  clear c75 g74
  by_cases c76 : n < 1232
  · exact chunk_ids3 16 1216 _ _ _ _ t76 t79 t82 t85 ka76 kb76 kc76 n h1 (g75) c76
  have g76 : 1232 ≤ n := Nat.le_of_not_lt c76
  clear c76 g75
  by_cases c77 : n < 1248
  · exact chunk_ids3 16 1232 _ _ _ _ t77 t80 t83 t86 ka77 kb77 kc77 n h1 (g76) c77
  have g77 : 1248 ≤ n := Nat.le_of_not_lt c77
  clear c77 g76
  by_cases c78 : n < 1264
  · exact chunk_ids3 16 1248 _ _ _ _ t78 t81 t84 t87 ka78 kb78 kc78 n h1 (g77) c78
  have g78 : 1264 ≤ n := Nat.le_of_not_lt c78
  clear c78 g77
  by_cases c79 : n < 1280
  · exact chunk_ids3 16 1264 _ _ _ _ t79 t82 t85 t88 ka79 kb79 kc79 n h1 (g78) c79
  have g79 : 1280 ≤ n := Nat.le_of_not_lt c79
  clear c79 g78
  by_cases c80 : n < 1296
  · exact chunk_ids3 16 1280 _ _ _ _ t80 t83 t86 t89 ka80 kb80 kc80 n h1 (g79) c80
  have g80 : 1296 ≤ n := Nat.le_of_not_lt c80
  clear c80 g79
  by_cases c81 : n < 1312
  · exact chunk_ids3 16 1296 _ _ _ _ t81 t84 t87 t90 ka81 kb81 kc81 n h1 (g80) c81
  have g81 : 1312 ≤ n := Nat.le_of_not_lt c81
  clear c81 g80
  by_cases c82 : n < 1328
  · exact chunk_ids3 16 1312 _ _ _ _ t82 t85 t88 t91 ka82 kb82 kc82 n h1 (g81) c82
  have g82 : 1328 ≤ n := Nat.le_of_not_lt c82
  clear c82 g81
  by_cases c83 : n < 1344
  · exact chunk_ids3 16 1328 _ _ _ _ t83 t86 t89 t92 ka83 kb83 kc83 n h1 (g82) c83
  have g83 : 1344 ≤ n := Nat.le_of_not_lt c83
  clear c83 g82
  by_cases c84 : n < 1360
  · exact chunk_ids3 16 1344 _ _ _ _ t84 t87 t90 t93 ka84 kb84 kc84 n h1 (g83) c84
  have g84 : 1360 ≤ n := Nat.le_of_not_lt c84
  clear c84 g83
  by_cases c85 : n < 1376
  · exact chunk_ids3 16 1360 _ _ _ _ t85 t88 t91 t94 ka85 kb85 kc85 n h1 (g84) c85
  have g85 : 1376 ≤ n := Nat.le_of_not_lt c85
  clear c85 g84
  by_cases c86 : n < 1392
  · exact chunk_ids3 16 1376 _ _ _ _ t86 t89 t92 t95 ka86 kb86 kc86 n h1 (g85) c86
  have g86 : 1392 ≤ n := Nat.le_of_not_lt c86
  clear c86 g85
  by_cases c87 : n < 1408
  · exact chunk_ids3 16 1392 _ _ _ _ t87 t90 t93 t96 ka87 kb87 kc87 n h1 (g86) c87
  have g87 : 1408 ≤ n := Nat.le_of_not_lt c87
  clear c87 g86
  by_cases c88 : n < 1424
  · exact chunk_ids3 16 1408 _ _ _ _ t88 t91 t94 t97 ka88 kb88 kc88 n h1 (g87) c88
  have g88 : 1424 ≤ n := Nat.le_of_not_lt c88
  clear c88 g87
  by_cases c89 : n < 1440
  · exact chunk_ids3 16 1424 _ _ _ _ t89 t92 t95 t98 ka89 kb89 kc89 n h1 (g88) c89
  have g89 : 1440 ≤ n := Nat.le_of_not_lt c89
  clear c89 g88
  by_cases c90 : n < 1456
  · exact chunk_ids3 16 1440 _ _ _ _ t90 t93 t96 t99 ka90 kb90 kc90 n h1 (g89) c90
  have g90 : 1456 ≤ n := Nat.le_of_not_lt c90
  clear c90 g89
  by_cases c91 : n < 1472
  · exact chunk_ids3 16 1456 _ _ _ _ t91 t94 t97 t100 ka91 kb91 kc91 n h1 (g90) c91
  have g91 : 1472 ≤ n := Nat.le_of_not_lt c91
  clear c91 g90
  by_cases c92 : n < 1488
  · exact chunk_ids3 16 1472 _ _ _ _ t92 t95 t98 t101 ka92 kb92 kc92 n h1 (g91) c92
  have g92 : 1488 ≤ n := Nat.le_of_not_lt c92
  clear c92 g91
  by_cases c93 : n < 1504
  · exact chunk_ids3 16 1488 _ _ _ _ t93 t96 t99 t102 ka93 kb93 kc93 n h1 (g92) c93
  have g93 : 1504 ≤ n := Nat.le_of_not_lt c93
  clear c93 g92
  by_cases c94 : n < 1520
  · exact chunk_ids3 16 1504 _ _ _ _ t94 t97 t100 t103 ka94 kb94 kc94 n h1 (g93) c94
  have g94 : 1520 ≤ n := Nat.le_of_not_lt c94
  clear c94 g93
  by_cases c95 : n < 1536
  · exact chunk_ids3 16 1520 _ _ _ _ t95 t98 t101 t104 ka95 kb95 kc95 n h1 (g94) c95
  have g95 : 1536 ≤ n := Nat.le_of_not_lt c95
  clear c95 g94
  by_cases c96 : n < 1552
  · exact chunk_ids3 16 1536 _ _ _ _ t96 t99 t102 t105 ka96 kb96 kc96 n h1 (g95) c96
  have g96 : 1552 ≤ n := Nat.le_of_not_lt c96
  clear c96 g95
  by_cases c97 : n < 1568
  · exact chunk_ids3 16 1552 _ _ _ _ t97 t100 t103 t106 ka97 kb97 kc97 n h1 (g96) c97
  have g97 : 1568 ≤ n := Nat.le_of_not_lt c97
  clear c97 g96
  by_cases c98 : n < 1584
  · exact chunk_ids3 16 1568 _ _ _ _ t98 t101 t104 t107 ka98 kb98 kc98 n h1 (g97) c98
  have g98 : 1584 ≤ n := Nat.le_of_not_lt c98
  clear c98 g97
  by_cases c99 : n < 1600
  · exact chunk_ids3 16 1584 _ _ _ _ t99 t102 t105 t108 ka99 kb99 kc99 n h1 (g98) c99
  have g99 : 1600 ≤ n := Nat.le_of_not_lt c99
  clear c99 g98
  by_cases c100 : n < 1616
  · exact chunk_ids3 16 1600 _ _ _ _ t100 t103 t106 t109 ka100 kb100 kc100 n h1 (g99) c100
  have g100 : 1616 ≤ n := Nat.le_of_not_lt c100
  clear c100 g99
  by_cases c101 : n < 1632
  · exact chunk_ids3 16 1616 _ _ _ _ t101 t104 t107 t110 ka101 kb101 kc101 n h1 (g100) c101
  have g101 : 1632 ≤ n := Nat.le_of_not_lt c101
  clear c101 g100
  by_cases c102 : n < 1648
  · exact chunk_ids3 16 1632 _ _ _ _ t102 t105 t108 t111 ka102 kb102 kc102 n h1 (g101) c102
  have g102 : 1648 ≤ n := Nat.le_of_not_lt c102
  clear c102 g101
  by_cases c103 : n < 1664
  · exact chunk_ids3 16 1648 _ _ _ _ t103 t106 t109 t112 ka103 kb103 kc103 n h1 (g102) c103
  have g103 : 1664 ≤ n := Nat.le_of_not_lt c103
  clear c103 g102
  by_cases c104 : n < 1680
  · exact chunk_ids3 16 1664 _ _ _ _ t104 t107 t110 t113 ka104 kb104 kc104 n h1 (g103) c104
  have g104 : 1680 ≤ n := Nat.le_of_not_lt c104
  clear c104 g103
  by_cases c105 : n < 1696
  · exact chunk_ids3 16 1680 _ _ _ _ t105 t108 t111 t114 ka105 kb105 kc105 n h1 (g104) c105
  have g105 : 1696 ≤ n := Nat.le_of_not_lt c105
  clear c105 g104
  by_cases c106 : n < 1712
  · exact chunk_ids3 16 1696 _ _ _ _ t106 t109 t112 t115 ka106 kb106 kc106 n h1 (g105) c106
  have g106 : 1712 ≤ n := Nat.le_of_not_lt c106
  clear c106 g105
  by_cases c107 : n < 1728
  · exact chunk_ids3 16 1712 _ _ _ _ t107 t110 t113 t116 ka107 kb107 kc107 n h1 (g106) c107
  have g107 : 1728 ≤ n := Nat.le_of_not_lt c107
  clear c107 g106
  by_cases c108 : n < 1744
  · exact chunk_ids3 16 1728 _ _ _ _ t108 t111 t114 t117 ka108 kb108 kc108 n h1 (g107) c108
  have g108 : 1744 ≤ n := Nat.le_of_not_lt c108
  clear c108 g107
  by_cases c109 : n < 1760
  · exact chunk_ids3 16 1744 _ _ _ _ t109 t112 t115 t118 ka109 kb109 kc109 n h1 (g108) c109
  have g109 : 1760 ≤ n := Nat.le_of_not_lt c109
  clear c109 g108
  by_cases c110 : n < 1776
  · exact chunk_ids3 16 1760 _ _ _ _ t110 t113 t116 t119 ka110 kb110 kc110 n h1 (g109) c110
  have g110 : 1776 ≤ n := Nat.le_of_not_lt c110
  clear c110 g109
  by_cases c111 : n < 1792
  · exact chunk_ids3 16 1776 _ _ _ _ t111 t114 t117 t120 ka111 kb111 kc111 n h1 (g110) c111
  have g111 : 1792 ≤ n := Nat.le_of_not_lt c111
  clear c111 g110
  by_cases c112 : n < 1808
  · exact chunk_ids3 16 1792 _ _ _ _ t112 t115 t118 t121 ka112 kb112 kc112 n h1 (g111) c112
  have g112 : 1808 ≤ n := Nat.le_of_not_lt c112
  clear c112 g111
  by_cases c113 : n < 1824
  · exact chunk_ids3 16 1808 _ _ _ _ t113 t116 t119 t122 ka113 kb113 kc113 n h1 (g112) c113
  have g113 : 1824 ≤ n := Nat.le_of_not_lt c113
  clear c113 g112
  by_cases c114 : n < 1840
  · exact chunk_ids3 16 1824 _ _ _ _ t114 t117 t120 t123 ka114 kb114 kc114 n h1 (g113) c114
  have g114 : 1840 ≤ n := Nat.le_of_not_lt c114
  clear c114 g113
  by_cases c115 : n < 1856
  · exact chunk_ids3 16 1840 _ _ _ _ t115 t118 t121 t124 ka115 kb115 kc115 n h1 (g114) c115
  have g115 : 1856 ≤ n := Nat.le_of_not_lt c115
  clear c115 g114
  by_cases c116 : n < 1872
  · exact chunk_ids3 16 1856 _ _ _ _ t116 t119 t122 t125 ka116 kb116 kc116 n h1 (g115) c116
  have g116 : 1872 ≤ n := Nat.le_of_not_lt c116
  clear c116 g115
  by_cases c117 : n < 1888
  · exact chunk_ids3 16 1872 _ _ _ _ t117 t120 t123 t126 ka117 kb117 kc117 n h1 (g116) c117
  have g117 : 1888 ≤ n := Nat.le_of_not_lt c117
  clear c117 g116
  by_cases c118 : n < 1904
  · exact chunk_ids3 16 1888 _ _ _ _ t118 t121 t124 t127 ka118 kb118 kc118 n h1 (g117) c118
  have g118 : 1904 ≤ n := Nat.le_of_not_lt c118
  clear c118 g117
  by_cases c119 : n < 1920
  · exact chunk_ids3 16 1904 _ _ _ _ t119 t122 t125 t128 ka119 kb119 kc119 n h1 (g118) c119
  have g119 : 1920 ≤ n := Nat.le_of_not_lt c119
  clear c119 g118
  by_cases c120 : n < 1936
  · exact chunk_ids3 16 1920 _ _ _ _ t120 t123 t126 t129 ka120 kb120 kc120 n h1 (g119) c120
  have g120 : 1936 ≤ n := Nat.le_of_not_lt c120
  clear c120 g119
  by_cases c121 : n < 1952
  · exact chunk_ids3 16 1936 _ _ _ _ t121 t124 t127 t130 ka121 kb121 kc121 n h1 (g120) c121
  have g121 : 1952 ≤ n := Nat.le_of_not_lt c121
  clear c121 g120
  by_cases c122 : n < 1968
  · exact chunk_ids3 16 1952 _ _ _ _ t122 t125 t128 t131 ka122 kb122 kc122 n h1 (g121) c122
  have g122 : 1968 ≤ n := Nat.le_of_not_lt c122
  clear c122 g121
  by_cases c123 : n < 1984
  · exact chunk_ids3 16 1968 _ _ _ _ t123 t126 t129 t132 ka123 kb123 kc123 n h1 (g122) c123
  have g123 : 1984 ≤ n := Nat.le_of_not_lt c123
  clear c123 g122
  by_cases c124 : n < 2000
  · exact chunk_ids3 16 1984 _ _ _ _ t124 t127 t130 t133 ka124 kb124 kc124 n h1 (g123) c124
  have g124 : 2000 ≤ n := Nat.le_of_not_lt c124
  clear c124 g123
  by_cases c125 : n < 2016
  · exact chunk_ids3 16 2000 _ _ _ _ t125 t128 t131 t134 ka125 kb125 kc125 n h1 (g124) c125
  have g125 : 2016 ≤ n := Nat.le_of_not_lt c125
  clear c125 g124
  by_cases c126 : n < 2032
  · exact chunk_ids3 16 2016 _ _ _ _ t126 t129 t132 t135 ka126 kb126 kc126 n h1 (g125) c126
  have g126 : 2032 ≤ n := Nat.le_of_not_lt c126
  clear c126 g125
  by_cases c127 : n < 2048
  · exact chunk_ids3 16 2032 _ _ _ _ t127 t130 t133 t136 ka127 kb127 kc127 n h1 (g126) c127
  have g127 : 2048 ≤ n := Nat.le_of_not_lt c127
  clear c127 g126
  by_cases c128 : n < 2064
  · exact chunk_ids3 16 2048 _ _ _ _ t128 t131 t134 t137 ka128 kb128 kc128 n h1 (g127) c128
  have g128 : 2064 ≤ n := Nat.le_of_not_lt c128
  clear c128 g127
  by_cases c129 : n < 2080
  · exact chunk_ids3 16 2064 _ _ _ _ t129 t132 t135 t138 ka129 kb129 kc129 n h1 (g128) c129
  have g129 : 2080 ≤ n := Nat.le_of_not_lt c129
  clear c129 g128
  by_cases c130 : n < 2096
  · exact chunk_ids3 16 2080 _ _ _ _ t130 t133 t136 t139 ka130 kb130 kc130 n h1 (g129) c130
  have g130 : 2096 ≤ n := Nat.le_of_not_lt c130
  clear c130 g129
  by_cases c131 : n < 2112
  · exact chunk_ids3 16 2096 _ _ _ _ t131 t134 t137 t140 ka131 kb131 kc131 n h1 (g130) c131
  have g131 : 2112 ≤ n := Nat.le_of_not_lt c131
  clear c131 g130
  by_cases c132 : n < 2128
  · exact chunk_ids3 16 2112 _ _ _ _ t132 t135 t138 t141 ka132 kb132 kc132 n h1 (g131) c132
  have g132 : 2128 ≤ n := Nat.le_of_not_lt c132
  clear c132 g131
  by_cases c133 : n < 2144
  · exact chunk_ids3 16 2128 _ _ _ _ t133 t136 t139 t142 ka133 kb133 kc133 n h1 (g132) c133
  have g133 : 2144 ≤ n := Nat.le_of_not_lt c133
  clear c133 g132
  by_cases c134 : n < 2160
  · exact chunk_ids3 16 2144 _ _ _ _ t134 t137 t140 t143 ka134 kb134 kc134 n h1 (g133) c134
  have g134 : 2160 ≤ n := Nat.le_of_not_lt c134
  clear c134 g133
  by_cases c135 : n < 2176
  · exact chunk_ids3 16 2160 _ _ _ _ t135 t138 t141 t144 ka135 kb135 kc135 n h1 (g134) c135
  have g135 : 2176 ≤ n := Nat.le_of_not_lt c135
  clear c135 g134
  by_cases c136 : n < 2192
  · exact chunk_ids3 16 2176 _ _ _ _ t136 t139 t142 t145 ka136 kb136 kc136 n h1 (g135) c136
  have g136 : 2192 ≤ n := Nat.le_of_not_lt c136
  clear c136 g135
  by_cases c137 : n < 2208
  · exact chunk_ids3 16 2192 _ _ _ _ t137 t140 t143 t146 ka137 kb137 kc137 n h1 (g136) c137
  have g137 : 2208 ≤ n := Nat.le_of_not_lt c137
  clear c137 g136
  by_cases c138 : n < 2224
  · exact chunk_ids3 16 2208 _ _ _ _ t138 t141 t144 t147 ka138 kb138 kc138 n h1 (g137) c138
  have g138 : 2224 ≤ n := Nat.le_of_not_lt c138
  clear c138 g137
  by_cases c139 : n < 2240
  · exact chunk_ids3 16 2224 _ _ _ _ t139 t142 t145 t148 ka139 kb139 kc139 n h1 (g138) c139
  have g139 : 2240 ≤ n := Nat.le_of_not_lt c139
  clear c139 g138
  by_cases c140 : n < 2256
  · exact chunk_ids3 16 2240 _ _ _ _ t140 t143 t146 t149 ka140 kb140 kc140 n h1 (g139) c140
  have g140 : 2256 ≤ n := Nat.le_of_not_lt c140
  clear c140 g139
  by_cases c141 : n < 2272
  · exact chunk_ids3 16 2256 _ _ _ _ t141 t144 t147 t150 ka141 kb141 kc141 n h1 (g140) c141
  have g141 : 2272 ≤ n := Nat.le_of_not_lt c141
  clear c141 g140
  by_cases c142 : n < 2288
  · exact chunk_ids3 16 2272 _ _ _ _ t142 t145 t148 t151 ka142 kb142 kc142 n h1 (g141) c142
  have g142 : 2288 ≤ n := Nat.le_of_not_lt c142
  clear c142 g141
  by_cases c143 : n < 2304
  · exact chunk_ids3 16 2288 _ _ _ _ t143 t146 t149 t152 ka143 kb143 kc143 n h1 (g142) c143
  have g143 : 2304 ≤ n := Nat.le_of_not_lt c143
  clear c143 g142
  by_cases c144 : n < 2320
  · exact chunk_ids3 16 2304 _ _ _ _ t144 t147 t150 t153 ka144 kb144 kc144 n h1 (g143) c144
  have g144 : 2320 ≤ n := Nat.le_of_not_lt c144
  clear c144 g143
  by_cases c145 : n < 2336
  · exact chunk_ids3 16 2320 _ _ _ _ t145 t148 t151 t154 ka145 kb145 kc145 n h1 (g144) c145
  have g145 : 2336 ≤ n := Nat.le_of_not_lt c145
  clear c145 g144
  by_cases c146 : n < 2352
  · exact chunk_ids3 16 2336 _ _ _ _ t146 t149 t152 t155 ka146 kb146 kc146 n h1 (g145) c146
  have g146 : 2352 ≤ n := Nat.le_of_not_lt c146
  clear c146 g145
  by_cases c147 : n < 2368
  · exact chunk_ids3 16 2352 _ _ _ _ t147 t150 t153 t156 ka147 kb147 kc147 n h1 (g146) c147
  have g147 : 2368 ≤ n := Nat.le_of_not_lt c147
  clear c147 g146
  by_cases c148 : n < 2384
  · exact chunk_ids3 16 2368 _ _ _ _ t148 t151 t154 t157 ka148 kb148 kc148 n h1 (g147) c148
  have g148 : 2384 ≤ n := Nat.le_of_not_lt c148
  clear c148 g147
  by_cases c149 : n < 2400
  · exact chunk_ids3 16 2384 _ _ _ _ t149 t152 t155 t158 ka149 kb149 kc149 n h1 (g148) c149
  have g149 : 2400 ≤ n := Nat.le_of_not_lt c149
  clear c149 g148
  by_cases c150 : n < 2416
  · exact chunk_ids3 16 2400 _ _ _ _ t150 t153 t156 t159 ka150 kb150 kc150 n h1 (g149) c150
  have g150 : 2416 ≤ n := Nat.le_of_not_lt c150
  clear c150 g149
  by_cases c151 : n < 2432
  · exact chunk_ids3 16 2416 _ _ _ _ t151 t154 t157 t160 ka151 kb151 kc151 n h1 (g150) c151
  have g151 : 2432 ≤ n := Nat.le_of_not_lt c151
  clear c151 g150
  by_cases c152 : n < 2448
  · exact chunk_ids3 16 2432 _ _ _ _ t152 t155 t158 t161 ka152 kb152 kc152 n h1 (g151) c152
  have g152 : 2448 ≤ n := Nat.le_of_not_lt c152
  clear c152 g151
  by_cases c153 : n < 2464
  · exact chunk_ids3 16 2448 _ _ _ _ t153 t156 t159 t162 ka153 kb153 kc153 n h1 (g152) c153
  have g153 : 2464 ≤ n := Nat.le_of_not_lt c153
  clear c153 g152
  by_cases c154 : n < 2480
  · exact chunk_ids3 16 2464 _ _ _ _ t154 t157 t160 t163 ka154 kb154 kc154 n h1 (g153) c154
  have g154 : 2480 ≤ n := Nat.le_of_not_lt c154
  clear c154 g153
  by_cases c155 : n < 2496
  · exact chunk_ids3 16 2480 _ _ _ _ t155 t158 t161 t164 ka155 kb155 kc155 n h1 (g154) c155
  have g155 : 2496 ≤ n := Nat.le_of_not_lt c155
  clear c155 g154
  by_cases c156 : n < 2512
  · exact chunk_ids3 16 2496 _ _ _ _ t156 t159 t162 t165 ka156 kb156 kc156 n h1 (g155) c156
  have g156 : 2512 ≤ n := Nat.le_of_not_lt c156
  clear c156 g155
  by_cases c157 : n < 2528
  · exact chunk_ids3 16 2512 _ _ _ _ t157 t160 t163 t166 ka157 kb157 kc157 n h1 (g156) c157
  have g157 : 2528 ≤ n := Nat.le_of_not_lt c157
  clear c157 g156
  by_cases c158 : n < 2544
  · exact chunk_ids3 16 2528 _ _ _ _ t158 t161 t164 t167 ka158 kb158 kc158 n h1 (g157) c158
  have g158 : 2544 ≤ n := Nat.le_of_not_lt c158
  clear c158 g157
  by_cases c159 : n < 2560
  · exact chunk_ids3 16 2544 _ _ _ _ t159 t162 t165 t168 ka159 kb159 kc159 n h1 (g158) c159
  have g159 : 2560 ≤ n := Nat.le_of_not_lt c159
  clear c159 g158
  by_cases c160 : n < 2576
  · exact chunk_ids3 16 2560 _ _ _ _ t160 t163 t166 t169 ka160 kb160 kc160 n h1 (g159) c160
  have g160 : 2576 ≤ n := Nat.le_of_not_lt c160
  clear c160 g159
  by_cases c161 : n < 2592
  · exact chunk_ids3 16 2576 _ _ _ _ t161 t164 t167 t170 ka161 kb161 kc161 n h1 (g160) c161
  have g161 : 2592 ≤ n := Nat.le_of_not_lt c161
  clear c161 g160
  by_cases c162 : n < 2608
  · exact chunk_ids3 16 2592 _ _ _ _ t162 t165 t168 t171 ka162 kb162 kc162 n h1 (g161) c162
  have g162 : 2608 ≤ n := Nat.le_of_not_lt c162
  clear c162 g161
  by_cases c163 : n < 2624
  · exact chunk_ids3 16 2608 _ _ _ _ t163 t166 t169 t172 ka163 kb163 kc163 n h1 (g162) c163
  have g163 : 2624 ≤ n := Nat.le_of_not_lt c163
  clear c163 g162
  by_cases c164 : n < 2640
  · exact chunk_ids3 16 2624 _ _ _ _ t164 t167 t170 t173 ka164 kb164 kc164 n h1 (g163) c164
  have g164 : 2640 ≤ n := Nat.le_of_not_lt c164
  clear c164 g163
  by_cases c165 : n < 2656
  · exact chunk_ids3 16 2640 _ _ _ _ t165 t168 t171 t174 ka165 kb165 kc165 n h1 (g164) c165
  have g165 : 2656 ≤ n := Nat.le_of_not_lt c165
  clear c165 g164
  by_cases c166 : n < 2672
  · exact chunk_ids3 16 2656 _ _ _ _ t166 t169 t172 t175 ka166 kb166 kc166 n h1 (g165) c166
  have g166 : 2672 ≤ n := Nat.le_of_not_lt c166
  clear c166 g165
  by_cases c167 : n < 2688
  · exact chunk_ids3 16 2672 _ _ _ _ t167 t170 t173 t176 ka167 kb167 kc167 n h1 (g166) c167
  have g167 : 2688 ≤ n := Nat.le_of_not_lt c167
  clear c167 g166
  by_cases c168 : n < 2704
  · exact chunk_ids3 16 2688 _ _ _ _ t168 t171 t174 t177 ka168 kb168 kc168 n h1 (g167) c168
  have g168 : 2704 ≤ n := Nat.le_of_not_lt c168
  clear c168 g167
  by_cases c169 : n < 2720
  · exact chunk_ids3 16 2704 _ _ _ _ t169 t172 t175 t178 ka169 kb169 kc169 n h1 (g168) c169
  have g169 : 2720 ≤ n := Nat.le_of_not_lt c169
  clear c169 g168
  by_cases c170 : n < 2736
  · exact chunk_ids3 16 2720 _ _ _ _ t170 t173 t176 t179 ka170 kb170 kc170 n h1 (g169) c170
  have g170 : 2736 ≤ n := Nat.le_of_not_lt c170
  clear c170 g169
  by_cases c171 : n < 2752
  · exact chunk_ids3 16 2736 _ _ _ _ t171 t174 t177 t180 ka171 kb171 kc171 n h1 (g170) c171
  have g171 : 2752 ≤ n := Nat.le_of_not_lt c171
  clear c171 g170
  by_cases c172 : n < 2768
  · exact chunk_ids3 16 2752 _ _ _ _ t172 t175 t178 t181 ka172 kb172 kc172 n h1 (g171) c172
  have g172 : 2768 ≤ n := Nat.le_of_not_lt c172
  clear c172 g171
  by_cases c173 : n < 2784
  · exact chunk_ids3 16 2768 _ _ _ _ t173 t176 t179 t182 ka173 kb173 kc173 n h1 (g172) c173
  have g173 : 2784 ≤ n := Nat.le_of_not_lt c173
  clear c173 g172
  by_cases c174 : n < 2800
  · exact chunk_ids3 16 2784 _ _ _ _ t174 t177 t180 t183 ka174 kb174 kc174 n h1 (g173) c174
  have g174 : 2800 ≤ n := Nat.le_of_not_lt c174
  clear c174 g173
  by_cases c175 : n < 2816
  · exact chunk_ids3 16 2800 _ _ _ _ t175 t178 t181 t184 ka175 kb175 kc175 n h1 (g174) c175
  have g175 : 2816 ≤ n := Nat.le_of_not_lt c175
  clear c175 g174
  by_cases c176 : n < 2832
  · exact chunk_ids3 16 2816 _ _ _ _ t176 t179 t182 t185 ka176 kb176 kc176 n h1 (g175) c176
  have g176 : 2832 ≤ n := Nat.le_of_not_lt c176
  clear c176 g175
  by_cases c177 : n < 2848
  · exact chunk_ids3 16 2832 _ _ _ _ t177 t180 t183 t186 ka177 kb177 kc177 n h1 (g176) c177
  have g177 : 2848 ≤ n := Nat.le_of_not_lt c177
  clear c177 g176
  by_cases c178 : n < 2864
  · exact chunk_ids3 16 2848 _ _ _ _ t178 t181 t184 t187 ka178 kb178 kc178 n h1 (g177) c178
  have g178 : 2864 ≤ n := Nat.le_of_not_lt c178
  clear c178 g177
  by_cases c179 : n < 2880
  · exact chunk_ids3 16 2864 _ _ _ _ t179 t182 t185 t188 ka179 kb179 kc179 n h1 (g178) c179
  have g179 : 2880 ≤ n := Nat.le_of_not_lt c179
  clear c179 g178
  by_cases c180 : n < 2896
  · exact chunk_ids3 16 2880 _ _ _ _ t180 t183 t186 t189 ka180 kb180 kc180 n h1 (g179) c180
  have g180 : 2896 ≤ n := Nat.le_of_not_lt c180
  clear c180 g179
  by_cases c181 : n < 2912
  · exact chunk_ids3 16 2896 _ _ _ _ t181 t184 t187 t190 ka181 kb181 kc181 n h1 (g180) c181
  have g181 : 2912 ≤ n := Nat.le_of_not_lt c181
  clear c181 g180
  by_cases c182 : n < 2928
  · exact chunk_ids3 16 2912 _ _ _ _ t182 t185 t188 t191 ka182 kb182 kc182 n h1 (g181) c182
  have g182 : 2928 ≤ n := Nat.le_of_not_lt c182
  clear c182 g181
  by_cases c183 : n < 2944
  · exact chunk_ids3 16 2928 _ _ _ _ t183 t186 t189 t192 ka183 kb183 kc183 n h1 (g182) c183
  have g183 : 2944 ≤ n := Nat.le_of_not_lt c183
  clear c183 g182
  by_cases c184 : n < 2960
  · exact chunk_ids3 16 2944 _ _ _ _ t184 t187 t190 t193 ka184 kb184 kc184 n h1 (g183) c184
  have g184 : 2960 ≤ n := Nat.le_of_not_lt c184
  clear c184 g183
  by_cases c185 : n < 2976
  · exact chunk_ids3 16 2960 _ _ _ _ t185 t188 t191 t194 ka185 kb185 kc185 n h1 (g184) c185
  have g185 : 2976 ≤ n := Nat.le_of_not_lt c185
  clear c185 g184
  by_cases c186 : n < 2992
  · exact chunk_ids3 16 2976 _ _ _ _ t186 t189 t192 t195 ka186 kb186 kc186 n h1 (g185) c186
  have g186 : 2992 ≤ n := Nat.le_of_not_lt c186
  clear c186 g185
  by_cases c187 : n < 3008
  · exact chunk_ids3 16 2992 _ _ _ _ t187 t190 t193 t196 ka187 kb187 kc187 n h1 (g186) c187
  have g187 : 3008 ≤ n := Nat.le_of_not_lt c187
  clear c187 g186
  by_cases c188 : n < 3024
  · exact chunk_ids3 16 3008 _ _ _ _ t188 t191 t194 t197 ka188 kb188 kc188 n h1 (g187) c188
  have g188 : 3024 ≤ n := Nat.le_of_not_lt c188
  clear c188 g187
  by_cases c189 : n < 3040
  · exact chunk_ids3 16 3024 _ _ _ _ t189 t192 t195 t198 ka189 kb189 kc189 n h1 (g188) c189
  have g189 : 3040 ≤ n := Nat.le_of_not_lt c189
  clear c189 g188
  by_cases c190 : n < 3056
  · exact chunk_ids3 16 3040 _ _ _ _ t190 t193 t196 t199 ka190 kb190 kc190 n h1 (g189) c190
  have g190 : 3056 ≤ n := Nat.le_of_not_lt c190
  clear c190 g189
  by_cases c191 : n < 3072
  · exact chunk_ids3 16 3056 _ _ _ _ t191 t194 t197 t200 ka191 kb191 kc191 n h1 (g190) c191
  have g191 : 3072 ≤ n := Nat.le_of_not_lt c191
  clear c191 g190
  by_cases c192 : n < 3088
  · exact chunk_ids3 16 3072 _ _ _ _ t192 t195 t198 t201 ka192 kb192 kc192 n h1 (g191) c192
  have g192 : 3088 ≤ n := Nat.le_of_not_lt c192
  clear c192 g191
  by_cases c193 : n < 3104
  · exact chunk_ids3 16 3088 _ _ _ _ t193 t196 t199 t202 ka193 kb193 kc193 n h1 (g192) c193
  have g193 : 3104 ≤ n := Nat.le_of_not_lt c193
  clear c193 g192
  by_cases c194 : n < 3120
  · exact chunk_ids3 16 3104 _ _ _ _ t194 t197 t200 t203 ka194 kb194 kc194 n h1 (g193) c194
  have g194 : 3120 ≤ n := Nat.le_of_not_lt c194
  clear c194 g193
  by_cases c195 : n < 3136
  · exact chunk_ids3 16 3120 _ _ _ _ t195 t198 t201 t204 ka195 kb195 kc195 n h1 (g194) c195
  have g195 : 3136 ≤ n := Nat.le_of_not_lt c195
  clear c195 g194
  by_cases c196 : n < 3152
  · exact chunk_ids3 16 3136 _ _ _ _ t196 t199 t202 t205 ka196 kb196 kc196 n h1 (g195) c196
  have g196 : 3152 ≤ n := Nat.le_of_not_lt c196
  clear c196 g195
  by_cases c197 : n < 3168
  · exact chunk_ids3 16 3152 _ _ _ _ t197 t200 t203 t206 ka197 kb197 kc197 n h1 (g196) c197
  have g197 : 3168 ≤ n := Nat.le_of_not_lt c197
  clear c197 g196
  by_cases c198 : n < 3184
  · exact chunk_ids3 16 3168 _ _ _ _ t198 t201 t204 t207 ka198 kb198 kc198 n h1 (g197) c198
  have g198 : 3184 ≤ n := Nat.le_of_not_lt c198
  clear c198 g197
  by_cases c199 : n < 3200
  · exact chunk_ids3 16 3184 _ _ _ _ t199 t202 t205 t208 ka199 kb199 kc199 n h1 (g198) c199
  have g199 : 3200 ≤ n := Nat.le_of_not_lt c199
  clear c199 g198
  by_cases c200 : n < 3216
  · exact chunk_ids3 16 3200 _ _ _ _ t200 t203 t206 t209 ka200 kb200 kc200 n h1 (g199) c200
  have g200 : 3216 ≤ n := Nat.le_of_not_lt c200
  clear c200 g199
  by_cases c201 : n < 3232
  · exact chunk_ids3 16 3216 _ _ _ _ t201 t204 t207 t210 ka201 kb201 kc201 n h1 (g200) c201
  have g201 : 3232 ≤ n := Nat.le_of_not_lt c201
  clear c201 g200
  by_cases c202 : n < 3248
  · exact chunk_ids3 16 3232 _ _ _ _ t202 t205 t208 t211 ka202 kb202 kc202 n h1 (g201) c202
  have g202 : 3248 ≤ n := Nat.le_of_not_lt c202
  clear c202 g201
  by_cases c203 : n < 3264
  · exact chunk_ids3 16 3248 _ _ _ _ t203 t206 t209 t212 ka203 kb203 kc203 n h1 (g202) c203
  have g203 : 3264 ≤ n := Nat.le_of_not_lt c203
  clear c203 g202
  by_cases c204 : n < 3280
  · exact chunk_ids3 16 3264 _ _ _ _ t204 t207 t210 t213 ka204 kb204 kc204 n h1 (g203) c204
  have g204 : 3280 ≤ n := Nat.le_of_not_lt c204
  clear c204 g203
  by_cases c205 : n < 3296
  · exact chunk_ids3 16 3280 _ _ _ _ t205 t208 t211 t214 ka205 kb205 kc205 n h1 (g204) c205
  have g205 : 3296 ≤ n := Nat.le_of_not_lt c205
  clear c205 g204
  by_cases c206 : n < 3312
  · exact chunk_ids3 16 3296 _ _ _ _ t206 t209 t212 t215 ka206 kb206 kc206 n h1 (g205) c206
  have g206 : 3312 ≤ n := Nat.le_of_not_lt c206
  clear c206 g205
  by_cases c207 : n < 3328
  · exact chunk_ids3 16 3312 _ _ _ _ t207 t210 t213 t216 ka207 kb207 kc207 n h1 (g206) c207
  have g207 : 3328 ≤ n := Nat.le_of_not_lt c207
  clear c207 g206
  by_cases c208 : n < 3344
  · exact chunk_ids3 16 3328 _ _ _ _ t208 t211 t214 t217 ka208 kb208 kc208 n h1 (g207) c208
  have g208 : 3344 ≤ n := Nat.le_of_not_lt c208
  clear c208 g207
  by_cases c209 : n < 3360
  · exact chunk_ids3 16 3344 _ _ _ _ t209 t212 t215 t218 ka209 kb209 kc209 n h1 (g208) c209
  have g209 : 3360 ≤ n := Nat.le_of_not_lt c209
  clear c209 g208
  by_cases c210 : n < 3376
  · exact chunk_ids3 16 3360 _ _ _ _ t210 t213 t216 t219 ka210 kb210 kc210 n h1 (g209) c210
  have g210 : 3376 ≤ n := Nat.le_of_not_lt c210
  clear c210 g209
  by_cases c211 : n < 3392
  · exact chunk_ids3 16 3376 _ _ _ _ t211 t214 t217 t220 ka211 kb211 kc211 n h1 (g210) c211
  have g211 : 3392 ≤ n := Nat.le_of_not_lt c211
  clear c211 g210
  by_cases c212 : n < 3408
  · exact chunk_ids3 16 3392 _ _ _ _ t212 t215 t218 t221 ka212 kb212 kc212 n h1 (g211) c212
  have g212 : 3408 ≤ n := Nat.le_of_not_lt c212
  clear c212 g211
  by_cases c213 : n < 3424
  · exact chunk_ids3 16 3408 _ _ _ _ t213 t216 t219 t222 ka213 kb213 kc213 n h1 (g212) c213
  have g213 : 3424 ≤ n := Nat.le_of_not_lt c213
  clear c213 g212
  by_cases c214 : n < 3440
  · exact chunk_ids3 16 3424 _ _ _ _ t214 t217 t220 t223 ka214 kb214 kc214 n h1 (g213) c214
  have g214 : 3440 ≤ n := Nat.le_of_not_lt c214
  clear c214 g213
  by_cases c215 : n < 3456
  · exact chunk_ids3 16 3440 _ _ _ _ t215 t218 t221 t224 ka215 kb215 kc215 n h1 (g214) c215
  have g215 : 3456 ≤ n := Nat.le_of_not_lt c215
  clear c215 g214
  by_cases c216 : n < 3472
  · exact chunk_ids3 16 3456 _ _ _ _ t216 t219 t222 t225 ka216 kb216 kc216 n h1 (g215) c216
  have g216 : 3472 ≤ n := Nat.le_of_not_lt c216
  clear c216 g215
  by_cases c217 : n < 3488
  · exact chunk_ids3 16 3472 _ _ _ _ t217 t220 t223 t226 ka217 kb217 kc217 n h1 (g216) c217
  have g217 : 3488 ≤ n := Nat.le_of_not_lt c217
  clear c217 g216
  by_cases c218 : n < 3504
  · exact chunk_ids3 16 3488 _ _ _ _ t218 t221 t224 t227 ka218 kb218 kc218 n h1 (g217) c218
  have g218 : 3504 ≤ n := Nat.le_of_not_lt c218
  clear c218 g217
  by_cases c219 : n < 3520
  · exact chunk_ids3 16 3504 _ _ _ _ t219 t222 t225 t228 ka219 kb219 kc219 n h1 (g218) c219
  have g219 : 3520 ≤ n := Nat.le_of_not_lt c219
  clear c219 g218
  by_cases c220 : n < 3536
  · exact chunk_ids3 16 3520 _ _ _ _ t220 t223 t226 t229 ka220 kb220 kc220 n h1 (g219) c220
  have g220 : 3536 ≤ n := Nat.le_of_not_lt c220
  clear c220 g219
  by_cases c221 : n < 3552
  · exact chunk_ids3 16 3536 _ _ _ _ t221 t224 t227 t230 ka221 kb221 kc221 n h1 (g220) c221
  have g221 : 3552 ≤ n := Nat.le_of_not_lt c221
  clear c221 g220
  by_cases c222 : n < 3568
  · exact chunk_ids3 16 3552 _ _ _ _ t222 t225 t228 t231 ka222 kb222 kc222 n h1 (g221) c222
  have g222 : 3568 ≤ n := Nat.le_of_not_lt c222
  clear c222 g221
  by_cases c223 : n < 3584
  · exact chunk_ids3 16 3568 _ _ _ _ t223 t226 t229 t232 ka223 kb223 kc223 n h1 (g222) c223
  have g223 : 3584 ≤ n := Nat.le_of_not_lt c223
  clear c223 g222
  by_cases c224 : n < 3600
  · exact chunk_ids3 16 3584 _ _ _ _ t224 t227 t230 t233 ka224 kb224 kc224 n h1 (g223) c224
  have g224 : 3600 ≤ n := Nat.le_of_not_lt c224
  clear c224 g223
  by_cases c225 : n < 3616
  · exact chunk_ids3 16 3600 _ _ _ _ t225 t228 t231 t234 ka225 kb225 kc225 n h1 (g224) c225
  have g225 : 3616 ≤ n := Nat.le_of_not_lt c225
  clear c225 g224
  by_cases c226 : n < 3632
  · exact chunk_ids3 16 3616 _ _ _ _ t226 t229 t232 t235 ka226 kb226 kc226 n h1 (g225) c226
  have g226 : 3632 ≤ n := Nat.le_of_not_lt c226
  clear c226 g225
  by_cases c227 : n < 3648
  · exact chunk_ids3 16 3632 _ _ _ _ t227 t230 t233 t236 ka227 kb227 kc227 n h1 (g226) c227
  have g227 : 3648 ≤ n := Nat.le_of_not_lt c227
  clear c227 g226
  by_cases c228 : n < 3664
  · exact chunk_ids3 16 3648 _ _ _ _ t228 t231 t234 t237 ka228 kb228 kc228 n h1 (g227) c228
  have g228 : 3664 ≤ n := Nat.le_of_not_lt c228
  clear c228 g227
  by_cases c229 : n < 3680
  · exact chunk_ids3 16 3664 _ _ _ _ t229 t232 t235 t238 ka229 kb229 kc229 n h1 (g228) c229
  have g229 : 3680 ≤ n := Nat.le_of_not_lt c229
  clear c229 g228
  by_cases c230 : n < 3696
  · exact chunk_ids3 16 3680 _ _ _ _ t230 t233 t236 t239 ka230 kb230 kc230 n h1 (g229) c230
  have g230 : 3696 ≤ n := Nat.le_of_not_lt c230
  clear c230 g229
  by_cases c231 : n < 3712
  · exact chunk_ids3 16 3696 _ _ _ _ t231 t234 t237 t240 ka231 kb231 kc231 n h1 (g230) c231
  have g231 : 3712 ≤ n := Nat.le_of_not_lt c231
  clear c231 g230
  by_cases c232 : n < 3728
  · exact chunk_ids3 16 3712 _ _ _ _ t232 t235 t238 t241 ka232 kb232 kc232 n h1 (g231) c232
  have g232 : 3728 ≤ n := Nat.le_of_not_lt c232
  clear c232 g231
  by_cases c233 : n < 3744
  · exact chunk_ids3 16 3728 _ _ _ _ t233 t236 t239 t242 ka233 kb233 kc233 n h1 (g232) c233
  have g233 : 3744 ≤ n := Nat.le_of_not_lt c233
  clear c233 g232
  by_cases c234 : n < 3760
  · exact chunk_ids3 16 3744 _ _ _ _ t234 t237 t240 t243 ka234 kb234 kc234 n h1 (g233) c234
  have g234 : 3760 ≤ n := Nat.le_of_not_lt c234
  clear c234 g233
  by_cases c235 : n < 3776
  · exact chunk_ids3 16 3760 _ _ _ _ t235 t238 t241 t244 ka235 kb235 kc235 n h1 (g234) c235
  have g235 : 3776 ≤ n := Nat.le_of_not_lt c235
  clear c235 g234
  exact chunk_ids3 16 3776 _ _ _ _ t236 t239 t242 t245 ka236 kb236 kc236 n h1 (g235) h2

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
theorem H123_all :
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

theorem OMA.solution : OMA.R_oeis_a282984_R1.H1 := fun t x ht hx =>
  A282985Aux.axisH1_of_corner A282985ED.H123_all.1 A282985ED.H123_all.2.1 A282985ED.H123_all.2.2 t ht x hx
