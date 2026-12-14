import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H1.lean (same-root step reuse)
-- Target H3 of reduction R3 is textually identical to H1 of reduction R1.H2.R1 (same root statement file).
-- The block-compression lemma below is inlined from the R1.H2.R1 reduction module.

namespace OMAW_Butson

open ButsonHadamardMatrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.lean (via LTS Wiki)
private noncomputable def phase (a b : ℤ) : ℂ :=
  ⟨((a : ℝ) + b) / 2, ((b : ℝ) - a) / 2⟩

private lemma phase_root {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (phase a b)^4 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [show phase 1 1 = 1 by apply Complex.ext <;> norm_num [phase]]
    norm_num
  · rw [show phase 1 (-1) = -Complex.I by apply Complex.ext <;> norm_num [phase]]
    simp [pow_succ]
  · rw [show phase (-1) 1 = Complex.I by apply Complex.ext <;> norm_num [phase]]
    exact Complex.I_pow_four
  · rw [show phase (-1) (-1) = -1 by apply Complex.ext <;> norm_num [phase]]
    norm_num

private lemma gram_re (a b c d : ℤ) :
    (phase a b * star (phase c d)).re = (((a*c + b*d : ℤ) : ℝ) / 2) := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    phase, Int.cast_add, Int.cast_mul]
  ring

private lemma gram_im (a b c d : ℤ) :
    (phase a b * star (phase c d)).im = (((b*c - a*d : ℤ) : ℝ) / 2) := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    phase, Int.cast_sub, Int.cast_mul]
  ring

/-- The two real blocks of a doubled sign matrix give quaternary entries.
The real and imaginary row identities are exactly the two block Gram conditions. -/
theorem of_blocks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (signs : ∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1))
    (reGram : ∀ i k, (∑ j : Fin n, (A i j * A k j + B i j * B k j)) =
      if i = k then 2 * (n : ℤ) else 0)
    (imGram : ∀ i k, (∑ j : Fin n, (B i j * A k j - A i j * B k j)) = 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => phase (A i j) (B i j)
  refine ⟨M, by decide, fun i j => phase_root (signs i j).1 (signs i j).2, ?_⟩
  ext i k
  change (∑ j, phase (A i j) (B i j) * star (phase (A k j) (B k j))) = _
  apply Complex.ext
  · simp only [Complex.re_sum, gram_re, ← Finset.sum_div, ← Int.cast_sum, reGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]
  · simp only [Complex.im_sum, gram_im, ← Finset.sum_div, ← Int.cast_sum, imGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]

end OMAW_Butson

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ m ∈ {23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163}, ∃ M, IsButsonHadamard (n := 2*m) 4 M
-- m = 23, 29, 39, 43, 47, 59, 65, 67, 73, 93, 103, 113, 119, 127, 133, 151, 153, 163: cyclic Szöllősi arrays (arXiv:2603.09572, Thm 4);
--   rows generated in the kernel by rotating the block row masks.
-- m = 81, 89, 101, 109, 149: K = [[P, Q], [Q*, -P*]] from symmetric Williamson-type matrices (Seberry-Yamada),
--   P = αX1 + ᾱX2, Q = αX3 + ᾱX4; m = 107: Zaitsev QH214; these are stored as row bitmasks.
-- Every order is checked row pair by row pair on Nat bitmasks through ButsonSignedBlockCompression.of_blocks.

/-!
# Full-matrix `BH(n, 4)` certificates via `Nat` bitmasks

Adapted from Jay Trotter's `H3` checker (`ButsonSignedBlockCompression.of_blocks`), generalized to any
`n < 511`, with spread rows computed by a fast spread (checked once against `spread`) and only `i < k` pairs checked.
-/

namespace DrGrokFullBH

open ButsonHadamardMatrix

/-- Spread the low `n` bits of `x` into base-`512` digits. -/
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + 512 * spread n (x / 2)

/-- Number of set bits among the low `n` bits. -/
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + cnt n (x / 2)

theorem land_split {a b s t : ℕ} (ha : a < 2 ^ 9) (hb : b < 2 ^ 9) :
    (a + 2 ^ 9 * s) &&& (b + 2 ^ 9 * t) = (a &&& b) + 2 ^ 9 * (s &&& t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hab : a &&& b < 2 ^ 9 := Nat.and_lt_two_pow a hb
  rw [add_comm a, add_comm b, add_comm (a &&& b), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp [Nat.testBit_and]

theorem mod_two_and (x y : ℕ) : x % 2 &&& y % 2 = (x &&& y) % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2:ℕ) = 2 ^ 1 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  cases decide (i < 1) <;> simp

theorem div_two_and (x y : ℕ) : (x &&& y) / 2 = x / 2 &&& y / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_div_two]

theorem spread_land (n : ℕ) : ∀ x y, spread n x &&& spread n y = spread n (x &&& y) := by
  induction n with
  | zero => intro x y; simp [spread]
  | succ n ih =>
    intro x y
    simp only [spread]
    rw [show (512:ℕ) = 2 ^ 9 from rfl,
      land_split (lt_of_lt_of_le (Nat.mod_lt x two_pos) (by norm_num))
        (lt_of_lt_of_le (Nat.mod_lt y two_pos) (by norm_num)),
      ih, mod_two_and, div_two_and]

theorem spread_modEq (n : ℕ) : ∀ x, spread n x ≡ cnt n x [MOD 511] := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [spread, cnt]
    have h1 : 512 * spread n (x / 2) ≡ 1 * cnt n (x / 2) [MOD 511] :=
      Nat.ModEq.mul (by decide) (ih _)
    rw [one_mul] at h1
    exact Nat.ModEq.add_left _ h1

theorem cnt_le (n : ℕ) : ∀ x, cnt n x ≤ n := by
  induction n with
  | zero => intro x; simp [cnt]
  | succ n ih =>
    intro x
    simp only [cnt]
    have := Nat.mod_lt x two_pos
    have := ih (x / 2)
    omega

theorem spread_mod {n : ℕ} (hn : n < 511) (x : ℕ) : spread n x % 511 = cnt n x := by
  rw [spread_modEq n x]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cnt_le n x) hn)

theorem sum_ind (n : ℕ) : ∀ x : ℕ,
    (∑ j : Fin n, (if x.testBit j then (1:ℤ) else 0)) = (cnt n x : ℤ) := by
  induction n with
  | zero => intro x; simp [cnt]
  | succ n ih =>
    intro x
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, ← Nat.testBit_div_two, ih, cnt, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem sign_mul (p q : Bool) :
    (if p then (-1:ℤ) else 1) * (if q then -1 else 1) =
      1 - 2 * (if p then 1 else 0) - 2 * (if q then 1 else 0) + 4 * (if (p && q) then 1 else 0) := by
  cases p <;> cases q <;> decide

theorem dot (n x y : ℕ) :
    (∑ j : Fin n, (if x.testBit j then (-1:ℤ) else 1) * (if y.testBit j then -1 else 1)) =
      n - 2 * (cnt n x : ℤ) - 2 * (cnt n y : ℤ) + 4 * (cnt n (x &&& y) : ℤ) := by
  simp only [sign_mul, ← Nat.testBit_and]
  rw [← sum_ind, ← sum_ind, ← sum_ind]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp

/-- Spread a row pair. -/
def sp (n : ℕ) (r : ℕ × ℕ) : ℕ × ℕ := (spread n r.1, spread n r.2)

/-- Mask for one level of the fast spread: low `b` bits of every block of `18 * b` bits. -/
def msk (b : ℕ) : ℕ := (2 ^ b - 1) * ((2 ^ (18 * b * (256 / b)) - 1) / (2 ^ (18 * b) - 1))

/-- One level of the fast spread: move the high half of every block up by `8 * b` bits. -/
def lvl (b x : ℕ) : ℕ := (x &&& msk b) ||| ((x &&& (msk b <<< b)) <<< (8 * b))

/-- Fast spread into base-`512` digits (agrees with `spread n` below `2 ^ n`; checked per row in the kernel). -/
def fspread (x : ℕ) : ℕ :=
  lvl 1 (lvl 2 (lvl 4 (lvl 8 (lvl 16 (lvl 32 (lvl 64 (lvl 128 (lvl 256 x))))))))

/-- Fast spread of a row pair. -/
def fsp (r : ℕ × ℕ) : ℕ × ℕ := (fspread r.1, fspread r.2)

/-- Rotation of the low `m` bits of `P` by `(u * i) % m` (row generator for circulant blocks). -/
def hr (m P u i : ℕ) : ℕ :=
  ((P % 2 ^ m) >>> ((u * i) % m)) ||| ((P % 2 ^ ((u * i) % m)) <<< (m - (u * i) % m))

/-- Gram conditions for one pair of spread rows (real and imaginary parts). -/
def good (n : ℕ) (p q : ℕ × ℕ) : Bool :=
  (n + 2 * ((p.1 &&& q.1) % 511 + (p.2 &&& q.2) % 511) ==
      p.1 % 511 + q.1 % 511 + p.2 % 511 + q.2 % 511) &&
  (p.1 % 511 + q.2 % 511 + 2 * ((p.2 &&& q.1) % 511) ==
      p.2 % 511 + q.1 % 511 + 2 * ((p.1 &&& q.2) % 511))

theorem good_symm (n : ℕ) (p q : ℕ × ℕ) (h : good n p q = true) : good n q p = true := by
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rw [Nat.land_comm q.1 p.1, Nat.land_comm q.2 p.2, Nat.land_comm q.2 p.1, Nat.land_comm q.1 p.2]
  omega

/-- `heads r l c`: for the first `c` elements `x` of `l`, `r x y` for all later `y`. -/
def heads {α : Type} (r : α → α → Bool) : List α → ℕ → Bool
  | [], _ => true
  | _, 0 => true
  | x :: xs, c + 1 => xs.all (r x) && heads r xs c

theorem heads_spec {α : Type} (r : α → α → Bool) (l : List α) : ∀ c s, heads r (l.drop s) c = true →
    ∀ i k (hi : i < l.length) (hk : k < l.length), s ≤ i → i < s + c → i < k → r l[i] l[k] = true := by
  intro c
  induction c with
  | zero => intro s _ i k hi hk h1 h2; omega
  | succ c ih =>
    intro s h i k hi hk h1 h2 h3
    have hs : s < l.length := by omega
    rw [List.drop_eq_getElem_cons hs] at h
    simp only [heads, Bool.and_eq_true, List.all_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · apply h.1
      have hlen : k - (s + 1) < (l.drop (s + 1)).length := by simp; omega
      have hm := List.getElem_mem hlen
      simp only [List.getElem_drop] at hm
      have e : s + 1 + (k - (s + 1)) = k := by omega
      simpa [e] using hm
    · exact ih (s + 1) h.2 i k hi hk (by omega) (by omega) h3

/-- Generic full-matrix certificate: rows are `(A-mask, B-mask)` with bit `j` set iff the entry is
`-1`; `S = rows.map (sp n)` given as a literal; all pairs `i < k` satisfy `good`. -/
theorem of_rows (n : ℕ) (hn : n < 511) (rows S : List (ℕ × ℕ)) (hlen : rows.length = n)
    (hS : rows.map (sp n) = S)
    (hpairs : ∀ i k (hi : i < S.length) (hk : k < S.length), i < k → good n S[i] S[k] = true) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  have hSl : S.length = n := by rw [← hS, List.length_map, hlen]
  let ra : Fin n → ℕ := fun i => (rows.getD i (0, 0)).1
  let rb : Fin n → ℕ := fun i => (rows.getD i (0, 0)).2
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => if (ra i).testBit j then -1 else 1
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if (rb i).testBit j then -1 else 1
  have hgood : ∀ i k : Fin n, i ≠ k → good n (sp n (rows.getD i (0, 0))) (sp n (rows.getD k (0, 0))) = true := by
    intro i k h
    have hi : (i : ℕ) < rows.length := by rw [hlen]; exact i.2
    have hk : (k : ℕ) < rows.length := by rw [hlen]; exact k.2
    have hiS : (i : ℕ) < S.length := by rw [hSl]; exact i.2
    have hkS : (k : ℕ) < S.length := by rw [hSl]; exact k.2
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    have ei : sp n rows[(i : ℕ)] = S[(i : ℕ)] := by simp [← hS]
    have ek : sp n rows[(k : ℕ)] = S[(k : ℕ)] := by simp [← hS]
    rw [ei, ek]
    have hne : (i : ℕ) ≠ k := fun e => h (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpairs i k hiS hkS hlt
    · exact good_symm n _ _ (hpairs k i hkS hiS hgt)
  have facts : ∀ i k : Fin n, i ≠ k →
      n + 2 * (cnt n (ra i &&& ra k) + cnt n (rb i &&& rb k)) =
          cnt n (ra i) + cnt n (ra k) + cnt n (rb i) + cnt n (rb k) ∧
        cnt n (ra i) + cnt n (rb k) + 2 * cnt n (rb i &&& ra k) =
          cnt n (rb i) + cnt n (ra k) + 2 * cnt n (ra i &&& rb k) := by
    intro i k h
    have g := hgood i k h
    simp only [good, sp, spread_land, spread_mod hn, Bool.and_eq_true, beq_iff_eq] at g
    exact g
  refine OMAW_Butson.of_blocks A B ?_ ?_ ?_
  · intro i j
    simp only [A, B]
    constructor <;> split_ifs <;> simp
  · intro i k
    by_cases h : i = k
    · subst h
      simp only [if_true]
      have : ∀ j, A i j * A i j + B i j * B i j = 2 := by
        intro j; simp only [A, B]; split_ifs <;> norm_num
      simp [this, mul_comm]
    · simp only [h, if_false, Finset.sum_add_distrib, A, B, dot]
      have f := (facts i k h).1
      have f' : (n : ℤ) + 2 * ((cnt n (ra i &&& ra k) : ℤ) + cnt n (rb i &&& rb k)) =
          cnt n (ra i) + cnt n (ra k) + cnt n (rb i) + cnt n (rb k) := by exact_mod_cast f
      linarith
  · intro i k
    by_cases h : i = k
    · subst h
      simp [mul_comm]
    · simp only [Finset.sum_sub_distrib, A, B, dot]
      have f := (facts i k h).2
      have f' : (cnt n (ra i) : ℤ) + cnt n (rb k) + 2 * (cnt n (rb i &&& ra k) : ℤ) =
          cnt n (rb i) + cnt n (ra k) + 2 * cnt n (ra i &&& rb k) := by exact_mod_cast f
      linarith

end DrGrokFullBH


namespace Cyc46
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 23).map (fun i => (hr 23 0xb99d0 22 i ||| (hr 23 0x269857 1 i <<< 23),
    hr 23 0x1a581 22 i ||| (hr 23 0x1e9d62 22 i <<< 23))) ++
  (List.range 23).map (fun i => (hr 23 0x46b978 22 i ||| (hr 23 0x7e5a7e 22 i <<< 23),
    hr 23 0x269857 1 i ||| (hr 23 0x74662f 22 i <<< 23)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 46 p q

-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 46) ∧
    (rows.map (sp 46) = S) ∧
    (heads R (S.drop 0) 46 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 46 := certs.1

theorem S_eq : rows.map (sp 46) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 46 = true := certs.2.2

theorem S_len : S.length = 46 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 46 S[i] S[k] = true := by
  have hi' : i < 46 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 46) := by omega
  rcases this with ⟨_, _⟩
  · exact heads_spec R S 46 0 chunk0 i k hi hk (by omega) (by omega) hik

/-- `BH(46, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 46) 4 M :=
  of_rows 46 (by norm_num) rows S rows_len S_eq pairs

end Cyc46


namespace Cyc58
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 29).map (fun i => (hr 29 0x18a7f946 28 i ||| (hr 29 0x11a0b23c 1 i <<< 29),
    hr 29 0x1f2b353f 28 i ||| (hr 29 0x71c495d 28 i <<< 29))) ++
  (List.range 29).map (fun i => (hr 29 0xea48e39 28 i ||| (hr 29 0xd4cac0 28 i <<< 29),
    hr 29 0x11a0b23c 1 i ||| (hr 29 0x75806b9 28 i <<< 29)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 58 p q

-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 58) ∧
    (rows.map (sp 58) = S) ∧
    (heads R (S.drop 0) 58 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 58 := certs.1

theorem S_eq : rows.map (sp 58) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 58 = true := certs.2.2

theorem S_len : S.length = 58 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 58 S[i] S[k] = true := by
  have hi' : i < 58 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 58) := by omega
  rcases this with ⟨_, _⟩
  · exact heads_spec R S 58 0 chunk0 i k hi hk (by omega) (by omega) hik

/-- `BH(58, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 58) 4 M :=
  of_rows 58 (by norm_num) rows S rows_len S_eq pairs

end Cyc58


namespace Cyc78
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 39).map (fun i => (hr 39 0x66f6816f66 38 i ||| (hr 39 0x2378f51e54 1 i <<< 39),
    hr 39 0x90c7e3090 38 i ||| (hr 39 0x548f24f12a 38 i <<< 39))) ++
  (List.range 39).map (fun i => (hr 39 0x548f24f12a 38 i ||| (hr 39 0x76f381cf6f 38 i <<< 39),
    hr 39 0x2378f51e54 1 i ||| (hr 39 0x19097e9099 38 i <<< 39)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 78 p q

-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 78) ∧
    (rows.map (sp 78) = S) ∧
    (heads R (S.drop 0) 78 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 78 := certs.1

theorem S_eq : rows.map (sp 78) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 78 = true := certs.2.2

theorem S_len : S.length = 78 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 78 S[i] S[k] = true := by
  have hi' : i < 78 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 78) := by omega
  rcases this with ⟨_, _⟩
  · exact heads_spec R S 78 0 chunk0 i k hi hk (by omega) (by omega) hik

/-- `BH(78, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 78) 4 M :=
  of_rows 78 (by norm_num) rows S rows_len S_eq pairs

end Cyc78


namespace Cyc86
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 43).map (fun i => (hr 43 0x67aec0375e6 42 i ||| (hr 43 0x5a21fa88a90 1 i <<< 43),
    hr 43 0x348e264712c 42 i ||| (hr 43 0x387defc4b29 42 i <<< 43))) ++
  (List.range 43).map (fun i => (hr 43 0x14d23f7be1d 42 i ||| (hr 43 0x4b71d9b8ed3 42 i <<< 43),
    hr 43 0x5a21fa88a90 1 i ||| (hr 43 0x18513fc8a19 42 i <<< 43)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 86 p q

-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 86) ∧
    (rows.map (sp 86) = S) ∧
    (heads R (S.drop 0) 86 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 86 := certs.1

theorem S_eq : rows.map (sp 86) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 86 = true := certs.2.2

theorem S_len : S.length = 86 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 86 S[i] S[k] = true := by
  have hi' : i < 86 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 86) := by omega
  rcases this with ⟨_, _⟩
  · exact heads_spec R S 86 0 chunk0 i k hi hk (by omega) (by omega) hik

/-- `BH(86, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 86) 4 M :=
  of_rows 86 (by norm_num) rows S rows_len S_eq pairs

end Cyc86


namespace Cyc94
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 47).map (fun i => (hr 47 0x28a7342ce514 46 i ||| (hr 47 0x309593a4726 1 i <<< 47),
    hr 47 0xa74f81f2e50 46 i ||| (hr 47 0x562137d94e00 46 i <<< 47))) ++
  (List.range 47).map (fun i => (hr 47 0x729bec846a 46 i ||| (hr 47 0x758b07e0d1af 46 i <<< 47),
    hr 47 0x309593a4726 1 i ||| (hr 47 0x5758cbd31aeb 46 i <<< 47)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 94 p q

-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 94) ∧
    (rows.map (sp 94) = S) ∧
    (heads R (S.drop 0) 94 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 94 := certs.1

theorem S_eq : rows.map (sp 94) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 94 = true := certs.2.2

theorem S_len : S.length = 94 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 94 S[i] S[k] = true := by
  have hi' : i < 94 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 94) := by omega
  rcases this with ⟨_, _⟩
  · exact heads_spec R S 94 0 chunk0 i k hi hk (by omega) (by omega) hik

/-- `BH(94, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 94) 4 M :=
  of_rows 94 (by norm_num) rows S rows_len S_eq pairs

end Cyc94


namespace Cyc118
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 59).map (fun i => (hr 59 0x6f0ab6e676d50f6 58 i ||| (hr 59 0x7873748c4bb3879 1 i <<< 59),
    hr 59 0x6f5d6e976baf61 58 i ||| (hr 59 0x229f91f89f9441 58 i <<< 59))) ++
  (List.range 59).map (fun i => (hr 59 0x229f91f89f9441 58 i ||| (hr 59 0x790a2916894509e 58 i <<< 59),
    hr 59 0x7873748c4bb3879 1 i ||| (hr 59 0x10f54919892af09 58 i <<< 59)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 118 p q


-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 118) ∧
    (rows.map (sp 118) = S) ∧
    (heads R (S.drop 0) 75 = true) ∧
    (heads R (S.drop 75) 43 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 118 := certs.1

theorem S_eq : rows.map (sp 118) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 75 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 75) 43 = true := certs.2.2.2

theorem S_len : S.length = 118 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 118 S[i] S[k] = true := by
  have hi' : i < 118 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 75) ∨ (75 ≤ i ∧ i < 118) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 75 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 43 75 chunk1 i k hi hk (by omega) (by omega) hik

/-- `BH(118, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 118) 4 M :=
  of_rows 118 (by norm_num) rows S rows_len S_eq pairs

end Cyc118


namespace Cyc130
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 65).map (fun i => (hr 65 0x8ed0d3afd72c2dc4 64 i ||| (hr 65 0x2a1cbe9c6a02ccc 1 i <<< 65),
    hr 65 0x1713f2cd02cd3f23a 64 i ||| (hr 65 0x18492438af2246f50 64 i <<< 65))) ++
  (List.range 65).map (fun i => (hr 65 0x2bd8913d47092486 64 i ||| (hr 65 0x8ec0d32fd32c0dc5 64 i <<< 65),
    hr 65 0x2a1cbe9c6a02ccc 1 i ||| (hr 65 0x1712f2c5028d3d23b 64 i <<< 65)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 130 p q


-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 130) ∧
    (rows.map (sp 130) = S) ∧
    (heads R (S.drop 0) 60 = true) ∧
    (heads R (S.drop 60) 70 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 130 := certs.1

theorem S_eq : rows.map (sp 130) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 60 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 60) 70 = true := certs.2.2.2

theorem S_len : S.length = 130 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 130 S[i] S[k] = true := by
  have hi' : i < 130 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 130) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 60 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 70 60 chunk1 i k hi hk (by omega) (by omega) hik

/-- `BH(130, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 130) 4 M :=
  of_rows 130 (by norm_num) rows S rows_len S_eq pairs

end Cyc130


namespace Cyc134
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 67).map (fun i => (hr 67 0x33a3cab79ed53c5cc 66 i ||| (hr 67 0x6a60d5ed2cbc6eca5 1 i <<< 67),
    hr 67 0x139fb0440220df9c9 66 i ||| (hr 67 0x2c0f88536ca11f035 66 i <<< 67))) ++
  (List.range 67).map (fun i => (hr 67 0x2c0f88536ca11f035 66 i ||| (hr 67 0x6c604fbbfddf20636 66 i <<< 67),
    hr 67 0x6a60d5ed2cbc6eca5 1 i ||| (hr 67 0x4c5c3548612ac3a33 66 i <<< 67)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 134 p q


-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 134) ∧
    (rows.map (sp 134) = S) ∧
    (heads R (S.drop 0) 57 = true) ∧
    (heads R (S.drop 57) 77 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 134 := certs.1

theorem S_eq : rows.map (sp 134) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 57 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 57) 77 = true := certs.2.2.2

theorem S_len : S.length = 134 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 134 S[i] S[k] = true := by
  have hi' : i < 134 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 57) ∨ (57 ≤ i ∧ i < 134) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 57 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 77 57 chunk1 i k hi hk (by omega) (by omega) hik

/-- `BH(134, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 134) 4 M :=
  of_rows 134 (by norm_num) rows S rows_len S_eq pairs

end Cyc134


namespace Cyc146
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 73).map (fun i => (hr 73 0x14dd38bd86f472eca0 72 i ||| (hr 73 0x1a357989fb1f475efb6 1 i <<< 73),
    hr 73 0x48745fdc48efe8b848 72 i ||| (hr 73 0x1a356989e31e465ab16 72 i <<< 73))) ++
  (List.range 73).map (fun i => (hr 73 0x1a356989e31e465ab16 72 i ||| (hr 73 0x1b78ba023b7101747b7 72 i <<< 73),
    hr 73 0x1a357989fb1f475efb6 1 i ||| (hr 73 0x1eb22c742790b8d135f 72 i <<< 73)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 146 p q


-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 146) ∧
    (rows.map (sp 146) = S) ∧
    (heads R (S.drop 0) 49 = true) ∧
    (heads R (S.drop 49) 97 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 146 := certs.1

theorem S_eq : rows.map (sp 146) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 49 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 49) 97 = true := certs.2.2.2

theorem S_len : S.length = 146 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 146 S[i] S[k] = true := by
  have hi' : i < 146 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 49) ∨ (49 ≤ i ∧ i < 146) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 49 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 97 49 chunk1 i k hi hk (by omega) (by omega) hik

/-- `BH(146, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 146) 4 M :=
  of_rows 146 (by norm_num) rows S rows_len S_eq pairs

end Cyc146


namespace WT162
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x0, 0x1fffffffffffffffffffe),
  (0x2aaaaaaaa96aaaaaaaaa818007e61879e607ff9f8, 0x2aaaaaaaa96aaaaaaaaa807987e199f9987e19e05),
  (0x15555555569555555555418007e61879e607ff9f8, 0x15555555569555555555407987e199f9987e19e03),
  (0x199999999a5999999999806001f9861e7981ffe7e, 0x199999999a599999999981e61f8667e661f867811),
  (0x2666666665a666666666406001f9861e7981ffe7e, 0x2666666665a66666666641e61f8667e661f867809),
  (0x156956aa96956956aaaa9818007e61879e607ff9e, 0x156956aa96956956aaaa87987e199f9987e19e041),
  (0x2a96a955696a96a955555818007e61879e607ff9e, 0x2a96a955696a96a9555547987e199f9987e19e021),
  (0x265a6599a5a65a6599999e06001f9861e7981ffe6, 0x265a6599a5a65a6599999e61f8667e661f8678101),
  (0x19a59a665a59a59a66665e06001f9861e7981ffe6, 0x19a59a665a59a59a66665e61f8667e661f8678081),
  (0x169569696a9695696aaa9f818007e61879e607ff8, 0x169569696a9695696aaa9987e199f9987e19e0407),
  (0x296a969695696a9695555f818007e61879e607ff8, 0x296a969695696a9695555987e199f9987e19e0207),
  (0x25a65a5a59a5a65a599987e06001f9861e7981ffe, 0x25a65a5a59a5a65a5999861f8667e661f8678101f),
  (0x1a59a5a5a65a59a5a66647e06001f9861e7981ffe, 0x1a59a5a5a65a59a5a666461f8667e661f8678081f),
  (0x29569556aaa956956aaa99f818007e61879e607fe, 0x29569556aaa956956aaa987e199f9987e19e04079),
  (0x16a96aa95556a96a955559f818007e61879e607fe, 0x16a96aa95556a96a9555587e199f9987e19e02079),
  (0x1a65a665999a65a659999e7e06001f9861e7981fe, 0x1a65a665999a65a6599981f8667e661f8678101e7),
  (0x259a599a66659a59a6665e7e06001f9861e7981fe, 0x259a599a66659a59a66641f8667e661f8678081e7),
  (0x156aa9556a956aaa956a9f9f818007e61879e607e, 0x156aa9556a956aaa956a87e199f9987e19e040799),
  (0x2a9556aa956a95556a955f9f818007e61879e607e, 0x2a9556aa956a95556a9547e199f9987e19e020799),
  (0x26599a6659a65999a6599fe7e06001f9861e7981e, 0x26599a6659a65999a6599f8667e661f8678101e61),
  (0x19a66599a659a66659a65fe7e06001f9861e7981e, 0x19a66599a659a66659a65f8667e661f8678081e61),
  (0x16969696969696aa96969ff9f818007e61879e606, 0x16969696969696aa96969e199f9987e19e0407987),
  (0x296969696969695569695ff9f818007e61879e606, 0x296969696969695569695e199f9987e19e0207987),
  (0x25a5a5a5a5a5a599a5a59ffe7e06001f9861e7980, 0x25a5a5a5a5a5a599a5a598667e661f8678101e61f),
  (0x1a5a5a5a5a5a5a665a5a5ffe7e06001f9861e7980, 0x1a5a5a5a5a5a5a665a5a58667e661f8678081e61f),
  (0x29556aa956a956aaa95687ff9f818007e61879e60, 0x29556aa956a956aaa9568199f9987e19e0407987f),
  (0x16aa9556a956a95556a947ff9f818007e61879e60, 0x16aa9556a956a95556a94199f9987e19e0207987f),
  (0x1a66599a659a65999a6581ffe7e06001f9861e798, 0x1a66599a659a65999a658667e661f8678101e61f9),
  (0x2599a6659a659a66659a41ffe7e06001f9861e798, 0x2599a6659a659a66659a4667e661f8678081e61f9),
  (0x2a9556956aaaa956956a807ff9f818007e61879e6, 0x2a9556956aaaa956956a999f9987e19e0407987e1),
  (0x156aa96a955556a96a95407ff9f818007e61879e6, 0x156aa96a955556a96a95599f9987e19e0207987e1),
  (0x19a665a659999a65a659981ffe7e06001f9861e78, 0x19a665a659999a65a659867e661f8678101e61f87),
  (0x26599a59a666659a59a6581ffe7e06001f9861e78, 0x26599a59a666659a59a6467e661f8678081e61f87),
  (0x2969695696aaa96956968607ff9f818007e61879e, 0x2969695696aaa969569699f9987e19e0407987e19),
  (0x169696a969555696a9694607ff9f818007e61879e, 0x169696a969555696a96959f9987e19e0207987e19),
  (0x1a5a5a65a5999a5a65a59981ffe7e06001f9861e6, 0x1a5a5a65a5999a5a65a587e661f8678101e61f867),
  (0x25a5a59a5a6665a59a5a5981ffe7e06001f9861e6, 0x25a5a59a5a6665a59a5a47e661f8678081e61f867),
  (0x16aa956956aaaa9569569e607ff9f818007e61878, 0x16aa956956aaaa9569569f9987e19e0407987e199),
  (0x29556a96a955556a96a95e607ff9f818007e61878, 0x29556a96a955556a96a95f9987e19e0207987e199),
  (0x2599a65a659999a65a6587981ffe7e06001f9861e, 0x2599a65a659999a65a659e661f8678101e61f8667),
  (0x1a6659a59a666659a59a47981ffe7e06001f9861e, 0x1a6659a59a666659a59a5e661f8678081e61f8667),
  (0x15555555556aaaaaaaa959e607ff9f818007e6186, 0x15555555556aaaaaaaa959987e19e0407987e199f),
  (0x2aaaaaaaaa955555555699e607ff9f818007e6186, 0x2aaaaaaaaa955555555699987e19e0207987e199f),
  (0x2666666666599999999a5e7981ffe7e06001f9860, 0x2666666666599999999a4661f8678101e61f8667f),
  (0x1999999999a6666666659e7981ffe7e06001f9860, 0x1999999999a6666666658661f8678081e61f8667f),
  (0x2a96a95555556956aa96879e607ff9f818007e618, 0x2a96a95555556956aa969987e19e0407987e199f9),
  (0x156956aaaaaa96a95569479e607ff9f818007e618, 0x156956aaaaaa96a955695987e19e0207987e199f9),
  (0x19a59a6666665a6599a581e7981ffe7e06001f986, 0x19a59a6666665a6599a5861f8678101e61f8667e7),
  (0x265a65999999a59a665a41e7981ffe7e06001f986, 0x265a65999999a59a665a461f8678081e61f8667e7),
  (0x296a969555569569696a9879e607ff9f818007e60, 0x296a969555569569696a987e19e0407987e199f99),
  (0x1695696aaaa96a9696955879e607ff9f818007e60, 0x1695696aaaa96a969695587e19e0207987e199f99),
  (0x1a59a5a66665a65a5a59861e7981ffe7e06001f98, 0x1a59a5a66665a65a5a5981f8678101e61f8667e67),
  (0x25a65a59999a59a5a5a6461e7981ffe7e06001f98, 0x25a65a59999a59a5a5a641f8678081e61f8667e67),
  (0x16a96a955569569556aa81879e607ff9f818007e6, 0x16a96a955569569556aa87e19e0407987e199f999),
  (0x2956956aaa96a96aa95541879e607ff9f818007e6, 0x2956956aaa96a96aa95547e19e0207987e199f999),
  (0x259a59a6665a65a665999861e7981ffe7e06001f8, 0x259a59a6665a65a665999f8678101e61f8667e661),
  (0x1a65a65999a59a599a665861e7981ffe7e06001f8, 0x1a65a65999a59a599a665f8678081e61f8667e661),
  (0x2a95556a95556aa9556a861879e607ff9f818007e, 0x2a95556a95556aa9556a9e19e0407987e199f9987),
  (0x156aaa956aaa9556aa95461879e607ff9f818007e, 0x156aaa956aaa9556aa955e19e0207987e199f9987),
  (0x19a66659a666599a665999861e7981ffe7e06001e, 0x19a66659a666599a665998678101e61f8667e661f),
  (0x265999a65999a66599a659861e7981ffe7e06001e, 0x265999a65999a66599a658678081e61f8667e661f),
  (0x296955696956969696969e61879e607ff9f818006, 0x29695569695696969696819e0407987e199f9987f),
  (0x1696aa9696a9696969695e61879e607ff9f818006, 0x1696aa9696a969696969419e0207987e199f9987f),
  (0x1a5a665a5a65a5a5a5a59f9861e7981ffe7e06000, 0x1a5a665a5a65a5a5a5a58678101e61f8667e661f9),
  (0x25a599a5a59a5a5a5a5a5f9861e7981ffe7e06000, 0x25a599a5a59a5a5a5a5a4678081e61f8667e661f9),
  (0x16a95556a969556aa95687e61879e607ff9f81800, 0x16a95556a969556aa95699e0407987e199f9987e1),
  (0x2956aaa95696aa9556a947e61879e607ff9f81800, 0x2956aaa95696aa9556a959e0207987e199f9987e1),
  (0x259a66659a5a66599a6581f9861e7981ffe7e0600, 0x259a66659a5a66599a65878101e61f8667e661f87),
  (0x1a65999a65a599a6659a41f9861e7981ffe7e0600, 0x1a65999a65a599a6659a478081e61f8667e661f87),
  (0x1556a96a956a9556956a807e61879e607ff9f8180, 0x1556a96a956a9556956a9e0407987e199f9987e19),
  (0x2aa956956a956aa96a95407e61879e607ff9f8180, 0x2aa956956a956aa96a955e0207987e199f9987e19),
  (0x26659a59a659a665a659801f9861e7981ffe7e060, 0x26659a59a659a665a65998101e61f8667e661f867),
  (0x199a65a659a6599a59a6401f9861e7981ffe7e060, 0x199a65a659a6599a59a658081e61f8667e661f867),
  (0x155696a96969696956968007e61879e607ff9f818, 0x155696a969696969569680407987e199f9987e19f),
  (0x2aa9695696969696a9694007e61879e607ff9f818, 0x2aa9695696969696a96940207987e199f9987e19f),
  (0x2665a59a5a5a5a5a65a58001f9861e7981ffe7e06, 0x2665a59a5a5a5a5a65a58101e61f8667e661f8679),
  (0x199a5a65a5a5a5a59a5a4001f9861e7981ffe7e06, 0x199a5a65a5a5a5a59a5a4081e61f8667e661f8679),
  (0x15556a96a956aa95695698007e61879e607ff9f80, 0x15556a96a956aa9569568407987e199f9987e19e1),
  (0x2aaa956956a9556a96a958007e61879e607ff9f80, 0x2aaa956956a9556a96a94207987e199f9987e19e1),
  (0x266659a59a6599a65a6586001f9861e7981ffe7e0, 0x266659a59a6599a65a65901e61f8667e661f86781),
  (0x1999a65a659a6659a59a46001f9861e7981ffe7e0, 0x1999a65a659a6659a59a481e61f8667e661f86781),
  (0x200000000000000000000, 0x3fffffffffffffffffffe00000000000000000000),
  (0x3f0cf03ccc0ccf03cc3f5555555554b5555555554, 0x3cfff033cf0c33f000c0f555555554b5555555554),
  (0x3f0cf03ccc0ccf03cc3f8aaaaaaaab4aaaaaaaaaa, 0x3cfff033cf0c33f000c0eaaaaaaaab4aaaaaaaaaa),
  (0x3c33c0f330333c0f30fdcccccccccd2cccccccccc, 0x3f3ffc0cf3c30cfc00302ccccccccd2cccccccccc),
  (0x3c33c0f330333c0f30fed333333332d3333333332, 0x3f3ffc0cf3c30cfc00303333333332d3333333332),
  (0x30cf03ccc0ccf03cc3f7cab4ab554b4ab4ab55554, 0xfcfff033cf0c33f000c2ab4ab554b4ab4ab55554),
  (0x30cf03ccc0ccf03cc3fbd54b54aab4b54b54aaaaa, 0xfcfff033cf0c33f000c354b54aab4b54b54aaaaa),
  (0x33c0f330333c0f30fdfd32d32ccd2d32d32ccccc, 0x3f3ffc0cf3c30cfc003332d32ccd2d32d32ccccc),
  (0x33c0f330333c0f30fefccd2cd332d2cd2cd33332, 0x3f3ffc0cf3c30cfc0032cd2cd332d2cd2cd33332),
  (0xcf03ccc0ccf03cc3f7f0b4ab4b4b54b4ab4b5554, 0xfcfff033cf0c33f000eb4ab4b4b54b4ab4b5554),
  (0xcf03ccc0ccf03cc3fbf14b54b4b4ab4b54b4aaaa, 0xfcfff033cf0c33f000f4b54b4b4ab4b54b4aaaa),
  (0x33c0f330333c0f30fdfc12d32d2d2cd2d32d2cccc, 0x303f3ffc0cf3c30cfc0032d32d2d2cd2d32d2cccc),
  (0x33c0f330333c0f30fefc0d2cd2d2d32d2cd2d3332, 0x303f3ffc0cf3c30cfc002d2cd2d2d32d2cd2d3332),
  (0xf03ccc0ccf03cc3f7f0d4ab4aab5554ab4ab5554, 0xc0fcfff033cf0c33f0034ab4aab5554ab4ab5554),
  (0xf03ccc0ccf03cc3fbf0cb54b554aaab54b54aaaa, 0xc0fcfff033cf0c33f002b54b554aaab54b54aaaa),
  (0x3c0f330333c0f30fdfc30d32d332cccd32d32cccc, 0x303f3ffc0cf3c30cfc02d32d332cccd32d32cccc),
  (0x3c0f330333c0f30fefc312cd2ccd3332cd2cd3332, 0x303f3ffc0cf3c30cfc032cd2ccd3332cd2cd3332),
  (0x303ccc0ccf03cc3f7f0ccab554aab54ab5554ab54, 0xc0fcfff033cf0c33f02ab554aab54ab5554ab54),
  (0x303ccc0ccf03cc3fbf0cd54aab554ab54aaab54aa, 0xc0fcfff033cf0c33f0354aab554ab54aaab54aa),
  (0xf330333c0f30fdfc33d32ccd332cd32cccd32cc, 0x303f3ffc0cf3c30cfc332ccd332cd32cccd32cc),
  (0xf330333c0f30fefc33ccd332ccd32cd3332cd32, 0x303f3ffc0cf3c30cfc2cd332ccd32cd3332cd32),
  (0x3ccc0ccf03cc3f7f0cf0b4b4b4b4b4b4b554b4b4, 0xc0fcfff033cf0c33f2b4b4b4b4b4b4b554b4b4),
  (0x3ccc0ccf03cc3fbf0cf14b4b4b4b4b4b4aab4b4a, 0xc0fcfff033cf0c33f34b4b4b4b4b4b4aab4b4a),
  (0xf330333c0f30fdfc33c12d2d2d2d2d2d2ccd2d2c, 0x303f3ffc0cf3c30cff2d2d2d2d2d2d2ccd2d2c),
  (0xf330333c0f30fefc33c0d2d2d2d2d2d2d332d2d2, 0x303f3ffc0cf3c30cfed2d2d2d2d2d2d332d2d2),
  (0x3ccc0ccf03cc3f7f0cf014aab554ab54ab5554ab4, 0x3000c0fcfff033cf0c33f4aab554ab54ab5554ab4),
  (0x3ccc0ccf03cc3fbf0cf00b554aab54ab54aaab54a, 0x3000c0fcfff033cf0c33eb554aab54ab54aaab54a),
  (0x3330333c0f30fdfc33c0cd332ccd32cd32cccd32c, 0x3c00303f3ffc0cf3c30ced332ccd32cd32cccd32c),
  (0x3330333c0f30fefc33c0d2ccd332cd32cd3332cd2, 0x3c00303f3ffc0cf3c30cf2ccd332cd32cd3332cd2),
  (0xcc0ccf03cc3f7f0cf03d54aab4ab55554ab4ab54, 0x3f000c0fcfff033cf0c3354aab4ab55554ab4ab54),
  (0xcc0ccf03cc3fbf0cf03cab554b54aaaab54b54aa, 0x3f000c0fcfff033cf0c32ab554b54aaaab54b54aa),
  (0x330333c0f30fdfc33c0f0cd332d32ccccd32d32cc, 0xfc00303f3ffc0cf3c30ecd332d32ccccd32d32cc),
  (0x330333c0f30fefc33c0f132ccd2cd33332cd2cd32, 0xfc00303f3ffc0cf3c30f32ccd2cd33332cd2cd32),
  (0xc0ccf03cc3f7f0cf03cd4b4b4ab4b5554b4ab4b4, 0x33f000c0fcfff033cf0c34b4b4ab4b5554b4ab4b4),
  (0xc0ccf03cc3fbf0cf03ccb4b4b54b4aaab4b54b4a, 0x33f000c0fcfff033cf0c2b4b4b54b4aaab4b54b4a),
  (0x30333c0f30fdfc33c0f30d2d2d32d2cccd2d32d2c, 0xcfc00303f3ffc0cf3c32d2d2d32d2cccd2d32d2c),
  (0x30333c0f30fefc33c0f312d2d2cd2d3332d2cd2d2, 0xcfc00303f3ffc0cf3c332d2d2cd2d3332d2cd2d2),
  (0xccf03cc3f7f0cf03cccb554ab4ab55554ab4ab4, 0x33f000c0fcfff033cf0eb554ab4ab55554ab4ab4),
  (0xccf03cc3fbf0cf03ccd4aab54b54aaaab54b54a, 0x33f000c0fcfff033cf0f4aab54b54aaaab54b54a),
  (0x333c0f30fdfc33c0f3312ccd32d32ccccd32d32c, 0x30cfc00303f3ffc0cf3c32ccd32d32ccccd32d32c),
  (0x333c0f30fefc33c0f330d332cd2cd33332cd2cd2, 0x30cfc00303f3ffc0cf3c2d332cd2cd33332cd2cd2),
  (0xccf03cc3f7f0cf03ccc0aaaaaaaaab555555554a, 0xc33f000c0fcfff033cf2aaaaaaaaab555555554a),
  (0xccf03cc3fbf0cf03ccc15555555554aaaaaaaab4, 0xc33f000c0fcfff033cf35555555554aaaaaaaab4),
  (0x333c0f30fdfc33c0f33013333333332ccccccccd2, 0x30cfc00303f3ffc0cf3f3333333332ccccccccd2),
  (0x333c0f30fefc33c0f3300cccccccccd333333332c, 0x30cfc00303f3ffc0cf3ecccccccccd333333332c),
  (0xcf03cc3f7f0cf03ccc0d54b54aaaaaab4ab554b4, 0x30c33f000c0fcfff033cf54b54aaaaaab4ab554b4),
  (0xcf03cc3fbf0cf03ccc0cab4ab5555554b54aab4a, 0x30c33f000c0fcfff033ceab4ab5555554b54aab4a),
  (0x33c0f30fdfc33c0f33030cd2cd3333332d32ccd2c, 0x3c30cfc00303f3ffc0cf2cd2cd3333332d32ccd2c),
  (0x33c0f30fefc33c0f3303132d32ccccccd2cd332d2, 0x3c30cfc00303f3ffc0cf332d32ccccccd2cd332d2),
  (0xf03cc3f7f0cf03ccc0cd4b54b4aaaab4ab4b4b54, 0xf0c33f000c0fcfff033f4b54b4aaaab4ab4b4b54),
  (0xf03cc3fbf0cf03ccc0ccb4ab4b55554b54b4b4aa, 0xf0c33f000c0fcfff033eb4ab4b55554b54b4b4aa),
  (0x3c0f30fdfc33c0f330330d2cd2d33332d32d2d2cc, 0x33c30cfc00303f3ffc0ced2cd2d33332d32d2d2cc),
  (0x3c0f30fefc33c0f3303312d32d2ccccd2cd2d2d32, 0x33c30cfc00303f3ffc0cf2d32d2ccccd2cd2d2d32),
  (0x303cc3f7f0cf03ccc0cccb54b54aaab4ab4aab554, 0x3cf0c33f000c0fcfff032b54b54aaab4ab4aab554),
  (0x303cc3fbf0cf03ccc0ccd4ab4ab5554b54b554aaa, 0x3cf0c33f000c0fcfff0334ab4ab5554b54b554aaa),
  (0xf30fdfc33c0f330333d2cd2cd3332d32d332ccc, 0xf3c30cfc00303f3ffc0f2cd2cd3332d32d332ccc),
  (0xf30fefc33c0f330333cd32d32cccd2cd2ccd332, 0xf3c30cfc00303f3ffc0ed32d32cccd2cd2ccd332),
  (0x3cc3f7f0cf03ccc0ccf154aaab54aaab554aab54, 0x33cf0c33f000c0fcfff0354aaab54aaab554aab54),
  (0x3cc3fbf0cf03ccc0ccf0ab5554ab5554aab554aa, 0x33cf0c33f000c0fcfff02ab5554ab5554aab554aa),
  (0xf30fdfc33c0f330333c0cd3332cd3332ccd332cc, 0xcf3c30cfc00303f3ffc2cd3332cd3332ccd332cc),
  (0xf30fefc33c0f330333c132cccd32cccd332ccd32, 0xcf3c30cfc00303f3ffc332cccd32cccd332ccd32),
  (0x3cc3f7f0cf03ccc0ccf014b4aab4b4ab4b4b4b4b4, 0x33cf0c33f000c0fcfff34b4aab4b4ab4b4b4b4b4),
  (0x3cc3fbf0cf03ccc0ccf00b4b554b4b54b4b4b4b4a, 0x33cf0c33f000c0fcfff2b4b554b4b54b4b4b4b4a),
  (0x330fdfc33c0f330333c0cd2d332d2d32d2d2d2d2c, 0xcf3c30cfc00303f3ffed2d332d2d32d2d2d2d2c),
  (0x330fefc33c0f330333c0d2d2ccd2d2cd2d2d2d2d2, 0xcf3c30cfc00303f3fff2d2ccd2d2cd2d2d2d2d2),
  (0xc3f7f0cf03ccc0ccf03cb54aaab54b4aab554ab4, 0x3033cf0c33f000c0fcffeb54aaab54b4aab554ab4),
  (0xc3fbf0cf03ccc0ccf03d4ab5554ab4b554aab54a, 0x3033cf0c33f000c0fcfff4ab5554ab4b554aab54a),
  (0x30fdfc33c0f330333c0f12cd3332cd2d332ccd32c, 0x3c0cf3c30cfc00303f3ff2cd3332cd2d332ccd32c),
  (0x30fefc33c0f330333c0f0d32cccd32d2ccd332cd2, 0x3c0cf3c30cfc00303f3fed32cccd32d2ccd332cd2),
  (0x3f7f0cf03ccc0ccf03ccaab54b54ab54aab4ab54, 0x3f033cf0c33f000c0fcfeaab54b54ab54aab4ab54),
  (0x3fbf0cf03ccc0ccf03cd554ab4ab54ab554b54aa, 0x3f033cf0c33f000c0fcff554ab4ab54ab554b54aa),
  (0xfdfc33c0f330333c0f31332cd2cd32cd332d32cc, 0x3fc0cf3c30cfc00303f3f332cd2cd32cd332d32cc),
  (0xfefc33c0f330333c0f30ccd32d32cd32ccd2cd32, 0x3fc0cf3c30cfc00303f3eccd32d32cd32ccd2cd32),
  (0x3f7f0cf03ccc0ccf03cc0aab4b54b4b4b4b4ab4b4, 0x3ff033cf0c33f000c0fceaab4b54b4b4b4b4ab4b4),
  (0x3fbf0cf03ccc0ccf03cc1554b4ab4b4b4b4b54b4a, 0x3ff033cf0c33f000c0fcf554b4ab4b4b4b4b54b4a),
  (0x3dfc33c0f330333c0f30d332d2cd2d2d2d2d32d2c, 0x3ffc0cf3c30cfc00303f3332d2cd2d2d2d2d32d2c),
  (0x3efc33c0f330333c0f30cccd2d32d2d2d2d2cd2d2, 0x3ffc0cf3c30cfc00303f2ccd2d32d2d2d2d2cd2d2),
  (0x37f0cf03ccc0ccf03cc3caaab54b54ab554ab4ab4, 0xfff033cf0c33f000c0feaaab54b54ab554ab4ab4),
  (0x3bf0cf03ccc0ccf03cc3d5554ab4ab54aab54b54a, 0xfff033cf0c33f000c0ff5554ab4ab54aab54b54a),
  (0x1fc33c0f330333c0f30fd3332cd2cd32ccd32d32c, 0x33ffc0cf3c30cfc00303f3332cd2cd32ccd32d32c),
  (0x2fc33c0f330333c0f30fccccd32d32cd332cd2cd2, 0x33ffc0cf3c30cfc00303ecccd32d32cd332cd2cd2)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 162 p q



-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 162) ∧
    (rows.map (sp 162) = S) ∧
    (heads R (S.drop 0) 42 = true) ∧
    (heads R (S.drop 42) 71 = true) ∧
    (heads R (S.drop 113) 49 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 162 := certs.1

theorem S_eq : rows.map (sp 162) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 42 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 42) 71 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 113) 49 = true := certs.2.2.2.2

theorem S_len : S.length = 162 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 162 S[i] S[k] = true := by
  have hi' : i < 162 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 42) ∨ (42 ≤ i ∧ i < 113) ∨ (113 ≤ i ∧ i < 162) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 42 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 71 42 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 49 113 chunk2 i k hi hk (by omega) (by omega) hik

/-- `BH(162, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 162) 4 M :=
  of_rows 162 (by norm_num) rows S rows_len S_eq pairs

end WT162


namespace WT178
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x0, 0x1fffffffffffffffffffffe),
  (0x2aaaaaaaaaaaaaaaaaaaaa586781e18019ff9e1f86798, 0x2aaaaaaaaaaaaaaaaaaaaa5f867e01819f981807e61fd),
  (0x1555555555555555555555986781e18019ff9e1f86798, 0x15555555555555555555559f867e01819f981807e61fb),
  (0x25996a6aa566a5565699a68619e07860067fe787e19e6, 0x25996a6aa566a5565699a69e19f806067e60601f987f7),
  (0x1a6695955a995aa9a966594619e07860067fe787e19e6, 0x1a6695955a995aa9a966595e19f806067e60601f987ef),
  (0x29665a9aa959a95595a6699986781e18019ff9e1f8678, 0x29665a9aa959a95595a6699867e01819f981807e61fdf),
  (0x1699a56556a656aa6a59965986781e18019ff9e1f8678, 0x1699a56556a656aa6a59965867e01819f981807e61fbf),
  (0x1a5996a6aa566a5565699a86619e07860067fe787e19e, 0x1a5996a6aa566a5565699a819f806067e60601f987f7f),
  (0x25a6695955a995aa9a966546619e07860067fe787e19e, 0x25a6695955a995aa9a9665419f806067e60601f987eff),
  (0x269665a9aa959a95595a6699986781e18019ff9e1f866, 0x269665a9aa959a95595a66867e01819f981807e61fdf9),
  (0x19699a56556a656aa6a59959986781e18019ff9e1f866, 0x19699a56556a656aa6a599467e01819f981807e61fbf9),
  (0x29a5996a6aa566a55656999e6619e07860067fe787e18, 0x29a5996a6aa566a556569999f806067e60601f987f7e1),
  (0x165a6695955a995aa9a9665e6619e07860067fe787e18, 0x165a6695955a995aa9a96659f806067e60601f987efe1),
  (0x1a69665a9aa959a95595a6879986781e18019ff9e1f86, 0x1a69665a9aa959a95595a687e01819f981807e61fdf87),
  (0x259699a56556a656aa6a59479986781e18019ff9e1f86, 0x259699a56556a656aa6a5947e01819f981807e61fbf87),
  (0x269a5996a6aa566a55656999e6619e07860067fe787e0, 0x269a5996a6aa566a5565699f806067e60601f987f7e19),
  (0x1965a6695955a995aa9a9659e6619e07860067fe787e0, 0x1965a6695955a995aa9a965f806067e60601f987efe19),
  (0x19a69665a9aa959a95595a8679986781e18019ff9e1f8, 0x19a69665a9aa959a95595a9e01819f981807e61fdf867),
  (0x2659699a56556a656aa6a54679986781e18019ff9e1f8, 0x2659699a56556a656aa6a55e01819f981807e61fbf867),
  (0x2669a5996a6aa566a55656819e6619e07860067fe787e, 0x2669a5996a6aa566a556569806067e60601f987f7e19f),
  (0x19965a6695955a995aa9a9419e6619e07860067fe787e, 0x19965a6695955a995aa9a95806067e60601f987efe19f),
  (0x299a69665a9aa959a9559598679986781e18019ff9e1e, 0x299a69665a9aa959a95595801819f981807e61fdf867f),
  (0x16659699a56556a656aa6a58679986781e18019ff9e1e, 0x16659699a56556a656aa6a401819f981807e61fbf867f),
  (0x1a669a5996a6aa566a55659e19e6619e07860067fe786, 0x1a669a5996a6aa566a5565806067e60601f987f7e19f9),
  (0x259965a6695955a995aa9a5e19e6619e07860067fe786, 0x259965a6695955a995aa9a406067e60601f987efe19f9),
  (0x1699a69665a9aa959a95599f8679986781e18019ff9e0, 0x1699a69665a9aa959a955981819f981807e61fdf867e1),
  (0x296659699a56556a656aa65f8679986781e18019ff9e0, 0x296659699a56556a656aa641819f981807e61fbf867e1),
  (0x15a669a5996a6aa566a55687e19e6619e07860067fe78, 0x15a669a5996a6aa566a55686067e60601f987f7e19f81),
  (0x2a59965a6695955a995aa947e19e6619e07860067fe78, 0x2a59965a6695955a995aa946067e60601f987efe19f81),
  (0x25699a69665a9aa959a95581f8679986781e18019ff9e, 0x25699a69665a9aa959a9559819f981807e61fdf867e01),
  (0x1a96659699a56556a656aa41f8679986781e18019ff9e, 0x1a96659699a56556a656aa5819f981807e61fbf867e01),
  (0x195a669a5996a6aa566a55987e19e6619e07860067fe6, 0x195a669a5996a6aa566a558067e60601f987f7e19f807),
  (0x26a59965a6695955a995aa587e19e6619e07860067fe6, 0x26a59965a6695955a995aa4067e60601f987efe19f807),
  (0x165699a69665a9aa959a959e1f8679986781e18019ff8, 0x165699a69665a9aa959a95819f981807e61fdf867e019),
  (0x29a96659699a56556a656a5e1f8679986781e18019ff8, 0x29a96659699a56556a656a419f981807e61fbf867e019),
  (0x1595a669a5996a6aa566a58787e19e6619e07860067fe, 0x1595a669a5996a6aa566a5867e60601f987f7e19f8061),
  (0x2a6a59965a6695955a995a4787e19e6619e07860067fe, 0x2a6a59965a6695955a995a467e60601f987efe19f8061),
  (0x1565699a69665a9aa959a999e1f8679986781e18019fe, 0x1565699a69665a9aa959a999f981807e61fdf867e0181),
  (0x2a9a96659699a56556a65659e1f8679986781e18019fe, 0x2a9a96659699a56556a65659f981807e61fbf867e0181),
  (0x15595a669a5996a6aa566a9e787e19e6619e07860067e, 0x15595a669a5996a6aa566a87e60601f987f7e19f80607),
  (0x2aa6a59965a6695955a9955e787e19e6619e07860067e, 0x2aa6a59965a6695955a99547e60601f987efe19f80607),
  (0x25565699a69665a9aa959a9f9e1f8679986781e18019e, 0x25565699a69665a9aa959a9f981807e61fdf867e01819),
  (0x1aa9a96659699a56556a655f9e1f8679986781e18019e, 0x1aa9a96659699a56556a655f981807e61fbf867e01819),
  (0x295595a669a5996a6aa5669fe787e19e6619e07860066, 0x295595a669a5996a6aa5669e60601f987f7e19f806067),
  (0x16aa6a59965a6695955a995fe787e19e6619e07860066, 0x16aa6a59965a6695955a995e60601f987efe19f806067),
  (0x2a5565699a69665a9aa9599ff9e1f8679986781e18018, 0x2a5565699a69665a9aa9599981807e61fdf867e01819f),
  (0x15aa9a96659699a56556a65ff9e1f8679986781e18018, 0x15aa9a96659699a56556a65981807e61fbf867e01819f),
  (0x1a95595a669a5996a6aa5687fe787e19e6619e0786006, 0x1a95595a669a5996a6aa56860601f987f7e19f806067f),
  (0x256aa6a59965a6695955a947fe787e19e6619e0786006, 0x256aa6a59965a6695955a9460601f987efe19f806067f),
  (0x26a5565699a69665a9aa9599ff9e1f8679986781e1800, 0x26a5565699a69665a9aa95981807e61fdf867e01819f9),
  (0x195aa9a96659699a56556a59ff9e1f8679986781e1800, 0x195aa9a96659699a56556a581807e61fbf867e01819f9),
  (0x19a95595a669a5996a6aa5867fe787e19e6619e078600, 0x19a95595a669a5996a6aa580601f987f7e19f806067e7),
  (0x2656aa6a59965a6695955a467fe787e19e6619e078600, 0x2656aa6a59965a6695955a40601f987efe19f806067e7),
  (0x166a5565699a69665a9aa9819ff9e1f8679986781e180, 0x166a5565699a69665a9aa981807e61fdf867e01819f99),
  (0x2995aa9a96659699a56556419ff9e1f8679986781e180, 0x2995aa9a96659699a5655641807e61fbf867e01819f99),
  (0x159a95595a669a5996a6aa8067fe787e19e6619e07860, 0x159a95595a669a5996a6aa8601f987f7e19f806067e61),
  (0x2a656aa6a59965a66959554067fe787e19e6619e07860, 0x2a656aa6a59965a66959554601f987efe19f806067e61),
  (0x2566a5565699a69665a9aa8019ff9e1f8679986781e18, 0x2566a5565699a69665a9aa9807e61fdf867e01819f981),
  (0x1a995aa9a96659699a56554019ff9e1f8679986781e18, 0x1a995aa9a96659699a56555807e61fbf867e01819f981),
  (0x2959a95595a669a5996a6a80067fe787e19e6619e0786, 0x2959a95595a669a5996a6a801f987f7e19f806067e607),
  (0x16a656aa6a59965a66959540067fe787e19e6619e0786, 0x16a656aa6a59965a669595401f987efe19f806067e607),
  (0x2a566a5565699a69665a9a98019ff9e1f8679986781e0, 0x2a566a5565699a69665a9a807e61fdf867e01819f9819),
  (0x15a995aa9a96659699a56558019ff9e1f8679986781e0, 0x15a995aa9a96659699a565407e61fbf867e01819f9819),
  (0x2a959a95595a669a5996a6860067fe787e19e6619e078, 0x2a959a95595a669a5996a681f987f7e19f806067e6061),
  (0x156a656aa6a59965a66959460067fe787e19e6619e078, 0x156a656aa6a59965a6695941f987efe19f806067e6061),
  (0x2aa566a5565699a69665a9818019ff9e1f8679986781e, 0x2aa566a5565699a69665a987e61fdf867e01819f98181),
  (0x155a995aa9a96659699a56418019ff9e1f8679986781e, 0x155a995aa9a96659699a5647e61fbf867e01819f98181),
  (0x1aa959a95595a669a5996a9860067fe787e19e6619e06, 0x1aa959a95595a669a5996a9f987f7e19f806067e60601),
  (0x2556a656aa6a59965a66955860067fe787e19e6619e06, 0x2556a656aa6a59965a66955f987efe19f806067e60601),
  (0x26aa566a5565699a69665a9e18019ff9e1f8679986780, 0x26aa566a5565699a69665a9e61fdf867e01819f981807),
  (0x1955a995aa9a96659699a55e18019ff9e1f8679986780, 0x1955a995aa9a96659699a55e61fbf867e01819f981807),
  (0x29aa959a95595a669a599687860067fe787e19e6619e0, 0x29aa959a95595a669a59969987f7e19f806067e60601f),
  (0x16556a656aa6a59965a66947860067fe787e19e6619e0, 0x16556a656aa6a59965a6695987efe19f806067e60601f),
  (0x2a6aa566a5565699a6966581e18019ff9e1f867998678, 0x2a6aa566a5565699a69665861fdf867e01819f981807f),
  (0x15955a995aa9a96659699a41e18019ff9e1f867998678, 0x15955a995aa9a96659699a461fbf867e01819f981807f),
  (0x1a9aa959a95595a669a599807860067fe787e19e6619e, 0x1a9aa959a95595a669a599987f7e19f806067e60601f9),
  (0x256556a656aa6a59965a66407860067fe787e19e6619e, 0x256556a656aa6a59965a66587efe19f806067e60601f9),
  (0x16a6aa566a5565699a6966981e18019ff9e1f86799866, 0x16a6aa566a5565699a696681fdf867e01819f981807e7),
  (0x295955a995aa9a96659699581e18019ff9e1f86799866, 0x295955a995aa9a9665969941fbf867e01819f981807e7),
  (0x25a9aa959a95595a669a599e07860067fe787e19e6618, 0x25a9aa959a95595a669a5987f7e19f806067e60601f99),
  (0x1a56556a656aa6a59965a65e07860067fe787e19e6618, 0x1a56556a656aa6a59965a647efe19f806067e60601f99),
  (0x196a6aa566a5565699a6968781e18019ff9e1f8679986, 0x196a6aa566a5565699a6969fdf867e01819f981807e61),
  (0x2695955a995aa9a96659694781e18019ff9e1f8679986, 0x2695955a995aa9a96659695fbf867e01819f981807e61),
  (0x265a9aa959a95595a669a599e07860067fe787e19e660, 0x265a9aa959a95595a669a59f7e19f806067e60601f987),
  (0x19a56556a656aa6a59965a59e07860067fe787e19e660, 0x19a56556a656aa6a59965a5efe19f806067e60601f987),
  (0x1996a6aa566a5565699a6986781e18019ff9e1f867998, 0x1996a6aa566a5565699a699df867e01819f981807e61f),
  (0x26695955a995aa9a96659646781e18019ff9e1f867998, 0x26695955a995aa9a9665965bf867e01819f981807e61f),
  (0x1665a9aa959a95595a669a819e07860067fe787e19e66, 0x1665a9aa959a95595a669a97e19f806067e60601f987f),
  (0x299a56556a656aa6a59965419e07860067fe787e19e66, 0x299a56556a656aa6a599654fe19f806067e60601f987f),
  (0x20000000000000000000000, 0x3fffffffffffffffffffffe0000000000000000000000),
  (0xf303fcfcc0cfcff033c055555555555555555555552, 0xf30fc3cffcc00c3c0f30cf5555555555555555555552),
  (0xf303fcfcc0cfcff033c08aaaaaaaaaaaaaaaaaaaaac, 0xf30fc3cffcc00c3c0f30ceaaaaaaaaaaaaaaaaaaaaac),
  (0x3cc0ff3f3033f3fc0cf0112ccb53552b352ab2b4cd34, 0x33cc3f0f3ff30030f03cc332ccb53552b352ab2b4cd34),
  (0x3cc0ff3f3033f3fc0cf020d334acaad4cad54d4b32ca, 0x33cc3f0f3ff30030f03cc32d334acaad4cad54d4b32ca),
  (0xf303fcfcc0cfcff033c0414b32d4d54acd4aacad334c, 0xcf30fc3cffcc00c3c0f30f4b32d4d54acd4aacad334c),
  (0xf303fcfcc0cfcff033c080b4cd2b2ab532b55352ccb2, 0xcf30fc3cffcc00c3c0f30eb4cd2b2ab532b55352ccb2),
  (0x3cc0ff3f3033f3fc0cf0100d2ccb53552b352ab2b4cd4, 0x333cc3f0f3ff30030f03cc2d2ccb53552b352ab2b4cd4),
  (0x3cc0ff3f3033f3fc0cf02012d334acaad4cad54d4b32a, 0x333cc3f0f3ff30030f03cc32d334acaad4cad54d4b32a),
  (0x3303fcfcc0cfcff033c040d34b32d4d54acd4aacad334, 0xccf30fc3cffcc00c3c0f3334b32d4d54acd4aacad334),
  (0x3303fcfcc0cfcff033c080ccb4cd2b2ab532b55352cca, 0xccf30fc3cffcc00c3c0f32cb4cd2b2ab532b55352cca),
  (0xc0ff3f3033f3fc0cf0103d4d2ccb53552b352ab2b4cc, 0x333cc3f0f3ff30030f03cf4d2ccb53552b352ab2b4cc),
  (0xc0ff3f3033f3fc0cf0203cb2d334acaad4cad54d4b32, 0x333cc3f0f3ff30030f03ceb2d334acaad4cad54d4b32),
  (0x303fcfcc0cfcff033c040f0d34b32d4d54acd4aacad34, 0x30ccf30fc3cffcc00c3c0f2d34b32d4d54acd4aacad34),
  (0x303fcfcc0cfcff033c080f12cb4cd2b2ab532b55352ca, 0x30ccf30fc3cffcc00c3c0f32cb4cd2b2ab532b55352ca),
  (0xff3f3033f3fc0cf0103cd34d2ccb53552b352ab2b4c, 0xc333cc3f0f3ff30030f03f34d2ccb53552b352ab2b4c),
  (0xff3f3033f3fc0cf0203cccb2d334acaad4cad54d4b2, 0xc333cc3f0f3ff30030f03ecb2d334acaad4cad54d4b2),
  (0x3fcfcc0cfcff033c040f30cd34b32d4d54acd4aacad4, 0x330ccf30fc3cffcc00c3c0ecd34b32d4d54acd4aacad4),
  (0x3fcfcc0cfcff033c080f3132cb4cd2b2ab532b55352a, 0x330ccf30fc3cffcc00c3c0f32cb4cd2b2ab532b55352a),
  (0xff3f3033f3fc0cf0103cc1334d2ccb53552b352ab2b4, 0x3cc333cc3f0f3ff30030f03334d2ccb53552b352ab2b4),
  (0xff3f3033f3fc0cf0203cc0ccb2d334acaad4cad54d4a, 0x3cc333cc3f0f3ff30030f02ccb2d334acaad4cad54d4a),
  (0x3fcfcc0cfcff033c040f3014cd34b32d4d54acd4aacac, 0xf30ccf30fc3cffcc00c3c34cd34b32d4d54acd4aacac),
  (0x3fcfcc0cfcff033c080f300b32cb4cd2b2ab532b55352, 0xf30ccf30fc3cffcc00c3c2b32cb4cd2b2ab532b55352),
  (0x3f3f3033f3fc0cf0103cc0cd334d2ccb53552b352ab2c, 0x3cc333cc3f0f3ff30030f2d334d2ccb53552b352ab2c),
  (0x3f3f3033f3fc0cf0203cc0d2ccb2d334acaad4cad54d2, 0x3cc333cc3f0f3ff30030f32ccb2d334acaad4cad54d2),
  (0x3cfcc0cfcff033c040f303cb4cd34b32d4d54acd4aacc, 0xf30ccf30fc3cffcc00c3eb4cd34b32d4d54acd4aacc),
  (0x3cfcc0cfcff033c080f303d4b32cb4cd2b2ab532b5532, 0xf30ccf30fc3cffcc00c3f4b32cb4cd2b2ab532b5532),
  (0x33f3033f3fc0cf0103cc0fcad334d2ccb53552b352ab4, 0x303cc333cc3f0f3ff30030ead334d2ccb53552b352ab4),
  (0x33f3033f3fc0cf0203cc0fd52ccb2d334acaad4cad54a, 0x303cc333cc3f0f3ff30030f52ccb2d334acaad4cad54a),
  (0xfcc0cfcff033c040f303fd2b4cd34b32d4d54acd4aac, 0x3c0f30ccf30fc3cffcc00c32b4cd34b32d4d54acd4aac),
  (0xfcc0cfcff033c080f303fcd4b32cb4cd2b2ab532b552, 0x3c0f30ccf30fc3cffcc00c2d4b32cb4cd2b2ab532b552),
  (0x3f3033f3fc0cf0103cc0ff0cad334d2ccb53552b352ac, 0xf03cc333cc3f0f3ff30032cad334d2ccb53552b352ac),
  (0x3f3033f3fc0cf0203cc0ff1352ccb2d334acaad4cad52, 0xf03cc333cc3f0f3ff30033352ccb2d334acaad4cad52),
  (0x3cc0cfcff033c040f303fccb2b4cd34b32d4d54acd4ac, 0x3c0f30ccf30fc3cffcc00eb2b4cd34b32d4d54acd4ac),
  (0x3cc0cfcff033c080f303fcd4d4b32cb4cd2b2ab532b52, 0x3c0f30ccf30fc3cffcc00f4d4b32cb4cd2b2ab532b52),
  (0x33033f3fc0cf0103cc0ff3cacad334d2ccb53552b352c, 0x30f03cc333cc3f0f3ff3002acad334d2ccb53552b352c),
  (0x33033f3fc0cf0203cc0ff3d5352ccb2d334acaad4cad2, 0x30f03cc333cc3f0f3ff30035352ccb2d334acaad4cad2),
  (0xc0cfcff033c040f303fcfcab2b4cd34b32d4d54acd4c, 0xc3c0f30ccf30fc3cffcc02ab2b4cd34b32d4d54acd4c),
  (0xc0cfcff033c080f303fcfd54d4b32cb4cd2b2ab532b2, 0xc3c0f30ccf30fc3cffcc0354d4b32cb4cd2b2ab532b2),
  (0x3033f3fc0cf0103cc0ff3f0aacad334d2ccb53552b354, 0x30f03cc333cc3f0f3ff302aacad334d2ccb53552b354),
  (0x3033f3fc0cf0203cc0ff3f155352ccb2d334acaad4caa, 0x30f03cc333cc3f0f3ff30355352ccb2d334acaad4caa),
  (0xcfcff033c040f303fcfcd2ab2b4cd34b32d4d54acd4, 0xc3c0f30ccf30fc3cffcc32ab2b4cd34b32d4d54acd4),
  (0xcfcff033c080f303fcfccd54d4b32cb4cd2b2ab532a, 0xc3c0f30ccf30fc3cffcc2d54d4b32cb4cd2b2ab532a),
  (0x33f3fc0cf0103cc0ff3f314aacad334d2ccb53552b34, 0x30f03cc333cc3f0f3ff334aacad334d2ccb53552b34),
  (0x33f3fc0cf0203cc0ff3f30b55352ccb2d334acaad4ca, 0x30f03cc333cc3f0f3ff32b55352ccb2d334acaad4ca),
  (0xcfcff033c040f303fcfcc152ab2b4cd34b32d4d54acc, 0xc3c0f30ccf30fc3cffcf52ab2b4cd34b32d4d54acc),
  (0xcfcff033c080f303fcfcc0ad54d4b32cb4cd2b2ab532, 0xc3c0f30ccf30fc3cffcead54d4b32cb4cd2b2ab532),
  (0x33f3fc0cf0103cc0ff3f300d4aacad334d2ccb53552b4, 0x30030f03cc333cc3f0f3ff2d4aacad334d2ccb53552b4),
  (0x33f3fc0cf0203cc0ff3f3012b55352ccb2d334acaad4a, 0x30030f03cc333cc3f0f3ff32b55352ccb2d334acaad4a),
  (0xfcff033c040f303fcfcc0d352ab2b4cd34b32d4d54ac, 0xc00c3c0f30ccf30fc3cfff352ab2b4cd34b32d4d54ac),
  (0xfcff033c080f303fcfcc0ccad54d4b32cb4cd2b2ab52, 0xc00c3c0f30ccf30fc3cffecad54d4b32cb4cd2b2ab52),
  (0x3f3fc0cf0103cc0ff3f3030cd4aacad334d2ccb53552c, 0x330030f03cc333cc3f0f3fecd4aacad334d2ccb53552c),
  (0x3f3fc0cf0203cc0ff3f303132b55352ccb2d334acaad2, 0x330030f03cc333cc3f0f3ff32b55352ccb2d334acaad2),
  (0x3cff033c040f303fcfcc0ccb352ab2b4cd34b32d4d54c, 0x3cc00c3c0f30ccf30fc3cfeb352ab2b4cd34b32d4d54c),
  (0x3cff033c080f303fcfcc0cd4cad54d4b32cb4cd2b2ab2, 0x3cc00c3c0f30ccf30fc3cff4cad54d4b32cb4cd2b2ab2),
  (0x33fc0cf0103cc0ff3f3033cacd4aacad334d2ccb53554, 0x3f30030f03cc333cc3f0f3eacd4aacad334d2ccb53554),
  (0x33fc0cf0203cc0ff3f3033d532b55352ccb2d334acaaa, 0x3f30030f03cc333cc3f0f3f532b55352ccb2d334acaaa),
  (0xff033c040f303fcfcc0cfd2b352ab2b4cd34b32d4d54, 0x3fcc00c3c0f30ccf30fc3cf2b352ab2b4cd34b32d4d54),
  (0xff033c080f303fcfcc0cfcd4cad54d4b32cb4cd2b2aa, 0x3fcc00c3c0f30ccf30fc3ced4cad54d4b32cb4cd2b2aa),
  (0x3fc0cf0103cc0ff3f3033f14acd4aacad334d2ccb5354, 0x3ff30030f03cc333cc3f0f34acd4aacad334d2ccb5354),
  (0x3fc0cf0203cc0ff3f3033f0b532b55352ccb2d334acaa, 0x3ff30030f03cc333cc3f0f2b532b55352ccb2d334acaa),
  (0x3f033c040f303fcfcc0cfcd52b352ab2b4cd34b32d4d4, 0xffcc00c3c0f30ccf30fc3f52b352ab2b4cd34b32d4d4),
  (0x3f033c080f303fcfcc0cfccad4cad54d4b32cb4cd2b2a, 0xffcc00c3c0f30ccf30fc3ead4cad54d4b32cb4cd2b2a),
  (0x3c0cf0103cc0ff3f3033f3d54acd4aacad334d2ccb534, 0x33ff30030f03cc333cc3f0f54acd4aacad334d2ccb534),
  (0x3c0cf0203cc0ff3f3033f3cab532b55352ccb2d334aca, 0x33ff30030f03cc333cc3f0eab532b55352ccb2d334aca),
  (0x3033c040f303fcfcc0cfcfd552b352ab2b4cd34b32d4c, 0x3cffcc00c3c0f30ccf30fc3552b352ab2b4cd34b32d4c),
  (0x3033c080f303fcfcc0cfcfcaad4cad54d4b32cb4cd2b2, 0x3cffcc00c3c0f30ccf30fc2aad4cad54d4b32cb4cd2b2),
  (0xcf0103cc0ff3f3033f3fcd54acd4aacad334d2ccb54, 0xf3ff30030f03cc333cc3f2d54acd4aacad334d2ccb54),
  (0xcf0203cc0ff3f3033f3fd2ab532b55352ccb2d334aa, 0xf3ff30030f03cc333cc3f32ab532b55352ccb2d334aa),
  (0x33c040f303fcfcc0cfcff13552b352ab2b4cd34b32d4, 0x3cffcc00c3c0f30ccf30ff3552b352ab2b4cd34b32d4),
  (0x33c080f303fcfcc0cfcff0caad4cad54d4b32cb4cd2a, 0x3cffcc00c3c0f30ccf30fecaad4cad54d4b32cb4cd2a),
  (0xcf0103cc0ff3f3033f3fc14d54acd4aacad334d2ccb4, 0x30f3ff30030f03cc333cc3f4d54acd4aacad334d2ccb4),
  (0xcf0203cc0ff3f3033f3fc0b2ab532b55352ccb2d334a, 0x30f3ff30030f03cc333cc3eb2ab532b55352ccb2d334a),
  (0x33c040f303fcfcc0cfcff0153552b352ab2b4cd34b32c, 0x3c3cffcc00c3c0f30ccf30f53552b352ab2b4cd34b32c),
  (0x33c080f303fcfcc0cfcff00acaad4cad54d4b32cb4cd2, 0x3c3cffcc00c3c0f30ccf30eacaad4cad54d4b32cb4cd2),
  (0xf0103cc0ff3f3033f3fc0cd4d54acd4aacad334d2ccc, 0x3f0f3ff30030f03cc333cc2d4d54acd4aacad334d2ccc),
  (0xf0203cc0ff3f3033f3fc0d2b2ab532b55352ccb2d332, 0x3f0f3ff30030f03cc333cc32b2ab532b55352ccb2d332),
  (0x3c040f303fcfcc0cfcff030b53552b352ab2b4cd34b34, 0xfc3cffcc00c3c0f30ccf32b53552b352ab2b4cd34b34),
  (0x3c080f303fcfcc0cfcff0314acaad4cad54d4b32cb4ca, 0xfc3cffcc00c3c0f30ccf334acaad4cad54d4b32cb4ca),
  (0x30103cc0ff3f3033f3fc0cd2d4d54acd4aacad334d2cc, 0x3f0f3ff30030f03cc333cf2d4d54acd4aacad334d2cc),
  (0x30203cc0ff3f3033f3fc0ccd2b2ab532b55352ccb2d32, 0x3f0f3ff30030f03cc333ced2b2ab532b55352ccb2d32),
  (0x40f303fcfcc0cfcff033ccb53552b352ab2b4cd34b4, 0x30fc3cffcc00c3c0f30ccf2cb53552b352ab2b4cd34b4),
  (0x80f303fcfcc0cfcff033d34acaad4cad54d4b32cb4a, 0x30fc3cffcc00c3c0f30ccf334acaad4cad54d4b32cb4a),
  (0x103cc0ff3f3033f3fc0cf132d4d54acd4aacad334d2c, 0xc3f0f3ff30030f03cc333f32d4d54acd4aacad334d2c),
  (0x203cc0ff3f3033f3fc0cf0cd2b2ab532b55352ccb2d2, 0xc3f0f3ff30030f03cc333ecd2b2ab532b55352ccb2d2),
  (0x40f303fcfcc0cfcff033c0ccb53552b352ab2b4cd34c, 0x330fc3cffcc00c3c0f30cceccb53552b352ab2b4cd34c),
  (0x80f303fcfcc0cfcff033c1334acaad4cad54d4b32cb2, 0x330fc3cffcc00c3c0f30ccf334acaad4cad54d4b32cb2),
  (0x103cc0ff3f3033f3fc0cf00b32d4d54acd4aacad334d4, 0x3cc3f0f3ff30030f03cc332b32d4d54acd4aacad334d4),
  (0x203cc0ff3f3033f3fc0cf014cd2b2ab532b55352ccb2a, 0x3cc3f0f3ff30030f03cc3334cd2b2ab532b55352ccb2a)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 178 p q



-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 178) ∧
    (rows.map (sp 178) = S) ∧
    (heads R (S.drop 0) 37 = true) ∧
    (heads R (S.drop 37) 52 = true) ∧
    (heads R (S.drop 89) 89 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 178 := certs.1

theorem S_eq : rows.map (sp 178) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 37 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 37) 52 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 89) 89 = true := certs.2.2.2.2

theorem S_len : S.length = 178 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 178 S[i] S[k] = true := by
  have hi' : i < 178 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 37) ∨ (37 ≤ i ∧ i < 89) ∨ (89 ≤ i ∧ i < 178) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 37 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 52 37 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 89 89 chunk2 i k hi hk (by omega) (by omega) hik

/-- `BH(178, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 178) 4 M :=
  of_rows 178 (by norm_num) rows S rows_len S_eq pairs

end WT178


namespace Cyc186
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 93).map (fun i => (hr 93 0x1dcd7122cfbc0f7cd123acee 92 i ||| (hr 93 0xcb4c28984f54e5c0bde6596 1 i <<< 93),
    hr 93 0xf850a57f2bedf53fa94287c 92 i ||| (hr 93 0xac27e6cef16da3dcd9f90d4 92 i <<< 93))) ++
  (List.range 93).map (fun i => (hr 93 0xac27e6cef16da3dcd9f90d4 92 i ||| (hr 93 0x107af5a80d4120ac056bd783 92 i <<< 93),
    hr 93 0xcb4c28984f54e5c0bde6596 1 i ||| (hr 93 0x2328edd3043f0832edc5311 92 i <<< 93)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 186 p q



-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 186) ∧
    (rows.map (sp 186) = S) ∧
    (heads R (S.drop 0) 35 = true) ∧
    (heads R (S.drop 35) 47 = true) ∧
    (heads R (S.drop 82) 104 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 186 := certs.1

theorem S_eq : rows.map (sp 186) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 35 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 35) 47 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 82) 104 = true := certs.2.2.2.2

theorem S_len : S.length = 186 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 186 S[i] S[k] = true := by
  have hi' : i < 186 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 35) ∨ (35 ≤ i ∧ i < 82) ∨ (82 ≤ i ∧ i < 186) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 35 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 47 35 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 104 82 chunk2 i k hi hk (by omega) (by omega) hik

/-- `BH(186, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 186) 4 M :=
  of_rows 186 (by norm_num) rows S rows_len S_eq pairs

end Cyc186


namespace WT202
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x0, 0x1ffffffffffffffffffffffffe),
  (0x2aaaaaaaaaaaaaaaaaaaaaaaa599e60187807987f879fe61998, 0x2aaaaaaaaaaaaaaaaaaaaaaaa8019e1ff8607e7e061ff879805),
  (0x1555555555555555555555555999e60187807987f879fe61998, 0x15555555555555555555555554019e1ff8607e7e061ff879803),
  (0x255a65996965a59966956aaa9866798061e01e61fe1e7f98666, 0x255a65996965a59966956aaaa806787fe181f9f8187fe1e6011),
  (0x1aa59a66969a5a66996a95556466798061e01e61fe1e7f98666, 0x1aa59a66969a5a66996a95555406787fe181f9f8187fe1e6009),
  (0x156a9665a59696659955aaaa69999e60187807987f879fe6198, 0x156a9665a59696659955aaaaa819e1ff8607e7e061ff8798041),
  (0x2a95699a5a69699a66aa555595999e60187807987f879fe6198, 0x2a95699a5a69699a66aa55555419e1ff8607e7e061ff8798021),
  (0x15a9599a965a59566656a6a9a8666798061e01e61fe1e7f9866, 0x15a9599a965a59566656a6aaa86787fe181f9f8187fe1e60101),
  (0x2a56a66569a5a6a999a9595654666798061e01e61fe1e7f9866, 0x2a56a66569a5a6a999a95955546787fe181f9f8187fe1e60081),
  (0x16a5666659696599995a96a6a99999e60187807987f879fe618, 0x16a5666659696599995a96aaa99e1ff8607e7e061ff87980401),
  (0x295a9999a6969a6666a56959559999e60187807987f879fe618, 0x295a9999a6969a6666a56955559e1ff8607e7e061ff87980201),
  (0x1a95999565a596a6656a569aa86666798061e01e61fe1e7f986, 0x1a95999565a596a6656a56aaa8787fe181f9f8187fe1e601007),
  (0x256a666a9a5a69599a95a965546666798061e01e61fe1e7f986, 0x256a666a9a5a69599a95a95554787fe181f9f8187fe1e600807),
  (0x2a55665996965a5996a9566aa999999e60187807987f879fe60, 0x2a55665996965a5996a956aaa9e1ff8607e7e061ff879804019),
  (0x15aa99a66969a5a66956a9955599999e60187807987f879fe60, 0x15aa99a66969a5a66956a95555e1ff8607e7e061ff879802019),
  (0x295699665a59696659a559aaa866666798061e01e61fe1e7f98, 0x295699665a59696659a55aaaa987fe181f9f8187fe1e6010067),
  (0x16a96699a5a69699a65aa6555466666798061e01e61fe1e7f98, 0x16a96699a5a69699a65aa5555587fe181f9f8187fe1e6008067),
  (0x19665a59696659a55aaaa655a8199999e60187807987f879fe6, 0x19665a59696659a55aaaaa55a81ff8607e7e061ff879804019f),
  (0x2699a5a69699a65aa55559aa54199999e60187807987f879fe6, 0x2699a5a69699a65aa55555aa541ff8607e7e061ff879802019f),
  (0x25996965a59966556aaa9956a9866666798061e01e61fe1e7f8, 0x25996965a59966556aaaa956a87fe181f9f8187fe1e60100679),
  (0x1a66969a5a6699aa955566a955866666798061e01e61fe1e7f8, 0x1a66969a5a6699aa955556a9547fe181f9f8187fe1e60080679),
  (0x1666a59696559995a9aa695a986199999e60187807987f879fe, 0x1666a59696559995a9aaa95a99ff8607e7e061ff879804019e1),
  (0x29995a6969aa666a565596a5646199999e60187807987f879fe, 0x29995a6969aa666a565556a565ff8607e7e061ff879802019e1),
  (0x1999965a59666656a5a9a96a599866666798061e01e61fe1e7e, 0x1999965a59666656a5aaa96a59fe181f9f8187fe1e601006787),
  (0x266669a5a69999a95a565695a59866666798061e01e61fe1e7e, 0x266669a5a69999a95a555695a5fe181f9f8187fe1e600806787),
  (0x2665596965a9995a95a6a9a959e6199999e60187807987f879e, 0x2665596965a9995a95aaa9a959f8607e7e061ff879804019e1f),
  (0x199aa6969a5666a56a595656a5e6199999e60187807987f879e, 0x199aa6969a5666a56a555656a5f8607e7e061ff879802019e1f),
  (0x199665a5969665aa559aaaa559f9866666798061e01e61fe1e6, 0x199665a5969665aa55aaaaa559e181f9f8187fe1e601006787f),
  (0x26699a5a69699a55aa65555aa5f9866666798061e01e61fe1e6, 0x26699a5a69699a55aa55555aa5e181f9f8187fe1e600806787f),
  (0x265996965a599669566aaa9569fe6199999e60187807987f878, 0x265996965a59966956aaaa95698607e7e061ff879804019e1ff),
  (0x19a66969a5a66996a995556a95fe6199999e60187807987f878, 0x19a66969a5a66996a955556a958607e7e061ff879802019e1ff),
  (0x16965a59966956aaa9956996687f9866666798061e01e61fe1e, 0x16965a59966956aaaa95699668181f9f8187fe1e601006787ff),
  (0x2969a5a66996a955566a9669947f9866666798061e01e61fe1e, 0x2969a5a66996a955556a966994181f9f8187fe1e600806787ff),
  (0x1a59696659955aaaa655aa59999fe6199999e60187807987f86, 0x1a59696659955aaaaa55aa5998607e7e061ff879804019e1ff9),
  (0x25a69699a66aa55559aa55a6659fe6199999e60187807987f86, 0x25a69699a66aa55555aa55a664607e7e061ff879802019e1ff9),
  (0x2965a59566656a6a9a56a56669e7f9866666798061e01e61fe0, 0x2965a59566656a6aaa56a5666981f9f8187fe1e601006787fe1),
  (0x169a5a6a999a959565a95a9995e7f9866666798061e01e61fe0, 0x169a5a6a999a959555a95a999581f9f8187fe1e600806787fe1),
  (0x259696599995a96a6a5a95999879fe6199999e60187807987f8, 0x259696599995a96aaa5a95999807e7e061ff879804019e1ff87),
  (0x1a6969a6666a569595a56a666479fe6199999e60187807987f8, 0x1a6969a6666a569555a56a666407e7e061ff879802019e1ff87),
  (0x165a596a6656a569aa6a5666581e7f9866666798061e01e61fe, 0x165a596a6656a56aaa6a5666581f9f8187fe1e601006787fe19),
  (0x29a5a69599a95a965595a999a41e7f9866666798061e01e61fe, 0x29a5a69599a95a955595a999a41f9f8187fe1e600806787fe19),
  (0x196965a5996a9566aaa9559969879fe6199999e60187807987e, 0x196965a5996a956aaaa95599687e7e061ff879804019e1ff861),
  (0x26969a5a66956a995556aa6695879fe6199999e60187807987e, 0x26969a5a66956a955556aa66947e7e061ff879802019e1ff861),
  (0x25a59696659a559aaaa55a6599e1e7f9866666798061e01e61e, 0x25a59696659a55aaaaa55a6599f9f8187fe1e601006787fe181),
  (0x1a5a69699a65aa65555aa59a65e1e7f9866666798061e01e61e, 0x1a5a69699a65aa55555aa59a65f9f8187fe1e600806787fe181),
  (0x1696659a55aaaa655a65996969f879fe6199999e60187807986, 0x1696659a55aaaaa55a65996969e7e061ff879804019e1ff8607),
  (0x29699a65aa55559aa59a669695f879fe6199999e60187807986, 0x29699a65aa55555aa59a669695e7e061ff879802019e1ff8607),
  (0x1a59966556aaa9956a9665a599fe1e7f9866666798061e01e60, 0x1a59966556aaaa956a9665a5999f8187fe1e601006787fe181f),
  (0x25a6699aa955566a95699a5a65fe1e7f9866666798061e01e60, 0x25a6699aa955556a95699a5a659f8187fe1e600806787fe181f),
  (0x296559995a9aa695a9599a96587f879fe6199999e6018780798, 0x296559995a9aaa95a9599a96587e061ff879804019e1ff8607f),
  (0x169aa666a565596a56a66569a47f879fe6199999e6018780798, 0x169aa666a565556a56a66569a47e061ff879802019e1ff8607f),
  (0x259666656a5a9a96a5666659681fe1e7f9866666798061e01e6, 0x259666656a5aaa96a566665969f8187fe1e601006787fe181f9),
  (0x1a69999a95a565695a9999a6941fe1e7f9866666798061e01e6, 0x1a69999a95a555695a9999a695f8187fe1e600806787fe181f9),
  (0x165a9995a95a6a9a95999565a987f879fe6199999e601878078, 0x165a9995a95aaa9a95999565a9e061ff879804019e1ff8607e7),
  (0x29a5666a56a595656a666a9a5587f879fe6199999e601878078, 0x29a5666a56a555656a666a9a55e061ff879802019e1ff8607e7),
  (0x1969665aa559aaaa556659969861fe1e7f9866666798061e01e, 0x1969665aa55aaaaa55665996998187fe1e601006787fe181f9f),
  (0x269699a55aa65555aa99a6696461fe1e7f9866666798061e01e, 0x269699a55aa55555aa99a669658187fe1e600806787fe181f9f),
  (0x25a599669566aaa95699665a59987f879fe6199999e60187806, 0x25a59966956aaaa95699665a58061ff879804019e1ff8607e7f),
  (0x1a5a66996a995556a96699a5a5987f879fe6199999e60187806, 0x1a5a66996a955556a96699a5a4061ff879802019e1ff8607e7f),
  (0x1966956aaa995699665a596969e61fe1e7f9866666798061e00, 0x1966956aaaa95699665a596968187fe1e601006787fe181f9f9),
  (0x26996a955566a96699a5a69695e61fe1e7f9866666798061e00, 0x26996a955556a96699a5a69694187fe1e600806787fe181f9f9),
  (0x259955aaaa655aa5996965a5987987f879fe6199999e6018780, 0x259955aaaaa55aa5996965a59861ff879804019e1ff8607e7e1),
  (0x1a66aa55559aa55a66969a5a647987f879fe6199999e6018780, 0x1a66aa55555aa55a66969a5a6461ff879802019e1ff8607e7e1),
  (0x166656a6a9a56a5666a59696581e61fe1e7f9866666798061e0, 0x166656a6aaa56a5666a596965987fe1e601006787fe181f9f81),
  (0x2999a959565a95a9995a6969a41e61fe1e7f9866666798061e0, 0x2999a959555a95a9995a6969a587fe1e600806787fe181f9f81),
  (0x19995a96a6a5a95999965a596807987f879fe6199999e601878, 0x19995a96aaa5a95999965a59681ff879804019e1ff8607e7e07),
  (0x2666a569595a56a66669a5a69407987f879fe6199999e601878, 0x2666a569555a56a66669a5a6941ff879802019e1ff8607e7e07),
  (0x26656a569aa6a56665596965a801e61fe1e7f9866666798061e, 0x26656a56aaa6a56665596965a87fe1e601006787fe181f9f819),
  (0x199a95a965595a999aa6969a5401e61fe1e7f9866666798061e, 0x199a95a955595a999aa6969a547fe1e600806787fe181f9f819),
  (0x1996a9566aaa95599665a59699807987f879fe6199999e60186, 0x1996a956aaaa95599665a59699ff879804019e1ff8607e7e061),
  (0x266956a995556aa6699a5a6965807987f879fe6199999e60186, 0x266956a955556aa6699a5a6965ff879802019e1ff8607e7e061),
  (0x2659a559aaaa55a65996965a59e01e61fe1e7f9866666798060, 0x2659a55aaaaa55a65996965a59fe1e601006787fe181f9f8187),
  (0x19a65aa65555aa59a66969a5a5e01e61fe1e7f9866666798060, 0x19a65aa55555aa59a66969a5a5fe1e600806787fe181f9f8187),
  (0x255aaaa655a65996965a5996687807987f879fe6199999e6018, 0x255aaaaa55a65996965a599669f879804019e1ff8607e7e061f),
  (0x1aa55559aa59a66969a5a669947807987f879fe6199999e6018, 0x1aa55555aa59a66969a5a66995f879802019e1ff8607e7e061f),
  (0x156aaa9956a9665a59696659981e01e61fe1e7f986666679806, 0x156aaaa956a9665a5969665999e1e601006787fe181f9f8187f),
  (0x2a955566a95699a5a69699a6641e01e61fe1e7f986666679806, 0x2a955556a95699a5a69699a665e1e600806787fe181f9f8187f),
  (0x15a9aa695a9599a965a595666987807987f879fe6199999e600, 0x15a9aaa95a9599a965a5956669879804019e1ff8607e7e061ff),
  (0x2a565596a56a66569a5a6a999587807987f879fe6199999e600, 0x2a565556a56a66569a5a6a9995879802019e1ff8607e7e061ff),
  (0x16a5a9a96a566665969659999861e01e61fe1e7f98666667980, 0x16a5aaa96a56666596965999981e601006787fe181f9f8187ff),
  (0x295a565695a9999a6969a6666461e01e61fe1e7f98666667980, 0x295a555695a9999a6969a666641e600806787fe181f9f8187ff),
  (0x1a95a6a9a95999565a596a6658187807987f879fe6199999e60, 0x1a95aaa9a95999565a596a665879804019e1ff8607e7e061ff9),
  (0x256a595656a666a9a5a69599a4187807987f879fe6199999e60, 0x256a555656a666a9a5a69599a479802019e1ff8607e7e061ff9),
  (0x2a559aaaa55665996965a59968061e01e61fe1e7f9866666798, 0x2a55aaaaa55665996965a59969e601006787fe181f9f8187fe1),
  (0x15aa65555aa99a66969a5a6694061e01e61fe1e7f9866666798, 0x15aa55555aa99a66969a5a6695e600806787fe181f9f8187fe1),
  (0x29566aaa95699665a5969665980187807987f879fe6199999e6, 0x2956aaaa95699665a5969665999804019e1ff8607e7e061ff87),
  (0x16a995556a96699a5a69699a640187807987f879fe6199999e6, 0x16a955556a96699a5a69699a659802019e1ff8607e7e061ff87),
  (0x2aa995699665a59696659a55a98061e01e61fe1e7f986666678, 0x2aaa95699665a59696659a55a8601006787fe181f9f8187fe1f),
  (0x15566a96699a5a69699a65aa558061e01e61fe1e7f986666678, 0x15556a96699a5a69699a65aa54600806787fe181f9f8187fe1f),
  (0x2aa655aa5996965a59966556a860187807987f879fe6199999e, 0x2aaa55aa5996965a59966556a9804019e1ff8607e7e061ff879),
  (0x1559aa55a66969a5a6699aa95460187807987f879fe6199999e, 0x1555aa55a66969a5a6699aa955802019e1ff8607e7e061ff879),
  (0x2a9a56a5666a59696559995a9998061e01e61fe1e7f98666666, 0x2aaa56a5666a59696559995a9801006787fe181f9f8187fe1e7),
  (0x1565a95a9995a6969aa666a56598061e01e61fe1e7f98666666, 0x1555a95a9995a6969aa666a56400806787fe181f9f8187fe1e7),
  (0x2a6a5a95999965a59666656a59e60187807987f879fe6199998, 0x2aaa5a95999965a59666656a5804019e1ff8607e7e061ff8799),
  (0x1595a56a66669a5a69999a95a5e60187807987f879fe6199998, 0x1555a56a66669a5a69999a95a402019e1ff8607e7e061ff8799),
  (0x29aa6a56665596965a9995a958798061e01e61fe1e7f9866666, 0x2aaa6a56665596965a9995a9581006787fe181f9f8187fe1e61),
  (0x165595a999aa6969a5666a56a4798061e01e61fe1e7f9866666, 0x155595a999aa6969a5666a56a40806787fe181f9f8187fe1e61),
  (0x26aaa95599665a5969665aa5599e60187807987f879fe619998, 0x2aaaa95599665a5969665aa5584019e1ff8607e7e061ff87981),
  (0x195556aa6699a5a69699a55aa59e60187807987f879fe619998, 0x155556aa6699a5a69699a55aa42019e1ff8607e7e061ff87981),
  (0x1aaaa55a65996965a5996695686798061e01e61fe1e7f986666, 0x2aaaa55a65996965a599669569006787fe181f9f8187fe1e601),
  (0x25555aa59a66969a5a66996a946798061e01e61fe1e7f986666, 0x15555aa59a66969a5a66996a94806787fe181f9f8187fe1e601),
  (0x20000000000000000000000000, 0x3ffffffffffffffffffffffffe0000000000000000000000000),
  (0x3fcc3c00f3f0303f3c00f0cff55555555555555555555555554, 0xcc33fcf0ff0cf00f0c033cccf5555555555555555555555552),
  (0x3fcc3c00f3f0303f3c00f0cff8aaaaaaaaaaaaaaaaaaaaaaaaa, 0xcc33fcf0ff0cf00f0c033ccceaaaaaaaaaaaaaaaaaaaaaaaac),
  (0x3f30f003cfc0c0fcf003c33fdd2ad32ccb4b2d2ccb34ab55554, 0x3330cff3c3fc33c03c300cf3332ad32ccb4b2d2ccb34ab5554c),
  (0x3f30f003cfc0c0fcf003c33fecd52cd334b4d2d334cb54aaaaa, 0x3330cff3c3fc33c03c300cf332d52cd334b4d2d334cb54aaab2),
  (0x3cc3c00f3f0303f3c00f0cff7cab54b32d2cb4b32ccaad55554, 0xccc33fcf0ff0cf00f0c033cceab54b32d2cb4b32ccaad55534),
  (0x3cc3c00f3f0303f3c00f0cffbd54ab4cd2d34b4cd33552aaaaa, 0xccc33fcf0ff0cf00f0c033ccf54ab4cd2d34b4cd33552aaaca),
  (0x330f003cfc0c0fcf003c33fdfcad4accd4b2d2cab332b535554, 0x33330cff3c3fc33c03c300cf32ad4accd4b2d2cab332b5354d4),
  (0x330f003cfc0c0fcf003c33fefd52b5332b4d2d354ccd4acaaaa, 0x33330cff3c3fc33c03c300cf3352b5332b4d2d354ccd4acab2a),
  (0xc3c00f3f0303f3c00f0cff7fcb52b3332cb4b2ccccad4b5554, 0xcccc33fcf0ff0cf00f0c033ceb52b3332cb4b2ccccad4b5354),
  (0xc3c00f3f0303f3c00f0cffbfd4ad4cccd34b4d333352b4aaaa, 0xcccc33fcf0ff0cf00f0c033cf4ad4cccd34b4d333352b4acaa),
  (0x30f003cfc0c0fcf003c33fdff0d4acccab2d2cb5332b52b5554, 0x333330cff3c3fc33c03c300cf2d4acccab2d2cb5332b52b4d54),
  (0x30f003cfc0c0fcf003c33feff12b533354d2d34accd4ad4aaaa, 0x333330cff3c3fc33c03c300cf32b533354d2d34accd4ad4b2aa),
  (0x3c00f3f0303f3c00f0cff7fcd52ab32ccb4b2d2ccb54ab5554, 0xccccc33fcf0ff0cf00f0c033f52ab32ccb4b2d2ccb54ab3554),
  (0x3c00f3f0303f3c00f0cffbfccad54cd334b4d2d334ab54aaaa, 0xccccc33fcf0ff0cf00f0c033ead54cd334b4d2d334ab54caaa),
  (0xf003cfc0c0fcf003c33fdff314ab4cb32d2cb4b32cd2ad5554, 0x3333330cff3c3fc33c03c300cf4ab4cb32d2cb4b32cd2acd554),
  (0xf003cfc0c0fcf003c33feff30b54b34cd2d34b4cd32d52aaaa, 0x3333330cff3c3fc33c03c300ceb54b34cd2d34b4cd32d532aaa),
  (0x3c00f3f0303f3c00f0cff7fcc0cb32d2cb4b32cd2ad55552ad4, 0x3cccccc33fcf0ff0cf00f0c032cb32d2cb4b32cd2ad55532ad4),
  (0x3c00f3f0303f3c00f0cffbfcc134cd2d34b4cd32d52aaaad52a, 0x3cccccc33fcf0ff0cf00f0c03334cd2d34b4cd32d52aaacd52a),
  (0x3003cfc0c0fcf003c33fdff30d2ccb4b2d2ccb32ab55554ab54, 0xf333330cff3c3fc33c03c300f2ccb4b2d2ccb32ab5554cab54),
  (0x3003cfc0c0fcf003c33feff30cd334b4d2d334cd54aaaab54aa, 0xf333330cff3c3fc33c03c300ed334b4d2d334cd54aaab354aa),
  (0xf3f0303f3c00f0cff7fcc3cb3352cb4b2acccad4d554ad4c, 0x33cccccc33fcf0ff0cf00f0c02b3352cb4b2acccad4d534ad4c),
  (0xf3f0303f3c00f0cffbfcc3d4ccad34b4d533352b2aab52b2, 0x33cccccc33fcf0ff0cf00f0c034ccad34b4d533352b2acb52b2),
  (0x3cfc0c0fcf003c33fdff30f0ccccb2d2cb3332b52d554b52c, 0xcf333330cff3c3fc33c03c302ccccb2d2cb3332b52d4d4b52c),
  (0x3cfc0c0fcf003c33feff30f133334d2d34cccd4ad2aab4ad2, 0xcf333330cff3c3fc33c03c30333334d2d34cccd4ad2b2b4ad2),
  (0xf3f0303f3c00f0cff7fcc3c1332acb4b2d4ccad4ad554d4ac, 0x33cccccc33fcf0ff0cf00f0c3332acb4b2d4ccad4ad354d4ac),
  (0xf3f0303f3c00f0cffbfcc3c0ccd534b4d2b3352b52aab2b52, 0x33cccccc33fcf0ff0cf00f0c2ccd534b4d2b3352b52cab2b52),
  (0x3cfc0c0fcf003c33fdff30f00ccb32d2cb4b32d52ad55552ac, 0xcf333330cff3c3fc33c03c32ccb32d2cb4b32d52acd5552ac),
  (0x3cfc0c0fcf003c33feff30f01334cd2d34b4cd2ad52aaaad52, 0xcf333330cff3c3fc33c03c33334cd2d34b4cd2ad532aaad52),
  (0xf3f0303f3c00f0cff7fcc3c0132ccb4b2d2ccb34ab55554ab4, 0x33cccccc33fcf0ff0cf00f0f32ccb4b2d2ccb34ab35554ab4),
  (0xf3f0303f3c00f0cffbfcc3c00cd334b4d2d334cb54aaaab54a, 0x33cccccc33fcf0ff0cf00f0ecd334b4d2d334cb54caaab54a),
  (0x3cfc0c0fcf003c33fdff30f000b4b2d2ccb34ab55554ab4cb34, 0x300cf333330cff3c3fc33c03c2b4b2d2ccb34ab5554cab4cb34),
  (0x3cfc0c0fcf003c33feff30f0014b4d2d334cb54aaaab54b34ca, 0x300cf333330cff3c3fc33c03c34b4d2d334cb54aaab354b34ca),
  (0x33f0303f3c00f0cff7fcc3c00cd2cb4b32ccaad55552ad52ccc, 0xc033cccccc33fcf0ff0cf00f2d2cb4b32ccaad55532ad52ccc),
  (0x33f0303f3c00f0cffbfcc3c00d2d34b4cd33552aaaad52ad332, 0xc033cccccc33fcf0ff0cf00f32d34b4cd33552aaacd52ad332),
  (0xfc0c0fcf003c33fdff30f003d4b2d2cab332b535552b52b334, 0x300cf333330cff3c3fc33c03f4b2d2cab332b5354d2b52b334),
  (0xfc0c0fcf003c33feff30f003cb4d2d354ccd4acaaad4ad4cca, 0x300cf333330cff3c3fc33c03eb4d2d354ccd4acab2d4ad4cca),
  (0x3f0303f3c00f0cff7fcc3c00f12cb4b2ccccad4b5552d4acccc, 0x30c033cccccc33fcf0ff0cf00f2cb4b2ccccad4b5352d4acccc),
  (0x3f0303f3c00f0cffbfcc3c00f0d34b4d333352b4aaad2b53332, 0x30c033cccccc33fcf0ff0cf00ed34b4d333352b4acad2b53332),
  (0x3c0c0fcf003c33fdff30f003ccb2d2cb5332b52b555352b332c, 0x3c300cf333330cff3c3fc33c02b2d2cb5332b52b4d5352b332c),
  (0x3c0c0fcf003c33feff30f003cd4d2d34accd4ad4aaacad4ccd2, 0x3c300cf333330cff3c3fc33c034d2d34accd4ad4b2acad4ccd2),
  (0x30303f3c00f0cff7fcc3c00f3ccb4b2d2ccb54ab55554aaccb4, 0xf0c033cccccc33fcf0ff0cf02cb4b2d2ccb54ab35554aaccb4),
  (0x30303f3c00f0cffbfcc3c00f3d34b4d2d334ab54aaaab55334a, 0xf0c033cccccc33fcf0ff0cf0334b4d2d334ab54caaab55334a),
  (0xc0fcf003c33fdff30f003cfd2d2cb4b32cd2ad55552ad32cc, 0x3c300cf333330cff3c3fc33c32d2cb4b32cd2acd5552ad32cc),
  (0xc0fcf003c33feff30f003cfcd2d34b4cd32d52aaaad52cd32, 0x3c300cf333330cff3c3fc33c2d2d34b4cd32d532aaad52cd32),
  (0x303f3c00f0cff7fcc3c00f3f0b4b32cd2ad55552ad32ccb4b4, 0xf0c033cccccc33fcf0ff0cf2b4b32cd2ad55532ad32ccb4b4),
  (0x303f3c00f0cffbfcc3c00f3f14b4cd32d52aaaad52cd334b4a, 0xf0c033cccccc33fcf0ff0cf34b4cd32d52aaacd52cd334b4a),
  (0xc0fcf003c33fdff30f003cfc0d2ccb32ab55554ab54b32d2cc, 0x3c300cf333330cff3c3fc33ed2ccb32ab5554cab54b32d2cc),
  (0xc0fcf003c33feff30f003cfc12d334cd54aaaab54ab4cd2d32, 0x3c300cf333330cff3c3fc33f2d334cd54aaab354ab4cd2d32),
  (0x303f3c00f0cff7fcc3c00f3f014b2acccad4d554ad4accd4b2c, 0x300f0c033cccccc33fcf0ff0cf4b2acccad4d534ad4accd4b2c),
  (0x303f3c00f0cffbfcc3c00f3f00b4d533352b2aab52b5332b4d2, 0x300f0c033cccccc33fcf0ff0ceb4d533352b2acb52b5332b4d2),
  (0xfcf003c33fdff30f003cfc0d2cb3332b52d554b52b3332cb4, 0x3c03c300cf333330cff3c3fc332cb3332b52d4d4b52b3332cb4),
  (0xfcf003c33feff30f003cfc0cd34cccd4ad2aab4ad4cccd34a, 0x3c03c300cf333330cff3c3fc32d34cccd4ad2b2b4ad4cccd34a),
  (0x3f3c00f0cff7fcc3c00f3f030b2d4ccad4ad554d4acccab2d4, 0xf00f0c033cccccc33fcf0ff0eb2d4ccad4ad354d4acccab2d4),
  (0x3f3c00f0cffbfcc3c00f3f0314d2b3352b52aab2b533354d2a, 0xf00f0c033cccccc33fcf0ff0f4d2b3352b52cab2b533354d2a),
  (0xfcf003c33fdff30f003cfc0c0cb4b32d52ad55552ab32ccb4c, 0x33c03c300cf333330cff3c3fc2cb4b32d52acd5552ab32ccb4c),
  (0xfcf003c33feff30f003cfc0c134b4cd2ad52aaaad54cd334b2, 0x33c03c300cf333330cff3c3fc334b4cd2ad532aaad54cd334b2),
  (0x3f3c00f0cff7fcc3c00f3f03012d2ccb34ab55554ab4cb32d2c, 0xcf00f0c033cccccc33fcf0ff32d2ccb34ab35554ab4cb32d2c),
  (0x3f3c00f0cffbfcc3c00f3f0300d2d334cb54aaaab54b34cd2d2, 0xcf00f0c033cccccc33fcf0ff2d2d334cb54caaab54b34cd2d2),
  (0x3cf003c33fdff30f003cfc0c0ccb34ab55554ab4cb32d2cb4b4, 0x33c03c300cf333330cff3c3fecb34ab5554cab4cb32d2cb4b4),
  (0x3cf003c33feff30f003cfc0c0d34cb54aaaab54b34cd2d34b4a, 0x33c03c300cf333330cff3c3ff34cb54aaab354b34cd2d34b4a),
  (0x33c00f0cff7fcc3c00f3f0303d2ccaad55552ad52ccb4b2d2cc, 0x30cf00f0c033cccccc33fcf0ff2ccaad55532ad52ccb4b2d2cc),
  (0x33c00f0cffbfcc3c00f3f0303cd33552aaaad52ad334b4d2d32, 0x30cf00f0c033cccccc33fcf0fed33552aaacd52ad334b4d2d32),
  (0xf003c33fdff30f003cfc0c0fcb332b535552b52b3352cb4b2c, 0x3c33c03c300cf333330cff3c3eb332b5354d2b52b3352cb4b2c),
  (0xf003c33feff30f003cfc0c0fd4ccd4acaaad4ad4ccad34b4d2, 0x3c33c03c300cf333330cff3c3f4ccd4acab2d4ad4ccad34b4d2),
  (0x3c00f0cff7fcc3c00f3f0303f0cccad4b5552d4accccb2d2cb4, 0x3f0cf00f0c033cccccc33fcf0ecccad4b5352d4accccb2d2cb4),
  (0x3c00f0cffbfcc3c00f3f0303f133352b4aaad2b533334d2d34a, 0x3f0cf00f0c033cccccc33fcf0f33352b4acad2b533334d2d34a),
  (0x3003c33fdff30f003cfc0c0fcd332b52b555352b332acb4b2d4, 0x3fc33c03c300cf333330cff3c3332b52b4d5352b332acb4b2d4),
  (0x3003c33feff30f003cfc0c0fccccd4ad4aaacad4ccd534b4d2a, 0x3fc33c03c300cf333330cff3c2ccd4ad4b2acad4ccd534b4d2a),
  (0xf0cff7fcc3c00f3f0303f3cccb54ab55554aaccb32d2cb4c, 0xff0cf00f0c033cccccc33fcf2ccb54ab35554aaccb32d2cb4c),
  (0xf0cffbfcc3c00f3f0303f3d334ab54aaaab55334cd2d34b2, 0xff0cf00f0c033cccccc33fcf3334ab54caaab55334cd2d34b2),
  (0x3c33fdff30f003cfc0c0fcf132cd2ad55552ad32ccb4b2d2c, 0x3fc33c03c300cf333330cff3f32cd2acd5552ad32ccb4b2d2c),
  (0x3c33feff30f003cfc0c0fcf0cd32d52aaaad52cd334b4d2d2, 0x3fc33c03c300cf333330cff3ecd32d532aaad52cd334b4d2d2),
  (0xf0cff7fcc3c00f3f0303f3c12ad55552ad32ccb4b2d2ccb34, 0x30ff0cf00f0c033cccccc33fcf2ad55532ad32ccb4b2d2ccb34),
  (0xf0cffbfcc3c00f3f0303f3c0d52aaaad52cd334b4d2d334ca, 0x30ff0cf00f0c033cccccc33fced52aaacd52cd334b4d2d334ca),
  (0x3c33fdff30f003cfc0c0fcf00ab55554ab54b32d2cb4b32ccc, 0x3c3fc33c03c300cf333330cff2ab5554cab54b32d2cb4b32ccc),
  (0x3c33feff30f003cfc0c0fcf0154aaaab54ab4cd2d34b4cd332, 0x3c3fc33c03c300cf333330cff354aaab354ab4cd2d34b4cd332),
  (0xf0cff7fcc3c00f3f0303f3c00ad4d554ad4accd4b2d2cab334, 0xf0ff0cf00f0c033cccccc33fead4d534ad4accd4b2d2cab334),
  (0xf0cffbfcc3c00f3f0303f3c0152b2aab52b5332b4d2d354cca, 0xf0ff0cf00f0c033cccccc33ff52b2acb52b5332b4d2d354cca),
  (0x3c33fdff30f003cfc0c0fcf000b52d554b52b3332cb4b2ccccc, 0x33c3fc33c03c300cf333330cfeb52d4d4b52b3332cb4b2ccccc),
  (0x3c33feff30f003cfc0c0fcf0014ad2aab4ad4cccd34b4d33332, 0x33c3fc33c03c300cf333330cff4ad2b2b4ad4cccd34b4d33332),
  (0x30cff7fcc3c00f3f0303f3c00cd4ad554d4acccab2d2cb5332c, 0x3cf0ff0cf00f0c033cccccc33ed4ad354d4acccab2d2cb5332c),
  (0x30cffbfcc3c00f3f0303f3c00d2b52aab2b533354d2d34accd2, 0x3cf0ff0cf00f0c033cccccc33f2b52cab2b533354d2d34accd2),
  (0x33fdff30f003cfc0c0fcf003d52ad55552ab32ccb4b2d2ccb4, 0x3f3c3fc33c03c300cf333330cf52acd5552ab32ccb4b2d2ccb4),
  (0x33feff30f003cfc0c0fcf003cad52aaaad54cd334b4d2d334a, 0x3f3c3fc33c03c300cf333330cead532aaad54cd334b4d2d334a),
  (0xcff7fcc3c00f3f0303f3c00f14ab55554ab4cb32d2cb4b32cc, 0x3fcf0ff0cf00f0c033cccccc334ab35554ab4cb32d2cb4b32cc),
  (0xcffbfcc3c00f3f0303f3c00f0b54aaaab54b34cd2d34b4cd32, 0x3fcf0ff0cf00f0c033cccccc32b54caaab54b34cd2d34b4cd32),
  (0x33fdff30f003cfc0c0fcf003c15554ab4cb32d2cb4b32cd2ad4, 0xff3c3fc33c03c300cf333330f554cab4cb32d2cb4b32cd2ad4),
  (0x33feff30f003cfc0c0fcf003c0aaab54b34cd2d34b4cd32d52a, 0xff3c3fc33c03c300cf333330eaab354b34cd2d34b4cd32d52a),
  (0xff7fcc3c00f3f0303f3c00f0d5552ad52ccb4b2d2ccb32ab54, 0x33fcf0ff0cf00f0c033cccccc35532ad52ccb4b2d2ccb32ab54),
  (0xffbfcc3c00f3f0303f3c00f0caaad52ad334b4d2d334cd54aa, 0x33fcf0ff0cf00f0c033cccccc2aacd52ad334b4d2d334cd54aa),
  (0x3fdff30f003cfc0c0fcf003c315552b52b3352cb4b2acccad4c, 0xcff3c3fc33c03c300cf33333354d2b52b3352cb4b2acccad4c),
  (0x3feff30f003cfc0c0fcf003c30aaad4ad4ccad34b4d533352b2, 0xcff3c3fc33c03c300cf333332ab2d4ad4ccad34b4d533352b2),
  (0x3f7fcc3c00f3f0303f3c00f0cd5552d4accccb2d2cb3332b52c, 0x33fcf0ff0cf00f0c033cccccf5352d4accccb2d2cb3332b52c),
  (0x3fbfcc3c00f3f0303f3c00f0ccaaad2b533334d2d34cccd4ad2, 0x33fcf0ff0cf00f0c033ccccceacad2b533334d2d34cccd4ad2),
  (0x3dff30f003cfc0c0fcf003c33d555352b332acb4b2d4ccad4ac, 0x30cff3c3fc33c03c300cf333334d5352b332acb4b2d4ccad4ac),
  (0x3eff30f003cfc0c0fcf003c33caaacad4ccd534b4d2b3352b52, 0x30cff3c3fc33c03c300cf33332b2acad4ccd534b4d2b3352b52),
  (0x37fcc3c00f3f0303f3c00f0cfd55554aaccb32d2cb4b32d52ac, 0xc33fcf0ff0cf00f0c033ccccf35554aaccb32d2cb4b32d52ac),
  (0x3bfcc3c00f3f0303f3c00f0cfcaaaab55334cd2d34b4cd2ad52, 0xc33fcf0ff0cf00f0c033ccccecaaab55334cd2d34b4cd2ad52),
  (0x1ff30f003cfc0c0fcf003c33fd55552ad32ccb4b2d2ccb34ab4, 0x330cff3c3fc33c03c300cf3332d5552ad32ccb4b2d2ccb34ab4),
  (0x2ff30f003cfc0c0fcf003c33fcaaaad52cd334b4d2d334cb54a, 0x330cff3c3fc33c03c300cf33332aaad52cd334b4d2d334cb54a)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 202 p q




-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 202) ∧
    (rows.map (sp 202) = S) ∧
    (heads R (S.drop 0) 32 = true) ∧
    (heads R (S.drop 32) 40 = true) ∧
    (heads R (S.drop 72) 60 = true) ∧
    (heads R (S.drop 132) 70 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 202 := certs.1

theorem S_eq : rows.map (sp 202) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 32 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 32) 40 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 72) 60 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 132) 70 = true := certs.2.2.2.2.2

theorem S_len : S.length = 202 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 202 S[i] S[k] = true := by
  have hi' : i < 202 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 72) ∨ (72 ≤ i ∧ i < 132) ∨ (132 ≤ i ∧ i < 202) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 32 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 40 32 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 60 72 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 70 132 chunk3 i k hi hk (by omega) (by omega) hik

/-- `BH(202, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 202) 4 M :=
  of_rows 202 (by norm_num) rows S rows_len S_eq pairs

end WT202


namespace Cyc206
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 103).map (fun i => (hr 103 0x4ca9a6850d1fc3f8b0a1659532 102 i ||| (hr 103 0x61970c40be3224b3b1314812b6 1 i <<< 103),
    hr 103 0x2fd46bdec8681816137bd62bf5 102 i ||| (hr 103 0xfa63bbc688cbd31163ddc65f0 102 i <<< 103))) ++
  (List.range 103).map (fun i => (hr 103 0xfa63bbc688cbd31163ddc65f0 102 i ||| (hr 103 0x502b94213797e7e9ec8429d40a 102 i <<< 103),
    hr 103 0x61970c40be3224b3b1314812b6 1 i ||| (hr 103 0x3356597af2e03c074f5e9a6acd 102 i <<< 103)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 206 p q




-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 206) ∧
    (rows.map (sp 206) = S) ∧
    (heads R (S.drop 0) 31 = true) ∧
    (heads R (S.drop 31) 38 = true) ∧
    (heads R (S.drop 69) 55 = true) ∧
    (heads R (S.drop 124) 82 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 206 := certs.1

theorem S_eq : rows.map (sp 206) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 31 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 31) 38 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 69) 55 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 124) 82 = true := certs.2.2.2.2.2

theorem S_len : S.length = 206 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 206 S[i] S[k] = true := by
  have hi' : i < 206 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 31) ∨ (31 ≤ i ∧ i < 69) ∨ (69 ≤ i ∧ i < 124) ∨ (124 ≤ i ∧ i < 206) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 31 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 38 31 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 55 69 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 82 124 chunk3 i k hi hk (by omega) (by omega) hik

/-- `BH(206, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 206) 4 M :=
  of_rows 206 (by norm_num) rows S rows_len S_eq pairs

end Cyc206


namespace Full214
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x3ffffffffffffffffffffffffff333333333333333333333333301, 0xcccccccccccccccccccccccccc9),
  (0x266666666666666666666666664000000000000000000000000018, 0x266666666666666666666666664000000000000000000000000002),
  (0x199999999999999999999999998000000000000000000000000017, 0x19999999999999999999999999800000000000000000000000000e),
  (0xccccccccccccccccccccccccce66666666666666666666666665a, 0x33333333333333333333333333199999999999999999999999999d),
  (0xcccccccccccccccccccccccccd999999999999999999999999984, 0x3333333333333333333333333314),
  (0x33333333333333333333333333266666666666666666666666664f, 0x3333333333333333333333333313),
  (0x3df53dea353508487dea086a218367835867a7bcbc83587c986e80, 0x3cc13cd3c10107477cd3c753fab906f91386c6ec6c7913ac53aa80),
  (0x3edabed51a9aa4243ed5241510c68f46b08f4f797946b0b9709d43, 0x39c239e782020e8eb9e78ea7b5724db2670d8d98d8f26718e71543),
  (0x3f4d7f4a8d4d52123f4a920aa84d1e8d215e9eb2f2cd2172e17a8f, 0x33c433cf44041d1d33cf5d0f6ae4db24ce5b1b31b1a4ce718e6a8f),
  (0x3fa6bf8566a689093f854905741a3d1a02fd3d25e5da02e5c2f54c, 0x27c827de88083a3a27deba1e95c9f609dcb636236349dca35c954c),
  (0x1fd35fe2935344849fe284a29a343a7405ba7a4bcbf4058bc5aac0, 0xfd00ffd101034744ffd347d2b93ac53b92c6c46c6d3b906f92a80),
  (0x2fe9afd169a982426fd142514d2874e84b34f4d797a84b178b15c3, 0x1fa01fba602028e8dfba68fa576718e73258d8cd8da7324db25543),
  (0x37d4f7e894d4e12137e8a1288690e9d0d629e9ef2f10d62f162b8f, 0x3f007f34c04051d1ff34d1f4ee8e718e64f1b19b1b0e64db24ea8f),
  (0x3bea7bd46a6a5090bbd45094436193e1ac13d3de5e61ac1e6c174c, 0x3e40be69c080a3a3be69e3a9dd5ca35c89e36376361c89f609d54c),
  (0x21bdf53dea353508487dea086a27835867a7bcbc83587c986e8340, 0x13cd3c10107477cd3c753fabcc6f91386c6ec6c7913ac53aab900),
  (0x10fedabed51a9aa4243ed524150f46b08f4f797946b0b9709d4683, 0x239e782020e8eb9e78ea7b579cdb2670d8d98d8f26718e7157243),
  (0x287f4d7f4a8d4d52123f4a920a9e8d215e9eb2f2cd2172e17a8d0f, 0x433cf44041d1d33cf5d0f6af3db24ce5b1b31b1a4ce718e6aa4cf),
  (0x343fa6bf8566a689093f8549057d1a02fd3d25e5da02e5c2f55a0c, 0x827de88083a3a27deba1e95e7f609dcb636236349dca35c9549cc),
  (0x1a1fd35fe2935344849fe284a2ba7405ba7a4bcbf4058bc5aaf400, 0x100ffd101034744ffd347d2b8fec53b92c6c46c6d3b906f92a9380),
  (0xd2fe9afd169a982426fd1425174e84b34f4d797a84b178b15e843, 0x201fba602028e8dfba68fa575f98e73258d8cd8da7324db2556703),
  (0x6b7d4f7e894d4e12137e8a128a9d0d629e9ef2f10d62f162b90cf, 0x7f34c04051d1ff34d1f4eebf318e64f1b19b1b0e64db24ea8e4f),
  (0x37bea7bd46a6a5090bbd4509453e1ac13d3de5e61ac1e6c17618c, 0xbe69c080a3a3be69e3a9dd7e635c89e36376361c89f609d55c8c),
  (0x2a21bdf53dea353508487dea08435867a7bcbc83587c986e836780, 0x3cd3c10107477cd3c753fabcc1391386c6ec6c7913ac53aab906c0),
  (0x1510fedabed51a9aa4243ed52406b08f4f797946b0b9709d468f43, 0x39e782020e8eb9e78ea7b579c232670d8d98d8f26718e715724d83),
  (0xaa87f4d7f4a8d4d52123f4a920d215e9eb2f2cd2172e17a8d1e8f, 0x33cf44041d1d33cf5d0f6af3c424ce5b1b31b1a4ce718e6aa4db0f),
  (0x5743fa6bf8566a689093f85491a02fd3d25e5da02e5c2f55a3d0c, 0x27de88083a3a27deba1e95e7c809dcb636236349dca35c9549f60c),
  (0x229a1fd35fe2935344849fe284b405ba7a4bcbf4058bc5aaf43a40, 0xffd101034744ffd347d2b8fd013b92c6c46c6d3b906f92a93ac40),
  (0x114d2fe9afd169a982426fd142684b34f4d797a84b178b15e874c3, 0x1fba602028e8dfba68fa575fa0273258d8cd8da7324db2556718c3),
  (0x2886b7d4f7e894d4e12137e8a110d629e9ef2f10d62f162b90e9cf, 0x3f34c04051d1ff34d1f4eebf004e64f1b19b1b0e64db24ea8e718f),
  (0x14437bea7bd46a6a5090bbd450a1ac13d3de5e61ac1e6c176193cc, 0x3e69c080a3a3be69e3a9dd7e409c89e36376361c89f609d55ca34c),
  (0x86a21bdf53dea353508487dea1867a7bcbc83587c986e83678340, 0x13c10107477cd3c753fabcc13cd386c6ec6c7913ac53aab906f900),
  (0x241510fedabed51a9aa4243ed5308f4f797946b0b9709d468f4683, 0x2782020e8eb9e78ea7b579c239e70d8d98d8f26718e715724db243),
  (0x120aa87f4d7f4a8d4d52123f4aa15e9eb2f2cd2172e17a8d1e8d0f, 0xf44041d1d33cf5d0f6af3c433ce5b1b31b1a4ce718e6aa4db24cf),
  (0x905743fa6bf8566a689093f8542fd3d25e5da02e5c2f55a3d1a0c, 0x1e88083a3a27deba1e95e7c827dcb636236349dca35c9549f609cc),
  (0x4a29a1fd35fe2935344849fe285ba7a4bcbf4058bc5aaf43a7400, 0x3d101034744ffd347d2b8fd00ff92c6c46c6d3b906f92a93ac5380),
  (0x2514d2fe9afd169a982426fd14b34f4d797a84b178b15e874e843, 0x3a602028e8dfba68fa575fa01fb258d8cd8da7324db2556718e703),
  (0x212886b7d4f7e894d4e12137e89629e9ef2f10d62f162b90e9d0cf, 0x34c04051d1ff34d1f4eebf007f24f1b19b1b0e64db24ea8e718e4f),
  (0x1094437bea7bd46a6a5090bbd46c13d3de5e61ac1e6c176193e18c, 0x29c080a3a3be69e3a9dd7e40be49e36376361c89f609d55ca35c8c),
  (0x2a086a21bdf53dea353508487de7a7bcbc83587c986e8367835840, 0x10107477cd3c753fabcc13cd3c6c6ec6c7913ac53aab906f91380),
  (0x15241510fedabed51a9aa4243ecf4f797946b0b9709d468f46b083, 0x2020e8eb9e78ea7b579c239e78d8d98d8f26718e715724db26703),
  (0xa920aa87f4d7f4a8d4d52123f5e9eb2f2cd2172e17a8d1e8d214f, 0x4041d1d33cf5d0f6af3c433cf5b1b31b1a4ce718e6aa4db24ce4f),
  (0x54905743fa6bf8566a689093fbd3d25e5da02e5c2f55a3d1a02cc, 0x8083a3a27deba1e95e7c827deb636236349dca35c9549f609dc8c),
  (0x2284a29a1fd35fe2935344849ffa7a4bcbf4058bc5aaf43a740580, 0x101034744ffd347d2b8fd00ffd2c6c46c6d3b906f92a93ac53b900),
  (0x1142514d2fe9afd169a982426ff4f4d797a84b178b15e874e84b03, 0x202028e8dfba68fa575fa01fba58d8cd8da7324db2556718e73243),
  (0x28a12886b7d4f7e894d4e12137e9e9ef2f10d62f162b90e9d0d60f, 0x4051d1ff34d1f4eebf007f34f1b19b1b0e64db24ea8e718e64cf),
  (0x145094437bea7bd46a6a5090bbd3d3de5e61ac1e6c176193e1ac0c, 0x80a3a3be69e3a9dd7e40be69e36376361c89f609d55ca35c89cc),
  (0x3dea086a21bdf53dea3535084867bcbc83587c986e836783586780, 0x107477cd3c753fabcc13cd3c106ec6c7913ac53aab906f91386c0),
  (0x3ed5241510fedabed51a9aa4240f797946b0b9709d468f46b08f43, 0x20e8eb9e78ea7b579c239e7820d98d8f26718e715724db2670d83),
  (0x3f4a920aa87f4d7f4a8d4d52121eb2f2cd2172e17a8d1e8d215e8f, 0x41d1d33cf5d0f6af3c433cf441b31b1a4ce718e6aa4db24ce5b0f),
  (0x3f854905743fa6bf8566a689093d25e5da02e5c2f55a3d1a02fd0c, 0x83a3a27deba1e95e7c827de8836236349dca35c9549f609dcb60c),
  (0x1fe284a29a1fd35fe293534484ba4bcbf4058bc5aaf43a7405ba40, 0x1034744ffd347d2b8fd00ffd102c46c6d3b906f92a93ac53b92c40),
  (0x2fd142514d2fe9afd169a9824274d797a84b178b15e874e84b34c3, 0x2028e8dfba68fa575fa01fba6018cd8da7324db2556718e73258c3),
  (0x37e8a12886b7d4f7e894d4e12129ef2f10d62f162b90e9d0d629cf, 0x51d1ff34d1f4eebf007f34c0719b1b0e64db24ea8e718e64f18f),
  (0x3bd45094437bea7bd46a6a509093de5e61ac1e6c176193e1ac13cc, 0xa3a3be69e3a9dd7e40be69c0a376361c89f609d55ca35c89e34c),
  (0x87dea086a21bdf53dea3535087cbc83587c986e8367835867a780, 0x7477cd3c753fabcc13cd3c1012c6c7913ac53aab906f91386c6c0),
  (0x243ed5241510fedabed51a9aa4397946b0b9709d468f46b08f4f43, 0xe8eb9e78ea7b579c239e7820218d8f26718e715724db2670d8d83),
  (0x123f4a920aa87f4d7f4a8d4d5232f2cd2172e17a8d1e8d215e9e8f, 0x1d1d33cf5d0f6af3c433cf440431b1a4ce718e6aa4db24ce5b1b0f),
  (0x93f854905743fa6bf8566a68925e5da02e5c2f55a3d1a02fd3d0c, 0x3a3a27deba1e95e7c827de8808236349dca35c9549f609dcb6360c),
  (0x49fe284a29a1fd35fe29353448bcbf4058bc5aaf43a7405ba7a40, 0x34744ffd347d2b8fd00ffd101006c6d3b906f92a93ac53b92c6c40),
  (0x26fd142514d2fe9afd169a9825797a84b178b15e874e84b34f4c3, 0x28e8dfba68fa575fa01fba60200d8da7324db2556718e73258d8c3),
  (0x2137e8a12886b7d4f7e894d4e12f2f10d62f162b90e9d0d629e9cf, 0x11d1ff34d1f4eebf007f34c0405b1b0e64db24ea8e718e64f1b18f),
  (0x10bbd45094437bea7bd46a6a509e5e61ac1e6c176193e1ac13d3cc, 0x23a3be69e3a9dd7e40be69c080b6361c89f609d55ca35c89e3634c),
  (0x8487dea086a21bdf53dea35353c83587c986e8367835867a7bc80, 0x77cd3c753fabcc13cd3c101076c7913ac53aab906f91386c6ec40),
  (0x24243ed5241510fedabed51a9ab946b0b9709d468f46b08f4f7943, 0xeb9e78ea7b579c239e782020e98f26718e715724db2670d8d98c3),
  (0x12123f4a920aa87f4d7f4a8d4d72cd2172e17a8d1e8d215e9eb2cf, 0x1d33cf5d0f6af3c433cf44041d31a4ce718e6aa4db24ce5b1b318f),
  (0x9093f854905743fa6bf8566a6a5da02e5c2f55a3d1a02fd3d25cc, 0x3a27deba1e95e7c827de88083a2349dca35c9549f609dcb636234c),
  (0x4849fe284a29a1fd35fe293534bf4058bc5aaf43a7405ba7a4bc0, 0x344ffd347d2b8fd00ffd10103446d3b906f92a93ac53b92c6c46c0),
  (0x2426fd142514d2fe9afd169a997a84b178b15e874e84b34f4d783, 0x28dfba68fa575fa01fba602028cda7324db2556718e73258d8cd83),
  (0x212137e8a12886b7d4f7e894d4ef10d62f162b90e9d0d629e9ef0f, 0x11ff34d1f4eebf007f34c04051db0e64db24ea8e718e64f1b19b0f),
  (0x1090bbd45094437bea7bd46a6a5e61ac1e6c176193e1ac13d3de4c, 0x23be69e3a9dd7e40be69c080a3b61c89f609d55ca35c89e363760c),
  (0x3508487dea086a21bdf53dea3503587c986e8367835867a7bcbc80, 0x3cd3c753fabcc13cd3c10107477913ac53aab906f91386c6ec6c40),
  (0x1aa4243ed5241510fedabed51a86b0b9709d468f46b08f4f797943, 0x39e78ea7b579c239e782020e8eb26718e715724db2670d8d98d8c3),
  (0xd52123f4a920aa87f4d7f4a8d4d2172e17a8d1e8d215e9eb2f2cf, 0x33cf5d0f6af3c433cf44041d1d24ce718e6aa4db24ce5b1b31b18f),
  (0x2689093f854905743fa6bf85669a02e5c2f55a3d1a02fd3d25e5cc, 0x27deba1e95e7c827de88083a3a09dca35c9549f609dcb63623634c),
  (0x1344849fe284a29a1fd35fe29374058bc5aaf43a7405ba7a4bcbc0, 0xffd347d2b8fd00ffd1010347453b906f92a93ac53b92c6c46c6c0),
  (0x2982426fd142514d2fe9afd169a84b178b15e874e84b34f4d79783, 0x1fba68fa575fa01fba602028e8e7324db2556718e73258d8cd8d83),
  (0x14e12137e8a12886b7d4f7e894d0d62f162b90e9d0d629e9ef2f0f, 0x3f34d1f4eebf007f34c04051d1ce64db24ea8e718e64f1b19b1b0f),
  (0x2a5090bbd45094437bea7bd46a61ac1e6c176193e1ac13d3de5e4c, 0x3e69e3a9dd7e40be69c080a3a39c89f609d55ca35c89e36376360c),
  (0x353508487dea086a21bdf53dea187c986e8367835867a7bcbc8340, 0x13c753fabcc13cd3c10107477cd3ac53aab906f91386c6ec6c7900),
  (0x1a9aa4243ed5241510fedabed530b9709d468f46b08f4f79794683, 0x278ea7b579c239e782020e8eb9e718e715724db2670d8d98d8f243),
  (0xd4d52123f4a920aa87f4d7f4aa172e17a8d1e8d215e9eb2f2cd0f, 0xf5d0f6af3c433cf44041d1d33ce718e6aa4db24ce5b1b31b1a4cf),
  (0x26a689093f854905743fa6bf8542e5c2f55a3d1a02fd3d25e5da0c, 0x1eba1e95e7c827de88083a3a27dca35c9549f609dcb636236349cc),
  (0x135344849fe284a29a1fd35fe2858bc5aaf43a7405ba7a4bcbf400, 0x3d347d2b8fd00ffd101034744ff906f92a93ac53b92c6c46c6d380),
  (0x29a982426fd142514d2fe9afd14b178b15e874e84b34f4d797a843, 0x3a68fa575fa01fba602028e8dfb24db2556718e73258d8cd8da703),
  (0x14d4e12137e8a12886b7d4f7e8962f162b90e9d0d629e9ef2f10cf, 0x34d1f4eebf007f34c04051d1ff24db24ea8e718e64f1b19b1b0e4f),
  (0x2a6a5090bbd45094437bea7bd46c1e6c176193e1ac13d3de5e618c, 0x29e3a9dd7e40be69c080a3a3be49f609d55ca35c89e36376361c8c),
  (0x2a353508487dea086a21bdf53dfc986e8367835867a7bcbc835840, 0x753fabcc13cd3c10107477cd3ec53aab906f91386c6ec6c791380),
  (0x151a9aa4243ed5241510fedabef9709d468f46b08f4f797946b083, 0xea7b579c239e782020e8eb9e798e715724db2670d8d98d8f26703),
  (0xa8d4d52123f4a920aa87f4d7f72e17a8d1e8d215e9eb2f2cd214f, 0x1d0f6af3c433cf44041d1d33cf718e6aa4db24ce5b1b31b1a4ce4f),
  (0x566a689093f854905743fa6bfa5c2f55a3d1a02fd3d25e5da02cc, 0x3a1e95e7c827de88083a3a27dea35c9549f609dcb636236349dc8c),
  (0x22935344849fe284a29a1fd35fcbc5aaf43a7405ba7a4bcbf40580, 0x347d2b8fd00ffd101034744ffd06f92a93ac53b92c6c46c6d3b900),
  (0x1169a982426fd142514d2fe9afd78b15e874e84b34f4d797a84b03, 0x28fa575fa01fba602028e8dfba4db2556718e73258d8cd8da73243),
  (0x2894d4e12137e8a12886b7d4f7ef162b90e9d0d629e9ef2f10d60f, 0x11f4eebf007f34c04051d1ff34db24ea8e718e64f1b19b1b0e64cf),
  (0x146a6a5090bbd45094437bea7bde6c176193e1ac13d3de5e61ac0c, 0x23a9dd7e40be69c080a3a3be69f609d55ca35c89e36376361c89cc),
  (0x3dea353508487dea086a21bdf5186e8367835867a7bcbc83587c80, 0x13fabcc13cd3c10107477cd3c753aab906f91386c6ec6c7913ac40),
  (0x3ed51a9aa4243ed5241510fedab09d468f46b08f4f797946b0b943, 0x27b579c239e782020e8eb9e78ea715724db2670d8d98d8f26718c3),
  (0x3f4a8d4d52123f4a920aa87f4d617a8d1e8d215e9eb2f2cd2172cf, 0xf6af3c433cf44041d1d33cf5d0e6aa4db24ce5b1b31b1a4ce718f),
  (0x3f8566a689093f854905743fa682f55a3d1a02fd3d25e5da02e5cc, 0x1e95e7c827de88083a3a27deba1c9549f609dcb636236349dca34c),
  (0x1fe2935344849fe284a29a1fd345aaf43a7405ba7a4bcbf4058bc0, 0x3d2b8fd00ffd101034744ffd34792a93ac53b92c6c46c6d3b906c0),
  (0x2fd169a982426fd142514d2fe98b15e874e84b34f4d797a84b1783, 0x3a575fa01fba602028e8dfba68f2556718e73258d8cd8da7324d83),
  (0x37e894d4e12137e8a12886b7d4d62b90e9d0d629e9ef2f10d62f0f, 0x34eebf007f34c04051d1ff34d1e4ea8e718e64f1b19b1b0e64db0f),
  (0x3bd46a6a5090bbd45094437bea6c176193e1ac13d3de5e61ac1e4c, 0x29dd7e40be69c080a3a3be69e389d55ca35c89e36376361c89f60c),
  (0x353dea353508487dea086a21bdee8367835867a7bcbc83587c9840, 0x3abcc13cd3c10107477cd3c753eab906f91386c6ec6c7913ac5380),
  (0x1abed51a9aa4243ed5241510fedd468f46b08f4f797946b0b97083, 0x3579c239e782020e8eb9e78ea795724db2670d8d98d8f26718e703),
  (0xd7f4a8d4d52123f4a920aa87f7a8d1e8d215e9eb2f2cd2172e14f, 0x2af3c433cf44041d1d33cf5d0f6aa4db24ce5b1b31b1a4ce718e4f),
  (0x26bf8566a689093f854905743fb55a3d1a02fd3d25e5da02e5c2cc, 0x15e7c827de88083a3a27deba1e9549f609dcb636236349dca35c8c),
  (0x135fe2935344849fe284a29a1feaf43a7405ba7a4bcbf4058bc580, 0x2b8fd00ffd101034744ffd347d2a93ac53b92c6c46c6d3b906f900),
  (0x29afd169a982426fd142514d2fd5e874e84b34f4d797a84b178b03, 0x175fa01fba602028e8dfba68fa556718e73258d8cd8da7324db243),
  (0x14f7e894d4e12137e8a12886b7eb90e9d0d629e9ef2f10d62f160f, 0x2ebf007f34c04051d1ff34d1f4ea8e718e64f1b19b1b0e64db24cf),
  (0x2a7bd46a6a5090bbd45094437bd76193e1ac13d3de5e61ac1e6c0c, 0x1d7e40be69c080a3a3be69e3a9d55ca35c89e36376361c89f609cc),
  (0x3906f91386c6ec6c7913ac53aa86a3869823a3afefc6982fd81455, 0x367835867a7bcbc83587c986e820ac215cacaf7b78215f795de55),
  (0x324db2670d8d98d8f26718e7154d074d3007475fdfcd301ff02899, 0x68f46b08f4f797946b0b9709d4125412ae5655bdbc12adbeaef19),
  (0x24db24ce5b1b31b1a4ce718e6a9a0e9a204e8ebfbf9a207fa05169, 0xd1e8d215e9eb2f2cd2172e17a80b280b572b2adedc0b56df5579a),
  (0x9f609dcb636236349dca35c95741d3400dd1d3f7f7400ff40e2a5, 0x1a3d1a02fd3d25e5da02e5c2f54059407a995976f6c07ab6fa8bd6),
  (0x13ac53b92c6c46c6d3b906f92aa87a2841ba3a3efee841bec18555, 0x343a7405ba7a4bcbf4058bc5aae02ca01d6cacbb7b601d7b5d65d5),
  (0x2718e73258d8cd8da7324db25550f450c334747dfdd0c33dc30a99, 0x2874e84b34f4d797a84b178b15d016502e96567dbd902ebdaeb2d9),
  (0xe718e64f1b19b1b0e64db24eaa1a8e18628e8fbfbe1863bc61529, 0x10e9d0d629e9ef2f10d62f162b882b08176b2b1edec8175ed7795a),
  (0x1ca35c89e36376361c89f609d54351c34c11d1f7f7c34c37cc2a25, 0x2193e1ac13d3de5e61ac1e6c174415842b9595af6f442baf6bbc96),
  (0x6f91386c6ec6c7913ac53aab923869823a3afefc6982fd8144695, 0x27835867a7bcbc83587c986e835e420ac215cacaf7b78215f795d5),
  (0xdb2670d8d98d8f26718e71572474d3007475fdfcd301ff0288d19, 0xf46b08f4f797946b0b9709d46af0125412ae5655bdbc12adbead9),
  (0x1b24ce5b1b31b1a4ce718e6aa4ce9a204e8ebfbf9a207fa0515a29, 0x1e8d215e9eb2f2cd2172e17a8d1780b280b572b2adedc0b56df55a),
  (0x3609dcb636236349dca35c9549dd3400dd1d3f7f7400ff40e2b425, 0x3d1a02fd3d25e5da02e5c2f55a0bc059407a995976f6c07ab6fa96),
  (0x2c53b92c6c46c6d3b906f92a93ba2841ba3a3efee841bec1856855, 0x3a7405ba7a4bcbf4058bc5aaf425e02ca01d6cacbb7b601d7b5d55),
  (0x18e73258d8cd8da7324db255673450c334747dfdd0c33dc30a90d9, 0x34e84b34f4d797a84b178b15e872d016502e96567dbd902ebdae99),
  (0x318e64f1b19b1b0e64db24ea8e68e18628e8fbfbe1863bc61521a9, 0x29d0d629e9ef2f10d62f162b90f9482b08176b2b1edec8175ed75a),
  (0x235c89e36376361c89f609d55c91c34c11d1f7f7c34c37cc2a0365, 0x13e1ac13d3de5e61ac1e6c1761bc8415842b9595af6f442baf6b96),
  (0x391386c6ec6c7913ac53aab906c69823a3afefc6982fd81446a395, 0x35867a7bcbc83587c986e836795de420ac215cacaf7b78215f795),
  (0x32670d8d98d8f26718e715724d8d3007475fdfcd301ff0288d0759, 0x6b08f4f797946b0b9709d468f6aef0125412ae5655bdbc12adbd9),
  (0x24ce5b1b31b1a4ce718e6aa4db1a204e8ebfbf9a207fa0515a0ea9, 0xd215e9eb2f2cd2172e17a8d1eb55780b280b572b2adedc0b56dda),
  (0x9dcb636236349dca35c9549f63400dd1d3f7f7400ff40e2b41d25, 0x1a02fd3d25e5da02e5c2f55a3d3a8bc059407a995976f6c07ab6d6),
  (0x13b92c6c46c6d3b906f92a93ac6841ba3a3efee841bec185687a15, 0x3405ba7a4bcbf4058bc5aaf43a5d65e02ca01d6cacbb7b601d7b55),
  (0x273258d8cd8da7324db2556718d0c334747dfdd0c33dc30a90f459, 0x284b34f4d797a84b178b15e874eeb2d016502e96567dbd902ebd99),
  (0xe64f1b19b1b0e64db24ea8e71a18628e8fbfbe1863bc61521a8e9, 0x10d629e9ef2f10d62f162b90e9d779482b08176b2b1edec8175eda),
  (0x1c89e36376361c89f609d55ca3434c11d1f7f7c34c37cc2a0351e5, 0x21ac13d3de5e61ac1e6c176193ebbc8415842b9595af6f442baf56),
  (0x1386c6ec6c7913ac53aab906f91823a3afefc6982fd81446a38695, 0x1867a7bcbc83587c986e8367837795de420ac215cacaf7b78215d5),
  (0x270d8d98d8f26718e715724db27007475fdfcd301ff0288d074d19, 0x308f4f797946b0b9709d468f469beaef0125412ae5655bdbc12ad9),
  (0xe5b1b31b1a4ce718e6aa4db24e04e8ebfbf9a207fa0515a0e9a29, 0x215e9eb2f2cd2172e17a8d1e8d2df55780b280b572b2adedc0b55a),
  (0x1cb636236349dca35c9549f609c0dd1d3f7f7400ff40e2b41d3425, 0x2fd3d25e5da02e5c2f55a3d1a36fa8bc059407a995976f6c07a96),
  (0x392c6c46c6d3b906f92a93ac5381ba3a3efee841bec185687a2855, 0x5ba7a4bcbf4058bc5aaf43a743b5d65e02ca01d6cacbb7b601d55),
  (0x3258d8cd8da7324db2556718e70334747dfdd0c33dc30a90f450d9, 0xb34f4d797a84b178b15e874e87daeb2d016502e96567dbd902e99),
  (0x24f1b19b1b0e64db24ea8e718e4628e8fbfbe1863bc61521a8e1a9, 0x1629e9ef2f10d62f162b90e9d0ded779482b08176b2b1edec8175a),
  (0x9e36376361c89f609d55ca35c8c11d1f7f7c34c37cc2a0351c365, 0x2c13d3de5e61ac1e6c176193e1af6bbc8415842b9595af6f442b96),
  (0x6c6ec6c7913ac53aab906f913a3a3afefc6982fd81446a3869815, 0x27a7bcbc83587c986e8367835855f795de420ac215cacaf7b78215),
  (0xd8d98d8f26718e715724db26707475fdfcd301ff0288d074d3019, 0xf4f797946b0b9709d468f46b0aadbeaef0125412ae5655bdbc119),
  (0x1b1b31b1a4ce718e6aa4db24ce4e8ebfbf9a207fa0515a0e9a2069, 0x1e9eb2f2cd2172e17a8d1e8d21756df55780b280b572b2adedc09a),
  (0x3636236349dca35c9549f609dc9d1d3f7f7400ff40e2b41d3400e5, 0x3d3d25e5da02e5c2f55a3d1a02fab6fa8bc059407a995976f6c056),
  (0x2c6c46c6d3b906f92a93ac53b93a3a3efee841bec185687a284195, 0x3a7a4bcbf4058bc5aaf43a74059d7b5d65e02ca01d6cacbb7b6015),
  (0x18d8cd8da7324db2556718e73274747dfdd0c33dc30a90f450c319, 0x34f4d797a84b178b15e874e84b2ebdaeb2d016502e96567dbd9019),
  (0x31b19b1b0e64db24ea8e718e64e8e8fbfbe1863bc61521a8e18629, 0x29e9ef2f10d62f162b90e9d0d6175ed779482b08176b2b1edec81a),
  (0x236376361c89f609d55ca35c89d1d1f7f7c34c37cc2a0351c34c25, 0x13d3de5e61ac1e6c176193e1ac2baf6bbc8415842b9595af6f4416),
  (0x6ec6c7913ac53aab906f91386e3afefc6982fd81446a386982395, 0x27bcbc83587c986e83678358678215f795de420ac215cacaf7b795),
  (0xd98d8f26718e715724db2670d875fdfcd301ff0288d074d300759, 0xf797946b0b9709d468f46b08f412adbeaef0125412ae5655bdbd9),
  (0x1b31b1a4ce718e6aa4db24ce5b0ebfbf9a207fa0515a0e9a204ea9, 0x1eb2f2cd2172e17a8d1e8d215e80b56df55780b280b572b2adedda),
  (0x36236349dca35c9549f609dcb61d3f7f7400ff40e2b41d3400dd25, 0x3d25e5da02e5c2f55a3d1a02fd007ab6fa8bc059407a995976f6d6),
  (0x2c46c6d3b906f92a93ac53b92c7a3efee841bec185687a2841ba15, 0x3a4bcbf4058bc5aaf43a7405ba601d7b5d65e02ca01d6cacbb7b55),
  (0x18cd8da7324db2556718e73258f47dfdd0c33dc30a90f450c33459, 0x34d797a84b178b15e874e84b34d02ebdaeb2d016502e96567dbd99),
  (0x319b1b0e64db24ea8e718e64f1a8fbfbe1863bc61521a8e18628e9, 0x29ef2f10d62f162b90e9d0d629c8175ed779482b08176b2b1ededa),
  (0x2376361c89f609d55ca35c89e351f7f7c34c37cc2a0351c34c11e5, 0x13de5e61ac1e6c176193e1ac13c42baf6bbc8415842b9595af6f56),
  (0x2c6c7913ac53aab906f91386c6efefc6982fd81446a3869823a395, 0x3cbc83587c986e8367835867a7b78215f795de420ac215cacaf795),
  (0x18d8f26718e715724db2670d8d9fdfcd301ff0288d074d30074759, 0x397946b0b9709d468f46b08f4f5bc12adbeaef0125412ae5655bd9),
  (0x31b1a4ce718e6aa4db24ce5b1b3fbf9a207fa0515a0e9a204e8ea9, 0x32f2cd2172e17a8d1e8d215e9eadc0b56df55780b280b572b2adda),
  (0x236349dca35c9549f609dcb6363f7f7400ff40e2b41d3400dd1d25, 0x25e5da02e5c2f55a3d1a02fd3d36c07ab6fa8bc059407a995976d6),
  (0x6c6d3b906f92a93ac53b92c6c7efee841bec185687a2841ba3a15, 0xbcbf4058bc5aaf43a7405ba7a7b601d7b5d65e02ca01d6cacbb55),
  (0xd8da7324db2556718e73258d8fdfdd0c33dc30a90f450c3347459, 0x1797a84b178b15e874e84b34f4fd902ebdaeb2d016502e96567d99),
  (0x1b1b0e64db24ea8e718e64f1b1bbfbe1863bc61521a8e18628e8e9, 0x2f2f10d62f162b90e9d0d629e9dec8175ed779482b08176b2b1eda),
  (0x36361c89f609d55ca35c89e36377f7c34c37cc2a0351c34c11d1e5, 0x1e5e61ac1e6c176193e1ac13d3ef442baf6bbc8415842b9595af56),
  (0x2c7913ac53aab906f91386c6ec6fc6982fd81446a3869823a3afd5, 0x3c83587c986e8367835867a7bcb7b78215f795de420ac215cacad5),
  (0x18f26718e715724db2670d8d98dfcd301ff0288d074d3007475fd9, 0x3946b0b9709d468f46b08f4f795bdbc12adbeaef0125412ae56559),
  (0x31a4ce718e6aa4db24ce5b1b31bf9a207fa0515a0e9a204e8ebfa9, 0x32cd2172e17a8d1e8d215e9eb2ededc0b56df55780b280b572b29a),
  (0x2349dca35c9549f609dcb636237f7400ff40e2b41d3400dd1d3f65, 0x25da02e5c2f55a3d1a02fd3d25f6f6c07ab6fa8bc059407a995956),
  (0x6d3b906f92a93ac53b92c6c46fee841bec185687a2841ba3a3ed5, 0xbf4058bc5aaf43a7405ba7a4bfb7b601d7b5d65e02ca01d6cac95),
  (0xda7324db2556718e73258d8cdbdd0c33dc30a90f450c334747dd9, 0x17a84b178b15e874e84b34f4d7bdbd902ebdaeb2d016502e965659),
  (0x1b0e64db24ea8e718e64f1b19b3be1863bc61521a8e18628e8fbe9, 0x2f10d62f162b90e9d0d629e9ef1edec8175ed779482b08176b2b1a),
  (0x361c89f609d55ca35c89e3637637c34c37cc2a0351c34c11d1f7e5, 0x1e61ac1e6c176193e1ac13d3de6f6f442baf6bbc8415842b959596),
  (0x3913ac53aab906f91386c6ec6c46982fd81446a3869823a3afefd5, 0x3587c986e8367835867a7bcbc8af7b78215f795de420ac215cad5),
  (0x326718e715724db2670d8d98d8cd301ff0288d074d3007475fdfd9, 0x6b0b9709d468f46b08f4f7979655bdbc12adbeaef0125412ae559),
  (0x24ce718e6aa4db24ce5b1b31b19a207fa0515a0e9a204e8ebfbfa9, 0xd2172e17a8d1e8d215e9eb2f2f2adedc0b56df55780b280b5729a),
  (0x9dca35c9549f609dcb63623637400ff40e2b41d3400dd1d3f7f65, 0x1a02e5c2f55a3d1a02fd3d25e5d976f6c07ab6fa8bc059407a9956),
  (0x13b906f92a93ac53b92c6c46c6e841bec185687a2841ba3a3efed5, 0x34058bc5aaf43a7405ba7a4bcbecbb7b601d7b5d65e02ca01d6c95),
  (0x27324db2556718e73258d8cd8d90c33dc30a90f450c334747dfdd9, 0x284b178b15e874e84b34f4d797967dbd902ebdaeb2d016502e9659),
  (0xe64db24ea8e718e64f1b19b1b21863bc61521a8e18628e8fbfbe9, 0x10d62f162b90e9d0d629e9ef2f2b1edec8175ed779482b08176b1a),
  (0x1c89f609d55ca35c89e3637636034c37cc2a0351c34c11d1f7f7e5, 0x21ac1e6c176193e1ac13d3de5e55af6f442baf6bbc8415842b9596),
  (0x13ac53aab906f91386c6ec6c79182fd81446a3869823a3afefc695, 0x187c986e8367835867a7bcbc834acaf7b78215f795de420ac215d5),
  (0x2718e715724db2670d8d98d8f2701ff0288d074d3007475fdfcd19, 0x30b9709d468f46b08f4f797946a5655bdbc12adbeaef0125412ad9),
  (0xe718e6aa4db24ce5b1b31b1a4e07fa0515a0e9a204e8ebfbf9a29, 0x2172e17a8d1e8d215e9eb2f2cd32b2adedc0b56df55780b280b55a),
  (0x1ca35c9549f609dcb636236349c0ff40e2b41d3400dd1d3f7f7425, 0x2e5c2f55a3d1a02fd3d25e5da195976f6c07ab6fa8bc059407a96),
  (0x3906f92a93ac53b92c6c46c6d381bec185687a2841ba3a3efee855, 0x58bc5aaf43a7405ba7a4bcbf42cacbb7b601d7b5d65e02ca01d55),
  (0x324db2556718e73258d8cd8da7033dc30a90f450c334747dfdd0d9, 0xb178b15e874e84b34f4d797a856567dbd902ebdaeb2d016502e99),
  (0x24db24ea8e718e64f1b19b1b0e463bc61521a8e18628e8fbfbe1a9, 0x162f162b90e9d0d629e9ef2f10eb2b1edec8175ed779482b08175a),
  (0x9f609d55ca35c89e36376361c8c37cc2a0351c34c11d1f7f7c365, 0x2c1e6c176193e1ac13d3de5e619595af6f442baf6bbc8415842b96),
  (0x2c53aab906f91386c6ec6c7913afd81446a3869823a3afefc69815, 0x3c986e8367835867a7bcbc835855cacaf7b78215f795de420ac215),
  (0x18e715724db2670d8d98d8f2671ff0288d074d3007475fdfcd3019, 0x39709d468f46b08f4f797946b0aae5655bdbc12adbeaef01254119),
  (0x318e6aa4db24ce5b1b31b1a4ce7fa0515a0e9a204e8ebfbf9a2069, 0x32e17a8d1e8d215e9eb2f2cd217572b2adedc0b56df55780b2809a),
  (0x235c9549f609dcb636236349dcbf40e2b41d3400dd1d3f7f7400e5, 0x25c2f55a3d1a02fd3d25e5da02fa995976f6c07ab6fa8bc0594056),
  (0x6f92a93ac53b92c6c46c6d3b93ec185687a2841ba3a3efee84195, 0xbc5aaf43a7405ba7a4bcbf4059d6cacbb7b601d7b5d65e02ca015),
  (0xdb2556718e73258d8cd8da7327dc30a90f450c334747dfdd0c319, 0x178b15e874e84b34f4d797a84b2e96567dbd902ebdaeb2d0165019),
  (0x1b24ea8e718e64f1b19b1b0e64fbc61521a8e18628e8fbfbe18629, 0x2f162b90e9d0d629e9ef2f10d6176b2b1edec8175ed779482b081a),
  (0x3609d55ca35c89e36376361c89f7cc2a0351c34c11d1f7f7c34c25, 0x1e6c176193e1ac13d3de5e61ac2b9595af6f442baf6bbc84158416),
  (0x13aab906f91386c6ec6c7913ac581446a3869823a3afefc6982fd5, 0x186e8367835867a7bcbc83587c8215cacaf7b78215f795de420ad5),
  (0x2715724db2670d8d98d8f26718f0288d074d3007475fdfcd301fd9, 0x309d468f46b08f4f797946b0b9412ae5655bdbc12adbeaef012559),
  (0xe6aa4db24ce5b1b31b1a4ce71a0515a0e9a204e8ebfbf9a207fa9, 0x217a8d1e8d215e9eb2f2cd2172c0b572b2adedc0b56df55780b29a),
  (0x1c9549f609dcb636236349dca340e2b41d3400dd1d3f7f7400ff65, 0x2f55a3d1a02fd3d25e5da02e5c07a995976f6c07ab6fa8bc05956),
  (0x392a93ac53b92c6c46c6d3b906c185687a2841ba3a3efee841bed5, 0x5aaf43a7405ba7a4bcbf4058be01d6cacbb7b601d7b5d65e02c95),
  (0x32556718e73258d8cd8da7324d830a90f450c334747dfdd0c33dd9, 0xb15e874e84b34f4d797a84b17902e96567dbd902ebdaeb2d01659),
  (0x24ea8e718e64f1b19b1b0e64db061521a8e18628e8fbfbe1863be9, 0x162b90e9d0d629e9ef2f10d62f08176b2b1edec8175ed779482b1a),
  (0x9d55ca35c89e36376361c89f60c2a0351c34c11d1f7f7c34c37e5, 0x2c176193e1ac13d3de5e61ac1e442b9595af6f442baf6bbc841596),
  (0x2ab906f91386c6ec6c7913ac539446a3869823a3afefc6982fd815, 0x2e8367835867a7bcbc83587c984ac215cacaf7b78215f795de4215),
  (0x15724db2670d8d98d8f26718e7288d074d3007475fdfcd301ff019, 0x1d468f46b08f4f797946b0b970a5412ae5655bdbc12adbeaef0119),
  (0x2aa4db24ce5b1b31b1a4ce718e515a0e9a204e8ebfbf9a207fa069, 0x3a8d1e8d215e9eb2f2cd2172e17280b572b2adedc0b56df557809a),
  (0x1549f609dcb636236349dca35ca2b41d3400dd1d3f7f7400ff40e5, 0x355a3d1a02fd3d25e5da02e5c2d9407a995976f6c07ab6fa8bc056),
  (0x2a93ac53b92c6c46c6d3b906f905687a2841ba3a3efee841bec195, 0x2af43a7405ba7a4bcbf4058bc5aca01d6cacbb7b601d7b5d65e015),
  (0x156718e73258d8cd8da7324db24a90f450c334747dfdd0c33dc319, 0x15e874e84b34f4d797a84b178b16502e96567dbd902ebdaeb2d019),
  (0x2a8e718e64f1b19b1b0e64db24d521a8e18628e8fbfbe1863bc629, 0x2b90e9d0d629e9ef2f10d62f162b08176b2b1edec8175ed779481a),
  (0x155ca35c89e36376361c89f609ea0351c34c11d1f7f7c34c37cc25, 0x176193e1ac13d3de5e61ac1e6c15842b9595af6f442baf6bbc8416)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 214 p q




-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 214) ∧
    (rows.map (sp 214) = S) ∧
    (heads R (S.drop 0) 30 = true) ∧
    (heads R (S.drop 30) 36 = true) ∧
    (heads R (S.drop 66) 48 = true) ∧
    (heads R (S.drop 114) 100 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 214 := certs.1

theorem S_eq : rows.map (sp 214) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 30 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 30) 36 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 66) 48 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 114) 100 = true := certs.2.2.2.2.2

theorem S_len : S.length = 214 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 214 S[i] S[k] = true := by
  have hi' : i < 214 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 66) ∨ (66 ≤ i ∧ i < 114) ∨ (114 ≤ i ∧ i < 214) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 30 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 36 30 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 48 66 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 100 114 chunk3 i k hi hk (by omega) (by omega) hik

/-- `BH(214, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 214) 4 M :=
  of_rows 214 (by norm_num) rows S rows_len S_eq pairs

end Full214


namespace WT218
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x0, 0x1ffffffffffffffffffffffffffe),
  (0x2aaaaaaaaaaaaaaaaaaaaaaaaaa4187981987e7fe0060799f9879f8, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaa99fe78067981e007819e601e7f9d),
  (0x1555555555555555555555555558187981987e7fe0060799f9879f8, 0x15555555555555555555555555559fe78067981e007819e601e7f9b),
  (0x259a6a66a555a5a555a99a9a6598061e60661f9ff80181e67e61e7e, 0x259a6a66a555a5a555a99a9a65a87f9e019e607801e06798079fe77),
  (0x1a6595995aaa5a5aaa5665659a64061e60661f9ff80181e67e61e7e, 0x1a6595995aaa5a5aaa5665659a547f9e019e607801e06798079fe6f),
  (0x1669a99a9556969556a66a6996698187981987e7fe0060799f9879e, 0x1669a99a9556969556a66a6996a9fe78067981e007819e601e7f9d9),
  (0x299656656aa9696aa959959669958187981987e7fe0060799f9879e, 0x299656656aa9696aa95995966955fe78067981e007819e601e7f9b9),
  (0x19a6a66a555a5a555a99a9a65999e061e60661f9ff80181e67e61e6, 0x19a6a66a555a5a555a99a9a65a99f9e019e607801e06798079fe767),
  (0x26595995aaa5a5aaa5665659a665e061e60661f9ff80181e67e61e6, 0x26595995aaa5a5aaa5665659a565f9e019e607801e06798079fe6e7),
  (0x269a99a9556969556a66a6996659f8187981987e7fe0060799f9878, 0x269a99a9556969556a66a6996a59e78067981e007819e601e7f9d9f),
  (0x19656656aa9696aa9599596699a5f8187981987e7fe0060799f9878, 0x19656656aa9696aa9599596695a5e78067981e007819e601e7f9b9f),
  (0x1a6a66a555a5a555a99a9a6599687e061e60661f9ff80181e67e61e, 0x1a6a66a555a5a555a99a9a65a9699e019e607801e06798079fe767f),
  (0x2595995aaa5a5aaa5665659a66947e061e60661f9ff80181e67e61e, 0x2595995aaa5a5aaa5665659a56959e019e607801e06798079fe6e7f),
  (0x29a99a9556969556a66a699665999f8187981987e7fe0060799f986, 0x29a99a9556969556a66a6996a59878067981e007819e601e7f9d9ff),
  (0x1656656aa9696aa9599596699a659f8187981987e7fe0060799f986, 0x1656656aa9696aa9599596695a6478067981e007819e601e7f9b9ff),
  (0x26a66a555a5a555a99a9a6599669e7e061e60661f9ff80181e67e60, 0x26a66a555a5a555a99a9a65a9669e019e607801e06798079fe767f9),
  (0x195995aaa5a5aaa5665659a66995e7e061e60661f9ff80181e67e60, 0x195995aaa5a5aaa5665659a56995e019e607801e06798079fe6e7f9),
  (0x1a99a9556969556a66a6996659a879f8187981987e7fe0060799f98, 0x1a99a9556969556a66a6996a59a98067981e007819e601e7f9d9fe7),
  (0x256656aa9696aa9599596699a65479f8187981987e7fe0060799f98, 0x256656aa9696aa9599596695a6558067981e007819e601e7f9b9fe7),
  (0x2a66a555a5a555a99a9a659966981e7e061e60661f9ff80181e67e6, 0x2a66a555a5a555a99a9a65a96698019e607801e06798079fe767f9f),
  (0x15995aaa5a5aaa5665659a6699641e7e061e60661f9ff80181e67e6, 0x15995aaa5a5aaa5665659a569964019e607801e06798079fe6e7f9f),
  (0x299a9556969556a66a6996659a69879f8187981987e7fe0060799f8, 0x299a9556969556a66a6996a59a68067981e007819e601e7f9d9fe79),
  (0x16656aa9696aa9599596699a6595879f8187981987e7fe0060799f8, 0x16656aa9696aa9599596695a6594067981e007819e601e7f9b9fe79),
  (0x266a555a5a555a99a9a6599669a861e7e061e60661f9ff80181e67e, 0x266a555a5a555a99a9a65a9669a819e607801e06798079fe767f9e1),
  (0x1995aaa5a5aaa5665659a669965461e7e061e60661f9ff80181e67e, 0x1995aaa5a5aaa5665659a569965419e607801e06798079fe6e7f9e1),
  (0x19a9556969556a66a6996659a6a99879f8187981987e7fe0060799e, 0x19a9556969556a66a6996a59a6a867981e007819e601e7f9d9fe781),
  (0x2656aa9696aa9599596699a659559879f8187981987e7fe0060799e, 0x2656aa9696aa9599596695a6595467981e007819e601e7f9b9fe781),
  (0x26a555a5a555a99a9a6599669a99e61e7e061e60661f9ff80181e66, 0x26a555a5a555a99a9a65a9669a999e607801e06798079fe767f9e01),
  (0x195aaa5a5aaa5665659a66996565e61e7e061e60661f9ff80181e66, 0x195aaa5a5aaa5665659a569965659e607801e06798079fe6e7f9e01),
  (0x1a9556969556a66a6996659a6a69f9879f8187981987e7fe0060798, 0x1a9556969556a66a6996a59a6a687981e007819e601e7f9d9fe7807),
  (0x256aa9696aa9599596699a659595f9879f8187981987e7fe0060798, 0x256aa9696aa9599596695a6595947981e007819e601e7f9b9fe7807),
  (0x2a555a5a555a99a9a6599669a9987e61e7e061e60661f9ff80181e6, 0x2a555a5a555a99a9a65a9669a999e607801e06798079fe767f9e019),
  (0x15aaa5a5aaa5665659a6699656647e61e7e061e60661f9ff80181e6, 0x15aaa5a5aaa5665659a569965665e607801e06798079fe6e7f9e019),
  (0x29556969556a66a6996659a6a6699f9879f8187981987e7fe006078, 0x29556969556a66a6996a59a6a669981e007819e601e7f9d9fe78067),
  (0x16aa9696aa9599596699a65959959f9879f8187981987e7fe006078, 0x16aa9696aa9599596695a6595995981e007819e601e7f9b9fe78067),
  (0x2555a5a555a99a9a6599669a99a867e61e7e061e60661f9ff80181e, 0x2555a5a555a99a9a65a9669a99a8607801e06798079fe767f9e019f),
  (0x1aaa5a5aaa5665659a669965665467e61e7e061e60661f9ff80181e, 0x1aaa5a5aaa5665659a5699656654607801e06798079fe6e7f9e019f),
  (0x1556969556a66a6996659a6a66a999f9879f8187981987e7fe00606, 0x1556969556a66a6996a59a6a66a981e007819e601e7f9d9fe780679),
  (0x2aa9696aa9599596699a6595995599f9879f8187981987e7fe00606, 0x2aa9696aa9599596695a6595995581e007819e601e7f9b9fe780679),
  (0x155a5a555a99a9a6599669a99a99e67e61e7e061e60661f9ff80180, 0x155a5a555a99a9a65a9669a99a9807801e06798079fe767f9e019e7),
  (0x2aa5a5aaa5665659a66996566565e67e61e7e061e60661f9ff80180, 0x2aa5a5aaa5665659a5699656656407801e06798079fe6e7f9e019e7),
  (0x156969556a66a6996659a6a66a58799f9879f8187981987e7fe0060, 0x156969556a66a6996a59a6a66a581e007819e601e7f9d9fe7806799),
  (0x2a9696aa9599596699a6595995a4799f9879f8187981987e7fe0060, 0x2a9696aa9599596695a6595995a41e007819e601e7f9b9fe7806799),
  (0x15a5a555a99a9a6599669a99a9581e67e61e7e061e60661f9ff8018, 0x15a5a555a99a9a65a9669a99a9587801e06798079fe767f9e019e61),
  (0x2a5a5aaa5665659a6699656656a41e67e61e7e061e60661f9ff8018, 0x2a5a5aaa5665659a5699656656a47801e06798079fe6e7f9e019e61),
  (0x16969556a66a6996659a6a66a5580799f9879f8187981987e7fe006, 0x16969556a66a6996a59a6a66a559e007819e601e7f9d9fe78067981),
  (0x29696aa9599596699a6595995aa40799f9879f8187981987e7fe006, 0x29696aa9599596695a6595995aa5e007819e601e7f9b9fe78067981),
  (0x1a5a555a99a9a6599669a99a955981e67e61e7e061e60661f9ff800, 0x1a5a555a99a9a65a9669a99a9559801e06798079fe767f9e019e607),
  (0x25a5aaa5665659a6699656656aa581e67e61e7e061e60661f9ff800, 0x25a5aaa5665659a5699656656aa5801e06798079fe6e7f9e019e607),
  (0x2969556a66a6996659a6a66a555860799f9879f8187981987e7fe00, 0x2969556a66a6996a59a6a66a5558007819e601e7f9d9fe78067981f),
  (0x1696aa9599596699a6595995aaa460799f9879f8187981987e7fe00, 0x1696aa9599596695a6595995aaa4007819e601e7f9b9fe78067981f),
  (0x25a555a99a9a6599669a99a95568181e67e61e7e061e60661f9ff80, 0x25a555a99a9a65a9669a99a9556801e06798079fe767f9e019e6079),
  (0x1a5aaa5665659a6699656656aa94181e67e61e7e061e60661f9ff80, 0x1a5aaa5665659a5699656656aa9401e06798079fe6e7f9e019e6079),
  (0x169556a66a6996659a6a66a555a8060799f9879f8187981987e7fe0, 0x169556a66a6996a59a6a66a555a807819e601e7f9d9fe78067981e1),
  (0x296aa9599596699a6595995aaa54060799f9879f8187981987e7fe0, 0x296aa9599596695a6595995aaa5407819e601e7f9b9fe78067981e1),
  (0x1a555a99a9a6599669a99a9556980181e67e61e7e061e60661f9ff8, 0x1a555a99a9a65a9669a99a9556981e06798079fe767f9e019e60781),
  (0x25aaa5665659a6699656656aa9640181e67e61e7e061e60661f9ff8, 0x25aaa5665659a5699656656aa9641e06798079fe6e7f9e019e60781),
  (0x29556a66a6996659a6a66a555a580060799f9879f8187981987e7fe, 0x29556a66a6996a59a6a66a555a587819e601e7f9d9fe78067981e01),
  (0x16aa9599596699a6595995aaa5a40060799f9879f8187981987e7fe, 0x16aa9599596695a6595995aaa5a47819e601e7f9b9fe78067981e01),
  (0x2555a99a9a6599669a99a955696980181e67e61e7e061e60661f9fe, 0x2555a99a9a65a9669a99a9556969e06798079fe767f9e019e607801),
  (0x1aaa5665659a6699656656aa969580181e67e61e7e061e60661f9fe, 0x1aaa5665659a5699656656aa9695e06798079fe6e7f9e019e607801),
  (0x1556a66a6996659a6a66a555a5a9e0060799f9879f8187981987e7e, 0x1556a66a6996a59a6a66a555a5a9819e601e7f9d9fe78067981e007),
  (0x2aa9599596699a6595995aaa5a55e0060799f9879f8187981987e7e, 0x2aa9599596695a6595995aaa5a55819e601e7f9b9fe78067981e007),
  (0x155a99a9a6599669a99a95569699f80181e67e61e7e061e60661f9e, 0x155a99a9a65a9669a99a9556969806798079fe767f9e019e607801f),
  (0x2aa5665659a6699656656aa96965f80181e67e61e7e061e60661f9e, 0x2aa5665659a5699656656aa9696406798079fe6e7f9e019e607801f),
  (0x156a66a6996659a6a66a555a5a59fe0060799f9879f8187981987e6, 0x156a66a6996a59a6a66a555a5a5819e601e7f9d9fe78067981e0079),
  (0x2a9599596699a6595995aaa5a5a5fe0060799f9879f8187981987e6, 0x2a9599596695a6595995aaa5a5a419e601e7f9b9fe78067981e0079),
  (0x15a99a9a6599669a99a955696959ff80181e67e61e7e061e60661f8, 0x15a99a9a65a9669a99a9556969586798079fe767f9e019e607801e1),
  (0x2a5665659a6699656656aa9696a5ff80181e67e61e7e061e60661f8, 0x2a5665659a5699656656aa9696a46798079fe6e7f9e019e607801e1),
  (0x16a66a6996659a6a66a555a5a5587fe0060799f9879f8187981987e, 0x16a66a6996a59a6a66a555a5a5599e601e7f9d9fe78067981e00781),
  (0x29599596699a6595995aaa5a5aa47fe0060799f9879f8187981987e, 0x29599596695a6595995aaa5a5aa59e601e7f9b9fe78067981e00781),
  (0x1a99a9a6599669a99a95569695599ff80181e67e61e7e061e60661e, 0x1a99a9a65a9669a99a9556969558798079fe767f9e019e607801e07),
  (0x25665659a6699656656aa9696aa59ff80181e67e61e7e061e60661e, 0x25665659a5699656656aa9696aa4798079fe6e7f9e019e607801e07),
  (0x2a66a6996659a6a66a555a5a5559e7fe0060799f9879f8187981986, 0x2a66a6996a59a6a66a555a5a5559e601e7f9d9fe78067981e007819),
  (0x1599596699a6595995aaa5a5aaa5e7fe0060799f9879f8187981986, 0x1599596695a6595995aaa5a5aaa5e601e7f9b9fe78067981e007819),
  (0x299a9a6599669a99a95569695569f9ff80181e67e61e7e061e60660, 0x299a9a65a9669a99a9556969556998079fe767f9e019e607801e067),
  (0x1665659a6699656656aa9696aa95f9ff80181e67e61e7e061e60660, 0x1665659a5699656656aa9696aa9598079fe6e7f9e019e607801e067),
  (0x266a6996659a6a66a555a5a555a87e7fe0060799f9879f818798198, 0x266a6996a59a6a66a555a5a555a8601e7f9d9fe78067981e007819f),
  (0x199596699a6595995aaa5a5aaa547e7fe0060799f9879f818798198, 0x199596695a6595995aaa5a5aaa54601e7f9b9fe78067981e007819f),
  (0x19a9a6599669a99a9556969556a81f9ff80181e67e61e7e061e6066, 0x19a9a65a9669a99a9556969556a98079fe767f9e019e607801e0679),
  (0x265659a6699656656aa9696aa9541f9ff80181e67e61e7e061e6066, 0x265659a5699656656aa9696aa9558079fe6e7f9e019e607801e0679),
  (0x26a6996659a6a66a555a5a555a9987e7fe0060799f9879f81879818, 0x26a6996a59a6a66a555a5a555a9801e7f9d9fe78067981e007819e7),
  (0x19596699a6595995aaa5a5aaa56587e7fe0060799f9879f81879818, 0x19596695a6595995aaa5a5aaa56401e7f9b9fe78067981e007819e7),
  (0x1a9a6599669a99a9556969556a6861f9ff80181e67e61e7e061e606, 0x1a9a65a9669a99a9556969556a68079fe767f9e019e607801e06799),
  (0x25659a6699656656aa9696aa959461f9ff80181e67e61e7e061e606, 0x25659a5699656656aa9696aa9594079fe6e7f9e019e607801e06799),
  (0x2a6996659a6a66a555a5a555a999987e7fe0060799f9879f8187980, 0x2a6996a59a6a66a555a5a555a9981e7f9d9fe78067981e007819e61),
  (0x1596699a6595995aaa5a5aaa5665987e7fe0060799f9879f8187980, 0x1596695a6595995aaa5a5aaa56641e7f9b9fe78067981e007819e61),
  (0x29a6599669a99a9556969556a668661f9ff80181e67e61e7e061e60, 0x29a65a9669a99a9556969556a66879fe767f9e019e607801e067981),
  (0x1659a6699656656aa9696aa95994661f9ff80181e67e61e7e061e60, 0x1659a5699656656aa9696aa9599479fe6e7f9e019e607801e067981),
  (0x26996659a6a66a555a5a555a99a81987e7fe0060799f9879f818798, 0x26996a59a6a66a555a5a555a99a9e7f9d9fe78067981e007819e601),
  (0x196699a6595995aaa5a5aaa566541987e7fe0060799f9879f818798, 0x196695a6595995aaa5a5aaa56655e7f9b9fe78067981e007819e601),
  (0x1a6599669a99a9556969556a66a80661f9ff80181e67e61e7e061e6, 0x1a65a9669a99a9556969556a66a99fe767f9e019e607801e0679807),
  (0x259a6699656656aa9696aa9599540661f9ff80181e67e61e7e061e6, 0x259a5699656656aa9696aa9599559fe6e7f9e019e607801e0679807),
  (0x2996659a6a66a555a5a555a99a9981987e7fe0060799f9879f81878, 0x2996a59a6a66a555a5a555a99a987f9d9fe78067981e007819e601f),
  (0x16699a6595995aaa5a5aaa56656581987e7fe0060799f9879f81878, 0x16695a6595995aaa5a5aaa5665647f9b9fe78067981e007819e601f),
  (0x26599669a99a9556969556a66a6860661f9ff80181e67e61e7e061e, 0x265a9669a99a9556969556a66a69fe767f9e019e607801e06798079),
  (0x19a6699656656aa9696aa959959460661f9ff80181e67e61e7e061e, 0x19a5699656656aa9696aa9599595fe6e7f9e019e607801e06798079),
  (0x196659a6a66a555a5a555a99a9a9981987e7fe0060799f9879f8186, 0x196a59a6a66a555a5a555a99a9a9f9d9fe78067981e007819e601e7),
  (0x2699a6595995aaa5a5aaa5665655981987e7fe0060799f9879f8186, 0x2695a6595995aaa5a5aaa5665655f9b9fe78067981e007819e601e7),
  (0x2599669a99a9556969556a66a699e60661f9ff80181e67e61e7e060, 0x25a9669a99a9556969556a66a699e767f9e019e607801e06798079f),
  (0x1a6699656656aa9696aa95995965e60661f9ff80181e67e61e7e060, 0x1a5699656656aa9696aa95995965e6e7f9e019e607801e06798079f),
  (0x16659a6a66a555a5a555a99a9a687981987e7fe0060799f9879f818, 0x16a59a6a66a555a5a555a99a9a699d9fe78067981e007819e601e7f),
  (0x299a6595995aaa5a5aaa566565947981987e7fe0060799f9879f818, 0x295a6595995aaa5a5aaa566565959b9fe78067981e007819e601e7f),
  (0x199669a99a9556969556a66a69981e60661f9ff80181e67e61e7e06, 0x1a9669a99a9556969556a66a6998767f9e019e607801e06798079ff),
  (0x26699656656aa9696aa9599596641e60661f9ff80181e67e61e7e06, 0x25699656656aa9696aa9599596646e7f9e019e607801e06798079ff),
  (0x2659a6a66a555a5a555a99a9a65987981987e7fe0060799f9879f80, 0x2a59a6a66a555a5a555a99a9a659d9fe78067981e007819e601e7f9),
  (0x19a6595995aaa5a5aaa5665659a587981987e7fe0060799f9879f80, 0x15a6595995aaa5a5aaa5665659a5b9fe78067981e007819e601e7f9),
  (0x19669a99a9556969556a66a6996861e60661f9ff80181e67e61e7e0, 0x29669a99a9556969556a66a6996967f9e019e607801e06798079fe7),
  (0x2699656656aa9696aa959959669461e60661f9ff80181e67e61e7e0, 0x1699656656aa9696aa9599596694e7f9e019e607801e06798079fe7),
  (0x2000000000000000000000000000, 0x3ffffffffffffffffffffffffffe000000000000000000000000000),
  (0xc030ff30cfc3ff0fcc33fc300c5555555555555555555555555554, 0x3cf0cfccf03003ff3f0cc0cf0c0f555555555555555555555555552),
  (0xc030ff30cfc3ff0fcc33fc300c8aaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3cf0cfccf03003ff3f0cc0cf0c0eaaaaaaaaaaaaaaaaaaaaaaaaaac),
  (0x300c3fcc33f0ffc3f30cff0c03112cd353352aad2d2aad4cd4d32d4, 0x3f3c33f33c0c00ffcfc33033c3032cd353352aad2d2aad4cd4d32cc),
  (0x300c3fcc33f0ffc3f30cff0c0320d32caccad552d2d552b32b2cd2a, 0x3f3c33f33c0c00ffcfc33033c302d32caccad552d2d552b32b2cd32),
  (0x30ff30cfc3ff0fcc33fc300c4cb34d4cd4aab4b4aab533534cb54, 0xfcf0cfccf03003ff3f0cc0cf0c2b34d4cd4aab4b4aab533534cb34),
  (0x30ff30cfc3ff0fcc33fc300c8d4cb2b32b554b4b554accacb34aa, 0xfcf0cfccf03003ff3f0cc0cf0c34cb2b32b554b4b554accacb34ca),
  (0xc3fcc33f0ffc3f30cff0c03130cd353352aad2d2aad4cd4d32d4c, 0x3f3c33f33c0c00ffcfc33033c32cd353352aad2d2aad4cd4d32ccc),
  (0xc3fcc33f0ffc3f30cff0c0323132caccad552d2d552b32b2cd2b2, 0x3f3c33f33c0c00ffcfc33033c3332caccad552d2d552b32b2cd332),
  (0x30ff30cfc3ff0fcc33fc300c4c134d4cd4aab4b4aab533534cb52c, 0xfcf0cfccf03003ff3f0cc0cf0f34d4cd4aab4b4aab533534cb32c),
  (0x30ff30cfc3ff0fcc33fc300c8c0cb2b32b554b4b554accacb34ad2, 0xfcf0cfccf03003ff3f0cc0cf0ecb2b32b554b4b554accacb34cd2),
  (0xc3fcc33f0ffc3f30cff0c031300d353352aad2d2aad4cd4d32d4b4, 0x303f3c33f33c0c00ffcfc33033c2d353352aad2d2aad4cd4d32ccb4),
  (0xc3fcc33f0ffc3f30cff0c0323012caccad552d2d552b32b2cd2b4a, 0x303f3c33f33c0c00ffcfc33033c32caccad552d2d552b32b2cd334a),
  (0x30ff30cfc3ff0fcc33fc300c4c014d4cd4aab4b4aab533534cb52cc, 0xc0fcf0cfccf03003ff3f0cc0cf34d4cd4aab4b4aab533534cb32cc),
  (0x30ff30cfc3ff0fcc33fc300c8c00b2b32b554b4b554accacb34ad32, 0xc0fcf0cfccf03003ff3f0cc0cf2b2b32b554b4b554accacb34cd32),
  (0x3fcc33f0ffc3f30cff0c031300d353352aad2d2aad4cd4d32d4b34, 0x303f3c33f33c0c00ffcfc33033f353352aad2d2aad4cd4d32ccb34),
  (0x3fcc33f0ffc3f30cff0c032300ccaccad552d2d552b32b2cd2b4ca, 0x303f3c33f33c0c00ffcfc33033ecaccad552d2d552b32b2cd334ca),
  (0xff30cfc3ff0fcc33fc300c4c030d4cd4aab4b4aab533534cb52cd4, 0x30c0fcf0cfccf03003ff3f0cc0ced4cd4aab4b4aab533534cb32cd4),
  (0xff30cfc3ff0fcc33fc300c8c0312b32b554b4b554accacb34ad32a, 0x30c0fcf0cfccf03003ff3f0cc0cf2b32b554b4b554accacb34cd32a),
  (0x3fcc33f0ffc3f30cff0c031300c153352aad2d2aad4cd4d32d4b34c, 0x3c303f3c33f33c0c00ffcfc3303353352aad2d2aad4cd4d32ccb34c),
  (0x3fcc33f0ffc3f30cff0c032300c0accad552d2d552b32b2cd2b4cb2, 0x3c303f3c33f33c0c00ffcfc33032accad552d2d552b32b2cd334cb2),
  (0x3f30cfc3ff0fcc33fc300c4c030d4cd4aab4b4aab533534cb52cd34, 0xf0c0fcf0cfccf03003ff3f0cc0f4cd4aab4b4aab533534cb32cd34),
  (0x3f30cfc3ff0fcc33fc300c8c030cb32b554b4b554accacb34ad32ca, 0xf0c0fcf0cfccf03003ff3f0cc0eb32b554b4b554accacb34cd32ca),
  (0x3cc33f0ffc3f30cff0c031300c3d3352aad2d2aad4cd4d32d4b34d4, 0x33c303f3c33f33c0c00ffcfc33033352aad2d2aad4cd4d32ccb34d4),
  (0x3cc33f0ffc3f30cff0c032300c3cccad552d2d552b32b2cd2b4cb2a, 0x33c303f3c33f33c0c00ffcfc3302ccad552d2d552b32b2cd334cb2a),
  (0x330cfc3ff0fcc33fc300c4c030fccd4aab4b4aab533534cb52cd354, 0xcf0c0fcf0cfccf03003ff3f0cc2cd4aab4b4aab533534cb32cd354),
  (0x330cfc3ff0fcc33fc300c8c030fd32b554b4b554accacb34ad32caa, 0xcf0c0fcf0cfccf03003ff3f0cc332b554b4b554accacb34cd32caa),
  (0xc33f0ffc3f30cff0c031300c3fd352aad2d2aad4cd4d32d4b34d4c, 0x33c303f3c33f33c0c00ffcfc333352aad2d2aad4cd4d32ccb34d4c),
  (0xc33f0ffc3f30cff0c032300c3fccad552d2d552b32b2cd2b4cb2b2, 0x33c303f3c33f33c0c00ffcfc332cad552d2d552b32b2cd334cb2b2),
  (0x30cfc3ff0fcc33fc300c4c030ff0d4aab4b4aab533534cb52cd3534, 0xcf0c0fcf0cfccf03003ff3f0ced4aab4b4aab533534cb32cd3534),
  (0x30cfc3ff0fcc33fc300c8c030ff12b554b4b554accacb34ad32caca, 0xcf0c0fcf0cfccf03003ff3f0cf2b554b4b554accacb34cd32caca),
  (0x33f0ffc3f30cff0c031300c3fcd52aad2d2aad4cd4d32d4b34d4cc, 0x3033c303f3c33f33c0c00ffcfc3352aad2d2aad4cd4d32ccb34d4cc),
  (0x33f0ffc3f30cff0c032300c3fccad552d2d552b32b2cd2b4cb2b32, 0x3033c303f3c33f33c0c00ffcfc32ad552d2d552b32b2cd334cb2b32),
  (0xcfc3ff0fcc33fc300c4c030ff314aab4b4aab533534cb52cd35334, 0xc0cf0c0fcf0cfccf03003ff3f0f4aab4b4aab533534cb32cd35334),
  (0xcfc3ff0fcc33fc300c8c030ff30b554b4b554accacb34ad32cacca, 0xc0cf0c0fcf0cfccf03003ff3f0eb554b4b554accacb34cd32cacca),
  (0x33f0ffc3f30cff0c031300c3fcc12aad2d2aad4cd4d32d4b34d4cd4, 0x33033c303f3c33f33c0c00ffcfc32aad2d2aad4cd4d32ccb34d4cd4),
  (0x33f0ffc3f30cff0c032300c3fcc0d552d2d552b32b2cd2b4cb2b32a, 0x33033c303f3c33f33c0c00ffcfc2d552d2d552b32b2cd334cb2b32a),
  (0xfc3ff0fcc33fc300c4c030ff30caab4b4aab533534cb52cd353354, 0xcc0cf0c0fcf0cfccf03003ff3f2aab4b4aab533534cb32cd353354),
  (0xfc3ff0fcc33fc300c8c030ff30d554b4b554accacb34ad32caccaa, 0xcc0cf0c0fcf0cfccf03003ff3f3554b4b554accacb34cd32caccaa),
  (0x3f0ffc3f30cff0c031300c3fcc30aad2d2aad4cd4d32d4b34d4cd4c, 0x33033c303f3c33f33c0c00ffcfeaad2d2aad4cd4d32ccb34d4cd4c),
  (0x3f0ffc3f30cff0c032300c3fcc31552d2d552b32b2cd2b4cb2b32b2, 0x33033c303f3c33f33c0c00ffcff552d2d552b32b2cd334cb2b32b2),
  (0x3c3ff0fcc33fc300c4c030ff30ccab4b4aab533534cb52cd353352c, 0x30cc0cf0c0fcf0cfccf03003ff3eab4b4aab533534cb32cd353352c),
  (0x3c3ff0fcc33fc300c8c030ff30cd54b4b554accacb34ad32caccad2, 0x30cc0cf0c0fcf0cfccf03003ff3f54b4b554accacb34cd32caccad2),
  (0x30ffc3f30cff0c031300c3fcc33cad2d2aad4cd4d32d4b34d4cd4ac, 0x3c33033c303f3c33f33c0c00ffcead2d2aad4cd4d32ccb34d4cd4ac),
  (0x30ffc3f30cff0c032300c3fcc33d52d2d552b32b2cd2b4cb2b32b52, 0x3c33033c303f3c33f33c0c00ffcf52d2d552b32b2cd334cb2b32b52),
  (0x3ff0fcc33fc300c4c030ff30cfcb4b4aab533534cb52cd353352ac, 0x3f0cc0cf0c0fcf0cfccf03003ff2b4b4aab533534cb32cd353352ac),
  (0x3ff0fcc33fc300c8c030ff30cfd4b4b554accacb34ad32caccad52, 0x3f0cc0cf0c0fcf0cfccf03003ff34b4b554accacb34cd32caccad52),
  (0xffc3f30cff0c031300c3fcc33f0d2d2aad4cd4d32d4b34d4cd4aac, 0xfc33033c303f3c33f33c0c00ffed2d2aad4cd4d32ccb34d4cd4aac),
  (0xffc3f30cff0c032300c3fcc33f12d2d552b32b2cd2b4cb2b32b552, 0xfc33033c303f3c33f33c0c00fff2d2d552b32b2cd334cb2b32b552),
  (0x3ff0fcc33fc300c4c030ff30cfc14b4aab533534cb52cd353352aac, 0x33f0cc0cf0c0fcf0cfccf03003ff4b4aab533534cb32cd353352aac),
  (0x3ff0fcc33fc300c8c030ff30cfc0b4b554accacb34ad32caccad552, 0x33f0cc0cf0c0fcf0cfccf03003feb4b554accacb34cd32caccad552),
  (0x3fc3f30cff0c031300c3fcc33f0d2d2aad4cd4d32d4b34d4cd4aab4, 0x3cfc33033c303f3c33f33c0c00ff2d2aad4cd4d32ccb34d4cd4aab4),
  (0x3fc3f30cff0c032300c3fcc33f0cd2d552b32b2cd2b4cb2b32b554a, 0x3cfc33033c303f3c33f33c0c00fed2d552b32b2cd334cb2b32b554a),
  (0x3f0fcc33fc300c4c030ff30cfc3cb4aab533534cb52cd353352aad4, 0x3f3f0cc0cf0c0fcf0cfccf03003eb4aab533534cb32cd353352aad4),
  (0x3f0fcc33fc300c8c030ff30cfc3d4b554accacb34ad32caccad552a, 0x3f3f0cc0cf0c0fcf0cfccf03003f4b554accacb34cd32caccad552a),
  (0x3c3f30cff0c031300c3fcc33f0fcd2aad4cd4d32d4b34d4cd4aab4c, 0x3fcfc33033c303f3c33f33c0c00ed2aad4cd4d32ccb34d4cd4aab4c),
  (0x3c3f30cff0c032300c3fcc33f0fd2d552b32b2cd2b4cb2b32b554b2, 0x3fcfc33033c303f3c33f33c0c00f2d552b32b2cd334cb2b32b554b2),
  (0x30fcc33fc300c4c030ff30cfc3fd4aab533534cb52cd353352aad2c, 0x3ff3f0cc0cf0c0fcf0cfccf030034aab533534cb32cd353352aad2c),
  (0x30fcc33fc300c8c030ff30cfc3fcb554accacb34ad32caccad552d2, 0x3ff3f0cc0cf0c0fcf0cfccf03002b554accacb34cd32caccad552d2),
  (0x3f30cff0c031300c3fcc33f0ffd2aad4cd4d32d4b34d4cd4aab4b4, 0xffcfc33033c303f3c33f33c0c032aad4cd4d32ccb34d4cd4aab4b4),
  (0x3f30cff0c032300c3fcc33f0ffcd552b32b2cd2b4cb2b32b554b4a, 0xffcfc33033c303f3c33f33c0c02d552b32b2cd334cb2b32b554b4a),
  (0xfcc33fc300c4c030ff30cfc3ff0aab533534cb52cd353352aad2d4, 0x3ff3f0cc0cf0c0fcf0cfccf0302aab533534cb32cd353352aad2d4),
  (0xfcc33fc300c8c030ff30cfc3ff1554accacb34ad32caccad552d2a, 0x3ff3f0cc0cf0c0fcf0cfccf0303554accacb34cd32caccad552d2a),
  (0x3f30cff0c031300c3fcc33f0ffc0aad4cd4d32d4b34d4cd4aab4b4c, 0xffcfc33033c303f3c33f33c0c2aad4cd4d32ccb34d4cd4aab4b4c),
  (0x3f30cff0c032300c3fcc33f0ffc1552b32b2cd2b4cb2b32b554b4b2, 0xffcfc33033c303f3c33f33c0c3552b32b2cd334cb2b32b554b4b2),
  (0x3cc33fc300c4c030ff30cfc3ff0cab533534cb52cd353352aad2d2c, 0x3ff3f0cc0cf0c0fcf0cfccf032ab533534cb32cd353352aad2d2c),
  (0x3cc33fc300c8c030ff30cfc3ff0d54accacb34ad32caccad552d2d2, 0x3ff3f0cc0cf0c0fcf0cfccf03354accacb34cd32caccad552d2d2),
  (0x330cff0c031300c3fcc33f0ffc3cad4cd4d32d4b34d4cd4aab4b4ac, 0xffcfc33033c303f3c33f33c0ead4cd4d32ccb34d4cd4aab4b4ac),
  (0x330cff0c032300c3fcc33f0ffc3d52b32b2cd2b4cb2b32b554b4b52, 0xffcfc33033c303f3c33f33c0f52b32b2cd334cb2b32b554b4b52),
  (0xc33fc300c4c030ff30cfc3ff0fcb533534cb52cd353352aad2d2ac, 0x3003ff3f0cc0cf0c0fcf0cfccf02b533534cb32cd353352aad2d2ac),
  (0xc33fc300c8c030ff30cfc3ff0fd4accacb34ad32caccad552d2d52, 0x3003ff3f0cc0cf0c0fcf0cfccf034accacb34cd32caccad552d2d52),
  (0x30cff0c031300c3fcc33f0ffc3f0d4cd4d32d4b34d4cd4aab4b4aac, 0xc00ffcfc33033c303f3c33f33c2d4cd4d32ccb34d4cd4aab4b4aac),
  (0x30cff0c032300c3fcc33f0ffc3f12b32b2cd2b4cb2b32b554b4b552, 0xc00ffcfc33033c303f3c33f33c32b32b2cd334cb2b32b554b4b552),
  (0x33fc300c4c030ff30cfc3ff0fcd533534cb52cd353352aad2d2aac, 0x3003ff3f0cc0cf0c0fcf0cfccf3533534cb32cd353352aad2d2aac),
  (0x33fc300c8c030ff30cfc3ff0fccaccacb34ad32caccad552d2d552, 0x3003ff3f0cc0cf0c0fcf0cfccf2accacb34cd32caccad552d2d552),
  (0xcff0c031300c3fcc33f0ffc3f314cd4d32d4b34d4cd4aab4b4aab4, 0xc00ffcfc33033c303f3c33f33f4cd4d32ccb34d4cd4aab4b4aab4),
  (0xcff0c032300c3fcc33f0ffc3f30b32b2cd2b4cb2b32b554b4b554a, 0xc00ffcfc33033c303f3c33f33eb32b2cd334cb2b32b554b4b554a),
  (0x33fc300c4c030ff30cfc3ff0fcc133534cb52cd353352aad2d2aad4, 0x303003ff3f0cc0cf0c0fcf0cfccf33534cb32cd353352aad2d2aad4),
  (0x33fc300c8c030ff30cfc3ff0fcc0ccacb34ad32caccad552d2d552a, 0x303003ff3f0cc0cf0c0fcf0cfcceccacb34cd32caccad552d2d552a),
  (0xff0c031300c3fcc33f0ffc3f30ccd4d32d4b34d4cd4aab4b4aab54, 0x3c0c00ffcfc33033c303f3c33f32cd4d32ccb34d4cd4aab4b4aab54),
  (0xff0c032300c3fcc33f0ffc3f30d32b2cd2b4cb2b32b554b4b554aa, 0x3c0c00ffcfc33033c303f3c33f3332b2cd334cb2b32b554b4b554aa),
  (0x3fc300c4c030ff30cfc3ff0fcc313534cb52cd353352aad2d2aad4c, 0xf03003ff3f0cc0cf0c0fcf0cfcf3534cb32cd353352aad2d2aad4c),
  (0x3fc300c8c030ff30cfc3ff0fcc30cacb34ad32caccad552d2d552b2, 0xf03003ff3f0cc0cf0c0fcf0cfcecacb34cd32caccad552d2d552b2),
  (0x3f0c031300c3fcc33f0ffc3f30ccd4d32d4b34d4cd4aab4b4aab534, 0x33c0c00ffcfc33033c303f3c33f2d4d32ccb34d4cd4aab4b4aab534),
  (0x3f0c032300c3fcc33f0ffc3f30cd2b2cd2b4cb2b32b554b4b554aca, 0x33c0c00ffcfc33033c303f3c33f32b2cd334cb2b32b554b4b554aca),
  (0x3c300c4c030ff30cfc3ff0fcc33d534cb52cd353352aad2d2aad4cc, 0xcf03003ff3f0cc0cf0c0fcf0cff534cb32cd353352aad2d2aad4cc),
  (0x3c300c8c030ff30cfc3ff0fcc33cacb34ad32caccad552d2d552b32, 0xcf03003ff3f0cc0cf0c0fcf0cfeacb34cd32caccad552d2d552b32),
  (0x30c031300c3fcc33f0ffc3f30cfd4d32d4b34d4cd4aab4b4aab5334, 0x333c0c00ffcfc33033c303f3c33f4d32ccb34d4cd4aab4b4aab5334),
  (0x30c032300c3fcc33f0ffc3f30cfcb2cd2b4cb2b32b554b4b554acca, 0x333c0c00ffcfc33033c303f3c33eb2cd334cb2b32b554b4b554acca),
  (0x300c4c030ff30cfc3ff0fcc33fd34cb52cd353352aad2d2aad4cd4, 0x3ccf03003ff3f0cc0cf0c0fcf0cf34cb32cd353352aad2d2aad4cd4),
  (0x300c8c030ff30cfc3ff0fcc33fccb34ad32caccad552d2d552b32a, 0x3ccf03003ff3f0cc0cf0c0fcf0cecb34cd32caccad552d2d552b32a),
  (0xc031300c3fcc33f0ffc3f30cff0d32d4b34d4cd4aab4b4aab53354, 0x3f33c0c00ffcfc33033c303f3c32d32ccb34d4cd4aab4b4aab53354),
  (0xc032300c3fcc33f0ffc3f30cff12cd2b4cb2b32b554b4b554accaa, 0x3f33c0c00ffcfc33033c303f3c332cd334cb2b32b554b4b554accaa),
  (0x300c4c030ff30cfc3ff0fcc33fc14cb52cd353352aad2d2aad4cd4c, 0xfccf03003ff3f0cc0cf0c0fcf0f4cb32cd353352aad2d2aad4cd4c),
  (0x300c8c030ff30cfc3ff0fcc33fc0b34ad32caccad552d2d552b32b2, 0xfccf03003ff3f0cc0cf0c0fcf0eb34cd32caccad552d2d552b32b2),
  (0x31300c3fcc33f0ffc3f30cff0d32d4b34d4cd4aab4b4aab533534, 0x33f33c0c00ffcfc33033c303f3c332ccb34d4cd4aab4b4aab533534),
  (0x32300c3fcc33f0ffc3f30cff0ccd2b4cb2b32b554b4b554accaca, 0x33f33c0c00ffcfc33033c303f3c2cd334cb2b32b554b4b554accaca),
  (0xc4c030ff30cfc3ff0fcc33fc30cb52cd353352aad2d2aad4cd4d4, 0xcfccf03003ff3f0cc0cf0c0fcf2cb32cd353352aad2d2aad4cd4d4),
  (0xc8c030ff30cfc3ff0fcc33fc3134ad32caccad552d2d552b32b2a, 0xcfccf03003ff3f0cc0cf0c0fcf334cd32caccad552d2d552b32b2a),
  (0x31300c3fcc33f0ffc3f30cff0c12d4b34d4cd4aab4b4aab533534c, 0x33f33c0c00ffcfc33033c303f3f2ccb34d4cd4aab4b4aab533534c),
  (0x32300c3fcc33f0ffc3f30cff0c0d2b4cb2b32b554b4b554accacb2, 0x33f33c0c00ffcfc33033c303f3ed334cb2b32b554b4b554accacb2),
  (0xc4c030ff30cfc3ff0fcc33fc300b52cd353352aad2d2aad4cd4d34, 0x30cfccf03003ff3f0cc0cf0c0fceb32cd353352aad2d2aad4cd4d34),
  (0xc8c030ff30cfc3ff0fcc33fc3014ad32caccad552d2d552b32b2ca, 0x30cfccf03003ff3f0cc0cf0c0fcf4cd32caccad552d2d552b32b2ca),
  (0x31300c3fcc33f0ffc3f30cff0c00d4b34d4cd4aab4b4aab533534cc, 0x3c33f33c0c00ffcfc33033c303f2ccb34d4cd4aab4b4aab533534cc),
  (0x32300c3fcc33f0ffc3f30cff0c012b4cb2b32b554b4b554accacb32, 0x3c33f33c0c00ffcfc33033c303f3334cb2b32b554b4b554accacb32),
  (0x4c030ff30cfc3ff0fcc33fc300d52cd353352aad2d2aad4cd4d32c, 0xf0cfccf03003ff3f0cc0cf0c0ff32cd353352aad2d2aad4cd4d32c),
  (0x8c030ff30cfc3ff0fcc33fc300cad32caccad552d2d552b32b2cd2, 0xf0cfccf03003ff3f0cc0cf0c0fecd32caccad552d2d552b32b2cd2),
  (0x1300c3fcc33f0ffc3f30cff0c0314b34d4cd4aab4b4aab533534cb4, 0x33c33f33c0c00ffcfc33033c303ecb34d4cd4aab4b4aab533534cb4),
  (0x2300c3fcc33f0ffc3f30cff0c030b4cb2b32b554b4b554accacb34a, 0x33c33f33c0c00ffcfc33033c303f34cb2b32b554b4b554accacb34a)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 218 p q




-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 218) ∧
    (rows.map (sp 218) = S) ∧
    (heads R (S.drop 0) 29 = true) ∧
    (heads R (S.drop 29) 35 = true) ∧
    (heads R (S.drop 64) 45 = true) ∧
    (heads R (S.drop 109) 109 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 218 := certs.1

theorem S_eq : rows.map (sp 218) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 29 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 29) 35 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 64) 45 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 109) 109 = true := certs.2.2.2.2.2

theorem S_len : S.length = 218 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 218 S[i] S[k] = true := by
  have hi' : i < 218 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 29) ∨ (29 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 109) ∨ (109 ≤ i ∧ i < 218) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 29 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 35 29 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 45 64 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 109 109 chunk3 i k hi hk (by omega) (by omega) hik

/-- `BH(218, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 218) 4 M :=
  of_rows 218 (by norm_num) rows S rows_len S_eq pairs

end WT218


namespace Cyc226
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 113).map (fun i => (hr 113 0x83dc89862f64fb7c9bd18644ef04 112 i ||| (hr 113 0x1c38f02ae88ff9ba0019120a0d9d4 1 i <<< 113),
    hr 113 0x165e214bcae67884799d4f4a11e9a 112 i ||| (hr 113 0x12d02a0ad4721a44aec705b4b2cb2 112 i <<< 113))) ++
  (List.range 113).map (fun i => (hr 113 0x134d34b6838dd4896138ad41502d2 112 i ||| (hr 113 0x9a1deb43519877b8662b0b5ee165 112 i <<< 113),
    hr 113 0x1c38f02ae88ff9ba0019120a0d9d4 1 i ||| (hr 113 0x17c237679d09b0483642e79bb10fb 112 i <<< 113)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 226 p q





-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 226) ∧
    (rows.map (sp 226) = S) ∧
    (heads R (S.drop 0) 28 = true) ∧
    (heads R (S.drop 28) 33 = true) ∧
    (heads R (S.drop 61) 41 = true) ∧
    (heads R (S.drop 102) 66 = true) ∧
    (heads R (S.drop 168) 58 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 226 := certs.1

theorem S_eq : rows.map (sp 226) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 28 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 28) 33 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 61) 41 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 102) 66 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 168) 58 = true := certs.2.2.2.2.2.2

theorem S_len : S.length = 226 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 226 S[i] S[k] = true := by
  have hi' : i < 226 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 28) ∨ (28 ≤ i ∧ i < 61) ∨ (61 ≤ i ∧ i < 102) ∨ (102 ≤ i ∧ i < 168) ∨ (168 ≤ i ∧ i < 226) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 28 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 33 28 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 41 61 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 66 102 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 58 168 chunk4 i k hi hk (by omega) (by omega) hik

/-- `BH(226, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 226) 4 M :=
  of_rows 226 (by norm_num) rows S rows_len S_eq pairs

end Cyc226


namespace Cyc238
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 119).map (fun i => (hr 119 0x2b42ba7ec2418cdb3182437e5d42d5 118 i ||| (hr 119 0x2156d22e410311c10daa12dd19c7cf 1 i <<< 119),
    hr 119 0x16380f9535eec2664377aca9f01c69 118 i ||| (hr 119 0x3c6ca2c78084074c1ddaf60c9a8943 118 i <<< 119))) ++
  (List.range 119).map (fun i => (hr 119 0x429159306f5bb832e02101e345363d 118 i ||| (hr 119 0x69c7f06aca113d99bc8853560fe396 118 i <<< 119),
    hr 119 0x2156d22e410311c10daa12dd19c7cf 1 i ||| (hr 119 0x54bd45813dbe7324ce7dbc81a2bd2a 118 i <<< 119)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 238 p q





-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 238) ∧
    (rows.map (sp 238) = S) ∧
    (heads R (S.drop 0) 26 = true) ∧
    (heads R (S.drop 26) 30 = true) ∧
    (heads R (S.drop 56) 36 = true) ∧
    (heads R (S.drop 92) 49 = true) ∧
    (heads R (S.drop 141) 97 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 238 := certs.1

theorem S_eq : rows.map (sp 238) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 26 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 26) 30 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 56) 36 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 92) 49 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 141) 97 = true := certs.2.2.2.2.2.2

theorem S_len : S.length = 238 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 238 S[i] S[k] = true := by
  have hi' : i < 238 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 26) ∨ (26 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 92) ∨ (92 ≤ i ∧ i < 141) ∨ (141 ≤ i ∧ i < 238) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 26 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 30 26 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 36 56 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 49 92 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 97 141 chunk4 i k hi hk (by omega) (by omega) hik

/-- `BH(238, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 238) 4 M :=
  of_rows 238 (by norm_num) rows S rows_len S_eq pairs

end Cyc238


namespace Cyc254
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 127).map (fun i => (hr 127 0x7acce1a1b8028953ca91401d8587335f 126 i ||| (hr 127 0x4646c257df50c262aa3ff2201f01c69 1 i <<< 127),
    hr 127 0x69c3e40aac74059999a02e355027c397 126 i ||| (hr 127 0x125966962d68d3394da638d5b24f4b96 126 i <<< 127))) ++
  (List.range 127).map (fun i => (hr 127 0x69d2f24dab1c65b29ccb16b469669a48 126 i ||| (hr 127 0x163c1bf5538bfa66665fd1caafd83c68 126 i <<< 127),
    hr 127 0x4646c257df50c262aa3ff2201f01c69 1 i ||| (hr 127 0x5331e5e47fd76ac356ebfe27a78cca0 126 i <<< 127)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 254 p q






-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 254) ∧
    (rows.map (sp 254) = S) ∧
    (heads R (S.drop 0) 24 = true) ∧
    (heads R (S.drop 24) 27 = true) ∧
    (heads R (S.drop 51) 32 = true) ∧
    (heads R (S.drop 83) 39 = true) ∧
    (heads R (S.drop 122) 58 = true) ∧
    (heads R (S.drop 180) 74 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 254 := certs.1

theorem S_eq : rows.map (sp 254) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 24 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 24) 27 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 51) 32 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 83) 39 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 122) 58 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 180) 74 = true := certs.2.2.2.2.2.2.2

theorem S_len : S.length = 254 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 254 S[i] S[k] = true := by
  have hi' : i < 254 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 51) ∨ (51 ≤ i ∧ i < 83) ∨ (83 ≤ i ∧ i < 122) ∨ (122 ≤ i ∧ i < 180) ∨ (180 ≤ i ∧ i < 254) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 24 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 27 24 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 32 51 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 39 83 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 58 122 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 74 180 chunk5 i k hi hk (by omega) (by omega) hik

/-- `BH(254, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 254) 4 M :=
  of_rows 254 (by norm_num) rows S rows_len S_eq pairs

end Cyc254


namespace Cyc266
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 133).map (fun i => (hr 133 0xc97047603c57adcced7a8f01b883a4c1 132 i ||| (hr 133 0x4e53e3103e7b52d610722deda28331244 1 i <<< 133),
    hr 133 0xd60c5a7f7c9557a6197aaa4fbf968c1ac 132 i ||| (hr 133 0x14765a19bb71dfa0b3417ee3b766169b8a 132 i <<< 133))) ++
  (List.range 133).map (fun i => (hr 133 0x14765a19bb71dfa0b3417ee3b766169b8a 132 i ||| (hr 133 0x129f3a580836aa859e68555b0406973e53 132 i <<< 133),
    hr 133 0x4e53e3103e7b52d610722deda28331244 1 i ||| (hr 133 0x1f368fb89fc3a85233128570fe477c5b3e 132 i <<< 133)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 266 p q






-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 266) ∧
    (rows.map (sp 266) = S) ∧
    (heads R (S.drop 0) 23 = true) ∧
    (heads R (S.drop 23) 26 = true) ∧
    (heads R (S.drop 49) 29 = true) ∧
    (heads R (S.drop 78) 35 = true) ∧
    (heads R (S.drop 113) 46 = true) ∧
    (heads R (S.drop 159) 107 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 266 := certs.1

theorem S_eq : rows.map (sp 266) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 23 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 23) 26 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 49) 29 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 78) 35 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 113) 46 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 159) 107 = true := certs.2.2.2.2.2.2.2

theorem S_len : S.length = 266 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 266 S[i] S[k] = true := by
  have hi' : i < 266 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 23) ∨ (23 ≤ i ∧ i < 49) ∨ (49 ≤ i ∧ i < 78) ∨ (78 ≤ i ∧ i < 113) ∨ (113 ≤ i ∧ i < 159) ∨ (159 ≤ i ∧ i < 266) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 23 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 26 23 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 29 49 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 35 78 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 46 113 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 107 159 chunk5 i k hi hk (by omega) (by omega) hik

/-- `BH(266, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 266) 4 M :=
  of_rows 266 (by norm_num) rows S rows_len S_eq pairs

end Cyc266


namespace WT298
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)`: bit `j` set iff the entry is `-1` in that block. -/
def rows : List (ℕ × ℕ) := [
  (0x0, 0x1ffffffffffffffffffffffffffffffffffffe),
  (0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa400199e7f87fe7e19f9819e06007806199fff8, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8199e1e7981f87e601e78067e1f819e7879985),
  (0x1555555555555555555555555555555555555800199e7f87fe7e19f9819e06007806199fff8, 0x15555555555555555555555555555555555554199e1e7981f87e601e78067e1f819e7879983),
  (0x2a99a5959a56a65596a96559a95a6565a66a980006679fe1ff9f867e606781801e018667ffe, 0x2a99a5959a56a65596a96559a95a6565a66aa8667879e607e1f98079e019f87e0679e1e6611),
  (0x15665a6a65a959aa69569aa656a59a9a5995640006679fe1ff9f867e606781801e018667ffe, 0x15665a6a65a959aa69569aa656a59a9a599554667879e607e1f98079e019f87e0679e1e6609),
  (0x2a669656695a99565aa59566a569959699aa69800199e7f87fe7e19f9819e06007806199ffe, 0x2a669656695a99565aa59566a569959699aaa999e1e7981f87e601e78067e1f819e78799841),
  (0x159969a996a566a9a55a6a995a966a69665595800199e7f87fe7e19f9819e06007806199ffe, 0x159969a996a566a9a55a6a995a966a6966555599e1e7981f87e601e78067e1f819e78799821),
  (0x299a5959a56a65596a96559a95a6565a66a9a9e0006679fe1ff9f867e606781801e018667fe, 0x299a5959a56a65596a96559a95a6565a66aaa867879e607e1f98079e019f87e0679e1e66107),
  (0x1665a6a65a959aa69569aa656a59a9a5995655e0006679fe1ff9f867e606781801e018667fe, 0x1665a6a65a959aa69569aa656a59a9a599555467879e607e1f98079e019f87e0679e1e66087),
  (0x2669656695a99565aa59566a569959699aa6a9f800199e7f87fe7e19f9819e06007806199fe, 0x2669656695a99565aa59566a569959699aaaa99e1e7981f87e601e78067e1f819e787998419),
  (0x19969a996a566a9a55a6a995a966a696655955f800199e7f87fe7e19f9819e06007806199fe, 0x19969a996a566a9a55a6a995a966a6966555559e1e7981f87e601e78067e1f819e787998219),
  (0x19a5959a56a65596a96559a95a6565a66a9aa9fe0006679fe1ff9f867e606781801e018667e, 0x19a5959a56a65596a96559a95a6565a66aaaa87879e607e1f98079e019f87e0679e1e661067),
  (0x265a6a65a959aa69569aa656a59a9a59956555fe0006679fe1ff9f867e606781801e018667e, 0x265a6a65a959aa69569aa656a59a9a599555547879e607e1f98079e019f87e0679e1e660867),
  (0x269656695a99565aa59566a569959699aa6a99ff800199e7f87fe7e19f9819e06007806199e, 0x269656695a99565aa59566a569959699aaaa99e1e7981f87e601e78067e1f819e7879984199),
  (0x1969a996a566a9a55a6a995a966a6966559565ff800199e7f87fe7e19f9819e06007806199e, 0x1969a996a566a9a55a6a995a966a6966555565e1e7981f87e601e78067e1f819e7879982199),
  (0x1a5959a56a65596a96559a95a6565a66a9aa69ffe0006679fe1ff9f867e606781801e018666, 0x1a5959a56a65596a96559a95a6565a66aaaa69879e607e1f98079e019f87e0679e1e6610667),
  (0x25a6a65a959aa69569aa656a59a9a599565595ffe0006679fe1ff9f867e606781801e018666, 0x25a6a65a959aa69569aa656a59a9a599555595879e607e1f98079e019f87e0679e1e6608667),
  (0x29656695a99565aa59566a569959699aa6a999fff800199e7f87fe7e19f9819e06007806198, 0x29656695a99565aa59566a569959699aaaa9981e7981f87e601e78067e1f819e7879984199f),
  (0x169a996a566a9a55a6a995a966a69665595665fff800199e7f87fe7e19f9819e06007806198, 0x169a996a566a9a55a6a995a966a696655556641e7981f87e601e78067e1f819e7879982199f),
  (0x25959a56a65596a96559a95a6565a66a9aa6687ffe0006679fe1ff9f867e606781801e01866, 0x25959a56a65596a96559a95a6565a66aaaa66879e607e1f98079e019f87e0679e1e66106679),
  (0x1a6a65a959aa69569aa656a59a9a59956559947ffe0006679fe1ff9f867e606781801e01866, 0x1a6a65a959aa69569aa656a59a9a599555599479e607e1f98079e019f87e0679e1e66086679),
  (0x1656695a99565aa59566a569959699aa6a99a99fff800199e7f87fe7e19f9819e0600780618, 0x1656695a99565aa59566a569959699aaaa99a9e7981f87e601e78067e1f819e7879984199e1),
  (0x29a996a566a9a55a6a995a966a6966559566559fff800199e7f87fe7e19f9819e0600780618, 0x29a996a566a9a55a6a995a966a696655556655e7981f87e601e78067e1f819e7879982199e1),
  (0x1959a56a65596a96559a95a6565a66a9aa669867ffe0006679fe1ff9f867e606781801e0186, 0x1959a56a65596a96559a95a6565a66aaaa66999e607e1f98079e019f87e0679e1e661066787),
  (0x26a65a959aa69569aa656a59a9a5995655996467ffe0006679fe1ff9f867e606781801e0186, 0x26a65a959aa69569aa656a59a9a599555599659e607e1f98079e019f87e0679e1e660866787),
  (0x256695a99565aa59566a569959699aa6a99a5999fff800199e7f87fe7e19f9819e060078060, 0x256695a99565aa59566a569959699aaaa99a587981f87e601e78067e1f819e7879984199e1f),
  (0x1a996a566a9a55a6a995a966a69665595665a599fff800199e7f87fe7e19f9819e060078060, 0x1a996a566a9a55a6a995a966a69665555665a47981f87e601e78067e1f819e7879982199e1f),
  (0x159a56a65596a96559a95a6565a66a9aa66968667ffe0006679fe1ff9f867e606781801e018, 0x159a56a65596a96559a95a6565a66aaaa66969e607e1f98079e019f87e0679e1e6610667879),
  (0x2a65a959aa69569aa656a59a9a599565599694667ffe0006679fe1ff9f867e606781801e018, 0x2a65a959aa69569aa656a59a9a599555599695e607e1f98079e019f87e0679e1e6608667879),
  (0x16695a99565aa59566a569959699aa6a99a598199fff800199e7f87fe7e19f9819e06007806, 0x16695a99565aa59566a569959699aaaa99a599981f87e601e78067e1f819e7879984199e1e7),
  (0x2996a566a9a55a6a995a966a69665595665a64199fff800199e7f87fe7e19f9819e06007806, 0x2996a566a9a55a6a995a966a69665555665a65981f87e601e78067e1f819e7879982199e1e7),
  (0x19a56a65596a96559a95a6565a66a9aa6696598667ffe0006679fe1ff9f867e606781801e00, 0x19a56a65596a96559a95a6565a66aaaa669658607e1f98079e019f87e0679e1e6610667879f),
  (0x265a959aa69569aa656a59a9a59956559969a58667ffe0006679fe1ff9f867e606781801e00, 0x265a959aa69569aa656a59a9a59955559969a4607e1f98079e019f87e0679e1e6608667879f),
  (0x2695a99565aa59566a569959699aa6a99a59586199fff800199e7f87fe7e19f9819e0600780, 0x2695a99565aa59566a569959699aaaa99a595981f87e601e78067e1f819e7879984199e1e79),
  (0x196a566a9a55a6a995a966a69665595665a6a46199fff800199e7f87fe7e19f9819e0600780, 0x196a566a9a55a6a995a966a69665555665a6a581f87e601e78067e1f819e7879982199e1e79),
  (0x1a56a65596a96559a95a6565a66a9aa669656818667ffe0006679fe1ff9f867e606781801e0, 0x1a56a65596a96559a95a6565a66aaaa669656807e1f98079e019f87e0679e1e6610667879e7),
  (0x25a959aa69569aa656a59a9a59956559969a9418667ffe0006679fe1ff9f867e606781801e0, 0x25a959aa69569aa656a59a9a59955559969a9407e1f98079e019f87e0679e1e6608667879e7),
  (0x295a99565aa59566a569959699aa6a99a5959806199fff800199e7f87fe7e19f9819e060078, 0x295a99565aa59566a569959699aaaa99a595981f87e601e78067e1f819e7879984199e1e799),
  (0x16a566a9a55a6a995a966a69665595665a6a6406199fff800199e7f87fe7e19f9819e060078, 0x16a566a9a55a6a995a966a69665555665a6a641f87e601e78067e1f819e7879982199e1e799),
  (0x256a65596a96559a95a6565a66a9aa66965668018667ffe0006679fe1ff9f867e606781801e, 0x256a65596a96559a95a6565a66aaaa669656687e1f98079e019f87e0679e1e6610667879e61),
  (0x1a959aa69569aa656a59a9a59956559969a994018667ffe0006679fe1ff9f867e606781801e, 0x1a959aa69569aa656a59a9a59955559969a9947e1f98079e019f87e0679e1e6608667879e61),
  (0x15a99565aa59566a569959699aa6a99a5959a9806199fff800199e7f87fe7e19f9819e06006, 0x15a99565aa59566a569959699aaaa99a5959a9f87e601e78067e1f819e7879984199e1e7981),
  (0x2a566a9a55a6a995a966a69665595665a6a655806199fff800199e7f87fe7e19f9819e06006, 0x2a566a9a55a6a995a966a69665555665a6a655f87e601e78067e1f819e7879982199e1e7981),
  (0x16a65596a96559a95a6565a66a9aa669656699e018667ffe0006679fe1ff9f867e606781800, 0x16a65596a96559a95a6565a66aaaa669656699e1f98079e019f87e0679e1e6610667879e607),
  (0x2959aa69569aa656a59a9a59956559969a9965e018667ffe0006679fe1ff9f867e606781800, 0x2959aa69569aa656a59a9a59955559969a9965e1f98079e019f87e0679e1e6608667879e607),
  (0x1a99565aa59566a569959699aa6a99a5959a587806199fff800199e7f87fe7e19f9819e0600, 0x1a99565aa59566a569959699aaaa99a5959a5987e601e78067e1f819e7879984199e1e7981f),
  (0x2566a9a55a6a995a966a69665595665a6a65a47806199fff800199e7f87fe7e19f9819e0600, 0x2566a9a55a6a995a966a69665555665a6a65a587e601e78067e1f819e7879982199e1e7981f),
  (0x2a65596a96559a95a6565a66a9aa66965669581e018667ffe0006679fe1ff9f867e60678180, 0x2a65596a96559a95a6565a66aaaa66965669581f98079e019f87e0679e1e6610667879e607f),
  (0x159aa69569aa656a59a9a59956559969a996a41e018667ffe0006679fe1ff9f867e60678180, 0x159aa69569aa656a59a9a59955559969a996a41f98079e019f87e0679e1e6608667879e607f),
  (0x299565aa59566a569959699aa6a99a5959a56807806199fff800199e7f87fe7e19f9819e060, 0x299565aa59566a569959699aaaa99a5959a5687e601e78067e1f819e7879984199e1e7981f9),
  (0x166a9a55a6a995a966a69665595665a6a65a9407806199fff800199e7f87fe7e19f9819e060, 0x166a9a55a6a995a966a69665555665a6a65a947e601e78067e1f819e7879982199e1e7981f9),
  (0x265596a96559a95a6565a66a9aa669656695a801e018667ffe0006679fe1ff9f867e6067818, 0x265596a96559a95a6565a66aaaa669656695a9f98079e019f87e0679e1e6610667879e607e1),
  (0x19aa69569aa656a59a9a59956559969a996a5401e018667ffe0006679fe1ff9f867e6067818, 0x19aa69569aa656a59a9a59955559969a996a55f98079e019f87e0679e1e6608667879e607e1),
  (0x19565aa59566a569959699aa6a99a5959a56a8007806199fff800199e7f87fe7e19f9819e06, 0x19565aa59566a569959699aaaa99a5959a56a9e601e78067e1f819e7879984199e1e7981f87),
  (0x26a9a55a6a995a966a69665595665a6a65a954007806199fff800199e7f87fe7e19f9819e06, 0x26a9a55a6a995a966a69665555665a6a65a955e601e78067e1f819e7879982199e1e7981f87),
  (0x25596a96559a95a6565a66a9aa669656695a99801e018667ffe0006679fe1ff9f867e606780, 0x25596a96559a95a6565a66aaaa669656695a9998079e019f87e0679e1e6610667879e607e1f),
  (0x1aa69569aa656a59a9a59956559969a996a565801e018667ffe0006679fe1ff9f867e606780, 0x1aa69569aa656a59a9a59955559969a996a56598079e019f87e0679e1e6608667879e607e1f),
  (0x1565aa59566a569959699aa6a99a5959a56a686007806199fff800199e7f87fe7e19f9819e0, 0x1565aa59566a569959699aaaa99a5959a56a68601e78067e1f819e7879984199e1e7981f87f),
  (0x2a9a55a6a995a966a69665595665a6a65a95946007806199fff800199e7f87fe7e19f9819e0, 0x2a9a55a6a995a966a69665555665a6a65a9594601e78067e1f819e7879982199e1e7981f87f),
  (0x1596a96559a95a6565a66a9aa669656695a9981801e018667ffe0006679fe1ff9f867e60678, 0x1596a96559a95a6565a66aaaa669656695a9998079e019f87e0679e1e6610667879e607e1f9),
  (0x2a69569aa656a59a9a59956559969a996a56641801e018667ffe0006679fe1ff9f867e60678, 0x2a69569aa656a59a9a59955559969a996a56658079e019f87e0679e1e6608667879e607e1f9),
  (0x165aa59566a569959699aa6a99a5959a56a65806007806199fff800199e7f87fe7e19f9819e, 0x165aa59566a569959699aaaa99a5959a56a65801e78067e1f819e7879984199e1e7981f87e7),
  (0x29a55a6a995a966a69665595665a6a65a959a406007806199fff800199e7f87fe7e19f9819e, 0x29a55a6a995a966a69665555665a6a65a959a401e78067e1f819e7879982199e1e7981f87e7),
  (0x196a96559a95a6565a66a9aa669656695a995981801e018667ffe0006679fe1ff9f867e6066, 0x196a96559a95a6565a66aaaa669656695a9958079e019f87e0679e1e6610667879e607e1f99),
  (0x269569aa656a59a9a59956559969a996a566a581801e018667ffe0006679fe1ff9f867e6066, 0x269569aa656a59a9a59955559969a996a566a4079e019f87e0679e1e6608667879e607e1f99),
  (0x25aa59566a569959699aa6a99a5959a56a6559e06007806199fff800199e7f87fe7e19f9818, 0x25aa59566a569959699aaaa99a5959a56a65581e78067e1f819e7879984199e1e7981f87e61),
  (0x1a55a6a995a966a69665595665a6a65a959aa5e06007806199fff800199e7f87fe7e19f9818, 0x1a55a6a995a966a69665555665a6a65a959aa41e78067e1f819e7879982199e1e7981f87e61),
  (0x16a96559a95a6565a66a9aa669656695a99568781801e018667ffe0006679fe1ff9f867e606, 0x16a96559a95a6565a66aaaa669656695a9956879e019f87e0679e1e6610667879e607e1f981),
  (0x29569aa656a59a9a59956559969a996a566a94781801e018667ffe0006679fe1ff9f867e606, 0x29569aa656a59a9a59955559969a996a566a9479e019f87e0679e1e6608667879e607e1f981),
  (0x1aa59566a569959699aa6a99a5959a56a655999e06007806199fff800199e7f87fe7e19f980, 0x1aa59566a569959699aaaa99a5959a56a65599e78067e1f819e7879984199e1e7981f87e601),
  (0x255a6a995a966a69665595665a6a65a959aa659e06007806199fff800199e7f87fe7e19f980, 0x255a6a995a966a69665555665a6a65a959aa65e78067e1f819e7879982199e1e7981f87e601),
  (0x2a96559a95a6565a66a9aa669656695a9956586781801e018667ffe0006679fe1ff9f867e60, 0x2a96559a95a6565a66aaaa669656695a9956599e019f87e0679e1e6610667879e607e1f9807),
  (0x1569aa656a59a9a59956559969a996a566a9a46781801e018667ffe0006679fe1ff9f867e60, 0x1569aa656a59a9a59955559969a996a566a9a59e019f87e0679e1e6608667879e607e1f9807),
  (0x2a59566a569959699aa6a99a5959a56a65596819e06007806199fff800199e7f87fe7e19f98, 0x2a59566a569959699aaaa99a5959a56a65596878067e1f819e7879984199e1e7981f87e601f),
  (0x15a6a995a966a69665595665a6a65a959aa69419e06007806199fff800199e7f87fe7e19f98, 0x15a6a995a966a69665555665a6a65a959aa69478067e1f819e7879982199e1e7981f87e601f),
  (0x296559a95a6565a66a9aa669656695a99565a806781801e018667ffe0006679fe1ff9f867e6, 0x296559a95a6565a66aaaa669656695a99565a9e019f87e0679e1e6610667879e607e1f98079),
  (0x169aa656a59a9a59956559969a996a566a9a5406781801e018667ffe0006679fe1ff9f867e6, 0x169aa656a59a9a59955559969a996a566a9a55e019f87e0679e1e6608667879e607e1f98079),
  (0x259566a569959699aa6a99a5959a56a65596a9819e06007806199fff800199e7f87fe7e19f8, 0x259566a569959699aaaa99a5959a56a65596a98067e1f819e7879984199e1e7981f87e601e7),
  (0x1a6a995a966a69665595665a6a65a959aa6955819e06007806199fff800199e7f87fe7e19f8, 0x1a6a995a966a69665555665a6a65a959aa69558067e1f819e7879982199e1e7981f87e601e7),
  (0x16559a95a6565a66a9aa669656695a99565aa8606781801e018667ffe0006679fe1ff9f867e, 0x16559a95a6565a66aaaa669656695a99565aa8019f87e0679e1e6610667879e607e1f98079f),
  (0x29aa656a59a9a59956559969a996a566a9a554606781801e018667ffe0006679fe1ff9f867e, 0x29aa656a59a9a59955559969a996a566a9a554019f87e0679e1e6608667879e607e1f98079f),
  (0x19566a569959699aa6a99a5959a56a65596a999819e06007806199fff800199e7f87fe7e19e, 0x19566a569959699aaaa99a5959a56a65596a98067e1f819e7879984199e1e7981f87e601e79),
  (0x26a995a966a69665595665a6a65a959aa695659819e06007806199fff800199e7f87fe7e19e, 0x26a995a966a69665555665a6a65a959aa69564067e1f819e7879982199e1e7981f87e601e79),
  (0x2559a95a6565a66a9aa669656695a99565aa59e606781801e018667ffe0006679fe1ff9f866, 0x2559a95a6565a66aaaa669656695a99565aa5819f87e0679e1e6610667879e607e1f98079e1),
  (0x1aa656a59a9a59956559969a996a566a9a55a5e606781801e018667ffe0006679fe1ff9f866, 0x1aa656a59a9a59955559969a996a566a9a55a419f87e0679e1e6608667879e607e1f98079e1),
  (0x1566a569959699aa6a99a5959a56a65596a969f9819e06007806199fff800199e7f87fe7e18, 0x1566a569959699aaaa99a5959a56a65596a96867e1f819e7879984199e1e7981f87e601e781),
  (0x2a995a966a69665595665a6a65a959aa695695f9819e06007806199fff800199e7f87fe7e18, 0x2a995a966a69665555665a6a65a959aa69569467e1f819e7879982199e1e7981f87e601e781),
  (0x159a95a6565a66a9aa669656695a99565aa5987e606781801e018667ffe0006679fe1ff9f86, 0x159a95a6565a66aaaa669656695a99565aa5999f87e0679e1e6610667879e607e1f98079e01),
  (0x2a656a59a9a59956559969a996a566a9a55a647e606781801e018667ffe0006679fe1ff9f86, 0x2a656a59a9a59955559969a996a566a9a55a659f87e0679e1e6608667879e607e1f98079e01),
  (0x166a569959699aa6a99a5959a56a65596a96599f9819e06007806199fff800199e7f87fe7e0, 0x166a569959699aaaa99a5959a56a65596a96587e1f819e7879984199e1e7981f87e601e7807),
  (0x2995a966a69665595665a6a65a959aa69569a59f9819e06007806199fff800199e7f87fe7e0, 0x2995a966a69665555665a6a65a959aa69569a47e1f819e7879982199e1e7981f87e601e7807),
  (0x19a95a6565a66a9aa669656695a99565aa595867e606781801e018667ffe0006679fe1ff9f8, 0x19a95a6565a66aaaa669656695a99565aa5959f87e0679e1e6610667879e607e1f98079e019),
  (0x2656a59a9a59956559969a996a566a9a55a6a467e606781801e018667ffe0006679fe1ff9f8, 0x2656a59a9a59955559969a996a566a9a55a6a5f87e0679e1e6608667879e607e1f98079e019),
  (0x26a569959699aa6a99a5959a56a65596a9655819f9819e06007806199fff800199e7f87fe7e, 0x26a569959699aaaa99a5959a56a65596a96559e1f819e7879984199e1e7981f87e601e78067),
  (0x195a966a69665595665a6a65a959aa69569aa419f9819e06007806199fff800199e7f87fe7e, 0x195a966a69665555665a6a65a959aa69569aa5e1f819e7879982199e1e7981f87e601e78067),
  (0x1a95a6565a66a9aa669656695a99565aa59569867e606781801e018667ffe0006679fe1ff9e, 0x1a95a6565a66aaaa669656695a99565aa5956987e0679e1e6610667879e607e1f98079e019f),
  (0x256a59a9a59956559969a996a566a9a55a6a95867e606781801e018667ffe0006679fe1ff9e, 0x256a59a9a59955559969a996a566a9a55a6a9587e0679e1e6608667879e607e1f98079e019f),
  (0x2a569959699aa6a99a5959a56a65596a965599e19f9819e06007806199fff800199e7f87fe6, 0x2a569959699aaaa99a5959a56a65596a9655981f819e7879984199e1e7981f87e601e78067f),
  (0x15a966a69665595665a6a65a959aa69569aa65e19f9819e06007806199fff800199e7f87fe6, 0x15a966a69665555665a6a65a959aa69569aa641f819e7879982199e1e7981f87e601e78067f),
  (0x295a6565a66a9aa669656695a99565aa595669f867e606781801e018667ffe0006679fe1ff8, 0x295a6565a66aaaa669656695a99565aa5956687e0679e1e6610667879e607e1f98079e019f9),
  (0x16a59a9a59956559969a996a566a9a55a6a995f867e606781801e018667ffe0006679fe1ff8, 0x16a59a9a59955559969a996a566a9a55a6a9947e0679e1e6608667879e607e1f98079e019f9),
  (0x2569959699aa6a99a5959a56a65596a96559a87e19f9819e06007806199fff800199e7f87fe, 0x2569959699aaaa99a5959a56a65596a96559a9f819e7879984199e1e7981f87e601e78067e1),
  (0x1a966a69665595665a6a65a959aa69569aa6547e19f9819e06007806199fff800199e7f87fe, 0x1a966a69665555665a6a65a959aa69569aa655f819e7879982199e1e7981f87e601e78067e1),
  (0x15a6565a66a9aa669656695a99565aa59566a99f867e606781801e018667ffe0006679fe1fe, 0x15a6565a66aaaa669656695a99565aa59566a9e0679e1e6610667879e607e1f98079e019f87),
  (0x2a59a9a59956559969a996a566a9a55a6a99559f867e606781801e018667ffe0006679fe1fe, 0x2a59a9a59955559969a996a566a9a55a6a9955e0679e1e6608667879e607e1f98079e019f87),
  (0x169959699aa6a99a5959a56a65596a96559a99e7e19f9819e06007806199fff800199e7f87e, 0x169959699aaaa99a5959a56a65596a96559a99819e7879984199e1e7981f87e601e78067e1f),
  (0x2966a69665595665a6a65a959aa69569aa6565e7e19f9819e06007806199fff800199e7f87e, 0x2966a69665555665a6a65a959aa69569aa6565819e7879982199e1e7981f87e601e78067e1f),
  (0x1a6565a66a9aa669656695a99565aa59566a59f9f867e606781801e018667ffe0006679fe1e, 0x1a6565a66aaaa669656695a99565aa59566a580679e1e6610667879e607e1f98079e019f87f),
  (0x259a9a59956559969a996a566a9a55a6a995a5f9f867e606781801e018667ffe0006679fe1e, 0x259a9a59955559969a996a566a9a55a6a995a40679e1e6608667879e607e1f98079e019f87f),
  (0x29959699aa6a99a5959a56a65596a96559a959fe7e19f9819e06007806199fff800199e7f86, 0x29959699aaaa99a5959a56a65596a96559a95819e7879984199e1e7981f87e601e78067e1f9),
  (0x166a69665595665a6a65a959aa69569aa656a5fe7e19f9819e06007806199fff800199e7f86, 0x166a69665555665a6a65a959aa69569aa656a419e7879982199e1e7981f87e601e78067e1f9),
  (0x26565a66a9aa669656695a99565aa59566a569ff9f867e606781801e018667ffe0006679fe0, 0x26565a66aaaa669656695a99565aa59566a568679e1e6610667879e607e1f98079e019f87e1),
  (0x19a9a59956559969a996a566a9a55a6a995a95ff9f867e606781801e018667ffe0006679fe0, 0x19a9a59955559969a996a566a9a55a6a995a94679e1e6608667879e607e1f98079e019f87e1),
  (0x1959699aa6a99a5959a56a65596a96559a95a87fe7e19f9819e06007806199fff800199e7f8, 0x1959699aaaa99a5959a56a65596a96559a95a99e7879984199e1e7981f87e601e78067e1f81),
  (0x26a69665595665a6a65a959aa69569aa656a547fe7e19f9819e06007806199fff800199e7f8, 0x26a69665555665a6a65a959aa69569aa656a559e7879982199e1e7981f87e601e78067e1f81),
  (0x2565a66a9aa669656695a99565aa59566a56981ff9f867e606781801e018667ffe0006679fe, 0x2565a66aaaa669656695a99565aa59566a569879e1e6610667879e607e1f98079e019f87e07),
  (0x1a9a59956559969a996a566a9a55a6a995a9641ff9f867e606781801e018667ffe0006679fe, 0x1a9a59955559969a996a566a9a55a6a995a96479e1e6608667879e607e1f98079e019f87e07),
  (0x159699aa6a99a5959a56a65596a96559a95a6987fe7e19f9819e06007806199fff800199e7e, 0x159699aaaa99a5959a56a65596a96559a95a69e7879984199e1e7981f87e601e78067e1f819),
  (0x2a69665595665a6a65a959aa69569aa656a59587fe7e19f9819e06007806199fff800199e7e, 0x2a69665555665a6a65a959aa69569aa656a595e7879982199e1e7981f87e601e78067e1f819),
  (0x165a66a9aa669656695a99565aa59566a56999e1ff9f867e606781801e018667ffe0006679e, 0x165a66aaaa669656695a99565aa59566a569999e1e6610667879e607e1f98079e019f87e067),
  (0x29a59956559969a996a566a9a55a6a995a9665e1ff9f867e606781801e018667ffe0006679e, 0x29a59955559969a996a566a9a55a6a995a96659e1e6608667879e607e1f98079e019f87e067),
  (0x19699aa6a99a5959a56a65596a96559a95a659f87fe7e19f9819e06007806199fff800199e6, 0x19699aaaa99a5959a56a65596a96559a95a6587879984199e1e7981f87e601e78067e1f819f),
  (0x269665595665a6a65a959aa69569aa656a59a5f87fe7e19f9819e06007806199fff800199e6, 0x269665555665a6a65a959aa69569aa656a59a47879982199e1e7981f87e601e78067e1f819f),
  (0x25a66a9aa669656695a99565aa59566a569959fe1ff9f867e606781801e018667ffe0006678, 0x25a66aaaa669656695a99565aa59566a569959e1e6610667879e607e1f98079e019f87e0679),
  (0x1a59956559969a996a566a9a55a6a995a966a5fe1ff9f867e606781801e018667ffe0006678, 0x1a59955559969a996a566a9a55a6a995a966a5e1e6608667879e607e1f98079e019f87e0679),
  (0x1699aa6a99a5959a56a65596a96559a95a65687f87fe7e19f9819e06007806199fff800199e, 0x1699aaaa99a5959a56a65596a96559a95a6569879984199e1e7981f87e601e78067e1f819e7),
  (0x29665595665a6a65a959aa69569aa656a59a947f87fe7e19f9819e06007806199fff800199e, 0x29665555665a6a65a959aa69569aa656a59a95879982199e1e7981f87e601e78067e1f819e7),
  (0x1a66a9aa669656695a99565aa59566a56995999fe1ff9f867e606781801e018667ffe000666, 0x1a66aaaa669656695a99565aa59566a56995981e6610667879e607e1f98079e019f87e0679f),
  (0x259956559969a996a566a9a55a6a995a966a659fe1ff9f867e606781801e018667ffe000666, 0x259955559969a996a566a9a55a6a995a966a641e6608667879e607e1f98079e019f87e0679f),
  (0x299aa6a99a5959a56a65596a96559a95a65659e7f87fe7e19f9819e06007806199fff800198, 0x299aaaa99a5959a56a65596a96559a95a6565879984199e1e7981f87e601e78067e1f819e79),
  (0x1665595665a6a65a959aa69569aa656a59a9a5e7f87fe7e19f9819e06007806199fff800198, 0x1665555665a6a65a959aa69569aa656a59a9a479982199e1e7981f87e601e78067e1f819e79),
  (0x266a9aa669656695a99565aa59566a5699596879fe1ff9f867e606781801e018667ffe00066, 0x266aaaa669656695a99565aa59566a56995969e6610667879e607e1f98079e019f87e0679e1),
  (0x19956559969a996a566a9a55a6a995a966a69479fe1ff9f867e606781801e018667ffe00066, 0x19955559969a996a566a9a55a6a995a966a695e6608667879e607e1f98079e019f87e0679e1),
  (0x19aa6a99a5959a56a65596a96559a95a6565a99e7f87fe7e19f9819e06007806199fff80018, 0x19aaaa99a5959a56a65596a96559a95a6565a99984199e1e7981f87e601e78067e1f819e787),
  (0x265595665a6a65a959aa69569aa656a59a9a559e7f87fe7e19f9819e06007806199fff80018, 0x265555665a6a65a959aa69569aa656a59a9a559982199e1e7981f87e601e78067e1f819e787),
  (0x26a9aa669656695a99565aa59566a569959698679fe1ff9f867e606781801e018667ffe0006, 0x26aaaa669656695a99565aa59566a5699596986610667879e607e1f98079e019f87e0679e1f),
  (0x1956559969a996a566a9a55a6a995a966a6964679fe1ff9f867e606781801e018667ffe0006, 0x1955559969a996a566a9a55a6a995a966a69646608667879e607e1f98079e019f87e0679e1f),
  (0x1aa6a99a5959a56a65596a96559a95a6565a6999e7f87fe7e19f9819e06007806199fff8000, 0x1aaaa99a5959a56a65596a96559a95a6565a69984199e1e7981f87e601e78067e1f819e7879),
  (0x25595665a6a65a959aa69569aa656a59a9a59599e7f87fe7e19f9819e06007806199fff8000, 0x25555665a6a65a959aa69569aa656a59a9a595982199e1e7981f87e601e78067e1f819e7879),
  (0x2a9aa669656695a99565aa59566a56995969986679fe1ff9f867e606781801e018667ffe000, 0x2aaaa669656695a99565aa59566a5699596998610667879e607e1f98079e019f87e0679e1e7),
  (0x156559969a996a566a9a55a6a995a966a696646679fe1ff9f867e606781801e018667ffe000, 0x155559969a996a566a9a55a6a995a966a69664608667879e607e1f98079e019f87e0679e1e7),
  (0x2a6a99a5959a56a65596a96559a95a6565a668199e7f87fe7e19f9819e06007806199fff800, 0x2aaa99a5959a56a65596a96559a95a6565a66984199e1e7981f87e601e78067e1f819e78799),
  (0x1595665a6a65a959aa69569aa656a59a9a5994199e7f87fe7e19f9819e06007806199fff800, 0x1555665a6a65a959aa69569aa656a59a9a599582199e1e7981f87e601e78067e1f819e78799),
  (0x29aa669656695a99565aa59566a569959699a806679fe1ff9f867e606781801e018667ffe00, 0x2aaa669656695a99565aa59566a569959699a810667879e607e1f98079e019f87e0679e1e67),
  (0x16559969a996a566a9a55a6a995a966a69665406679fe1ff9f867e606781801e018667ffe00, 0x15559969a996a566a9a55a6a995a966a69665408667879e607e1f98079e019f87e0679e1e67),
  (0x26a99a5959a56a65596a96559a95a6565a66a80199e7f87fe7e19f9819e06007806199fff80, 0x2aa99a5959a56a65596a96559a95a6565a66a84199e1e7981f87e601e78067e1f819e787999),
  (0x195665a6a65a959aa69569aa656a59a9a599540199e7f87fe7e19f9819e06007806199fff80, 0x155665a6a65a959aa69569aa656a59a9a599542199e1e7981f87e601e78067e1f819e787999),
  (0x1aa669656695a99565aa59566a569959699aa8006679fe1ff9f867e606781801e018667ffe0, 0x2aa669656695a99565aa59566a569959699aa90667879e607e1f98079e019f87e0679e1e661),
  (0x2559969a996a566a9a55a6a995a966a6966554006679fe1ff9f867e606781801e018667ffe0, 0x1559969a996a566a9a55a6a995a966a69665548667879e607e1f98079e019f87e0679e1e661),
  (0x20000000000000000000000000000000000000, 0x3ffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000),
  (0x3ccc3c30cfc0f033fc30ff303c0fcc30f0ccf55555555555555555555555555555555555554, 0x3ffccc300f00303cc0cfcc3f3ff0ff3ccc000f5555555555555555555555555555555555552),
  (0x3ccc3c30cfc0f033fc30ff303c0fcc30f0ccf8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3ffccc300f00303cc0cfcc3f3ff0ff3ccc000eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac),
  (0x3330f0c33f03c0cff0c3fcc0f03f30c3c333dd54cd2cacd2b532acb54b2acd4ad32b2d33554, 0x3fff330c03c00c0f3033f30fcffc3fcf33000354cd2cacd2b532acb54b2acd4ad32b2d3354c),
  (0x3330f0c33f03c0cff0c3fcc0f03f30c3c333ecab32d3532d4acd534ab4d532b52cd4d2ccaaa, 0x3fff330c03c00c0f3033f30fcffc3fcf330002ab32d3532d4acd534ab4d532b52cd4d2ccab2),
  (0xcc3c30cfc0f033fc30ff303c0fcc30f0ccf7d5334b2b34ad4cab2d52cab352b4cacb4cd554, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc0035334b2b34ad4cab2d52cab352b4cacb4cd534),
  (0xcc3c30cfc0f033fc30ff303c0fcc30f0ccfbcaccb4d4cb52b354d2ad354cad4b3534b32aaa, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc002accb4d4cb52b354d2ad354cad4b3534b32aca),
  (0x330f0c33f03c0cff0c3fcc0f03f30c3c333df14cd2cacd2b532acb54b2acd4ad32b2d335554, 0x3fff330c03c00c0f3033f30fcffc3fcf330034cd2cacd2b532acb54b2acd4ad32b2d3354d4),
  (0x330f0c33f03c0cff0c3fcc0f03f30c3c333ef0b32d3532d4acd534ab4d532b52cd4d2ccaaaa, 0x3fff330c03c00c0f3033f30fcffc3fcf33002b32d3532d4acd534ab4d532b52cd4d2ccab2a),
  (0xc3c30cfc0f033fc30ff303c0fcc30f0ccf7cd334b2b34ad4cab2d52cab352b4cacb4cd5554, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc03334b2b34ad4cab2d52cab352b4cacb4cd5354),
  (0xc3c30cfc0f033fc30ff303c0fcc30f0ccfbccccb4d4cb52b354d2ad354cad4b3534b32aaaa, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc02ccb4d4cb52b354d2ad354cad4b3534b32acaa),
  (0x30f0c33f03c0cff0c3fcc0f03f30c3c333df30cd2cacd2b532acb54b2acd4ad32b2d3355554, 0x3fff330c03c00c0f3033f30fcffc3fcf3302cd2cacd2b532acb54b2acd4ad32b2d3354d54),
  (0x30f0c33f03c0cff0c3fcc0f03f30c3c333ef3132d3532d4acd534ab4d532b52cd4d2ccaaaaa, 0x3fff330c03c00c0f3033f30fcffc3fcf330332d3532d4acd534ab4d532b52cd4d2ccab2aa),
  (0x3c30cfc0f033fc30ff303c0fcc30f0ccf7ccd34b2b34ad4cab2d52cab352b4cacb4cd5554c, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc334b2b34ad4cab2d52cab352b4cacb4cd5354c),
  (0x3c30cfc0f033fc30ff303c0fcc30f0ccfbccccb4d4cb52b354d2ad354cad4b3534b32aaab2, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccc2cb4d4cb52b354d2ad354cad4b3534b32acab2),
  (0xf0c33f03c0cff0c3fcc0f03f30c3c333df330d2cacd2b532acb54b2acd4ad32b2d33555534, 0x3fff330c03c00c0f3033f30fcffc3fcf332d2cacd2b532acb54b2acd4ad32b2d3354d534),
  (0xf0c33f03c0cff0c3fcc0f03f30c3c333ef3312d3532d4acd534ab4d532b52cd4d2ccaaaaca, 0x3fff330c03c00c0f3033f30fcffc3fcf3332d3532d4acd534ab4d532b52cd4d2ccab2aca),
  (0x3c30cfc0f033fc30ff303c0fcc30f0ccf7ccc14b2b34ad4cab2d52cab352b4cacb4cd5554cc, 0xfffccc300f00303cc0cfcc3f3ff0ff3ccf4b2b34ad4cab2d52cab352b4cacb4cd5354cc),
  (0x3c30cfc0f033fc30ff303c0fcc30f0ccfbccc0b4d4cb52b354d2ad354cad4b3534b32aaab32, 0xfffccc300f00303cc0cfcc3f3ff0ff3cceb4d4cb52b354d2ad354cad4b3534b32acab32),
  (0x30c33f03c0cff0c3fcc0f03f30c3c333df330d2cacd2b532acb54b2acd4ad32b2d335555334, 0x30003fff330c03c00c0f3033f30fcffc3fcf332cacd2b532acb54b2acd4ad32b2d3354d5334),
  (0x30c33f03c0cff0c3fcc0f03f30c3c333ef330cd3532d4acd534ab4d532b52cd4d2ccaaaacca, 0x30003fff330c03c00c0f3033f30fcffc3fcf32d3532d4acd534ab4d532b52cd4d2ccab2acca),
  (0x30cfc0f033fc30ff303c0fcc30f0ccf7ccc3cb2b34ad4cab2d52cab352b4cacb4cd5554cd4, 0xc000fffccc300f00303cc0cfcc3f3ff0ff3ceb2b34ad4cab2d52cab352b4cacb4cd5354cd4),
  (0x30cfc0f033fc30ff303c0fcc30f0ccfbccc3d4d4cb52b354d2ad354cad4b3534b32aaab32a, 0xc000fffccc300f00303cc0cfcc3f3ff0ff3cf4d4cb52b354d2ad354cad4b3534b32acab32a),
  (0xc33f03c0cff0c3fcc0f03f30c3c333df330f0cacd2b532acb54b2acd4ad32b2d335555334c, 0x330003fff330c03c00c0f3033f30fcffc3fcf2cacd2b532acb54b2acd4ad32b2d3354d5334c),
  (0xc33f03c0cff0c3fcc0f03f30c3c333ef330f13532d4acd534ab4d532b52cd4d2ccaaaaccb2, 0x330003fff330c03c00c0f3033f30fcffc3fcf33532d4acd534ab4d532b52cd4d2ccab2accb2),
  (0x30cfc0f033fc30ff303c0fcc30f0ccf7ccc3c12b34ad4cab2d52cab352b4cacb4cd5554cd2c, 0xcc000fffccc300f00303cc0cfcc3f3ff0ff3f2b34ad4cab2d52cab352b4cacb4cd5354cd2c),
  (0x30cfc0f033fc30ff303c0fcc30f0ccfbccc3c0d4cb52b354d2ad354cad4b3534b32aaab32d2, 0xcc000fffccc300f00303cc0cfcc3f3ff0ff3ed4cb52b354d2ad354cad4b3534b32acab32d2),
  (0x33f03c0cff0c3fcc0f03f30c3c333df330f0cacd2b532acb54b2acd4ad32b2d335555334b4, 0x3330003fff330c03c00c0f3033f30fcffc3fceacd2b532acb54b2acd4ad32b2d3354d5334b4),
  (0x33f03c0cff0c3fcc0f03f30c3c333ef330f0d532d4acd534ab4d532b52cd4d2ccaaaaccb4a, 0x3330003fff330c03c00c0f3033f30fcffc3fcf532d4acd534ab4d532b52cd4d2ccab2accb4a),
  (0xcfc0f033fc30ff303c0fcc30f0ccf7ccc3c30b34ad4cab2d52cab352b4cacb4cd5554cd2cc, 0x3ccc000fffccc300f00303cc0cfcc3f3ff0ff2b34ad4cab2d52cab352b4cacb4cd5354cd2cc),
  (0xcfc0f033fc30ff303c0fcc30f0ccfbccc3c314cb52b354d2ad354cad4b3534b32aaab32d32, 0x3ccc000fffccc300f00303cc0cfcc3f3ff0ff34cb52b354d2ad354cad4b3534b32acab32d32),
  (0x33f03c0cff0c3fcc0f03f30c3c333df330f0c0cd2b532acb54b2acd4ad32b2d335555334b2c, 0xf330003fff330c03c00c0f3033f30fcffc3fecd2b532acb54b2acd4ad32b2d3354d5334b2c),
  (0x33f03c0cff0c3fcc0f03f30c3c333ef330f0c132d4acd534ab4d532b52cd4d2ccaaaaccb4d2, 0xf330003fff330c03c00c0f3033f30fcffc3ff32d4acd534ab4d532b52cd4d2ccab2accb4d2),
  (0xfc0f033fc30ff303c0fcc30f0ccf7ccc3c30d34ad4cab2d52cab352b4cacb4cd5554cd2cac, 0x33ccc000fffccc300f00303cc0cfcc3f3ff0ff34ad4cab2d52cab352b4cacb4cd5354cd2cac),
  (0xfc0f033fc30ff303c0fcc30f0ccfbccc3c30ccb52b354d2ad354cad4b3534b32aaab32d352, 0x33ccc000fffccc300f00303cc0cfcc3f3ff0fecb52b354d2ad354cad4b3534b32acab32d352),
  (0x3f03c0cff0c3fcc0f03f30c3c333df330f0c30d2b532acb54b2acd4ad32b2d335555334b2b4, 0x3cf330003fff330c03c00c0f3033f30fcffc3ed2b532acb54b2acd4ad32b2d3354d5334b2b4),
  (0x3f03c0cff0c3fcc0f03f30c3c333ef330f0c312d4acd534ab4d532b52cd4d2ccaaaaccb4d4a, 0x3cf330003fff330c03c00c0f3033f30fcffc3f2d4acd534ab4d532b52cd4d2ccab2accb4d4a),
  (0x3c0f033fc30ff303c0fcc30f0ccf7ccc3c30cd4ad4cab2d52cab352b4cacb4cd5554cd2cacc, 0x3f3ccc000fffccc300f00303cc0cfcc3f3ff0f4ad4cab2d52cab352b4cacb4cd5354cd2cacc),
  (0x3c0f033fc30ff303c0fcc30f0ccfbccc3c30ccb52b354d2ad354cad4b3534b32aaab32d3532, 0x3f3ccc000fffccc300f00303cc0cfcc3f3ff0eb52b354d2ad354cad4b3534b32acab32d3532),
  (0x303c0cff0c3fcc0f03f30c3c333df330f0c33d2b532acb54b2acd4ad32b2d335555334b2b34, 0x3fcf330003fff330c03c00c0f3033f30fcffc32b532acb54b2acd4ad32b2d3354d5334b2b34),
  (0x303c0cff0c3fcc0f03f30c3c333ef330f0c33cd4acd534ab4d532b52cd4d2ccaaaaccb4d4ca, 0x3fcf330003fff330c03c00c0f3033f30fcffc2d4acd534ab4d532b52cd4d2ccab2accb4d4ca),
  (0xf033fc30ff303c0fcc30f0ccf7ccc3c30cfcad4cab2d52cab352b4cacb4cd5554cd2cacd4, 0xff3ccc000fffccc300f00303cc0cfcc3f3ff2ad4cab2d52cab352b4cacb4cd5354cd2cacd4),
  (0xf033fc30ff303c0fcc30f0ccfbccc3c30cfd52b354d2ad354cad4b3534b32aaab32d3532a, 0xff3ccc000fffccc300f00303cc0cfcc3f3ff352b354d2ad354cad4b3534b32acab32d3532a),
  (0x3c0cff0c3fcc0f03f30c3c333df330f0c33f0b532acb54b2acd4ad32b2d335555334b2b34c, 0x3fcf330003fff330c03c00c0f3033f30fcffeb532acb54b2acd4ad32b2d3354d5334b2b34c),
  (0x3c0cff0c3fcc0f03f30c3c333ef330f0c33f14acd534ab4d532b52cd4d2ccaaaaccb4d4cb2, 0x3fcf330003fff330c03c00c0f3033f30fcfff4acd534ab4d532b52cd4d2ccab2accb4d4cb2),
  (0xf033fc30ff303c0fcc30f0ccf7ccc3c30cfc0d4cab2d52cab352b4cacb4cd5554cd2cacd2c, 0x30ff3ccc000fffccc300f00303cc0cfcc3f3fed4cab2d52cab352b4cacb4cd5354cd2cacd2c),
  (0xf033fc30ff303c0fcc30f0ccfbccc3c30cfc12b354d2ad354cad4b3534b32aaab32d3532d2, 0x30ff3ccc000fffccc300f00303cc0cfcc3f3ff2b354d2ad354cad4b3534b32acab32d3532d2),
  (0x3c0cff0c3fcc0f03f30c3c333df330f0c33f01532acb54b2acd4ad32b2d335555334b2b34ac, 0x3c3fcf330003fff330c03c00c0f3033f30fcff532acb54b2acd4ad32b2d3354d5334b2b34ac),
  (0x3c0cff0c3fcc0f03f30c3c333ef330f0c33f00acd534ab4d532b52cd4d2ccaaaaccb4d4cb52, 0x3c3fcf330003fff330c03c00c0f3033f30fcfeacd534ab4d532b52cd4d2ccab2accb4d4cb52),
  (0x3033fc30ff303c0fcc30f0ccf7ccc3c30cfc0d4cab2d52cab352b4cacb4cd5554cd2cacd2b4, 0x3f0ff3ccc000fffccc300f00303cc0cfcc3f3f4cab2d52cab352b4cacb4cd5354cd2cacd2b4),
  (0x3033fc30ff303c0fcc30f0ccfbccc3c30cfc0cb354d2ad354cad4b3534b32aaab32d3532d4a, 0x3f0ff3ccc000fffccc300f00303cc0cfcc3f3eb354d2ad354cad4b3534b32acab32d3532d4a),
  (0xcff0c3fcc0f03f30c3c333df330f0c33f03d32acb54b2acd4ad32b2d335555334b2b34ad4, 0x3fc3fcf330003fff330c03c00c0f3033f30fcf32acb54b2acd4ad32b2d3354d5334b2b34ad4),
  (0xcff0c3fcc0f03f30c3c333ef330f0c33f03ccd534ab4d532b52cd4d2ccaaaaccb4d4cb52a, 0x3fc3fcf330003fff330c03c00c0f3033f30fcecd534ab4d532b52cd4d2ccab2accb4d4cb52a),
  (0x33fc30ff303c0fcc30f0ccf7ccc3c30cfc0f0cab2d52cab352b4cacb4cd5554cd2cacd2b54, 0x3ff0ff3ccc000fffccc300f00303cc0cfcc3f2cab2d52cab352b4cacb4cd5354cd2cacd2b54),
  (0x33fc30ff303c0fcc30f0ccfbccc3c30cfc0f1354d2ad354cad4b3534b32aaab32d3532d4aa, 0x3ff0ff3ccc000fffccc300f00303cc0cfcc3f3354d2ad354cad4b3534b32acab32d3532d4aa),
  (0xcff0c3fcc0f03f30c3c333df330f0c33f03c12acb54b2acd4ad32b2d335555334b2b34ad4c, 0xffc3fcf330003fff330c03c00c0f3033f30ff2acb54b2acd4ad32b2d3354d5334b2b34ad4c),
  (0xcff0c3fcc0f03f30c3c333ef330f0c33f03c0d534ab4d532b52cd4d2ccaaaaccb4d4cb52b2, 0xffc3fcf330003fff330c03c00c0f3033f30fed534ab4d532b52cd4d2ccab2accb4d4cb52b2),
  (0x33fc30ff303c0fcc30f0ccf7ccc3c30cfc0f00ab2d52cab352b4cacb4cd5554cd2cacd2b534, 0x33ff0ff3ccc000fffccc300f00303cc0cfcc3eab2d52cab352b4cacb4cd5354cd2cacd2b534),
  (0x33fc30ff303c0fcc30f0ccfbccc3c30cfc0f0154d2ad354cad4b3534b32aaab32d3532d4aca, 0x33ff0ff3ccc000fffccc300f00303cc0cfcc3f54d2ad354cad4b3534b32acab32d3532d4aca),
  (0xff0c3fcc0f03f30c3c333df330f0c33f03c0cacb54b2acd4ad32b2d335555334b2b34ad4cc, 0x3cffc3fcf330003fff330c03c00c0f3033f30eacb54b2acd4ad32b2d3354d5334b2b34ad4cc),
  (0xff0c3fcc0f03f30c3c333ef330f0c33f03c0d534ab4d532b52cd4d2ccaaaaccb4d4cb52b32, 0x3cffc3fcf330003fff330c03c00c0f3033f30f534ab4d532b52cd4d2ccab2accb4d4cb52b32),
  (0x3fc30ff303c0fcc30f0ccf7ccc3c30cfc0f030b2d52cab352b4cacb4cd5554cd2cacd2b532c, 0x3f3ff0ff3ccc000fffccc300f00303cc0cfcc2b2d52cab352b4cacb4cd5354cd2cacd2b532c),
  (0x3fc30ff303c0fcc30f0ccfbccc3c30cfc0f0314d2ad354cad4b3534b32aaab32d3532d4acd2, 0x3f3ff0ff3ccc000fffccc300f00303cc0cfcc34d2ad354cad4b3534b32acab32d3532d4acd2),
  (0x3f0c3fcc0f03f30c3c333df330f0c33f03c0cccb54b2acd4ad32b2d335555334b2b34ad4cac, 0xfcffc3fcf330003fff330c03c00c0f3033f32cb54b2acd4ad32b2d3354d5334b2b34ad4cac),
  (0x3f0c3fcc0f03f30c3c333ef330f0c33f03c0cd34ab4d532b52cd4d2ccaaaaccb4d4cb52b352, 0xfcffc3fcf330003fff330c03c00c0f3033f3334ab4d532b52cd4d2ccab2accb4d4cb52b352),
  (0x3c30ff303c0fcc30f0ccf7ccc3c30cfc0f033d2d52cab352b4cacb4cd5554cd2cacd2b532ac, 0x3f3ff0ff3ccc000fffccc300f00303cc0cfcf2d52cab352b4cacb4cd5354cd2cacd2b532ac),
  (0x3c30ff303c0fcc30f0ccfbccc3c30cfc0f033cd2ad354cad4b3534b32aaab32d3532d4acd52, 0x3f3ff0ff3ccc000fffccc300f00303cc0cfced2ad354cad4b3534b32acab32d3532d4acd52),
  (0x30c3fcc0f03f30c3c333df330f0c33f03c0cfcb54b2acd4ad32b2d335555334b2b34ad4cab4, 0x30fcffc3fcf330003fff330c03c00c0f3033f2b54b2acd4ad32b2d3354d5334b2b34ad4cab4),
  (0x30c3fcc0f03f30c3c333ef330f0c33f03c0cfd4ab4d532b52cd4d2ccaaaaccb4d4cb52b354a, 0x30fcffc3fcf330003fff330c03c00c0f3033f34ab4d532b52cd4d2ccab2accb4d4cb52b354a),
  (0x30ff303c0fcc30f0ccf7ccc3c30cfc0f033fcd52cab352b4cacb4cd5554cd2cacd2b532acc, 0xc3f3ff0ff3ccc000fffccc300f00303cc0cfed52cab352b4cacb4cd5354cd2cacd2b532acc),
  (0x30ff303c0fcc30f0ccfbccc3c30cfc0f033fd2ad354cad4b3534b32aaab32d3532d4acd532, 0xc3f3ff0ff3ccc000fffccc300f00303cc0cff2ad354cad4b3534b32acab32d3532d4acd532),
  (0xc3fcc0f03f30c3c333df330f0c33f03c0cff154b2acd4ad32b2d335555334b2b34ad4cab2c, 0x330fcffc3fcf330003fff330c03c00c0f3033f54b2acd4ad32b2d3354d5334b2b34ad4cab2c),
  (0xc3fcc0f03f30c3c333ef330f0c33f03c0cff0ab4d532b52cd4d2ccaaaaccb4d4cb52b354d2, 0x330fcffc3fcf330003fff330c03c00c0f3033eab4d532b52cd4d2ccab2accb4d4cb52b354d2),
  (0x30ff303c0fcc30f0ccf7ccc3c30cfc0f033fc152cab352b4cacb4cd5554cd2cacd2b532acb4, 0x3cc3f3ff0ff3ccc000fffccc300f00303cc0cf52cab352b4cacb4cd5354cd2cacd2b532acb4),
  (0x30ff303c0fcc30f0ccfbccc3c30cfc0f033fc0ad354cad4b3534b32aaab32d3532d4acd534a, 0x3cc3f3ff0ff3ccc000fffccc300f00303cc0cead354cad4b3534b32acab32d3532d4acd534a),
  (0x3fcc0f03f30c3c333df330f0c33f03c0cff0d4b2acd4ad32b2d335555334b2b34ad4cab2d4, 0x3f30fcffc3fcf330003fff330c03c00c0f30334b2acd4ad32b2d3354d5334b2b34ad4cab2d4),
  (0x3fcc0f03f30c3c333ef330f0c33f03c0cff0cb4d532b52cd4d2ccaaaaccb4d4cb52b354d2a, 0x3f30fcffc3fcf330003fff330c03c00c0f3032b4d532b52cd4d2ccab2accb4d4cb52b354d2a),
  (0xff303c0fcc30f0ccf7ccc3c30cfc0f033fc312cab352b4cacb4cd5554cd2cacd2b532acb54, 0xfcc3f3ff0ff3ccc000fffccc300f00303cc0f2cab352b4cacb4cd5354cd2cacd2b532acb54),
  (0xff303c0fcc30f0ccfbccc3c30cfc0f033fc30d354cad4b3534b32aaab32d3532d4acd534aa, 0xfcc3f3ff0ff3ccc000fffccc300f00303cc0ed354cad4b3534b32acab32d3532d4acd534aa),
  (0x3fcc0f03f30c3c333df330f0c33f03c0cff0c0b2acd4ad32b2d335555334b2b34ad4cab2d54, 0x33f30fcffc3fcf330003fff330c03c00c0f302b2acd4ad32b2d3354d5334b2b34ad4cab2d54),
  (0x3fcc0f03f30c3c333ef330f0c33f03c0cff0c14d532b52cd4d2ccaaaaccb4d4cb52b354d2aa, 0x33f30fcffc3fcf330003fff330c03c00c0f3034d532b52cd4d2ccab2accb4d4cb52b354d2aa),
  (0x3f303c0fcc30f0ccf7ccc3c30cfc0f033fc30ccab352b4cacb4cd5554cd2cacd2b532acb54c, 0xcfcc3f3ff0ff3ccc000fffccc300f00303cc2cab352b4cacb4cd5354cd2cacd2b532acb54c),
  (0x3f303c0fcc30f0ccfbccc3c30cfc0f033fc30d354cad4b3534b32aaab32d3532d4acd534ab2, 0xcfcc3f3ff0ff3ccc000fffccc300f00303cc3354cad4b3534b32acab32d3532d4acd534ab2),
  (0x3cc0f03f30c3c333df330f0c33f03c0cff0c3d2acd4ad32b2d335555334b2b34ad4cab2d52c, 0x33f30fcffc3fcf330003fff330c03c00c0f332acd4ad32b2d3354d5334b2b34ad4cab2d52c),
  (0x3cc0f03f30c3c333ef330f0c33f03c0cff0c3cd532b52cd4d2ccaaaaccb4d4cb52b354d2ad2, 0x33f30fcffc3fcf330003fff330c03c00c0f32d532b52cd4d2ccab2accb4d4cb52b354d2ad2),
  (0x3303c0fcc30f0ccf7ccc3c30cfc0f033fc30fcab352b4cacb4cd5554cd2cacd2b532acb54b4, 0xcfcc3f3ff0ff3ccc000fffccc300f00303ceab352b4cacb4cd5354cd2cacd2b532acb54b4),
  (0x3303c0fcc30f0ccfbccc3c30cfc0f033fc30fd54cad4b3534b32aaab32d3532d4acd534ab4a, 0xcfcc3f3ff0ff3ccc000fffccc300f00303cf54cad4b3534b32acab32d3532d4acd534ab4a),
  (0xc0f03f30c3c333df330f0c33f03c0cff0c3fcacd4ad32b2d335555334b2b34ad4cab2d52cc, 0x3033f30fcffc3fcf330003fff330c03c00c0f2acd4ad32b2d3354d5334b2b34ad4cab2d52cc),
  (0xc0f03f30c3c333ef330f0c33f03c0cff0c3fd532b52cd4d2ccaaaaccb4d4cb52b354d2ad32, 0x3033f30fcffc3fcf330003fff330c03c00c0f3532b52cd4d2ccab2accb4d4cb52b354d2ad32),
  (0x303c0fcc30f0ccf7ccc3c30cfc0f033fc30ff0b352b4cacb4cd5554cd2cacd2b532acb54b2c, 0xc0cfcc3f3ff0ff3ccc000fffccc300f00303eb352b4cacb4cd5354cd2cacd2b532acb54b2c),
  (0x303c0fcc30f0ccfbccc3c30cfc0f033fc30ff14cad4b3534b32aaab32d3532d4acd534ab4d2, 0xc0cfcc3f3ff0ff3ccc000fffccc300f00303f4cad4b3534b32acab32d3532d4acd534ab4d2),
  (0xf03f30c3c333df330f0c33f03c0cff0c3fcccd4ad32b2d335555334b2b34ad4cab2d52cac, 0x33033f30fcffc3fcf330003fff330c03c00c0ecd4ad32b2d3354d5334b2b34ad4cab2d52cac),
  (0xf03f30c3c333ef330f0c33f03c0cff0c3fcd32b52cd4d2ccaaaaccb4d4cb52b354d2ad352, 0x33033f30fcffc3fcf330003fff330c03c00c0f32b52cd4d2ccab2accb4d4cb52b354d2ad352),
  (0x3c0fcc30f0ccf7ccc3c30cfc0f033fc30ff31352b4cacb4cd5554cd2cacd2b532acb54b2ac, 0x3cc0cfcc3f3ff0ff3ccc000fffccc300f00303352b4cacb4cd5354cd2cacd2b532acb54b2ac),
  (0x3c0fcc30f0ccfbccc3c30cfc0f033fc30ff30cad4b3534b32aaab32d3532d4acd534ab4d52, 0x3cc0cfcc3f3ff0ff3ccc000fffccc300f00302cad4b3534b32acab32d3532d4acd534ab4d52),
  (0xf03f30c3c333df330f0c33f03c0cff0c3fcc0d4ad32b2d335555334b2b34ad4cab2d52cab4, 0xf3033f30fcffc3fcf330003fff330c03c00c2d4ad32b2d3354d5334b2b34ad4cab2d52cab4),
  (0xf03f30c3c333ef330f0c33f03c0cff0c3fcc12b52cd4d2ccaaaaccb4d4cb52b354d2ad354a, 0xf3033f30fcffc3fcf330003fff330c03c00c32b52cd4d2ccab2accb4d4cb52b354d2ad354a),
  (0x3c0fcc30f0ccf7ccc3c30cfc0f033fc30ff30152b4cacb4cd5554cd2cacd2b532acb54b2acc, 0x3cc0cfcc3f3ff0ff3ccc000fffccc300f003352b4cacb4cd5354cd2cacd2b532acb54b2acc),
  (0x3c0fcc30f0ccfbccc3c30cfc0f033fc30ff300ad4b3534b32aaab32d3532d4acd534ab4d532, 0x3cc0cfcc3f3ff0ff3ccc000fffccc300f0032ad4b3534b32acab32d3532d4acd534ab4d532),
  (0x303f30c3c333df330f0c33f03c0cff0c3fcc0d4ad32b2d335555334b2b34ad4cab2d52cab34, 0xf3033f30fcffc3fcf330003fff330c03c00f4ad32b2d3354d5334b2b34ad4cab2d52cab34),
  (0x303f30c3c333ef330f0c33f03c0cff0c3fcc0cb52cd4d2ccaaaaccb4d4cb52b354d2ad354ca, 0xf3033f30fcffc3fcf330003fff330c03c00eb52cd4d2ccab2accb4d4cb52b354d2ad354ca),
  (0xfcc30f0ccf7ccc3c30cfc0f033fc30ff303d2b4cacb4cd5554cd2cacd2b532acb54b2acd4, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f0032b4cacb4cd5354cd2cacd2b532acb54b2acd4),
  (0xfcc30f0ccfbccc3c30cfc0f033fc30ff303cd4b3534b32aaab32d3532d4acd534ab4d532a, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f002d4b3534b32acab32d3532d4acd534ab4d532a),
  (0x3f30c3c333df330f0c33f03c0cff0c3fcc0f0ad32b2d335555334b2b34ad4cab2d52cab354, 0xc0f3033f30fcffc3fcf330003fff330c03c02ad32b2d3354d5334b2b34ad4cab2d52cab354),
  (0x3f30c3c333ef330f0c33f03c0cff0c3fcc0f152cd4d2ccaaaaccb4d4cb52b354d2ad354caa, 0xc0f3033f30fcffc3fcf330003fff330c03c0352cd4d2ccab2accb4d4cb52b354d2ad354caa),
  (0xfcc30f0ccf7ccc3c30cfc0f033fc30ff303c0b4cacb4cd5554cd2cacd2b532acb54b2acd4c, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f02b4cacb4cd5354cd2cacd2b532acb54b2acd4c),
  (0xfcc30f0ccfbccc3c30cfc0f033fc30ff303c14b3534b32aaab32d3532d4acd534ab4d532b2, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f034b3534b32acab32d3532d4acd534ab4d532b2),
  (0x3f30c3c333df330f0c33f03c0cff0c3fcc0f00d32b2d335555334b2b34ad4cab2d52cab352c, 0xc0f3033f30fcffc3fcf330003fff330c03c2d32b2d3354d5334b2b34ad4cab2d52cab352c),
  (0x3f30c3c333ef330f0c33f03c0cff0c3fcc0f012cd4d2ccaaaaccb4d4cb52b354d2ad354cad2, 0xc0f3033f30fcffc3fcf330003fff330c03c32cd4d2ccab2accb4d4cb52b354d2ad354cad2),
  (0x3cc30f0ccf7ccc3c30cfc0f033fc30ff303c0d4cacb4cd5554cd2cacd2b532acb54b2acd4ac, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f34cacb4cd5354cd2cacd2b532acb54b2acd4ac),
  (0x3cc30f0ccfbccc3c30cfc0f033fc30ff303c0cb3534b32aaab32d3532d4acd534ab4d532b52, 0x303cc0cfcc3f3ff0ff3ccc000fffccc300f2b3534b32acab32d3532d4acd534ab4d532b52),
  (0x330c3c333df330f0c33f03c0cff0c3fcc0f03d32b2d335555334b2b34ad4cab2d52cab352b4, 0xc0f3033f30fcffc3fcf330003fff330c03f32b2d3354d5334b2b34ad4cab2d52cab352b4),
  (0x330c3c333ef330f0c33f03c0cff0c3fcc0f03ccd4d2ccaaaaccb4d4cb52b354d2ad354cad4a, 0xc0f3033f30fcffc3fcf330003fff330c03ecd4d2ccab2accb4d4cb52b354d2ad354cad4a),
  (0xc30f0ccf7ccc3c30cfc0f033fc30ff303c0fccacb4cd5554cd2cacd2b532acb54b2acd4ad4, 0x300303cc0cfcc3f3ff0ff3ccc000fffccc300ecacb4cd5354cd2cacd2b532acb54b2acd4ad4),
  (0xc30f0ccfbccc3c30cfc0f033fc30ff303c0fd3534b32aaab32d3532d4acd534ab4d532b52a, 0x300303cc0cfcc3f3ff0ff3ccc000fffccc300f3534b32acab32d3532d4acd534ab4d532b52a),
  (0x30c3c333df330f0c33f03c0cff0c3fcc0f03f12b2d335555334b2b34ad4cab2d52cab352b4c, 0x3c00c0f3033f30fcffc3fcf330003fff330c032b2d3354d5334b2b34ad4cab2d52cab352b4c),
  (0x30c3c333ef330f0c33f03c0cff0c3fcc0f03f0d4d2ccaaaaccb4d4cb52b354d2ad354cad4b2, 0x3c00c0f3033f30fcffc3fcf330003fff330c02d4d2ccab2accb4d4cb52b354d2ad354cad4b2),
  (0x30f0ccf7ccc3c30cfc0f033fc30ff303c0fccacb4cd5554cd2cacd2b532acb54b2acd4ad34, 0xf00303cc0cfcc3f3ff0ff3ccc000fffccc302acb4cd5354cd2cacd2b532acb54b2acd4ad34),
  (0x30f0ccfbccc3c30cfc0f033fc30ff303c0fcd534b32aaab32d3532d4acd534ab4d532b52ca, 0xf00303cc0cfcc3f3ff0ff3ccc000fffccc303534b32acab32d3532d4acd534ab4d532b52ca),
  (0xc3c333df330f0c33f03c0cff0c3fcc0f03f30b2d335555334b2b34ad4cab2d52cab352b4cc, 0x3c00c0f3033f30fcffc3fcf330003fff330c2b2d3354d5334b2b34ad4cab2d52cab352b4cc),
  (0xc3c333ef330f0c33f03c0cff0c3fcc0f03f314d2ccaaaaccb4d4cb52b354d2ad354cad4b32, 0x3c00c0f3033f30fcffc3fcf330003fff330c34d2ccab2accb4d4cb52b354d2ad354cad4b32),
  (0x30f0ccf7ccc3c30cfc0f033fc30ff303c0fcc0cb4cd5554cd2cacd2b532acb54b2acd4ad32c, 0xf00303cc0cfcc3f3ff0ff3ccc000fffccc32cb4cd5354cd2cacd2b532acb54b2acd4ad32c),
  (0x30f0ccfbccc3c30cfc0f033fc30ff303c0fcc134b32aaab32d3532d4acd534ab4d532b52cd2, 0xf00303cc0cfcc3f3ff0ff3ccc000fffccc3334b32acab32d3532d4acd534ab4d532b52cd2),
  (0x3c333df330f0c33f03c0cff0c3fcc0f03f30d2d335555334b2b34ad4cab2d52cab352b4cac, 0x3c00c0f3033f30fcffc3fcf330003fff330f2d3354d5334b2b34ad4cab2d52cab352b4cac),
  (0x3c333ef330f0c33f03c0cff0c3fcc0f03f30cd2ccaaaaccb4d4cb52b354d2ad354cad4b352, 0x3c00c0f3033f30fcffc3fcf330003fff330ed2ccab2accb4d4cb52b354d2ad354cad4b352),
  (0xf0ccf7ccc3c30cfc0f033fc30ff303c0fcc30b4cd5554cd2cacd2b532acb54b2acd4ad32b4, 0x300f00303cc0cfcc3f3ff0ff3ccc000fffccc2b4cd5354cd2cacd2b532acb54b2acd4ad32b4),
  (0xf0ccfbccc3c30cfc0f033fc30ff303c0fcc314b32aaab32d3532d4acd534ab4d532b52cd4a, 0x300f00303cc0cfcc3f3ff0ff3ccc000fffccc34b32acab32d3532d4acd534ab4d532b52cd4a),
  (0x3c333df330f0c33f03c0cff0c3fcc0f03f30c0d335555334b2b34ad4cab2d52cab352b4cacc, 0xc03c00c0f3033f30fcffc3fcf330003fff332d3354d5334b2b34ad4cab2d52cab352b4cacc),
  (0x3c333ef330f0c33f03c0cff0c3fcc0f03f30c12ccaaaaccb4d4cb52b354d2ad354cad4b3532, 0xc03c00c0f3033f30fcffc3fcf330003fff3332ccab2accb4d4cb52b354d2ad354cad4b3532),
  (0x30ccf7ccc3c30cfc0f033fc30ff303c0fcc30d4cd5554cd2cacd2b532acb54b2acd4ad32b2c, 0x300f00303cc0cfcc3f3ff0ff3ccc000fffccf4cd5354cd2cacd2b532acb54b2acd4ad32b2c),
  (0x30ccfbccc3c30cfc0f033fc30ff303c0fcc30cb32aaab32d3532d4acd534ab4d532b52cd4d2, 0x300f00303cc0cfcc3f3ff0ff3ccc000fffcceb32acab32d3532d4acd534ab4d532b52cd4d2),
  (0x333df330f0c33f03c0cff0c3fcc0f03f30c3d335555334b2b34ad4cab2d52cab352b4cacb4, 0x30c03c00c0f3033f30fcffc3fcf330003fff333354d5334b2b34ad4cab2d52cab352b4cacb4),
  (0x333ef330f0c33f03c0cff0c3fcc0f03f30c3cccaaaaccb4d4cb52b354d2ad354cad4b3534a, 0x30c03c00c0f3033f30fcffc3fcf330003fff32ccab2accb4d4cb52b354d2ad354cad4b3534a),
  (0xccf7ccc3c30cfc0f033fc30ff303c0fcc30f0cd5554cd2cacd2b532acb54b2acd4ad32b2d4, 0xc300f00303cc0cfcc3f3ff0ff3ccc000fffcecd5354cd2cacd2b532acb54b2acd4ad32b2d4),
  (0xccfbccc3c30cfc0f033fc30ff303c0fcc30f132aaab32d3532d4acd534ab4d532b52cd4d2a, 0xc300f00303cc0cfcc3f3ff0ff3ccc000fffcf32acab32d3532d4acd534ab4d532b52cd4d2a),
  (0x333df330f0c33f03c0cff0c3fcc0f03f30c3c135555334b2b34ad4cab2d52cab352b4cacb4c, 0x330c03c00c0f3033f30fcffc3fcf330003fff3354d5334b2b34ad4cab2d52cab352b4cacb4c),
  (0x333ef330f0c33f03c0cff0c3fcc0f03f30c3c0caaaaccb4d4cb52b354d2ad354cad4b3534b2, 0x330c03c00c0f3033f30fcffc3fcf330003fff2cab2accb4d4cb52b354d2ad354cad4b3534b2),
  (0xcf7ccc3c30cfc0f033fc30ff303c0fcc30f0cd5554cd2cacd2b532acb54b2acd4ad32b2d34, 0xcc300f00303cc0cfcc3f3ff0ff3ccc000fffed5354cd2cacd2b532acb54b2acd4ad32b2d34),
  (0xcfbccc3c30cfc0f033fc30ff303c0fcc30f0d2aaab32d3532d4acd534ab4d532b52cd4d2ca, 0xcc300f00303cc0cfcc3f3ff0ff3ccc000ffff2acab32d3532d4acd534ab4d532b52cd4d2ca),
  (0x33df330f0c33f03c0cff0c3fcc0f03f30c3c315555334b2b34ad4cab2d52cab352b4cacb4cc, 0x3330c03c00c0f3033f30fcffc3fcf330003fff54d5334b2b34ad4cab2d52cab352b4cacb4cc),
  (0x33ef330f0c33f03c0cff0c3fcc0f03f30c3c30aaaaccb4d4cb52b354d2ad354cad4b3534b32, 0x3330c03c00c0f3033f30fcffc3fcf330003ffeab2accb4d4cb52b354d2ad354cad4b3534b32),
  (0xf7ccc3c30cfc0f033fc30ff303c0fcc30f0cd5554cd2cacd2b532acb54b2acd4ad32b2d334, 0x3ccc300f00303cc0cfcc3f3ff0ff3ccc000fff5354cd2cacd2b532acb54b2acd4ad32b2d334),
  (0xfbccc3c30cfc0f033fc30ff303c0fcc30f0ccaaab32d3532d4acd534ab4d532b52cd4d2cca, 0x3ccc300f00303cc0cfcc3f3ff0ff3ccc000ffeacab32d3532d4acd534ab4d532b52cd4d2cca),
  (0x3df330f0c33f03c0cff0c3fcc0f03f30c3c331555334b2b34ad4cab2d52cab352b4cacb4cd4, 0x3f330c03c00c0f3033f30fcffc3fcf330003ff4d5334b2b34ad4cab2d52cab352b4cacb4cd4),
  (0x3ef330f0c33f03c0cff0c3fcc0f03f30c3c330aaaccb4d4cb52b354d2ad354cad4b3534b32a, 0x3f330c03c00c0f3033f30fcffc3fcf330003feb2accb4d4cb52b354d2ad354cad4b3534b32a),
  (0x37ccc3c30cfc0f033fc30ff303c0fcc30f0ccd554cd2cacd2b532acb54b2acd4ad32b2d3354, 0x3fccc300f00303cc0cfcc3f3ff0ff3ccc000ff354cd2cacd2b532acb54b2acd4ad32b2d3354),
  (0x3bccc3c30cfc0f033fc30ff303c0fcc30f0cccaab32d3532d4acd534ab4d532b52cd4d2ccaa, 0x3fccc300f00303cc0cfcc3f3ff0ff3ccc000fecab32d3532d4acd534ab4d532b52cd4d2ccaa),
  (0x1f330f0c33f03c0cff0c3fcc0f03f30c3c333d55334b2b34ad4cab2d52cab352b4cacb4cd54, 0x3ff330c03c00c0f3033f30fcffc3fcf330003ed5334b2b34ad4cab2d52cab352b4cacb4cd54),
  (0x2f330f0c33f03c0cff0c3fcc0f03f30c3c333caaccb4d4cb52b354d2ad354cad4b3534b32aa, 0x3ff330c03c00c0f3033f30fcffc3fcf330003f2accb4d4cb52b354d2ad354cad4b3534b32aa)]

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 298 p q








-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 298) ∧
    (rows.map (sp 298) = S) ∧
    (heads R (S.drop 0) 20 = true) ∧
    (heads R (S.drop 20) 22 = true) ∧
    (heads R (S.drop 42) 24 = true) ∧
    (heads R (S.drop 66) 27 = true) ∧
    (heads R (S.drop 93) 31 = true) ∧
    (heads R (S.drop 124) 38 = true) ∧
    (heads R (S.drop 162) 55 = true) ∧
    (heads R (S.drop 217) 81 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 298 := certs.1

theorem S_eq : rows.map (sp 298) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 20 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 20) 22 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 42) 24 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 66) 27 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 93) 31 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 124) 38 = true := certs.2.2.2.2.2.2.2.1

theorem chunk6 : heads R (S.drop 162) 55 = true := certs.2.2.2.2.2.2.2.2.1

theorem chunk7 : heads R (S.drop 217) 81 = true := certs.2.2.2.2.2.2.2.2.2

theorem S_len : S.length = 298 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 298 S[i] S[k] = true := by
  have hi' : i < 298 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 42) ∨ (42 ≤ i ∧ i < 66) ∨ (66 ≤ i ∧ i < 93) ∨ (93 ≤ i ∧ i < 124) ∨ (124 ≤ i ∧ i < 162) ∨ (162 ≤ i ∧ i < 217) ∨ (217 ≤ i ∧ i < 298) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 20 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 22 20 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 24 42 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 27 66 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 31 93 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 38 124 chunk5 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 55 162 chunk6 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 81 217 chunk7 i k hi hk (by omega) (by omega) hik

/-- `BH(298, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 298) 4 M :=
  of_rows 298 (by norm_num) rows S rows_len S_eq pairs

end WT298


namespace Cyc302
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 151).map (fun i => (hr 151 0x52b212e23d74d8778500a1ee1b2ebc47484d4b 150 i ||| (hr 151 0x81d474bc4075321247d04e4d9ec4d8033ba55 1 i <<< 151),
    hr 151 0x62cddf495601cb1484e72128d3806a92fbb347 150 i ||| (hr 151 0x60cfde4d060862108dc74b3af1829a9dba874b 150 i <<< 151))) ++
  (List.range 151).map (fun i => (hr 151 0x52e15db959418f5cd2e3b108461060b27bf307 150 i ||| (hr 151 0x1d3220b6a9fe34eb7b18ded72c7f956d044cb8 150 i <<< 151),
    hr 151 0x81d474bc4075321247d04e4d9ec4d8033ba55 1 i ||| (hr 151 0x2d4ded1dc28b27887aff5e11e4d143b8b7b2b4 150 i <<< 151)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 302 p q








-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 302) ∧
    (rows.map (sp 302) = S) ∧
    (heads R (S.drop 0) 20 = true) ∧
    (heads R (S.drop 20) 22 = true) ∧
    (heads R (S.drop 42) 24 = true) ∧
    (heads R (S.drop 66) 27 = true) ∧
    (heads R (S.drop 93) 31 = true) ∧
    (heads R (S.drop 124) 37 = true) ∧
    (heads R (S.drop 161) 52 = true) ∧
    (heads R (S.drop 213) 89 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 302 := certs.1

theorem S_eq : rows.map (sp 302) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 20 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 20) 22 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 42) 24 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 66) 27 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 93) 31 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 124) 37 = true := certs.2.2.2.2.2.2.2.1

theorem chunk6 : heads R (S.drop 161) 52 = true := certs.2.2.2.2.2.2.2.2.1

theorem chunk7 : heads R (S.drop 213) 89 = true := certs.2.2.2.2.2.2.2.2.2

theorem S_len : S.length = 302 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 302 S[i] S[k] = true := by
  have hi' : i < 302 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 42) ∨ (42 ≤ i ∧ i < 66) ∨ (66 ≤ i ∧ i < 93) ∨ (93 ≤ i ∧ i < 124) ∨ (124 ≤ i ∧ i < 161) ∨ (161 ≤ i ∧ i < 213) ∨ (213 ≤ i ∧ i < 302) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 20 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 22 20 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 24 42 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 27 66 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 31 93 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 37 124 chunk5 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 52 161 chunk6 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 89 213 chunk7 i k hi hk (by omega) (by omega) hik

/-- `BH(302, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 302) 4 M :=
  of_rows 302 (by norm_num) rows S rows_len S_eq pairs

end Cyc302


namespace Cyc306
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 153).map (fun i => (hr 153 0x918f9d2dbbec20a89f03e45410df76d2e7c624 152 i ||| (hr 153 0x15e686e94c702179300cc0327a1038ca5d859ea 1 i <<< 153),
    hr 153 0x16e7162d2c4139f5740fc0babe7208d2d1a39da 152 i ||| (hr 153 0x15e696e944702579320cc1327a90388a5da59ea 152 i <<< 153))) ++
  (List.range 153).map (fun i => (hr 153 0x15e696e944702579320cc1327a90388a5da59ea 152 i ||| (hr 153 0x918e9d2d3bec60a8bf03f45418df72d2e5c625 152 i <<< 153),
    hr 153 0x15e686e94c702179300cc0327a1038ca5d859ea 1 i ||| (hr 153 0x16e7062d24413df5760fc1babef20892d1839db 152 i <<< 153)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 306 p q








-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 306) ∧
    (rows.map (sp 306) = S) ∧
    (heads R (S.drop 0) 20 = true) ∧
    (heads R (S.drop 20) 21 = true) ∧
    (heads R (S.drop 41) 23 = true) ∧
    (heads R (S.drop 64) 26 = true) ∧
    (heads R (S.drop 90) 29 = true) ∧
    (heads R (S.drop 119) 35 = true) ∧
    (heads R (S.drop 154) 46 = true) ∧
    (heads R (S.drop 200) 106 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 306 := certs.1

theorem S_eq : rows.map (sp 306) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 20 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 20) 21 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 41) 23 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 64) 26 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 90) 29 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 119) 35 = true := certs.2.2.2.2.2.2.2.1

theorem chunk6 : heads R (S.drop 154) 46 = true := certs.2.2.2.2.2.2.2.2.1

theorem chunk7 : heads R (S.drop 200) 106 = true := certs.2.2.2.2.2.2.2.2.2

theorem S_len : S.length = 306 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 306 S[i] S[k] = true := by
  have hi' : i < 306 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 41) ∨ (41 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 90) ∨ (90 ≤ i ∧ i < 119) ∨ (119 ≤ i ∧ i < 154) ∨ (154 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 306) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 20 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 21 20 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 23 41 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 26 64 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 29 90 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 35 119 chunk5 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 46 154 chunk6 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 106 200 chunk7 i k hi hk (by omega) (by omega) hik

/-- `BH(306, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 306) 4 M :=
  of_rows 306 (by norm_num) rows S rows_len S_eq pairs

end Cyc306


namespace Cyc326
open ButsonHadamardMatrix DrGrokFullBH

/-- Row masks `(A, B)` of the Szöllősi array, generated by rotations. -/
def rows : List (ℕ × ℕ) :=
  (List.range 163).map (fun i => (hr 163 0x444ca193eea8b4b5a8130c815ad2d1577c9853222 162 i ||| (hr 163 0x503839a692e83e333af32cdbccdea0bcf4585c612 1 i <<< 163),
    hr 163 0x6cce6d9ec28b085e8150a817a10d14379b673361 162 i ||| (hr 163 0x42895fce03ab3d7842067f8568db021c772ff83c6 162 i <<< 163))) ++
  (List.range 163).map (fun i => (hr 163 0x63c1ff4ee3840db16a1fe60421ebcd5c073fa9142 162 i ||| (hr 163 0x7933192613d74f7a17eaf57e85ef2ebc86498cc9e 162 i <<< 163),
    hr 163 0x503839a692e83e333af32cdbccdea0bcf4585c612 1 i ||| (hr 163 0x3bb35e6c11574b4a57ecf37ea52d2ea88367acddd 162 i <<< 163)))

/-- Spread rows (base-512 digits). -/
def S : List (ℕ × ℕ) := rows.map fsp




/-- Pair relation. -/
def R (p q : ℕ × ℕ) : Bool := good 326 p q









-- All kernel-checked certificates of this order, packed in one declaration.
set_option maxHeartbeats 4000000 in
theorem certs :
    (rows.length = 326) ∧
    (rows.map (sp 326) = S) ∧
    (heads R (S.drop 0) 18 = true) ∧
    (heads R (S.drop 18) 20 = true) ∧
    (heads R (S.drop 38) 21 = true) ∧
    (heads R (S.drop 59) 23 = true) ∧
    (heads R (S.drop 82) 26 = true) ∧
    (heads R (S.drop 108) 29 = true) ∧
    (heads R (S.drop 137) 35 = true) ∧
    (heads R (S.drop 172) 45 = true) ∧
    (heads R (S.drop 217) 109 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem rows_len : rows.length = 326 := certs.1

theorem S_eq : rows.map (sp 326) = S := certs.2.1

theorem chunk0 : heads R (S.drop 0) 18 = true := certs.2.2.1

theorem chunk1 : heads R (S.drop 18) 20 = true := certs.2.2.2.1

theorem chunk2 : heads R (S.drop 38) 21 = true := certs.2.2.2.2.1

theorem chunk3 : heads R (S.drop 59) 23 = true := certs.2.2.2.2.2.1

theorem chunk4 : heads R (S.drop 82) 26 = true := certs.2.2.2.2.2.2.1

theorem chunk5 : heads R (S.drop 108) 29 = true := certs.2.2.2.2.2.2.2.1

theorem chunk6 : heads R (S.drop 137) 35 = true := certs.2.2.2.2.2.2.2.2.1

theorem chunk7 : heads R (S.drop 172) 45 = true := certs.2.2.2.2.2.2.2.2.2.1

theorem chunk8 : heads R (S.drop 217) 109 = true := certs.2.2.2.2.2.2.2.2.2.2

theorem S_len : S.length = 326 := by simp only [S, List.length_map, rows_len]

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 326 S[i] S[k] = true := by
  have hi' : i < 326 := S_len ▸ hi
  have : (0 ≤ i ∧ i < 18) ∨ (18 ≤ i ∧ i < 38) ∨ (38 ≤ i ∧ i < 59) ∨ (59 ≤ i ∧ i < 82) ∨ (82 ≤ i ∧ i < 108) ∨ (108 ≤ i ∧ i < 137) ∨ (137 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 217) ∨ (217 ≤ i ∧ i < 326) := by omega
  rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact heads_spec R S 18 0 chunk0 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 20 18 chunk1 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 21 38 chunk2 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 23 59 chunk3 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 26 82 chunk4 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 29 108 chunk5 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 35 137 chunk6 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 45 172 chunk7 i k hi hk (by omega) (by omega) hik
  · exact heads_spec R S 109 217 chunk8 i k hi hk (by omega) (by omega) hik

/-- `BH(326, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 326) 4 M :=
  of_rows 326 (by norm_num) rows S rows_len S_eq pairs

end Cyc326

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H3 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cyc46.bh
  · exact Cyc58.bh
  · exact Cyc78.bh
  · exact Cyc86.bh
  · exact Cyc94.bh
  · exact Cyc118.bh
  · exact Cyc130.bh
  · exact Cyc134.bh
  · exact Cyc146.bh
  · exact WT162.bh
  · exact WT178.bh
  · exact Cyc186.bh
  · exact WT202.bh
  · exact Cyc206.bh
  · exact Full214.bh
  · exact WT218.bh
  · exact Cyc226.bh
  · exact Cyc238.bh
  · exact Cyc254.bh
  · exact Cyc266.bh
  · exact WT298.bh
  · exact Cyc302.bh
  · exact Cyc306.bh
  · exact Cyc326.bh
