import OMAReductions.R_oeis_a254677_R1
import Mathlib

namespace OMA.A254677H1

open OMA.S_oeis_a254677

def T (x : ℕ) : ℕ := x * (x + 1) / 2
def S (y : ℕ) : ℕ := (2 * y) ^ 2
def P (z : ℕ) : ℕ := z * (3 * z - 1) / 2

def go (v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => go v b (if P (acc + 2 ^ b) ≤ v then acc + 2 ^ b else acc)

def zc (v : ℕ) : ℕ := go v 8 0

theorem zc_P : ∀ z, z < 256 → zc (P z) = z := by decide +kernel

theorem le_P (z : ℕ) : z * z ≤ P z := by
  unfold P
  rcases Nat.eq_zero_or_pos z with h | h
  · subst h; simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h2 : 2 * z ≤ 3 * z - 1 := by omega
    calc z * z * 2 = z * (2 * z) := by ring
      _ ≤ z * (3 * z - 1) := Nat.mul_le_mul_left z h2

def f (m x y : ℕ) : ℕ :=
  if T x + S y ≤ m ∧ P (zc (m - T x - S y)) = m - T x - S y then 1 else 0

theorem inner (m x y : ℕ) (hm : m < 65536) :
    (∑ z ∈ Finset.range (m + 1), if T x + S y + P z = m then 1 else 0) = f m x y := by
  have key : ∀ z, T x + S y + P z = m → zc (m - T x - S y) = z := by
    intro z hz
    have h1 : m - T x - S y = P z := by omega
    have h2 : z * z < 256 * 256 := by
      have := le_P z
      nlinarith
    have h3 : z < 256 := by nlinarith
    rw [h1]
    exact zc_P z h3
  unfold f
  by_cases hg : T x + S y ≤ m ∧ P (zc (m - T x - S y)) = m - T x - S y
  · rw [if_pos hg]
    obtain ⟨hg1, hg2⟩ := hg
    rw [Finset.sum_eq_single (zc (m - T x - S y))]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (key b h).symm
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      have h4 := Nat.le_mul_self (zc (m - T x - S y))
      have h5 := le_P (zc (m - T x - S y))
      omega
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg]
    intro h
    apply hg
    refine ⟨by omega, ?_⟩
    rw [key z h]
    omega

theorem r_eq (m : ℕ) (hm : m < 65536) :
    r m = ∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1), f m x y := by
  unfold r
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact inner m x y hm

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem S_mono {a b : ℕ} (h : a ≤ b) : S a ≤ S b :=
  Nat.pow_le_pow_left (by omega) 2

def cntY (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => cntY m x y + f m x y

def cntX (m Y : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cntX m Y x + cntY m x Y

theorem cntY_eq (m x Y : ℕ) : cntY m x Y = ∑ y ∈ Finset.range Y, f m x y := by
  induction Y with
  | zero => simp [cntY]
  | succ k ih => rw [cntY, ih, Finset.sum_range_succ]

theorem cntX_eq (m Y X : ℕ) :
    cntX m Y X = ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f m x y := by
  induction X with
  | zero => simp [cntX]
  | succ k ih => rw [cntX, ih, Finset.sum_range_succ, cntY_eq]

theorem cut (m X Y : ℕ) (hX : X ≤ m + 1) (hY : Y ≤ m + 1) (hTX : m < T X)
    (hSY : m < S Y) :
    (∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1), f m x y) =
      ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f m x y := by
  have h1 : ∀ x, (∑ y ∈ Finset.range (m + 1), f m x y) = ∑ y ∈ Finset.range Y, f m x y := by
    intro x
    refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hY)) ?_).symm
    intro y _ hy
    rw [Finset.mem_range, not_lt] at hy
    have := S_mono hy
    unfold f
    rw [if_neg]
    omega
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hi) hX)) ?_).symm
  intro x _ hx
  rw [Finset.mem_range, not_lt] at hx
  have := T_mono hx
  apply Finset.sum_eq_zero
  intro y _
  unfold f
  rw [if_neg]
  omega

theorem wit (m n X Y : ℕ) (hm : m < 65536) (hX : X ≤ m + 1) (hY : Y ≤ m + 1)
    (hTX : m < T X) (hSY : m < S Y) (h : cntX m Y X = n) : r m = n := by
  rw [r_eq m hm, cut m X Y hX hY hTX hSY, ← cntX_eq, h]


theorem w1 : r 2 = 1 := wit 2 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w2 : r 1 = 2 := wit 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w3 : r 5 = 3 := wit 5 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w4 : r 19 = 4 := wit 19 4 6 3 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w5 : r 15 = 5 := wit 15 5 6 2 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w6 : r 22 = 6 := wit 22 6 7 3 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w7 : r 37 = 7 := wit 37 7 9 4 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w8 : r 92 = 8 := wit 92 8 14 5 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w9 : r 71 = 9 := wit 71 9 12 5 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w10 : r 156 = 10 := wit 156 10 18 7 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w11 : r 136 = 11 := wit 136 11 17 6 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w12 : r 222 = 12 := wit 222 12 21 8 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w13 : r 206 = 13 := wit 206 13 20 8 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w14 : r 211 = 14 := wit 211 14 21 8 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w15 : r 257 = 15 := wit 257 15 23 9 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w16 : r 292 = 16 := wit 292 16 24 9 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w17 : r 506 = 17 := wit 506 17 32 12 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w18 : r 402 = 18 := wit 402 18 28 11 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w19 : r 577 = 19 := wit 577 19 34 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w20 : r 521 = 20 := wit 521 20 32 12 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w21 : r 632 = 21 := wit 632 21 36 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w22 : r 789 = 22 := wit 789 22 40 15 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w23 : r 682 = 23 := wit 682 23 37 14 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w24 : r 796 = 24 := wit 796 24 40 15 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w25 : r 742 = 25 := wit 742 25 39 14 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w26 : r 1006 = 26 := wit 1006 26 45 16 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w27 : r 1046 = 27 := wit 1046 27 46 17 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w28 : r 1192 = 28 := wit 1192 28 49 18 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w29 : r 1346 = 29 := wit 1346 29 52 19 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w30 : r 1482 = 30 := wit 1482 30 54 20 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w31 : r 1312 = 31 := wit 1312 31 51 19 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w32 : r 1507 = 32 := wit 1507 32 55 20 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w33 : r 2021 = 33 := wit 2021 33 64 23 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w34 : r 1522 = 34 := wit 1522 34 55 20 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w35 : r 2172 = 35 := wit 2172 35 66 24 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w36 : r 1977 = 36 := wit 1977 36 63 23 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w37 : r 1962 = 37 := wit 1962 37 63 23 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w38 : r 2007 = 38 := wit 2007 38 63 23 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w39 : r 2161 = 39 := wit 2161 39 66 24 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w40 : r 2479 = 40 := wit 2479 40 70 25 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w41 : r 2502 = 41 := wit 2502 41 71 26 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w42 : r 3047 = 42 := wit 3047 42 78 28 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w43 : r 2761 = 43 := wit 2761 43 74 27 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w44 : r 2326 = 44 := wit 2326 44 68 25 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w45 : r 3097 = 45 := wit 3097 45 79 28 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w46 : r 2876 = 46 := wit 2876 46 76 27 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w47 : r 3316 = 47 := wit 3316 47 81 29 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w48 : r 3216 = 48 := wit 3216 48 80 29 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w49 : r 3421 = 49 := wit 3421 49 83 30 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w50 : r 3386 = 50 := wit 3386 50 82 30 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w51 : r 3902 = 51 := wit 3902 51 88 32 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w52 : r 3652 = 52 := wit 3652 52 85 31 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w53 : r 4406 = 53 := wit 4406 53 94 34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w54 : r 4356 = 54 := wit 4356 54 93 34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w55 : r 4587 = 55 := wit 4587 55 96 34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w56 : r 4492 = 56 := wit 4492 56 95 34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w57 : r 4342 = 57 := wit 4342 57 93 33 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w58 : r 4917 = 58 := wit 4917 58 99 36 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w59 : r 4811 = 59 := wit 4811 59 98 35 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w60 : r 5472 = 60 := wit 5472 60 105 37 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w61 : r 5406 = 61 := wit 5406 61 104 37 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w62 : r 5966 = 62 := wit 5966 62 109 39 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w63 : r 5812 = 63 := wit 5812 63 108 39 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w64 : r 5329 = 64 := wit 5329 64 103 37 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w65 : r 5346 = 65 := wit 5346 65 103 37 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w66 : r 6212 = 66 := wit 6212 66 111 40 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w67 : r 6947 = 67 := wit 6947 67 118 42 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w68 : r 6681 = 68 := wit 6681 68 116 41 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w69 : r 5757 = 69 := wit 5757 69 107 38 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w70 : r 7946 = 70 := wit 7946 70 126 45 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w71 : r 6792 = 71 := wit 6792 71 117 42 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w72 : r 7177 = 72 := wit 7177 72 120 43 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w73 : r 6641 = 73 := wit 6641 73 115 41 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w74 : r 7297 = 74 := wit 7297 74 121 43 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w75 : r 8661 = 75 := wit 8661 75 132 47 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w76 : r 8871 = 76 := wit 8871 76 133 48 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w77 : r 8321 = 77 := wit 8321 77 129 46 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w78 : r 8332 = 78 := wit 8332 78 129 46 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w79 : r 8937 = 79 := wit 8937 79 134 48 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w80 : r 7607 = 80 := wit 7607 80 123 44 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w81 : r 8507 = 81 := wit 8507 81 130 47 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w82 : r 10146 = 82 := wit 10146 82 142 51 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w83 : r 9336 = 83 := wit 9336 83 137 49 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w84 : r 9662 = 84 := wit 9662 84 139 50 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w85 : r 11756 = 85 := wit 11756 85 153 55 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w86 : r 9816 = 86 := wit 9816 86 140 50 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w87 : r 10271 = 87 := wit 10271 87 143 51 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w88 : r 11027 = 88 := wit 11027 88 149 53 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w89 : r 9376 = 89 := wit 9376 89 137 49 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w90 : r 10687 = 90 := wit 10687 90 146 52 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w91 : r 13162 = 91 := wit 13162 91 162 58 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w92 : r 13002 = 92 := wit 13002 92 161 58 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w93 : r 11237 = 93 := wit 11237 93 150 54 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w94 : r 10652 = 94 := wit 10652 94 146 52 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w95 : r 10887 = 95 := wit 10887 95 148 53 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w96 : r 14117 = 96 := wit 14117 96 168 60 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w97 : r 12512 = 97 := wit 12512 97 158 56 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w98 : r 14691 = 98 := wit 14691 98 171 61 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w99 : r 13057 = 99 := wit 13057 99 162 58 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)
theorem w100 : r 11737 = 100 := wit 11737 100 153 55 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel)

end OMA.A254677H1

theorem OMA.solution : OMA.R_oeis_a254677_R1.H1 := by
  unfold OMA.R_oeis_a254677_R1.H1
  intro n hn hpos
  interval_cases n
  · exact ⟨2, by norm_num, OMA.A254677H1.w1⟩
  · exact ⟨1, by norm_num, OMA.A254677H1.w2⟩
  · exact ⟨5, by norm_num, OMA.A254677H1.w3⟩
  · exact ⟨19, by norm_num, OMA.A254677H1.w4⟩
  · exact ⟨15, by norm_num, OMA.A254677H1.w5⟩
  · exact ⟨22, by norm_num, OMA.A254677H1.w6⟩
  · exact ⟨37, by norm_num, OMA.A254677H1.w7⟩
  · exact ⟨92, by norm_num, OMA.A254677H1.w8⟩
  · exact ⟨71, by norm_num, OMA.A254677H1.w9⟩
  · exact ⟨156, by norm_num, OMA.A254677H1.w10⟩
  · exact ⟨136, by norm_num, OMA.A254677H1.w11⟩
  · exact ⟨222, by norm_num, OMA.A254677H1.w12⟩
  · exact ⟨206, by norm_num, OMA.A254677H1.w13⟩
  · exact ⟨211, by norm_num, OMA.A254677H1.w14⟩
  · exact ⟨257, by norm_num, OMA.A254677H1.w15⟩
  · exact ⟨292, by norm_num, OMA.A254677H1.w16⟩
  · exact ⟨506, by norm_num, OMA.A254677H1.w17⟩
  · exact ⟨402, by norm_num, OMA.A254677H1.w18⟩
  · exact ⟨577, by norm_num, OMA.A254677H1.w19⟩
  · exact ⟨521, by norm_num, OMA.A254677H1.w20⟩
  · exact ⟨632, by norm_num, OMA.A254677H1.w21⟩
  · exact ⟨789, by norm_num, OMA.A254677H1.w22⟩
  · exact ⟨682, by norm_num, OMA.A254677H1.w23⟩
  · exact ⟨796, by norm_num, OMA.A254677H1.w24⟩
  · exact ⟨742, by norm_num, OMA.A254677H1.w25⟩
  · exact ⟨1006, by norm_num, OMA.A254677H1.w26⟩
  · exact ⟨1046, by norm_num, OMA.A254677H1.w27⟩
  · exact ⟨1192, by norm_num, OMA.A254677H1.w28⟩
  · exact ⟨1346, by norm_num, OMA.A254677H1.w29⟩
  · exact ⟨1482, by norm_num, OMA.A254677H1.w30⟩
  · exact ⟨1312, by norm_num, OMA.A254677H1.w31⟩
  · exact ⟨1507, by norm_num, OMA.A254677H1.w32⟩
  · exact ⟨2021, by norm_num, OMA.A254677H1.w33⟩
  · exact ⟨1522, by norm_num, OMA.A254677H1.w34⟩
  · exact ⟨2172, by norm_num, OMA.A254677H1.w35⟩
  · exact ⟨1977, by norm_num, OMA.A254677H1.w36⟩
  · exact ⟨1962, by norm_num, OMA.A254677H1.w37⟩
  · exact ⟨2007, by norm_num, OMA.A254677H1.w38⟩
  · exact ⟨2161, by norm_num, OMA.A254677H1.w39⟩
  · exact ⟨2479, by norm_num, OMA.A254677H1.w40⟩
  · exact ⟨2502, by norm_num, OMA.A254677H1.w41⟩
  · exact ⟨3047, by norm_num, OMA.A254677H1.w42⟩
  · exact ⟨2761, by norm_num, OMA.A254677H1.w43⟩
  · exact ⟨2326, by norm_num, OMA.A254677H1.w44⟩
  · exact ⟨3097, by norm_num, OMA.A254677H1.w45⟩
  · exact ⟨2876, by norm_num, OMA.A254677H1.w46⟩
  · exact ⟨3316, by norm_num, OMA.A254677H1.w47⟩
  · exact ⟨3216, by norm_num, OMA.A254677H1.w48⟩
  · exact ⟨3421, by norm_num, OMA.A254677H1.w49⟩
  · exact ⟨3386, by norm_num, OMA.A254677H1.w50⟩
  · exact ⟨3902, by norm_num, OMA.A254677H1.w51⟩
  · exact ⟨3652, by norm_num, OMA.A254677H1.w52⟩
  · exact ⟨4406, by norm_num, OMA.A254677H1.w53⟩
  · exact ⟨4356, by norm_num, OMA.A254677H1.w54⟩
  · exact ⟨4587, by norm_num, OMA.A254677H1.w55⟩
  · exact ⟨4492, by norm_num, OMA.A254677H1.w56⟩
  · exact ⟨4342, by norm_num, OMA.A254677H1.w57⟩
  · exact ⟨4917, by norm_num, OMA.A254677H1.w58⟩
  · exact ⟨4811, by norm_num, OMA.A254677H1.w59⟩
  · exact ⟨5472, by norm_num, OMA.A254677H1.w60⟩
  · exact ⟨5406, by norm_num, OMA.A254677H1.w61⟩
  · exact ⟨5966, by norm_num, OMA.A254677H1.w62⟩
  · exact ⟨5812, by norm_num, OMA.A254677H1.w63⟩
  · exact ⟨5329, by norm_num, OMA.A254677H1.w64⟩
  · exact ⟨5346, by norm_num, OMA.A254677H1.w65⟩
  · exact ⟨6212, by norm_num, OMA.A254677H1.w66⟩
  · exact ⟨6947, by norm_num, OMA.A254677H1.w67⟩
  · exact ⟨6681, by norm_num, OMA.A254677H1.w68⟩
  · exact ⟨5757, by norm_num, OMA.A254677H1.w69⟩
  · exact ⟨7946, by norm_num, OMA.A254677H1.w70⟩
  · exact ⟨6792, by norm_num, OMA.A254677H1.w71⟩
  · exact ⟨7177, by norm_num, OMA.A254677H1.w72⟩
  · exact ⟨6641, by norm_num, OMA.A254677H1.w73⟩
  · exact ⟨7297, by norm_num, OMA.A254677H1.w74⟩
  · exact ⟨8661, by norm_num, OMA.A254677H1.w75⟩
  · exact ⟨8871, by norm_num, OMA.A254677H1.w76⟩
  · exact ⟨8321, by norm_num, OMA.A254677H1.w77⟩
  · exact ⟨8332, by norm_num, OMA.A254677H1.w78⟩
  · exact ⟨8937, by norm_num, OMA.A254677H1.w79⟩
  · exact ⟨7607, by norm_num, OMA.A254677H1.w80⟩
  · exact ⟨8507, by norm_num, OMA.A254677H1.w81⟩
  · exact ⟨10146, by norm_num, OMA.A254677H1.w82⟩
  · exact ⟨9336, by norm_num, OMA.A254677H1.w83⟩
  · exact ⟨9662, by norm_num, OMA.A254677H1.w84⟩
  · exact ⟨11756, by norm_num, OMA.A254677H1.w85⟩
  · exact ⟨9816, by norm_num, OMA.A254677H1.w86⟩
  · exact ⟨10271, by norm_num, OMA.A254677H1.w87⟩
  · exact ⟨11027, by norm_num, OMA.A254677H1.w88⟩
  · exact ⟨9376, by norm_num, OMA.A254677H1.w89⟩
  · exact ⟨10687, by norm_num, OMA.A254677H1.w90⟩
  · exact ⟨13162, by norm_num, OMA.A254677H1.w91⟩
  · exact ⟨13002, by norm_num, OMA.A254677H1.w92⟩
  · exact ⟨11237, by norm_num, OMA.A254677H1.w93⟩
  · exact ⟨10652, by norm_num, OMA.A254677H1.w94⟩
  · exact ⟨10887, by norm_num, OMA.A254677H1.w95⟩
  · exact ⟨14117, by norm_num, OMA.A254677H1.w96⟩
  · exact ⟨12512, by norm_num, OMA.A254677H1.w97⟩
  · exact ⟨14691, by norm_num, OMA.A254677H1.w98⟩
  · exact ⟨13057, by norm_num, OMA.A254677H1.w99⟩
  · exact ⟨11737, by norm_num, OMA.A254677H1.w100⟩

