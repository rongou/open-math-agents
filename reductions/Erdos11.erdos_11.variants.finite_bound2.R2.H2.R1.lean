import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2
import Mathlib

-- Credit: @LordMike for the doubling mask and `dbl_testBit` (kernel toolkit `KT.dbl_testBit`);
-- `term`, `bad` and their lemmas follow the merged proof of `Erdos11.erdos_11.variants.finite_bound1`.
-- The certificate `check 8388608 8 1600 12 2` is the one already kernel-checked for every odd
-- `n < 2 ^ 24` in `proofs/Erdos11.erdos_11.variants.all_odd.R2.H1.lean`. This reduction applies it
-- to odd n not divisible by 3 in `2 ^ 16 < n < 2 ^ 24` and leaves the tail up to `2 ^ 50` as H1, H2, H3.
-- Credit: @Deldor14

/-!
Odd numbers `2 j + 1` are stored by index `j`; the odd number `q ^ 2 * (2 i + 1)` has index
`pos q i`. The mask `fullMask M Q D I` has bit `pos q i` set for every prime `3 ≤ q ≤ B` and every
`i` with `pos q i < M`: small `q < Q` by doubling masks (`om`), large `q` by one balanced tree per
`i ≤ I` (`tri`, `big`), whose bits are sorted in `q`. So every odd non-squarefree number below
`2 M` is marked. The kernel then checks that each index `1 ≤ j < M` has some `t ≤ T` with
`2 ^ t ≤ j` and bit `j - 2 ^ t` clear, that is, `2 j + 1 - 2 ^ (t + 1)` squarefree.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1

private def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

private theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

private def g (q : ℕ) : Bool :=
  q % 2 == 1 && 3 ≤ q && (q ≤ 61 ||
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].all (fun d => q % d != 0))

private def pj (M s : ℕ) : ℕ := Nat.log2 (M / s) + 1

private def om (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cond (g t) (dbl (t * t) (pj M (t * t)) <<< ((t * t - 1) / 2)) 0 ||| om M t

/-- Index of the odd number `q ^ 2 * (2 i + 1)`. -/
private def pos (q i : ℕ) : ℕ := (q * q - 1) / 2 + q * q * i

private def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

private theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

private def gm : ℕ → ℕ
  | 0 => 0
  | t + 1 => cond (g t) (2 ^ t) 0 ||| gm t

/-- Bits `pos q i - pos lo i` for `lo ≤ q < lo + 2 ^ d` with bit `q` of `G` set and `pos q i < M`. -/
private def tri (G M i : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => cond ((G >>> lo) % 2 == 1 && decide (pos lo i < M)) 1 0
  | d + 1, lo => tri G M i d lo ||| (tri G M i d (lo + 2 ^ d) <<< (pos (lo + 2 ^ d) i - pos lo i))

private def big (G M D Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (tri G M i D Q <<< pos Q i) ||| big G M D Q i

private def fullMask (M Q D I : ℕ) : ℕ :=
  om M Q ||| withVal (gm (Q + 2 ^ D)) fun G => big G M D Q (I + 1)

private def term (S t : ℕ) : ℕ := (S <<< (2 ^ t)) ||| (2 ^ (2 ^ t) - 1)

private def bad (S : ℕ) : ℕ → ℕ
  | 0 => term S 0
  | t + 1 => term S (t + 1) &&& bad S t

private def check (M T Q D I : ℕ) : Bool :=
  withVal (fullMask M Q D I) fun O => ((bad O T >>> 1) &&& (2 ^ (M - 1) - 1)) == 0

private theorem g_of_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : g p = true := by
  have key : ∀ d, d ∣ p → d = 1 ∨ d = p := fun d hd => hp.eq_one_or_self_of_dvd d hd
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rcases key 2 ⟨r, by omega⟩ with h | h <;> omega
    · omega
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h : p ≤ 61
  · simp [g, h, hodd, h3]
  · have hall : [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].all
        (fun d => p % d != 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      have hd' : 3 ≤ d ∧ d ≤ 61 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rw [bne_iff_ne, ne_eq]
      intro h0
      rcases key d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
    simp [g, h, hodd, h3, hall]

private theorem om_testBit (M : ℕ) : ∀ t q i, q < t → g q = true → i < 2 ^ pj M (q * q) →
    (om M t).testBit (pos q i) = true := by
  intro t
  induction t with
  | zero => intro q i hq; omega
  | succ t ih =>
    intro q i hq hg hi
    rw [om, Nat.testBit_or, Bool.or_eq_true]
    by_cases hqt : q = t
    · subst hqt
      left
      have hpos : 0 < q * q := by
        have : 3 ≤ q := by simp [g] at hg; omega
        positivity
      rw [hg, cond_true, Nat.testBit_shiftLeft, dbl_testBit _ hpos, pos]
      simp only [ge_iff_le, Nat.le_add_right, decide_true, Nat.add_sub_cancel_left,
        Bool.true_and, decide_eq_true_eq]
      exact ⟨⟨i, rfl⟩, Nat.mul_lt_mul_of_pos_left hi hpos⟩
    · right
      exact ih q i (by omega) hg hi

private theorem pos_mono {q q' : ℕ} (i : ℕ) (h : q ≤ q') : pos q i ≤ pos q' i := by
  have h1 : q * q ≤ q' * q' := Nat.mul_le_mul h h
  have h2 : q * q * i ≤ q' * q' * i := Nat.mul_le_mul_right i h1
  have h3 : (q * q - 1) / 2 ≤ (q' * q' - 1) / 2 := Nat.div_le_div_right (by omega)
  unfold pos
  omega

private theorem pos_mono_i (q : ℕ) {i i' : ℕ} (h : i ≤ i') : pos q i ≤ pos q i' := by
  have : q * q * i ≤ q * q * i' := Nat.mul_le_mul_left _ h
  unfold pos
  omega

private theorem gm_testBit : ∀ n q, q < n → g q = true → (gm n).testBit q = true := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq hg
    rw [gm, Nat.testBit_or, Bool.or_eq_true]
    by_cases hqn : q = n
    · subst hqn
      left
      rw [hg, cond_true, Nat.testBit_two_pow_self]
    · right
      exact ih q (by omega) hg

private theorem tri_testBit (G M i : ℕ) : ∀ d lo q, lo ≤ q → q < lo + 2 ^ d → G.testBit q = true →
    pos q i < M → (tri G M i d lo).testBit (pos q i - pos lo i) = true := by
  intro d
  induction d with
  | zero =>
    intro lo q h1 h2 hG hM
    have hq : q = lo := by simp at h2; omega
    subst hq
    have hb : ((G >>> q) % 2 == 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hG
      rw [Nat.shiftRight_eq_div_pow, beq_iff_eq]
      simpa using hG
    rw [tri, hb, decide_eq_true hM, Bool.true_and, cond_true, Nat.sub_self]
    rfl
  | succ d ih =>
    intro lo q h1 h2 hG hM
    rw [tri, Nat.testBit_or, Bool.or_eq_true]
    by_cases hq : q < lo + 2 ^ d
    · left
      exact ih lo q h1 hq hG hM
    · right
      have hm1 : pos lo i ≤ pos (lo + 2 ^ d) i := pos_mono i (by omega)
      have hm2 : pos (lo + 2 ^ d) i ≤ pos q i := pos_mono i (by omega)
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have he : pos q i - pos lo i - (pos (lo + 2 ^ d) i - pos lo i) =
          pos q i - pos (lo + 2 ^ d) i := by omega
      rw [he]
      have h2' : q < lo + 2 ^ d + 2 ^ d := by rw [pow_succ] at h2; omega
      exact ih (lo + 2 ^ d) q (by omega) h2' hG hM

private theorem big_testBit (G M D Q : ℕ) : ∀ I i q, i < I →
    (tri G M i D Q).testBit (pos q i - pos Q i) = true → pos Q i ≤ pos q i →
    (big G M D Q I).testBit (pos q i) = true := by
  intro I
  induction I with
  | zero => intro i q hi; omega
  | succ I ih =>
    intro i q hi ht hle
    rw [big, Nat.testBit_or, Bool.or_eq_true]
    by_cases hiI : i = I
    · subst hiI
      left
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hle, ht⟩
    · right
      exact ih i q (by omega) ht hle

private theorem term_false (S t n : ℕ) (h : (term S t).testBit n = false) :
    2 ^ t ≤ n ∧ S.testBit (n - 2 ^ t) = false := by
  unfold term at h
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  by_cases hl : 2 ^ t ≤ n
  · refine ⟨hl, ?_⟩
    have hl' : ¬ n < 2 ^ t := Nat.not_lt.mpr hl
    simpa [hl, hl'] using h
  · have hl' : n < 2 ^ t := Nat.lt_of_not_le hl
    simp [hl, hl'] at h

private theorem bad_false (S : ℕ) : ∀ T n, (bad S T).testBit n = false →
    ∃ t, t ≤ T ∧ 2 ^ t ≤ n ∧ S.testBit (n - 2 ^ t) = false := by
  intro T
  induction T with
  | zero =>
    intro n h
    obtain ⟨hl, hS⟩ := term_false S 0 n h
    exact ⟨0, le_refl 0, hl, hS⟩
  | succ T ih =>
    intro n h
    rw [bad, Nat.testBit_and] at h
    rcases Bool.and_eq_false_iff.mp h with h1 | h2
    · obtain ⟨hl, hS⟩ := term_false S (T + 1) n h1
      exact ⟨T + 1, le_refl _, hl, hS⟩
    · obtain ⟨t, ht, h3, h4⟩ := ih n h2
      exact ⟨t, by omega, h3, h4⟩

/-- The mask marks `pos p i` for every odd prime `p ≤ B` with `pos p i < M`. -/
private theorem cover (M Q D I B : ℕ) (hBD : B < Q + 2 ^ D) (hI : M ≤ pos Q (I + 1)) (p i : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpB : p ≤ B) (hpos : pos p i < M) :
    (fullMask M Q D I).testBit (pos p i) = true := by
  have hg := g_of_prime p hp hp2
  rw [fullMask, Nat.testBit_or, withVal_eq, Bool.or_eq_true]
  by_cases hpQ : p < Q
  · left
    refine om_testBit M Q p i hpQ hg ?_
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have h1 : p * p * i < M := by unfold pos at hpos; omega
    have h2 : i ≤ M / (p * p) := (Nat.le_div_iff_mul_le hpp).2 (by rw [Nat.mul_comm]; omega)
    exact lt_of_le_of_lt h2 Nat.lt_log2_self
  · right
    have hQp : pos Q i ≤ pos p i := pos_mono i (by omega)
    have hiI : i < I + 1 := by
      by_contra hc
      have := pos_mono_i Q (show I + 1 ≤ i by omega)
      omega
    refine big_testBit _ M D Q (I + 1) i p hiI ?_ hQp
    have hG : (gm (Q + 2 ^ D)).testBit p = true := gm_testBit _ p (by omega) hg
    have := tri_testBit (gm (Q + 2 ^ D)) M i D Q p (by omega) (by omega) hG hpos
    exact this

private theorem key (M T Q D I B : ℕ) (hc : check M T Q D I = true) (hB : 2 * M ≤ (B + 1) ^ 2)
    (hBD : B < Q + 2 ^ D) (hI : M ≤ pos Q (I + 1)) (n : ℕ) (hn : Odd n) (h1 : 1 < n)
    (h2 : n < 2 * M) : ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have hcov := cover M Q D I B hBD hI
  rw [check, withVal_eq, beq_iff_eq] at hc
  generalize fullMask M Q D I = O at hc hcov
  obtain ⟨j, rfl⟩ := hn
  have hbit := congrArg (fun x => Nat.testBit x (j - 1)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  have hj : j - 1 < M - 1 := by omega
  rw [decide_eq_true hj, Bool.and_true, show 1 + (j - 1) = j by omega] at hbit
  obtain ⟨t, -, ht, hS⟩ := bad_false O T j hbit
  have h2t : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  refine ⟨2 * (j - 2 ^ t) + 1, t + 1, ?_, by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨m, hm⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hmodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      have : 2 * (j - 2 ^ t) + 1 = 2 * (p * p * r) := by rw [hm, hr]; ring
      omega
    · omega
  obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
  have hk : 2 * (j - 2 ^ t) + 1 = 2 * (p * p * i) + p * p := by rw [hm]; ring
  have hpp : p * p % 2 = 1 := by rw [Nat.mul_mod, hpodd]
  have hidx : j - 2 ^ t = pos p i := by unfold pos; omega
  have hpB : p ≤ B := by
    have hle : p * p ≤ 2 * (j - 2 ^ t) + 1 := by rw [hk]; omega
    by_contra hc'
    have : (B + 1) ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have := hcov p i hp hp2 hpB (by omega)
  rw [← hidx, hS] at this
  exact Bool.false_ne_true this

set_option maxRecDepth 100000 in
private theorem bench : check 8388608 8 1600 12 2 = true := by decide +kernel

private theorem below (n : ℕ) (hn : Odd n) (hlo : 2 ^ 16 < n) (hhi : n < 2 ^ 24)
    (_h3 : ¬ 3 ∣ n) : ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have h1 : 1 < n := by omega
  exact key 8388608 8 1600 12 2 4095 bench (by norm_num) (by norm_num)
    (by norm_num [pos]) n hn h1 (by norm_num at hhi ⊢; omega)

/-- Odd numbers not divisible by 3 from `2 ^ 24` up to `2 ^ 32`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 24 ≤ n → n < 2 ^ 32 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd numbers not divisible by 3 from `2 ^ 32` up to `2 ^ 41`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd numbers not divisible by 3 from `2 ^ 41` up to `2 ^ 50`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 41 ≤ n → n < 2 ^ 50 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2.H2 := by
  intro h24 h32 h41 n hn hlo h50 h3
  by_cases hsmall : n < 2 ^ 24
  · exact below n hn hlo hsmall h3
  · by_cases hmid : n < 2 ^ 32
    · exact h24 n hn (by omega) hmid h3
    · by_cases hrest : n < 2 ^ 41
      · exact h32 n hn (by omega) hrest h3
      · exact h41 n hn (by omega) h50 h3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1
