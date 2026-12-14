import OMAReductions.R_oeis_a261671_R2_H2_R1
import Mathlib

-- Step oeis-a261671.R2.H2.R1.H1: a word of at most 24 letters has no fixed point above 272.

/-!
A verified search over all words instead of 33 million separate cases.

A word is read from its last letter to its first; after reading a suffix the pair is (a, c) with
a = 3^(number of true letters) and the power of two is p = 2^(number of letters read). The word
has the fixed point x exactly when p x + c = a x. `ok a c p` decides "every such x is at most 272"
for one word: if a <= p there is no positive x, otherwise x = c / (a - p). `chk f a c p` checks
every word obtained by putting at most f more letters in front. A whole subtree is skipped when
a 3^f < p 2^f, because then a stays below p for every longer word (each letter multiplies a by at
most 3 and p by 2). `sound` proves that a successful search gives the statement; the search itself
(about 5.2 million words) is evaluated by the kernel, cut at depth 8 into 256 subtrees so that the
kernel's memory stays small; `node` joins two subtrees.
-/

namespace A261671

def step (b : Bool) (s : ℕ × ℕ) : ℕ × ℕ := if b then (3*s.1, s.1+2*s.2) else (s.1, 2*s.2)

/-- Every positive `x` with `p x + c = a x` is at most 272. -/
def ok (a c p : ℕ) : Bool :=
  if Nat.ble a p then (Nat.blt a p || Nat.blt 0 c)
  else (!(Nat.beq (c % (a - p)) 0) || Nat.ble c (272 * (a - p)))

def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f+1, a, c, p =>
    Nat.blt (a * Nat.pow 3 (f+1)) (p * Nat.pow 2 (f+1)) ||
    (ok (3*a) (a+2*c) (2*p) && chk f (3*a) (a+2*c) (2*p) &&
     ok a (2*c) (2*p) && chk f a (2*c) (2*p))

def Good (a c p : ℕ) : Prop := ∀ x : ℕ, 0 < x → p*x + c = a*x → x ≤ 272

theorem ok_spec (a c p : ℕ) (h : ok a c p = true) : Good a c p := by
  intro x hx he
  unfold ok at h
  by_cases hap : a ≤ p
  · rw [if_pos (Nat.ble_eq.mpr hap)] at h
    exfalso
    have h1 : a * x ≤ p * x := Nat.mul_le_mul_right x hap
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    rcases h with h | h
    · have : a * x < p * x := Nat.mul_lt_mul_of_pos_right h hx
      omega
    · omega
  · rw [if_neg (by rw [Nat.ble_eq]; exact hap)] at h
    have hd : c = (a - p) * x := by rw [Nat.sub_mul]; omega
    rw [Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · exfalso
      have h0 : Nat.beq (c % (a - p)) 0 = true := by
        have h00 : c % (a - p) = 0 := by rw [hd]; exact Nat.mul_mod_right _ _
        rw [h00]; rfl
      rw [h0] at h; exact absurd h (by decide)
    · rw [hd, mul_comm 272] at h
      have hpos : 0 < a - p := by omega
      exact Nat.le_of_mul_le_mul_left h hpos

theorem fst_le (u : List Bool) (a c : ℕ) : (u.foldr step (a, c)).1 ≤ a * 3^u.length := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ]
    cases b
    · simp only [step, Bool.false_eq_true, if_false]
      nlinarith [ih, Nat.zero_le (a * 3^u.length)]
    · simp only [step, if_true]
      nlinarith [ih]

theorem sound : ∀ f a c p, chk f a c p = true → ∀ u : List Bool, u ≠ [] → u.length ≤ f →
    Good (u.foldr step (a, c)).1 (u.foldr step (a, c)).2 (p * 2^u.length) := by
  intro f
  induction f with
  | zero =>
    intro a c p _ u hne hl
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | succ f ih =>
    intro a c p h u hne hl
    rw [chk] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have hlt : a * 3^(f+1) < p * 2^(f+1) := by
        have := Nat.blt_eq.mp h
        simpa using this
      have key : a * 3^u.length < p * 2^u.length := by
        obtain ⟨k, hk⟩ : ∃ k, f+1 = u.length + k := ⟨f+1-u.length, by omega⟩
        rw [hk, pow_add, pow_add] at hlt
        have h23 : (2:ℕ)^k ≤ 3^k := Nat.pow_le_pow_left (by norm_num) k
        by_contra hcon0
        have hcon := Nat.le_of_not_lt hcon0
        have h5 : p * (2^u.length * 2^k) ≤ a * (3^u.length * 3^k) := by
          calc p * (2^u.length * 2^k) = (p * 2^u.length) * 2^k := by ring
            _ ≤ (a * 3^u.length) * 3^k := Nat.mul_le_mul hcon h23
            _ = a * (3^u.length * 3^k) := by ring
        omega
      have hfst := fst_le u a c
      intro x hx he
      exfalso
      have h6 : (u.foldr step (a, c)).1 * x < p * 2^u.length * x :=
        Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hfst key) hx
      omega
    · rcases List.eq_nil_or_concat u with hu | ⟨v, b, rfl⟩
      · exact absurd hu hne
      · rw [List.concat_eq_append] at hne hl ⊢
        have hp : p * 2^(v ++ [b]).length = 2*p * 2^v.length := by
          rw [List.length_append, List.length_singleton, pow_succ]; ring
        rw [hp, List.foldr_append]
        have hlv : v.length ≤ f := by
          rw [List.length_append, List.length_singleton] at hl; omega
        cases b
        · have hs : List.foldr step (a, c) [false] = (a, 2*c) := by simp [step]
          rw [hs]
          by_cases hv : v = []
          · subst hv
            simpa using ok_spec _ _ _ h3
          · exact ih _ _ _ h4 v hv hlv
        · have hs : List.foldr step (a, c) [true] = (3*a, a+2*c) := by simp [step]
          rw [hs]
          by_cases hv : v = []
          · subst hv
            simpa using ok_spec _ _ _ h1
          · exact ih _ _ _ h2 v hv hlv

theorem node (f a c p : ℕ) (h1 : ok (3*a) (a+2*c) (2*p) = true)
    (h2 : chk f (3*a) (a+2*c) (2*p) = true) (h3 : ok a (2*c) (2*p) = true)
    (h4 : chk f a (2*c) (2*p) = true) : chk (f+1) a c p = true := by
  rw [chk]; simp [h1, h2, h3, h4]

set_option maxHeartbeats 0 in
theorem n_11111111 : chk 16 6561 6305 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11111110 : chk 16 2187 4118 256 = true := by decide +kernel
theorem n_1111111 : chk 17 2187 2059 128 = true :=
  node 16 2187 2059 128 (by decide) n_11111111 (by decide) n_11111110
set_option maxHeartbeats 0 in
theorem n_11111101 : chk 16 2187 3389 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11111100 : chk 16 729 2660 256 = true := by decide +kernel
theorem n_1111110 : chk 17 729 1330 128 = true :=
  node 16 729 1330 128 (by decide) n_11111101 (by decide) n_11111100
theorem n_111111 : chk 18 729 665 64 = true :=
  node 17 729 665 64 (by decide) n_1111111 (by decide) n_1111110
set_option maxHeartbeats 0 in
theorem n_11111011 : chk 16 2187 2903 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11111010 : chk 16 729 2174 256 = true := by decide +kernel
theorem n_1111101 : chk 17 729 1087 128 = true :=
  node 16 729 1087 128 (by decide) n_11111011 (by decide) n_11111010
set_option maxHeartbeats 0 in
theorem n_11111001 : chk 16 729 1931 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11111000 : chk 16 243 1688 256 = true := by decide +kernel
theorem n_1111100 : chk 17 243 844 128 = true :=
  node 16 243 844 128 (by decide) n_11111001 (by decide) n_11111000
theorem n_111110 : chk 18 243 422 64 = true :=
  node 17 243 422 64 (by decide) n_1111101 (by decide) n_1111100
theorem n_11111 : chk 19 243 211 32 = true :=
  node 18 243 211 32 (by decide) n_111111 (by decide) n_111110
set_option maxHeartbeats 0 in
theorem n_11110111 : chk 16 2187 2579 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11110110 : chk 16 729 1850 256 = true := by decide +kernel
theorem n_1111011 : chk 17 729 925 128 = true :=
  node 16 729 925 128 (by decide) n_11110111 (by decide) n_11110110
set_option maxHeartbeats 0 in
theorem n_11110101 : chk 16 729 1607 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11110100 : chk 16 243 1364 256 = true := by decide +kernel
theorem n_1111010 : chk 17 243 682 128 = true :=
  node 16 243 682 128 (by decide) n_11110101 (by decide) n_11110100
theorem n_111101 : chk 18 243 341 64 = true :=
  node 17 243 341 64 (by decide) n_1111011 (by decide) n_1111010
set_option maxHeartbeats 0 in
theorem n_11110011 : chk 16 729 1445 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11110010 : chk 16 243 1202 256 = true := by decide +kernel
theorem n_1111001 : chk 17 243 601 128 = true :=
  node 16 243 601 128 (by decide) n_11110011 (by decide) n_11110010
set_option maxHeartbeats 0 in
theorem n_11110001 : chk 16 243 1121 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11110000 : chk 16 81 1040 256 = true := by decide +kernel
theorem n_1111000 : chk 17 81 520 128 = true :=
  node 16 81 520 128 (by decide) n_11110001 (by decide) n_11110000
theorem n_111100 : chk 18 81 260 64 = true :=
  node 17 81 260 64 (by decide) n_1111001 (by decide) n_1111000
theorem n_11110 : chk 19 81 130 32 = true :=
  node 18 81 130 32 (by decide) n_111101 (by decide) n_111100
theorem n_1111 : chk 20 81 65 16 = true :=
  node 19 81 65 16 (by decide) n_11111 (by decide) n_11110
set_option maxHeartbeats 0 in
theorem n_11101111 : chk 16 2187 2363 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11101110 : chk 16 729 1634 256 = true := by decide +kernel
theorem n_1110111 : chk 17 729 817 128 = true :=
  node 16 729 817 128 (by decide) n_11101111 (by decide) n_11101110
set_option maxHeartbeats 0 in
theorem n_11101101 : chk 16 729 1391 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11101100 : chk 16 243 1148 256 = true := by decide +kernel
theorem n_1110110 : chk 17 243 574 128 = true :=
  node 16 243 574 128 (by decide) n_11101101 (by decide) n_11101100
theorem n_111011 : chk 18 243 287 64 = true :=
  node 17 243 287 64 (by decide) n_1110111 (by decide) n_1110110
set_option maxHeartbeats 0 in
theorem n_11101011 : chk 16 729 1229 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11101010 : chk 16 243 986 256 = true := by decide +kernel
theorem n_1110101 : chk 17 243 493 128 = true :=
  node 16 243 493 128 (by decide) n_11101011 (by decide) n_11101010
set_option maxHeartbeats 0 in
theorem n_11101001 : chk 16 243 905 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11101000 : chk 16 81 824 256 = true := by decide +kernel
theorem n_1110100 : chk 17 81 412 128 = true :=
  node 16 81 412 128 (by decide) n_11101001 (by decide) n_11101000
theorem n_111010 : chk 18 81 206 64 = true :=
  node 17 81 206 64 (by decide) n_1110101 (by decide) n_1110100
theorem n_11101 : chk 19 81 103 32 = true :=
  node 18 81 103 32 (by decide) n_111011 (by decide) n_111010
set_option maxHeartbeats 0 in
theorem n_11100111 : chk 16 729 1121 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11100110 : chk 16 243 878 256 = true := by decide +kernel
theorem n_1110011 : chk 17 243 439 128 = true :=
  node 16 243 439 128 (by decide) n_11100111 (by decide) n_11100110
set_option maxHeartbeats 0 in
theorem n_11100101 : chk 16 243 797 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11100100 : chk 16 81 716 256 = true := by decide +kernel
theorem n_1110010 : chk 17 81 358 128 = true :=
  node 16 81 358 128 (by decide) n_11100101 (by decide) n_11100100
theorem n_111001 : chk 18 81 179 64 = true :=
  node 17 81 179 64 (by decide) n_1110011 (by decide) n_1110010
set_option maxHeartbeats 0 in
theorem n_11100011 : chk 16 243 743 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11100010 : chk 16 81 662 256 = true := by decide +kernel
theorem n_1110001 : chk 17 81 331 128 = true :=
  node 16 81 331 128 (by decide) n_11100011 (by decide) n_11100010
set_option maxHeartbeats 0 in
theorem n_11100001 : chk 16 81 635 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11100000 : chk 16 27 608 256 = true := by decide +kernel
theorem n_1110000 : chk 17 27 304 128 = true :=
  node 16 27 304 128 (by decide) n_11100001 (by decide) n_11100000
theorem n_111000 : chk 18 27 152 64 = true :=
  node 17 27 152 64 (by decide) n_1110001 (by decide) n_1110000
theorem n_11100 : chk 19 27 76 32 = true :=
  node 18 27 76 32 (by decide) n_111001 (by decide) n_111000
theorem n_1110 : chk 20 27 38 16 = true :=
  node 19 27 38 16 (by decide) n_11101 (by decide) n_11100
theorem n_111 : chk 21 27 19 8 = true :=
  node 20 27 19 8 (by decide) n_1111 (by decide) n_1110
set_option maxHeartbeats 0 in
theorem n_11011111 : chk 16 2187 2219 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11011110 : chk 16 729 1490 256 = true := by decide +kernel
theorem n_1101111 : chk 17 729 745 128 = true :=
  node 16 729 745 128 (by decide) n_11011111 (by decide) n_11011110
set_option maxHeartbeats 0 in
theorem n_11011101 : chk 16 729 1247 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11011100 : chk 16 243 1004 256 = true := by decide +kernel
theorem n_1101110 : chk 17 243 502 128 = true :=
  node 16 243 502 128 (by decide) n_11011101 (by decide) n_11011100
theorem n_110111 : chk 18 243 251 64 = true :=
  node 17 243 251 64 (by decide) n_1101111 (by decide) n_1101110
set_option maxHeartbeats 0 in
theorem n_11011011 : chk 16 729 1085 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11011010 : chk 16 243 842 256 = true := by decide +kernel
theorem n_1101101 : chk 17 243 421 128 = true :=
  node 16 243 421 128 (by decide) n_11011011 (by decide) n_11011010
set_option maxHeartbeats 0 in
theorem n_11011001 : chk 16 243 761 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11011000 : chk 16 81 680 256 = true := by decide +kernel
theorem n_1101100 : chk 17 81 340 128 = true :=
  node 16 81 340 128 (by decide) n_11011001 (by decide) n_11011000
theorem n_110110 : chk 18 81 170 64 = true :=
  node 17 81 170 64 (by decide) n_1101101 (by decide) n_1101100
theorem n_11011 : chk 19 81 85 32 = true :=
  node 18 81 85 32 (by decide) n_110111 (by decide) n_110110
set_option maxHeartbeats 0 in
theorem n_11010111 : chk 16 729 977 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11010110 : chk 16 243 734 256 = true := by decide +kernel
theorem n_1101011 : chk 17 243 367 128 = true :=
  node 16 243 367 128 (by decide) n_11010111 (by decide) n_11010110
set_option maxHeartbeats 0 in
theorem n_11010101 : chk 16 243 653 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11010100 : chk 16 81 572 256 = true := by decide +kernel
theorem n_1101010 : chk 17 81 286 128 = true :=
  node 16 81 286 128 (by decide) n_11010101 (by decide) n_11010100
theorem n_110101 : chk 18 81 143 64 = true :=
  node 17 81 143 64 (by decide) n_1101011 (by decide) n_1101010
set_option maxHeartbeats 0 in
theorem n_11010011 : chk 16 243 599 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11010010 : chk 16 81 518 256 = true := by decide +kernel
theorem n_1101001 : chk 17 81 259 128 = true :=
  node 16 81 259 128 (by decide) n_11010011 (by decide) n_11010010
set_option maxHeartbeats 0 in
theorem n_11010001 : chk 16 81 491 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11010000 : chk 16 27 464 256 = true := by decide +kernel
theorem n_1101000 : chk 17 27 232 128 = true :=
  node 16 27 232 128 (by decide) n_11010001 (by decide) n_11010000
theorem n_110100 : chk 18 27 116 64 = true :=
  node 17 27 116 64 (by decide) n_1101001 (by decide) n_1101000
theorem n_11010 : chk 19 27 58 32 = true :=
  node 18 27 58 32 (by decide) n_110101 (by decide) n_110100
theorem n_1101 : chk 20 27 29 16 = true :=
  node 19 27 29 16 (by decide) n_11011 (by decide) n_11010
set_option maxHeartbeats 0 in
theorem n_11001111 : chk 16 729 905 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11001110 : chk 16 243 662 256 = true := by decide +kernel
theorem n_1100111 : chk 17 243 331 128 = true :=
  node 16 243 331 128 (by decide) n_11001111 (by decide) n_11001110
set_option maxHeartbeats 0 in
theorem n_11001101 : chk 16 243 581 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11001100 : chk 16 81 500 256 = true := by decide +kernel
theorem n_1100110 : chk 17 81 250 128 = true :=
  node 16 81 250 128 (by decide) n_11001101 (by decide) n_11001100
theorem n_110011 : chk 18 81 125 64 = true :=
  node 17 81 125 64 (by decide) n_1100111 (by decide) n_1100110
set_option maxHeartbeats 0 in
theorem n_11001011 : chk 16 243 527 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11001010 : chk 16 81 446 256 = true := by decide +kernel
theorem n_1100101 : chk 17 81 223 128 = true :=
  node 16 81 223 128 (by decide) n_11001011 (by decide) n_11001010
set_option maxHeartbeats 0 in
theorem n_11001001 : chk 16 81 419 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11001000 : chk 16 27 392 256 = true := by decide +kernel
theorem n_1100100 : chk 17 27 196 128 = true :=
  node 16 27 196 128 (by decide) n_11001001 (by decide) n_11001000
theorem n_110010 : chk 18 27 98 64 = true :=
  node 17 27 98 64 (by decide) n_1100101 (by decide) n_1100100
theorem n_11001 : chk 19 27 49 32 = true :=
  node 18 27 49 32 (by decide) n_110011 (by decide) n_110010
set_option maxHeartbeats 0 in
theorem n_11000111 : chk 16 243 491 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11000110 : chk 16 81 410 256 = true := by decide +kernel
theorem n_1100011 : chk 17 81 205 128 = true :=
  node 16 81 205 128 (by decide) n_11000111 (by decide) n_11000110
set_option maxHeartbeats 0 in
theorem n_11000101 : chk 16 81 383 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11000100 : chk 16 27 356 256 = true := by decide +kernel
theorem n_1100010 : chk 17 27 178 128 = true :=
  node 16 27 178 128 (by decide) n_11000101 (by decide) n_11000100
theorem n_110001 : chk 18 27 89 64 = true :=
  node 17 27 89 64 (by decide) n_1100011 (by decide) n_1100010
set_option maxHeartbeats 0 in
theorem n_11000011 : chk 16 81 365 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11000010 : chk 16 27 338 256 = true := by decide +kernel
theorem n_1100001 : chk 17 27 169 128 = true :=
  node 16 27 169 128 (by decide) n_11000011 (by decide) n_11000010
set_option maxHeartbeats 0 in
theorem n_11000001 : chk 16 27 329 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_11000000 : chk 16 9 320 256 = true := by decide +kernel
theorem n_1100000 : chk 17 9 160 128 = true :=
  node 16 9 160 128 (by decide) n_11000001 (by decide) n_11000000
theorem n_110000 : chk 18 9 80 64 = true :=
  node 17 9 80 64 (by decide) n_1100001 (by decide) n_1100000
theorem n_11000 : chk 19 9 40 32 = true :=
  node 18 9 40 32 (by decide) n_110001 (by decide) n_110000
theorem n_1100 : chk 20 9 20 16 = true :=
  node 19 9 20 16 (by decide) n_11001 (by decide) n_11000
theorem n_110 : chk 21 9 10 8 = true :=
  node 20 9 10 8 (by decide) n_1101 (by decide) n_1100
theorem n_11 : chk 22 9 5 4 = true :=
  node 21 9 5 4 (by decide) n_111 (by decide) n_110
set_option maxHeartbeats 0 in
theorem n_10111111 : chk 16 2187 2123 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10111110 : chk 16 729 1394 256 = true := by decide +kernel
theorem n_1011111 : chk 17 729 697 128 = true :=
  node 16 729 697 128 (by decide) n_10111111 (by decide) n_10111110
set_option maxHeartbeats 0 in
theorem n_10111101 : chk 16 729 1151 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10111100 : chk 16 243 908 256 = true := by decide +kernel
theorem n_1011110 : chk 17 243 454 128 = true :=
  node 16 243 454 128 (by decide) n_10111101 (by decide) n_10111100
theorem n_101111 : chk 18 243 227 64 = true :=
  node 17 243 227 64 (by decide) n_1011111 (by decide) n_1011110
set_option maxHeartbeats 0 in
theorem n_10111011 : chk 16 729 989 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10111010 : chk 16 243 746 256 = true := by decide +kernel
theorem n_1011101 : chk 17 243 373 128 = true :=
  node 16 243 373 128 (by decide) n_10111011 (by decide) n_10111010
set_option maxHeartbeats 0 in
theorem n_10111001 : chk 16 243 665 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10111000 : chk 16 81 584 256 = true := by decide +kernel
theorem n_1011100 : chk 17 81 292 128 = true :=
  node 16 81 292 128 (by decide) n_10111001 (by decide) n_10111000
theorem n_101110 : chk 18 81 146 64 = true :=
  node 17 81 146 64 (by decide) n_1011101 (by decide) n_1011100
theorem n_10111 : chk 19 81 73 32 = true :=
  node 18 81 73 32 (by decide) n_101111 (by decide) n_101110
set_option maxHeartbeats 0 in
theorem n_10110111 : chk 16 729 881 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10110110 : chk 16 243 638 256 = true := by decide +kernel
theorem n_1011011 : chk 17 243 319 128 = true :=
  node 16 243 319 128 (by decide) n_10110111 (by decide) n_10110110
set_option maxHeartbeats 0 in
theorem n_10110101 : chk 16 243 557 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10110100 : chk 16 81 476 256 = true := by decide +kernel
theorem n_1011010 : chk 17 81 238 128 = true :=
  node 16 81 238 128 (by decide) n_10110101 (by decide) n_10110100
theorem n_101101 : chk 18 81 119 64 = true :=
  node 17 81 119 64 (by decide) n_1011011 (by decide) n_1011010
set_option maxHeartbeats 0 in
theorem n_10110011 : chk 16 243 503 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10110010 : chk 16 81 422 256 = true := by decide +kernel
theorem n_1011001 : chk 17 81 211 128 = true :=
  node 16 81 211 128 (by decide) n_10110011 (by decide) n_10110010
set_option maxHeartbeats 0 in
theorem n_10110001 : chk 16 81 395 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10110000 : chk 16 27 368 256 = true := by decide +kernel
theorem n_1011000 : chk 17 27 184 128 = true :=
  node 16 27 184 128 (by decide) n_10110001 (by decide) n_10110000
theorem n_101100 : chk 18 27 92 64 = true :=
  node 17 27 92 64 (by decide) n_1011001 (by decide) n_1011000
theorem n_10110 : chk 19 27 46 32 = true :=
  node 18 27 46 32 (by decide) n_101101 (by decide) n_101100
theorem n_1011 : chk 20 27 23 16 = true :=
  node 19 27 23 16 (by decide) n_10111 (by decide) n_10110
set_option maxHeartbeats 0 in
theorem n_10101111 : chk 16 729 809 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10101110 : chk 16 243 566 256 = true := by decide +kernel
theorem n_1010111 : chk 17 243 283 128 = true :=
  node 16 243 283 128 (by decide) n_10101111 (by decide) n_10101110
set_option maxHeartbeats 0 in
theorem n_10101101 : chk 16 243 485 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10101100 : chk 16 81 404 256 = true := by decide +kernel
theorem n_1010110 : chk 17 81 202 128 = true :=
  node 16 81 202 128 (by decide) n_10101101 (by decide) n_10101100
theorem n_101011 : chk 18 81 101 64 = true :=
  node 17 81 101 64 (by decide) n_1010111 (by decide) n_1010110
set_option maxHeartbeats 0 in
theorem n_10101011 : chk 16 243 431 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10101010 : chk 16 81 350 256 = true := by decide +kernel
theorem n_1010101 : chk 17 81 175 128 = true :=
  node 16 81 175 128 (by decide) n_10101011 (by decide) n_10101010
set_option maxHeartbeats 0 in
theorem n_10101001 : chk 16 81 323 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10101000 : chk 16 27 296 256 = true := by decide +kernel
theorem n_1010100 : chk 17 27 148 128 = true :=
  node 16 27 148 128 (by decide) n_10101001 (by decide) n_10101000
theorem n_101010 : chk 18 27 74 64 = true :=
  node 17 27 74 64 (by decide) n_1010101 (by decide) n_1010100
theorem n_10101 : chk 19 27 37 32 = true :=
  node 18 27 37 32 (by decide) n_101011 (by decide) n_101010
set_option maxHeartbeats 0 in
theorem n_10100111 : chk 16 243 395 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10100110 : chk 16 81 314 256 = true := by decide +kernel
theorem n_1010011 : chk 17 81 157 128 = true :=
  node 16 81 157 128 (by decide) n_10100111 (by decide) n_10100110
set_option maxHeartbeats 0 in
theorem n_10100101 : chk 16 81 287 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10100100 : chk 16 27 260 256 = true := by decide +kernel
theorem n_1010010 : chk 17 27 130 128 = true :=
  node 16 27 130 128 (by decide) n_10100101 (by decide) n_10100100
theorem n_101001 : chk 18 27 65 64 = true :=
  node 17 27 65 64 (by decide) n_1010011 (by decide) n_1010010
set_option maxHeartbeats 0 in
theorem n_10100011 : chk 16 81 269 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10100010 : chk 16 27 242 256 = true := by decide +kernel
theorem n_1010001 : chk 17 27 121 128 = true :=
  node 16 27 121 128 (by decide) n_10100011 (by decide) n_10100010
set_option maxHeartbeats 0 in
theorem n_10100001 : chk 16 27 233 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10100000 : chk 16 9 224 256 = true := by decide +kernel
theorem n_1010000 : chk 17 9 112 128 = true :=
  node 16 9 112 128 (by decide) n_10100001 (by decide) n_10100000
theorem n_101000 : chk 18 9 56 64 = true :=
  node 17 9 56 64 (by decide) n_1010001 (by decide) n_1010000
theorem n_10100 : chk 19 9 28 32 = true :=
  node 18 9 28 32 (by decide) n_101001 (by decide) n_101000
theorem n_1010 : chk 20 9 14 16 = true :=
  node 19 9 14 16 (by decide) n_10101 (by decide) n_10100
theorem n_101 : chk 21 9 7 8 = true :=
  node 20 9 7 8 (by decide) n_1011 (by decide) n_1010
set_option maxHeartbeats 0 in
theorem n_10011111 : chk 16 729 761 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10011110 : chk 16 243 518 256 = true := by decide +kernel
theorem n_1001111 : chk 17 243 259 128 = true :=
  node 16 243 259 128 (by decide) n_10011111 (by decide) n_10011110
set_option maxHeartbeats 0 in
theorem n_10011101 : chk 16 243 437 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10011100 : chk 16 81 356 256 = true := by decide +kernel
theorem n_1001110 : chk 17 81 178 128 = true :=
  node 16 81 178 128 (by decide) n_10011101 (by decide) n_10011100
theorem n_100111 : chk 18 81 89 64 = true :=
  node 17 81 89 64 (by decide) n_1001111 (by decide) n_1001110
set_option maxHeartbeats 0 in
theorem n_10011011 : chk 16 243 383 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10011010 : chk 16 81 302 256 = true := by decide +kernel
theorem n_1001101 : chk 17 81 151 128 = true :=
  node 16 81 151 128 (by decide) n_10011011 (by decide) n_10011010
set_option maxHeartbeats 0 in
theorem n_10011001 : chk 16 81 275 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10011000 : chk 16 27 248 256 = true := by decide +kernel
theorem n_1001100 : chk 17 27 124 128 = true :=
  node 16 27 124 128 (by decide) n_10011001 (by decide) n_10011000
theorem n_100110 : chk 18 27 62 64 = true :=
  node 17 27 62 64 (by decide) n_1001101 (by decide) n_1001100
theorem n_10011 : chk 19 27 31 32 = true :=
  node 18 27 31 32 (by decide) n_100111 (by decide) n_100110
set_option maxHeartbeats 0 in
theorem n_10010111 : chk 16 243 347 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10010110 : chk 16 81 266 256 = true := by decide +kernel
theorem n_1001011 : chk 17 81 133 128 = true :=
  node 16 81 133 128 (by decide) n_10010111 (by decide) n_10010110
set_option maxHeartbeats 0 in
theorem n_10010101 : chk 16 81 239 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10010100 : chk 16 27 212 256 = true := by decide +kernel
theorem n_1001010 : chk 17 27 106 128 = true :=
  node 16 27 106 128 (by decide) n_10010101 (by decide) n_10010100
theorem n_100101 : chk 18 27 53 64 = true :=
  node 17 27 53 64 (by decide) n_1001011 (by decide) n_1001010
set_option maxHeartbeats 0 in
theorem n_10010011 : chk 16 81 221 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10010010 : chk 16 27 194 256 = true := by decide +kernel
theorem n_1001001 : chk 17 27 97 128 = true :=
  node 16 27 97 128 (by decide) n_10010011 (by decide) n_10010010
set_option maxHeartbeats 0 in
theorem n_10010001 : chk 16 27 185 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10010000 : chk 16 9 176 256 = true := by decide +kernel
theorem n_1001000 : chk 17 9 88 128 = true :=
  node 16 9 88 128 (by decide) n_10010001 (by decide) n_10010000
theorem n_100100 : chk 18 9 44 64 = true :=
  node 17 9 44 64 (by decide) n_1001001 (by decide) n_1001000
theorem n_10010 : chk 19 9 22 32 = true :=
  node 18 9 22 32 (by decide) n_100101 (by decide) n_100100
theorem n_1001 : chk 20 9 11 16 = true :=
  node 19 9 11 16 (by decide) n_10011 (by decide) n_10010
set_option maxHeartbeats 0 in
theorem n_10001111 : chk 16 243 323 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10001110 : chk 16 81 242 256 = true := by decide +kernel
theorem n_1000111 : chk 17 81 121 128 = true :=
  node 16 81 121 128 (by decide) n_10001111 (by decide) n_10001110
set_option maxHeartbeats 0 in
theorem n_10001101 : chk 16 81 215 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10001100 : chk 16 27 188 256 = true := by decide +kernel
theorem n_1000110 : chk 17 27 94 128 = true :=
  node 16 27 94 128 (by decide) n_10001101 (by decide) n_10001100
theorem n_100011 : chk 18 27 47 64 = true :=
  node 17 27 47 64 (by decide) n_1000111 (by decide) n_1000110
set_option maxHeartbeats 0 in
theorem n_10001011 : chk 16 81 197 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10001010 : chk 16 27 170 256 = true := by decide +kernel
theorem n_1000101 : chk 17 27 85 128 = true :=
  node 16 27 85 128 (by decide) n_10001011 (by decide) n_10001010
set_option maxHeartbeats 0 in
theorem n_10001001 : chk 16 27 161 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10001000 : chk 16 9 152 256 = true := by decide +kernel
theorem n_1000100 : chk 17 9 76 128 = true :=
  node 16 9 76 128 (by decide) n_10001001 (by decide) n_10001000
theorem n_100010 : chk 18 9 38 64 = true :=
  node 17 9 38 64 (by decide) n_1000101 (by decide) n_1000100
theorem n_10001 : chk 19 9 19 32 = true :=
  node 18 9 19 32 (by decide) n_100011 (by decide) n_100010
set_option maxHeartbeats 0 in
theorem n_10000111 : chk 16 81 185 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10000110 : chk 16 27 158 256 = true := by decide +kernel
theorem n_1000011 : chk 17 27 79 128 = true :=
  node 16 27 79 128 (by decide) n_10000111 (by decide) n_10000110
set_option maxHeartbeats 0 in
theorem n_10000101 : chk 16 27 149 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10000100 : chk 16 9 140 256 = true := by decide +kernel
theorem n_1000010 : chk 17 9 70 128 = true :=
  node 16 9 70 128 (by decide) n_10000101 (by decide) n_10000100
theorem n_100001 : chk 18 9 35 64 = true :=
  node 17 9 35 64 (by decide) n_1000011 (by decide) n_1000010
set_option maxHeartbeats 0 in
theorem n_10000011 : chk 16 27 143 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10000010 : chk 16 9 134 256 = true := by decide +kernel
theorem n_1000001 : chk 17 9 67 128 = true :=
  node 16 9 67 128 (by decide) n_10000011 (by decide) n_10000010
set_option maxHeartbeats 0 in
theorem n_10000001 : chk 16 9 131 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_10000000 : chk 16 3 128 256 = true := by decide +kernel
theorem n_1000000 : chk 17 3 64 128 = true :=
  node 16 3 64 128 (by decide) n_10000001 (by decide) n_10000000
theorem n_100000 : chk 18 3 32 64 = true :=
  node 17 3 32 64 (by decide) n_1000001 (by decide) n_1000000
theorem n_10000 : chk 19 3 16 32 = true :=
  node 18 3 16 32 (by decide) n_100001 (by decide) n_100000
theorem n_1000 : chk 20 3 8 16 = true :=
  node 19 3 8 16 (by decide) n_10001 (by decide) n_10000
theorem n_100 : chk 21 3 4 8 = true :=
  node 20 3 4 8 (by decide) n_1001 (by decide) n_1000
theorem n_10 : chk 22 3 2 4 = true :=
  node 21 3 2 4 (by decide) n_101 (by decide) n_100
theorem n_1 : chk 23 3 1 2 = true :=
  node 22 3 1 2 (by decide) n_11 (by decide) n_10
set_option maxHeartbeats 0 in
theorem n_01111111 : chk 16 2187 2059 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01111110 : chk 16 729 1330 256 = true := by decide +kernel
theorem n_0111111 : chk 17 729 665 128 = true :=
  node 16 729 665 128 (by decide) n_01111111 (by decide) n_01111110
set_option maxHeartbeats 0 in
theorem n_01111101 : chk 16 729 1087 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01111100 : chk 16 243 844 256 = true := by decide +kernel
theorem n_0111110 : chk 17 243 422 128 = true :=
  node 16 243 422 128 (by decide) n_01111101 (by decide) n_01111100
theorem n_011111 : chk 18 243 211 64 = true :=
  node 17 243 211 64 (by decide) n_0111111 (by decide) n_0111110
set_option maxHeartbeats 0 in
theorem n_01111011 : chk 16 729 925 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01111010 : chk 16 243 682 256 = true := by decide +kernel
theorem n_0111101 : chk 17 243 341 128 = true :=
  node 16 243 341 128 (by decide) n_01111011 (by decide) n_01111010
set_option maxHeartbeats 0 in
theorem n_01111001 : chk 16 243 601 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01111000 : chk 16 81 520 256 = true := by decide +kernel
theorem n_0111100 : chk 17 81 260 128 = true :=
  node 16 81 260 128 (by decide) n_01111001 (by decide) n_01111000
theorem n_011110 : chk 18 81 130 64 = true :=
  node 17 81 130 64 (by decide) n_0111101 (by decide) n_0111100
theorem n_01111 : chk 19 81 65 32 = true :=
  node 18 81 65 32 (by decide) n_011111 (by decide) n_011110
set_option maxHeartbeats 0 in
theorem n_01110111 : chk 16 729 817 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01110110 : chk 16 243 574 256 = true := by decide +kernel
theorem n_0111011 : chk 17 243 287 128 = true :=
  node 16 243 287 128 (by decide) n_01110111 (by decide) n_01110110
set_option maxHeartbeats 0 in
theorem n_01110101 : chk 16 243 493 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01110100 : chk 16 81 412 256 = true := by decide +kernel
theorem n_0111010 : chk 17 81 206 128 = true :=
  node 16 81 206 128 (by decide) n_01110101 (by decide) n_01110100
theorem n_011101 : chk 18 81 103 64 = true :=
  node 17 81 103 64 (by decide) n_0111011 (by decide) n_0111010
set_option maxHeartbeats 0 in
theorem n_01110011 : chk 16 243 439 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01110010 : chk 16 81 358 256 = true := by decide +kernel
theorem n_0111001 : chk 17 81 179 128 = true :=
  node 16 81 179 128 (by decide) n_01110011 (by decide) n_01110010
set_option maxHeartbeats 0 in
theorem n_01110001 : chk 16 81 331 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01110000 : chk 16 27 304 256 = true := by decide +kernel
theorem n_0111000 : chk 17 27 152 128 = true :=
  node 16 27 152 128 (by decide) n_01110001 (by decide) n_01110000
theorem n_011100 : chk 18 27 76 64 = true :=
  node 17 27 76 64 (by decide) n_0111001 (by decide) n_0111000
theorem n_01110 : chk 19 27 38 32 = true :=
  node 18 27 38 32 (by decide) n_011101 (by decide) n_011100
theorem n_0111 : chk 20 27 19 16 = true :=
  node 19 27 19 16 (by decide) n_01111 (by decide) n_01110
set_option maxHeartbeats 0 in
theorem n_01101111 : chk 16 729 745 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01101110 : chk 16 243 502 256 = true := by decide +kernel
theorem n_0110111 : chk 17 243 251 128 = true :=
  node 16 243 251 128 (by decide) n_01101111 (by decide) n_01101110
set_option maxHeartbeats 0 in
theorem n_01101101 : chk 16 243 421 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01101100 : chk 16 81 340 256 = true := by decide +kernel
theorem n_0110110 : chk 17 81 170 128 = true :=
  node 16 81 170 128 (by decide) n_01101101 (by decide) n_01101100
theorem n_011011 : chk 18 81 85 64 = true :=
  node 17 81 85 64 (by decide) n_0110111 (by decide) n_0110110
set_option maxHeartbeats 0 in
theorem n_01101011 : chk 16 243 367 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01101010 : chk 16 81 286 256 = true := by decide +kernel
theorem n_0110101 : chk 17 81 143 128 = true :=
  node 16 81 143 128 (by decide) n_01101011 (by decide) n_01101010
set_option maxHeartbeats 0 in
theorem n_01101001 : chk 16 81 259 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01101000 : chk 16 27 232 256 = true := by decide +kernel
theorem n_0110100 : chk 17 27 116 128 = true :=
  node 16 27 116 128 (by decide) n_01101001 (by decide) n_01101000
theorem n_011010 : chk 18 27 58 64 = true :=
  node 17 27 58 64 (by decide) n_0110101 (by decide) n_0110100
theorem n_01101 : chk 19 27 29 32 = true :=
  node 18 27 29 32 (by decide) n_011011 (by decide) n_011010
set_option maxHeartbeats 0 in
theorem n_01100111 : chk 16 243 331 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01100110 : chk 16 81 250 256 = true := by decide +kernel
theorem n_0110011 : chk 17 81 125 128 = true :=
  node 16 81 125 128 (by decide) n_01100111 (by decide) n_01100110
set_option maxHeartbeats 0 in
theorem n_01100101 : chk 16 81 223 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01100100 : chk 16 27 196 256 = true := by decide +kernel
theorem n_0110010 : chk 17 27 98 128 = true :=
  node 16 27 98 128 (by decide) n_01100101 (by decide) n_01100100
theorem n_011001 : chk 18 27 49 64 = true :=
  node 17 27 49 64 (by decide) n_0110011 (by decide) n_0110010
set_option maxHeartbeats 0 in
theorem n_01100011 : chk 16 81 205 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01100010 : chk 16 27 178 256 = true := by decide +kernel
theorem n_0110001 : chk 17 27 89 128 = true :=
  node 16 27 89 128 (by decide) n_01100011 (by decide) n_01100010
set_option maxHeartbeats 0 in
theorem n_01100001 : chk 16 27 169 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01100000 : chk 16 9 160 256 = true := by decide +kernel
theorem n_0110000 : chk 17 9 80 128 = true :=
  node 16 9 80 128 (by decide) n_01100001 (by decide) n_01100000
theorem n_011000 : chk 18 9 40 64 = true :=
  node 17 9 40 64 (by decide) n_0110001 (by decide) n_0110000
theorem n_01100 : chk 19 9 20 32 = true :=
  node 18 9 20 32 (by decide) n_011001 (by decide) n_011000
theorem n_0110 : chk 20 9 10 16 = true :=
  node 19 9 10 16 (by decide) n_01101 (by decide) n_01100
theorem n_011 : chk 21 9 5 8 = true :=
  node 20 9 5 8 (by decide) n_0111 (by decide) n_0110
set_option maxHeartbeats 0 in
theorem n_01011111 : chk 16 729 697 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01011110 : chk 16 243 454 256 = true := by decide +kernel
theorem n_0101111 : chk 17 243 227 128 = true :=
  node 16 243 227 128 (by decide) n_01011111 (by decide) n_01011110
set_option maxHeartbeats 0 in
theorem n_01011101 : chk 16 243 373 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01011100 : chk 16 81 292 256 = true := by decide +kernel
theorem n_0101110 : chk 17 81 146 128 = true :=
  node 16 81 146 128 (by decide) n_01011101 (by decide) n_01011100
theorem n_010111 : chk 18 81 73 64 = true :=
  node 17 81 73 64 (by decide) n_0101111 (by decide) n_0101110
set_option maxHeartbeats 0 in
theorem n_01011011 : chk 16 243 319 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01011010 : chk 16 81 238 256 = true := by decide +kernel
theorem n_0101101 : chk 17 81 119 128 = true :=
  node 16 81 119 128 (by decide) n_01011011 (by decide) n_01011010
set_option maxHeartbeats 0 in
theorem n_01011001 : chk 16 81 211 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01011000 : chk 16 27 184 256 = true := by decide +kernel
theorem n_0101100 : chk 17 27 92 128 = true :=
  node 16 27 92 128 (by decide) n_01011001 (by decide) n_01011000
theorem n_010110 : chk 18 27 46 64 = true :=
  node 17 27 46 64 (by decide) n_0101101 (by decide) n_0101100
theorem n_01011 : chk 19 27 23 32 = true :=
  node 18 27 23 32 (by decide) n_010111 (by decide) n_010110
set_option maxHeartbeats 0 in
theorem n_01010111 : chk 16 243 283 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01010110 : chk 16 81 202 256 = true := by decide +kernel
theorem n_0101011 : chk 17 81 101 128 = true :=
  node 16 81 101 128 (by decide) n_01010111 (by decide) n_01010110
set_option maxHeartbeats 0 in
theorem n_01010101 : chk 16 81 175 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01010100 : chk 16 27 148 256 = true := by decide +kernel
theorem n_0101010 : chk 17 27 74 128 = true :=
  node 16 27 74 128 (by decide) n_01010101 (by decide) n_01010100
theorem n_010101 : chk 18 27 37 64 = true :=
  node 17 27 37 64 (by decide) n_0101011 (by decide) n_0101010
set_option maxHeartbeats 0 in
theorem n_01010011 : chk 16 81 157 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01010010 : chk 16 27 130 256 = true := by decide +kernel
theorem n_0101001 : chk 17 27 65 128 = true :=
  node 16 27 65 128 (by decide) n_01010011 (by decide) n_01010010
set_option maxHeartbeats 0 in
theorem n_01010001 : chk 16 27 121 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01010000 : chk 16 9 112 256 = true := by decide +kernel
theorem n_0101000 : chk 17 9 56 128 = true :=
  node 16 9 56 128 (by decide) n_01010001 (by decide) n_01010000
theorem n_010100 : chk 18 9 28 64 = true :=
  node 17 9 28 64 (by decide) n_0101001 (by decide) n_0101000
theorem n_01010 : chk 19 9 14 32 = true :=
  node 18 9 14 32 (by decide) n_010101 (by decide) n_010100
theorem n_0101 : chk 20 9 7 16 = true :=
  node 19 9 7 16 (by decide) n_01011 (by decide) n_01010
set_option maxHeartbeats 0 in
theorem n_01001111 : chk 16 243 259 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01001110 : chk 16 81 178 256 = true := by decide +kernel
theorem n_0100111 : chk 17 81 89 128 = true :=
  node 16 81 89 128 (by decide) n_01001111 (by decide) n_01001110
set_option maxHeartbeats 0 in
theorem n_01001101 : chk 16 81 151 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01001100 : chk 16 27 124 256 = true := by decide +kernel
theorem n_0100110 : chk 17 27 62 128 = true :=
  node 16 27 62 128 (by decide) n_01001101 (by decide) n_01001100
theorem n_010011 : chk 18 27 31 64 = true :=
  node 17 27 31 64 (by decide) n_0100111 (by decide) n_0100110
set_option maxHeartbeats 0 in
theorem n_01001011 : chk 16 81 133 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01001010 : chk 16 27 106 256 = true := by decide +kernel
theorem n_0100101 : chk 17 27 53 128 = true :=
  node 16 27 53 128 (by decide) n_01001011 (by decide) n_01001010
set_option maxHeartbeats 0 in
theorem n_01001001 : chk 16 27 97 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01001000 : chk 16 9 88 256 = true := by decide +kernel
theorem n_0100100 : chk 17 9 44 128 = true :=
  node 16 9 44 128 (by decide) n_01001001 (by decide) n_01001000
theorem n_010010 : chk 18 9 22 64 = true :=
  node 17 9 22 64 (by decide) n_0100101 (by decide) n_0100100
theorem n_01001 : chk 19 9 11 32 = true :=
  node 18 9 11 32 (by decide) n_010011 (by decide) n_010010
set_option maxHeartbeats 0 in
theorem n_01000111 : chk 16 81 121 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01000110 : chk 16 27 94 256 = true := by decide +kernel
theorem n_0100011 : chk 17 27 47 128 = true :=
  node 16 27 47 128 (by decide) n_01000111 (by decide) n_01000110
set_option maxHeartbeats 0 in
theorem n_01000101 : chk 16 27 85 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01000100 : chk 16 9 76 256 = true := by decide +kernel
theorem n_0100010 : chk 17 9 38 128 = true :=
  node 16 9 38 128 (by decide) n_01000101 (by decide) n_01000100
theorem n_010001 : chk 18 9 19 64 = true :=
  node 17 9 19 64 (by decide) n_0100011 (by decide) n_0100010
set_option maxHeartbeats 0 in
theorem n_01000011 : chk 16 27 79 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01000010 : chk 16 9 70 256 = true := by decide +kernel
theorem n_0100001 : chk 17 9 35 128 = true :=
  node 16 9 35 128 (by decide) n_01000011 (by decide) n_01000010
set_option maxHeartbeats 0 in
theorem n_01000001 : chk 16 9 67 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_01000000 : chk 16 3 64 256 = true := by decide +kernel
theorem n_0100000 : chk 17 3 32 128 = true :=
  node 16 3 32 128 (by decide) n_01000001 (by decide) n_01000000
theorem n_010000 : chk 18 3 16 64 = true :=
  node 17 3 16 64 (by decide) n_0100001 (by decide) n_0100000
theorem n_01000 : chk 19 3 8 32 = true :=
  node 18 3 8 32 (by decide) n_010001 (by decide) n_010000
theorem n_0100 : chk 20 3 4 16 = true :=
  node 19 3 4 16 (by decide) n_01001 (by decide) n_01000
theorem n_010 : chk 21 3 2 8 = true :=
  node 20 3 2 8 (by decide) n_0101 (by decide) n_0100
theorem n_01 : chk 22 3 1 4 = true :=
  node 21 3 1 4 (by decide) n_011 (by decide) n_010
set_option maxHeartbeats 0 in
theorem n_00111111 : chk 16 729 665 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00111110 : chk 16 243 422 256 = true := by decide +kernel
theorem n_0011111 : chk 17 243 211 128 = true :=
  node 16 243 211 128 (by decide) n_00111111 (by decide) n_00111110
set_option maxHeartbeats 0 in
theorem n_00111101 : chk 16 243 341 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00111100 : chk 16 81 260 256 = true := by decide +kernel
theorem n_0011110 : chk 17 81 130 128 = true :=
  node 16 81 130 128 (by decide) n_00111101 (by decide) n_00111100
theorem n_001111 : chk 18 81 65 64 = true :=
  node 17 81 65 64 (by decide) n_0011111 (by decide) n_0011110
set_option maxHeartbeats 0 in
theorem n_00111011 : chk 16 243 287 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00111010 : chk 16 81 206 256 = true := by decide +kernel
theorem n_0011101 : chk 17 81 103 128 = true :=
  node 16 81 103 128 (by decide) n_00111011 (by decide) n_00111010
set_option maxHeartbeats 0 in
theorem n_00111001 : chk 16 81 179 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00111000 : chk 16 27 152 256 = true := by decide +kernel
theorem n_0011100 : chk 17 27 76 128 = true :=
  node 16 27 76 128 (by decide) n_00111001 (by decide) n_00111000
theorem n_001110 : chk 18 27 38 64 = true :=
  node 17 27 38 64 (by decide) n_0011101 (by decide) n_0011100
theorem n_00111 : chk 19 27 19 32 = true :=
  node 18 27 19 32 (by decide) n_001111 (by decide) n_001110
set_option maxHeartbeats 0 in
theorem n_00110111 : chk 16 243 251 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00110110 : chk 16 81 170 256 = true := by decide +kernel
theorem n_0011011 : chk 17 81 85 128 = true :=
  node 16 81 85 128 (by decide) n_00110111 (by decide) n_00110110
set_option maxHeartbeats 0 in
theorem n_00110101 : chk 16 81 143 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00110100 : chk 16 27 116 256 = true := by decide +kernel
theorem n_0011010 : chk 17 27 58 128 = true :=
  node 16 27 58 128 (by decide) n_00110101 (by decide) n_00110100
theorem n_001101 : chk 18 27 29 64 = true :=
  node 17 27 29 64 (by decide) n_0011011 (by decide) n_0011010
set_option maxHeartbeats 0 in
theorem n_00110011 : chk 16 81 125 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00110010 : chk 16 27 98 256 = true := by decide +kernel
theorem n_0011001 : chk 17 27 49 128 = true :=
  node 16 27 49 128 (by decide) n_00110011 (by decide) n_00110010
set_option maxHeartbeats 0 in
theorem n_00110001 : chk 16 27 89 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00110000 : chk 16 9 80 256 = true := by decide +kernel
theorem n_0011000 : chk 17 9 40 128 = true :=
  node 16 9 40 128 (by decide) n_00110001 (by decide) n_00110000
theorem n_001100 : chk 18 9 20 64 = true :=
  node 17 9 20 64 (by decide) n_0011001 (by decide) n_0011000
theorem n_00110 : chk 19 9 10 32 = true :=
  node 18 9 10 32 (by decide) n_001101 (by decide) n_001100
theorem n_0011 : chk 20 9 5 16 = true :=
  node 19 9 5 16 (by decide) n_00111 (by decide) n_00110
set_option maxHeartbeats 0 in
theorem n_00101111 : chk 16 243 227 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00101110 : chk 16 81 146 256 = true := by decide +kernel
theorem n_0010111 : chk 17 81 73 128 = true :=
  node 16 81 73 128 (by decide) n_00101111 (by decide) n_00101110
set_option maxHeartbeats 0 in
theorem n_00101101 : chk 16 81 119 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00101100 : chk 16 27 92 256 = true := by decide +kernel
theorem n_0010110 : chk 17 27 46 128 = true :=
  node 16 27 46 128 (by decide) n_00101101 (by decide) n_00101100
theorem n_001011 : chk 18 27 23 64 = true :=
  node 17 27 23 64 (by decide) n_0010111 (by decide) n_0010110
set_option maxHeartbeats 0 in
theorem n_00101011 : chk 16 81 101 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00101010 : chk 16 27 74 256 = true := by decide +kernel
theorem n_0010101 : chk 17 27 37 128 = true :=
  node 16 27 37 128 (by decide) n_00101011 (by decide) n_00101010
set_option maxHeartbeats 0 in
theorem n_00101001 : chk 16 27 65 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00101000 : chk 16 9 56 256 = true := by decide +kernel
theorem n_0010100 : chk 17 9 28 128 = true :=
  node 16 9 28 128 (by decide) n_00101001 (by decide) n_00101000
theorem n_001010 : chk 18 9 14 64 = true :=
  node 17 9 14 64 (by decide) n_0010101 (by decide) n_0010100
theorem n_00101 : chk 19 9 7 32 = true :=
  node 18 9 7 32 (by decide) n_001011 (by decide) n_001010
set_option maxHeartbeats 0 in
theorem n_00100111 : chk 16 81 89 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00100110 : chk 16 27 62 256 = true := by decide +kernel
theorem n_0010011 : chk 17 27 31 128 = true :=
  node 16 27 31 128 (by decide) n_00100111 (by decide) n_00100110
set_option maxHeartbeats 0 in
theorem n_00100101 : chk 16 27 53 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00100100 : chk 16 9 44 256 = true := by decide +kernel
theorem n_0010010 : chk 17 9 22 128 = true :=
  node 16 9 22 128 (by decide) n_00100101 (by decide) n_00100100
theorem n_001001 : chk 18 9 11 64 = true :=
  node 17 9 11 64 (by decide) n_0010011 (by decide) n_0010010
set_option maxHeartbeats 0 in
theorem n_00100011 : chk 16 27 47 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00100010 : chk 16 9 38 256 = true := by decide +kernel
theorem n_0010001 : chk 17 9 19 128 = true :=
  node 16 9 19 128 (by decide) n_00100011 (by decide) n_00100010
set_option maxHeartbeats 0 in
theorem n_00100001 : chk 16 9 35 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00100000 : chk 16 3 32 256 = true := by decide +kernel
theorem n_0010000 : chk 17 3 16 128 = true :=
  node 16 3 16 128 (by decide) n_00100001 (by decide) n_00100000
theorem n_001000 : chk 18 3 8 64 = true :=
  node 17 3 8 64 (by decide) n_0010001 (by decide) n_0010000
theorem n_00100 : chk 19 3 4 32 = true :=
  node 18 3 4 32 (by decide) n_001001 (by decide) n_001000
theorem n_0010 : chk 20 3 2 16 = true :=
  node 19 3 2 16 (by decide) n_00101 (by decide) n_00100
theorem n_001 : chk 21 3 1 8 = true :=
  node 20 3 1 8 (by decide) n_0011 (by decide) n_0010
set_option maxHeartbeats 0 in
theorem n_00011111 : chk 16 243 211 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00011110 : chk 16 81 130 256 = true := by decide +kernel
theorem n_0001111 : chk 17 81 65 128 = true :=
  node 16 81 65 128 (by decide) n_00011111 (by decide) n_00011110
set_option maxHeartbeats 0 in
theorem n_00011101 : chk 16 81 103 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00011100 : chk 16 27 76 256 = true := by decide +kernel
theorem n_0001110 : chk 17 27 38 128 = true :=
  node 16 27 38 128 (by decide) n_00011101 (by decide) n_00011100
theorem n_000111 : chk 18 27 19 64 = true :=
  node 17 27 19 64 (by decide) n_0001111 (by decide) n_0001110
set_option maxHeartbeats 0 in
theorem n_00011011 : chk 16 81 85 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00011010 : chk 16 27 58 256 = true := by decide +kernel
theorem n_0001101 : chk 17 27 29 128 = true :=
  node 16 27 29 128 (by decide) n_00011011 (by decide) n_00011010
set_option maxHeartbeats 0 in
theorem n_00011001 : chk 16 27 49 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00011000 : chk 16 9 40 256 = true := by decide +kernel
theorem n_0001100 : chk 17 9 20 128 = true :=
  node 16 9 20 128 (by decide) n_00011001 (by decide) n_00011000
theorem n_000110 : chk 18 9 10 64 = true :=
  node 17 9 10 64 (by decide) n_0001101 (by decide) n_0001100
theorem n_00011 : chk 19 9 5 32 = true :=
  node 18 9 5 32 (by decide) n_000111 (by decide) n_000110
set_option maxHeartbeats 0 in
theorem n_00010111 : chk 16 81 73 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00010110 : chk 16 27 46 256 = true := by decide +kernel
theorem n_0001011 : chk 17 27 23 128 = true :=
  node 16 27 23 128 (by decide) n_00010111 (by decide) n_00010110
set_option maxHeartbeats 0 in
theorem n_00010101 : chk 16 27 37 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00010100 : chk 16 9 28 256 = true := by decide +kernel
theorem n_0001010 : chk 17 9 14 128 = true :=
  node 16 9 14 128 (by decide) n_00010101 (by decide) n_00010100
theorem n_000101 : chk 18 9 7 64 = true :=
  node 17 9 7 64 (by decide) n_0001011 (by decide) n_0001010
set_option maxHeartbeats 0 in
theorem n_00010011 : chk 16 27 31 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00010010 : chk 16 9 22 256 = true := by decide +kernel
theorem n_0001001 : chk 17 9 11 128 = true :=
  node 16 9 11 128 (by decide) n_00010011 (by decide) n_00010010
set_option maxHeartbeats 0 in
theorem n_00010001 : chk 16 9 19 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00010000 : chk 16 3 16 256 = true := by decide +kernel
theorem n_0001000 : chk 17 3 8 128 = true :=
  node 16 3 8 128 (by decide) n_00010001 (by decide) n_00010000
theorem n_000100 : chk 18 3 4 64 = true :=
  node 17 3 4 64 (by decide) n_0001001 (by decide) n_0001000
theorem n_00010 : chk 19 3 2 32 = true :=
  node 18 3 2 32 (by decide) n_000101 (by decide) n_000100
theorem n_0001 : chk 20 3 1 16 = true :=
  node 19 3 1 16 (by decide) n_00011 (by decide) n_00010
set_option maxHeartbeats 0 in
theorem n_00001111 : chk 16 81 65 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00001110 : chk 16 27 38 256 = true := by decide +kernel
theorem n_0000111 : chk 17 27 19 128 = true :=
  node 16 27 19 128 (by decide) n_00001111 (by decide) n_00001110
set_option maxHeartbeats 0 in
theorem n_00001101 : chk 16 27 29 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00001100 : chk 16 9 20 256 = true := by decide +kernel
theorem n_0000110 : chk 17 9 10 128 = true :=
  node 16 9 10 128 (by decide) n_00001101 (by decide) n_00001100
theorem n_000011 : chk 18 9 5 64 = true :=
  node 17 9 5 64 (by decide) n_0000111 (by decide) n_0000110
set_option maxHeartbeats 0 in
theorem n_00001011 : chk 16 27 23 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00001010 : chk 16 9 14 256 = true := by decide +kernel
theorem n_0000101 : chk 17 9 7 128 = true :=
  node 16 9 7 128 (by decide) n_00001011 (by decide) n_00001010
set_option maxHeartbeats 0 in
theorem n_00001001 : chk 16 9 11 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00001000 : chk 16 3 8 256 = true := by decide +kernel
theorem n_0000100 : chk 17 3 4 128 = true :=
  node 16 3 4 128 (by decide) n_00001001 (by decide) n_00001000
theorem n_000010 : chk 18 3 2 64 = true :=
  node 17 3 2 64 (by decide) n_0000101 (by decide) n_0000100
theorem n_00001 : chk 19 3 1 32 = true :=
  node 18 3 1 32 (by decide) n_000011 (by decide) n_000010
set_option maxHeartbeats 0 in
theorem n_00000111 : chk 16 27 19 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00000110 : chk 16 9 10 256 = true := by decide +kernel
theorem n_0000011 : chk 17 9 5 128 = true :=
  node 16 9 5 128 (by decide) n_00000111 (by decide) n_00000110
set_option maxHeartbeats 0 in
theorem n_00000101 : chk 16 9 7 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00000100 : chk 16 3 4 256 = true := by decide +kernel
theorem n_0000010 : chk 17 3 2 128 = true :=
  node 16 3 2 128 (by decide) n_00000101 (by decide) n_00000100
theorem n_000001 : chk 18 3 1 64 = true :=
  node 17 3 1 64 (by decide) n_0000011 (by decide) n_0000010
set_option maxHeartbeats 0 in
theorem n_00000011 : chk 16 9 5 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00000010 : chk 16 3 2 256 = true := by decide +kernel
theorem n_0000001 : chk 17 3 1 128 = true :=
  node 16 3 1 128 (by decide) n_00000011 (by decide) n_00000010
set_option maxHeartbeats 0 in
theorem n_00000001 : chk 16 3 1 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem n_00000000 : chk 16 1 0 256 = true := by decide +kernel
theorem n_0000000 : chk 17 1 0 128 = true :=
  node 16 1 0 128 (by decide) n_00000001 (by decide) n_00000000
theorem n_000000 : chk 18 1 0 64 = true :=
  node 17 1 0 64 (by decide) n_0000001 (by decide) n_0000000
theorem n_00000 : chk 19 1 0 32 = true :=
  node 18 1 0 32 (by decide) n_000001 (by decide) n_000000
theorem n_0000 : chk 20 1 0 16 = true :=
  node 19 1 0 16 (by decide) n_00001 (by decide) n_00000
theorem n_000 : chk 21 1 0 8 = true :=
  node 20 1 0 8 (by decide) n_0001 (by decide) n_0000
theorem n_00 : chk 22 1 0 4 = true :=
  node 21 1 0 4 (by decide) n_001 (by decide) n_000
theorem n_0 : chk 23 1 0 2 = true :=
  node 22 1 0 2 (by decide) n_01 (by decide) n_00
theorem n_ : chk 24 1 0 1 = true :=
  node 23 1 0 1 (by decide) n_1 (by decide) n_0

theorem main : ∀ w : List Bool, w ≠ [] → w.length ≤ 24 → ∀ x : ℕ, 0 < x →
    let c := w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)
    2^w.length*x+c.2 = c.1*x → x ≤ 272 := by
  intro w hne hl x hx c hc
  have h := sound 24 1 0 1 n_ w hne hl x hx
  rw [one_mul] at h
  exact h hc

end A261671

theorem OMA.solution : OMA.R_oeis_a261671_R2_H2_R1.H1 := A261671.main
