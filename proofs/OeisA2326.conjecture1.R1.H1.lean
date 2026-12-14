import OMAReductions.R_OeisA2326_conjecture1_R1

def R (p : ℕ) : ℕ := (2 ^ ((p - 1) / 64) % p ^ 3) ^ 64 * 2 ^ ((p - 1) % 64) % p ^ 3

def P (p : ℕ) : Bool := decide (1 < p.gcd 200560490130 ∧ p.gcd 200560490130 < p) || R p != 1

def S : ℕ → ℕ → Bool
  | 0, l => P l
  | d + 1, l => S d l && S d (l + 2 ^ d)

lemma L (d l p : ℕ) (h : S d l) (h1 : l ≤ p) (h2 : p < l + 2 ^ d) : P p := by
  induction d generalizing l with
  | zero => obtain rfl : p = l := by omega
            exact h
  | succ d ih =>
    simp only [S, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    by_cases h3 : p < l + 2 ^ d
    exacts [ih l h.1 h1 h3, ih _ h.2 (by omega) (by omega)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA2326_conjecture1_R1.H1 := by
  intro p hp hl hd
  have : S 20 2 := by
    iterate 10 (all_goals rw [S, Bool.and_eq_true]; constructor)
    all_goals decide +kernel
  have := L 20 2 p this hp.two_le (by omega)
  rw [P, R, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod', ← (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hd] at this
  rcases (Nat.dvd_prime hp).1 (Nat.gcd_dvd_left p 200560490130) with h | h <;> simp [h, Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt : 1 < p ^ 3)] at this
