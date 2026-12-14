import OMAStatements.S_mo_394169
import Mathlib

namespace OMA.W237b

open OMA.S_mo_394169

def A (n : ℕ) : ℕ :=
  if n < 19 then [1,0,1,0,0,0,1,1,0,1,1,1,0,0,0,1,1,0,1].getD n 0
  else [0,0,0,1,1,1,1,0].getD ((n - 19) % 8) 0

theorem adv_succ (a : ℕ → ℕ) (k n : ℕ) :
    adv a (k + 1) (n + 1) = adv a (k + 1) n + adv a k n := by
  simp only [adv, Finset.sum_range_succ]

theorem adv_zero (a : ℕ → ℕ) (k : ℕ) : adv a (k + 1) 0 = 0 := by
  simp [adv]

theorem A_per (n : ℕ) (h : 19 ≤ n) : A (n + 8) = A n := by
  unfold A
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

theorem A_adv_per : ∀ m k, k ≤ 4 → adv A k (19 + m + 8) = adv A k (19 + m) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    set_option maxRecDepth 200000 in
    interval_cases k <;> decide
  | succ m ih =>
    intro k hk
    rcases k with _ | k
    · simp only [adv]
      rw [show 19 + (m + 1) + 8 = 19 + (m + 1) + 8 from rfl, A_per _ (by omega)]
    · rw [show 19 + (m + 1) + 8 = (19 + m + 8) + 1 by ring, show 19 + (m + 1) = (19 + m) + 1 by ring,
        adv_succ A k (19 + m + 8), adv_succ A k (19 + m), ih (k + 1) hk, ih k (by omega)]

theorem A_adv_per' (j : ℕ) : ∀ q, adv A 4 (19 + j + 8 * q) = adv A 4 (19 + j) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 19 + j + 8 * (q + 1) = 19 + (j + 8 * q) + 8 by ring, A_adv_per _ 4 le_rfl,
      ← add_assoc, ih]

theorem A_sum (q : ℕ) :
    ∑ i ∈ Finset.range (19 + 8 * q), |adv A 4 i| = 244 + 28 * q := by
  induction q with
  | zero =>
    set_option maxRecDepth 200000 in
    decide
  | succ q ih =>
    rw [show 19 + 8 * (q + 1) = (19 + 8 * q) + 8 by ring, Finset.sum_range_add, ih]
    have h : ∀ x ∈ Finset.range 8, |adv A 4 (19 + 8 * q + x)| = |adv A 4 (19 + x)| := by
      intro x _
      rw [show 19 + 8 * q + x = 19 + x + 8 * q by ring, A_adv_per']
    rw [Finset.sum_congr rfl h]
    have h8 : ∑ x ∈ Finset.range 8, |adv A 4 (19 + x)| = 28 := by
      set_option maxRecDepth 200000 in
      decide
    rw [h8]
    push_cast
    ring

def s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem s_two (n e : ℕ) (he : e < 2) : s (2 * n + e) = s n + e := by
  rcases Nat.eq_zero_or_pos (2 * n + e) with h | h
  · have hn : n = 0 := by omega
    have hE : e = 0 := by omega
    subst hn hE
    simp
  · unfold s
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]
    rw [show (2 * n + e) % 2 = e by omega, show (2 * n + e) / 2 = n by omega]
    ring

theorem s_blk : ∀ r m j, j < 2 ^ r → s (2 ^ r * m + j) = s m + s j := by
  intro r
  induction r with
  | zero =>
    intro m j hj
    have : j = 0 := by simpa using hj
    subst this
    simp [s]
  | succ r ih =>
    intro m j hj
    have h1 : 2 ^ (r + 1) * m + j = 2 * (2 ^ r * m + j / 2) + j % 2 := by
      rw [pow_succ, show 2 ^ r * 2 * m = 2 * (2 ^ r * m) by ring]; omega
    have h2 : j = 2 * (j / 2) + j % 2 := by omega
    rw [h1, s_two _ _ (Nat.mod_lt _ (by norm_num)), ih m (j / 2) (by rw [pow_succ] at hj; omega)]
    conv_rhs => rw [h2, s_two _ _ (Nat.mod_lt _ (by norm_num))]
    ring

theorem eps_T (n : ℕ) : adv T 0 n = (-1) ^ (s n) := by
  simp only [adv, T]
  rw [show s n = (Nat.digits 2 n).sum from rfl]
  by_cases h : Even (Nat.digits 2 n).sum
  · rw [Even.neg_one_pow h]; simp [h]
  · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]; simp [h]

theorem eps_blk (m j : ℕ) (hj : j < 32) : adv T 0 (32 * m + j) = (-1) ^ (s m) * adv T 0 j := by
  rw [eps_T, eps_T, show 32 * m + j = 2 ^ 5 * m + j by norm_num, s_blk 5 m j (by norm_num; omega),
    pow_add]

theorem T_P (m : ℕ) (hQ : ∀ k, 1 ≤ k → k ≤ 4 → adv T k (32 * m) = 0) :
    ∀ j, j < 32 → ∀ k ≤ 4, adv T k (32 * m + j) = (-1) ^ (s m) * adv T k j := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    rcases k with _ | k
    · exact eps_blk m 0 (by norm_num)
    · rw [add_zero, hQ (k + 1) (by omega) hk, adv_zero, mul_zero]
  | succ j ih =>
    intro hj k hk
    rcases k with _ | k
    · exact eps_blk m (j + 1) hj
    · rw [← add_assoc, adv_succ, adv_succ, ih (by omega) (k + 1) hk, ih (by omega) k (by omega)]
      ring

theorem T_Q : ∀ m, ∀ k, 1 ≤ k → k ≤ 4 → adv T k (32 * m) = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk _
    rcases k with _ | k
    · omega
    · simp [adv_zero]
  | succ m ih =>
    intro k hk hk4
    rcases k with _ | k
    · omega
    · have hP := T_P m ih
      rw [show 32 * (m + 1) = (32 * m + 31) + 1 by ring, adv_succ, hP 31 (by norm_num) (k + 1) hk4,
        hP 31 (by norm_num) k (by omega), ← mul_add, ← adv_succ]
      have hk3 : k ≤ 3 := by omega
      have : adv T (k + 1) (31 + 1) = 0 := by
        set_option maxRecDepth 200000 in
        interval_cases k <;> decide
      rw [this, mul_zero]

theorem T_sum (M : ℕ) : ∑ i ∈ Finset.range (32 * M), |adv T 4 i| = 128 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 32 * (M + 1) = 32 * M + 32 by ring, Finset.sum_range_add, ih]
    have h : ∀ x ∈ Finset.range 32, |adv T 4 (32 * M + x)| = |adv T 4 x| := by
      intro x hx
      rw [T_P M (T_Q M) x (Finset.mem_range.mp hx) 4 le_rfl, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
    rw [Finset.sum_congr rfl h]
    have h32 : ∑ x ∈ Finset.range 32, |adv T 4 x| = 128 := by
      set_option maxRecDepth 200000 in
      decide
    rw [h32]
    push_cast
    ring

end OMA.W237b

open OMA.S_mo_394169 OMA.W237b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394169.main) := by
  intro hmain
  have hA1 : ∀ n, A n ≤ 1 := by
    intro n
    unfold A
    split_ifs with h
    · interval_cases n <;> decide
    · have : (n - 19) % 8 < 8 := Nat.mod_lt _ (by norm_num)
      interval_cases ((n - 19) % 8) <;> decide
  have hA0 : A 0 = 1 := by decide
  have hAT : A ≠ T := by
    intro h
    have := congrFun h 2
    revert this
    decide
  obtain ⟨hge, _⟩ := hmain A hA1 hA0 hAT
  obtain ⟨N, _, hN⟩ := hge 4 (by norm_num)
  have key := hN (32 * (N + 12) + 2) (by omega)
  rw [show 32 * (N + 12) + 2 + 1 = 19 + 8 * (4 * (N + 12) - 2) by omega, A_sum] at key
  have hmono : ∑ i ∈ Finset.range (32 * (N + 12)), |adv T 4 i| ≤
      ∑ i ∈ Finset.range (19 + 8 * (4 * (N + 12) - 2)), |adv T 4 i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => abs_nonneg _)
  rw [T_sum] at hmono
  have hc : ((4 * (N + 12) - 2 : ℕ) : ℤ) = 4 * ((N : ℤ) + 12) - 2 := by
    push_cast [show 2 ≤ 4 * (N + 12) by omega]
    ring
  rw [hc] at key
  push_cast at hmono
  linarith
