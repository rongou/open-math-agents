import OMAReductions.R_oeis_a216217_R1

-- Step oeis-a216217.R1.H1: hypothesis H1 of reduction oeis-a216217.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 40 → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5)
-- The Lucas (Pratt) primality checker `modPow` / `checkLucas` / `primeFromLucas` is reused from
-- proofs/oeis-a109132.R1.H1.lean (Credit: @manolosake, adapted from ehsanmok's checker).
--
-- Proof outline. Writing j = 2^(n-1) - k, the pair is 2*j*3^n - 1, 2*j*3^n + 1.
-- * n ≠ 5: for each n an explicit k (found by a computer search) is given, and both members are
--   certified prime by a Lucas certificate; the prime factors of p - 1 are all below 10^6 and are
--   proved prime by `norm_num`.
-- * n = 5: for k ≥ 16 the truncated subtraction gives 0 and 1, which are not prime; for
--   1 ≤ k ≤ 15 one of the two numbers 486*(16-k) ± 1 is composite, checked by `norm_num`.

namespace A216217H1

open OMA.S_oeis_a216217

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a * a % m) (e / 2) m
    else a * modPow f (a * a % m) (e / 2) m % m

theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def checkLucas (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && modPow 400 a (p - 1) p == 1 &&
    L.all (fun qk => modPow 400 a ((p - 1) / qk.1) p != 1)

theorem primeFromLucas (p a : ℕ) (L : List (ℕ × ℕ)) (hc : checkLucas p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    modPow_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

/-- Both members of the pair are prime, given a Lucas certificate for each. -/
theorem twin_of_lucas {n k : ℕ} (a b : ℕ) (L M : List (ℕ × ℕ))
    (hc1 : checkLucas (6 ^ n - 2 * k * 3 ^ n - 1) a L = true)
    (hc2 : checkLucas (6 ^ n - 2 * k * 3 ^ n + 1) b M = true)
    (hp : 1 < 6 ^ n - 2 * k * 3 ^ n - 1)
    (hL : ∀ qk ∈ L, qk.1.Prime) (hM : ∀ qk ∈ M, qk.1.Prime) : IsTwinPair n k :=
  ⟨primeFromLucas _ a L hc1 hp hL, primeFromLucas _ b M hc2 (by omega) hM⟩

private theorem twin_2 : IsTwinPair 2 1 :=
  twin_of_lucas 3 2 [(2, 4)]
    [(2, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_3 : IsTwinPair 3 2 :=
  twin_of_lucas 2 6 [(2, 1), (53, 1)]
    [(2, 2), (3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_4 : IsTwinPair 4 3 :=
  twin_of_lucas 3 3 [(2, 3), (101, 1)]
    [(2, 1), (3, 4), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_6 : IsTwinPair 6 3 :=
  twin_of_lucas 11 2 [(2, 3), (5, 1), (7, 1), (151, 1)]
    [(2, 1), (3, 6), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_7 : IsTwinPair 7 32 :=
  twin_of_lucas 5 13 [(2, 1), (47, 1), (1489, 1)]
    [(2, 6), (3, 7)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_8 : IsTwinPair 8 114 :=
  twin_of_lucas 2 2 [(2, 1), (31, 1), (2963, 1)]
    [(2, 2), (3, 8), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_9 : IsTwinPair 9 244 :=
  twin_of_lucas 17 5 [(2, 1), (5, 1), (97, 1), (487, 1)]
    [(2, 3), (3, 10)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_10 : IsTwinPair 10 508 :=
  twin_of_lucas 17 5 [(2, 1), (5, 1), (97, 1), (487, 1)]
    [(2, 3), (3, 10)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_11 : IsTwinPair 11 919 :=
  twin_of_lucas 2 7 [(2, 2), (31, 1), (300007, 1)]
    [(2, 1), (3, 12), (5, 1), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_12 : IsTwinPair 12 2013 :=
  twin_of_lucas 2 7 [(2, 2), (31, 1), (300007, 1)]
    [(2, 1), (3, 12), (5, 1), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_13 : IsTwinPair 13 4078 :=
  twin_of_lucas 2 10 [(2, 1), (23, 1), (43, 1), (29017, 1)]
    [(2, 2), (3, 15)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_14 : IsTwinPair 14 8186 :=
  twin_of_lucas 2 10 [(2, 1), (23, 1), (43, 1), (29017, 1)]
    [(2, 2), (3, 15)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_15 : IsTwinPair 15 16382 :=
  twin_of_lucas 2 10 [(2, 1), (23, 1), (43, 1), (29017, 1)]
    [(2, 2), (3, 15)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_16 : IsTwinPair 16 32712 :=
  twin_of_lucas 11 5 [(2, 1), (5, 3), (107, 1), (180233, 1)]
    [(2, 4), (3, 16), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_17 : IsTwinPair 17 65494 :=
  twin_of_lucas 2 2 [(2, 1), (5, 1), (13, 2), (67, 1), (95803, 1)]
    [(2, 2), (3, 18), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_18 : IsTwinPair 18 131058 :=
  twin_of_lucas 2 2 [(2, 1), (5, 1), (13, 2), (67, 1), (95803, 1)]
    [(2, 2), (3, 18), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_19 : IsTwinPair 19 262134 :=
  twin_of_lucas 2 6 [(2, 1), (107, 1), (8779, 1), (12373, 1)]
    [(2, 2), (3, 19), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_20 : IsTwinPair 20 524243 :=
  twin_of_lucas 3 3 [(2, 3), (11, 1), (9341, 1), (381761, 1)]
    [(2, 1), (3, 22), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_21 : IsTwinPair 21 1048561 :=
  twin_of_lucas 3 3 [(2, 3), (11, 1), (9341, 1), (381761, 1)]
    [(2, 1), (3, 22), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_22 : IsTwinPair 22 2097147 :=
  twin_of_lucas 3 3 [(2, 3), (11, 1), (9341, 1), (381761, 1)]
    [(2, 1), (3, 22), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_23 : IsTwinPair 23 4193989 :=
  twin_of_lucas 3 2 [(2, 4), (13, 1), (89, 1), (307, 1), (1009, 1), (10343, 1)]
    [(2, 1), (3, 25), (5, 1), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_24 : IsTwinPair 24 8388503 :=
  twin_of_lucas 3 2 [(2, 4), (13, 1), (89, 1), (307, 1), (1009, 1), (10343, 1)]
    [(2, 1), (3, 25), (5, 1), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_25 : IsTwinPair 25 16777181 :=
  twin_of_lucas 3 2 [(2, 4), (13, 1), (89, 1), (307, 1), (1009, 1), (10343, 1)]
    [(2, 1), (3, 25), (5, 1), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_26 : IsTwinPair 26 33552181 :=
  twin_of_lucas 2 6 [(2, 2), (7, 1), (31, 1), (947, 1), (25357, 1), (549023, 1)]
    [(2, 1), (3, 26), (2251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_27 : IsTwinPair 27 67108002 :=
  twin_of_lucas 2 2 [(2, 1), (383, 1), (463, 1), (61379, 1), (603923, 1)]
    [(2, 2), (3, 27), (431, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_28 : IsTwinPair 28 134216639 :=
  twin_of_lucas 3 10 [(2, 5), (19, 1), (197, 1), (1399, 1), (2969, 1), (100151, 1)]
    [(2, 1), (3, 30), (11, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_29 : IsTwinPair 29 268435093 :=
  twin_of_lucas 3 10 [(2, 5), (19, 1), (197, 1), (1399, 1), (2969, 1), (100151, 1)]
    [(2, 1), (3, 30), (11, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_30 : IsTwinPair 30 536870791 :=
  twin_of_lucas 3 10 [(2, 5), (19, 1), (197, 1), (1399, 1), (2969, 1), (100151, 1)]
    [(2, 1), (3, 30), (11, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_31 : IsTwinPair 31 1073741359 :=
  twin_of_lucas 2 3 [(2, 2), (37, 1), (47, 1), (53, 1), (281, 1), (67481, 1), (82171, 1)]
    [(2, 1), (3, 32), (5, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_32 : IsTwinPair 32 2147483493 :=
  twin_of_lucas 2 3 [(2, 2), (37, 1), (47, 1), (53, 1), (281, 1), (67481, 1), (82171, 1)]
    [(2, 1), (3, 32), (5, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_33 : IsTwinPair 33 4294962058 :=
  twin_of_lucas 2 10 [(2, 1), (541, 1), (2539, 1), (7867, 1), (25943, 1), (103867, 1)]
    [(2, 2), (3, 36), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_34 : IsTwinPair 34 8589932846 :=
  twin_of_lucas 2 10 [(2, 1), (541, 1), (2539, 1), (7867, 1), (25943, 1), (103867, 1)]
    [(2, 2), (3, 36), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_35 : IsTwinPair 35 17179868602 :=
  twin_of_lucas 2 10 [(2, 1), (541, 1), (2539, 1), (7867, 1), (25943, 1), (103867, 1)]
    [(2, 2), (3, 36), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_36 : IsTwinPair 36 34359738174 :=
  twin_of_lucas 2 10 [(2, 1), (541, 1), (2539, 1), (7867, 1), (25943, 1), (103867, 1)]
    [(2, 2), (3, 36), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_37 : IsTwinPair 37 68719475691 :=
  twin_of_lucas 2 3 [(2, 2), (419, 1), (2399, 1), (8951, 1), (70241, 1), (372277, 1)]
    [(2, 1), (3, 37), (5, 1), (11, 1), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_38 : IsTwinPair 38 137438899981 :=
  twin_of_lucas 2 6 [(2, 2), (7, 2), (11, 2), (23, 1), (131, 1), (229, 1), (7607, 1), (29683, 1), (39113, 1)]
    [(2, 1), (3, 38), (149, 1), (359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_39 : IsTwinPair 39 274877870286 :=
  twin_of_lucas 2 2 [(2, 1), (5, 1), (7, 1), (29, 1), (97, 1), (179, 1), (27983, 1), (465173, 1), (647587, 1)]
    [(2, 2), (3, 39), (18329, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem twin_40 : IsTwinPair 40 549755541647 :=
  twin_of_lucas 3 3 [(2, 5), (5, 1), (41, 1), (557, 1), (829, 1), (5351, 1), (442781, 1), (922351, 1)]
    [(2, 1), (3, 44), (3361, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

/-- For `n = 5` no `k ≥ 1` gives a twin prime pair. -/
theorem no_twin_5 : ¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 5 k := by
  rintro ⟨k, hk, h1, h2⟩
  by_cases hk15 : k ≤ 15
  · revert h1 h2; interval_cases k <;> norm_num
  · have h0 : 6 ^ 5 - 2 * k * 3 ^ 5 = 0 := by
      rw [Nat.sub_eq_zero_iff_le]; norm_num; omega
    rw [h0] at h2
    exact Nat.not_prime_one h2

end A216217H1

open A216217H1

theorem OMA.solution : OMA.R_oeis_a216217_R1.H1 := by
  intro n hn2 hn40
  interval_cases n
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_2⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_3⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_4⟩) (by norm_num)
  · exact iff_of_true no_twin_5 rfl
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_6⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_7⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_8⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_9⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_10⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_11⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_12⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_13⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_14⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_15⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_16⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_17⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_18⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_19⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_20⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_21⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_22⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_23⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_24⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_25⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_26⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_27⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_28⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_29⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_30⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_31⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_32⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_33⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_34⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_35⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_36⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_37⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_38⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_39⟩) (by norm_num)
  · exact iff_of_false (fun h => h ⟨_, by norm_num, twin_40⟩) (by norm_num)
