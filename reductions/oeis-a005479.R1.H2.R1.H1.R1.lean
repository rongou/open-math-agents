import OMAReductions.R_oeis_a005479_R1_H2_R1

/-!
Reduction `oeis-a005479.R1.H2.R1.H1.R1` of step `H1` of `oeis-a005479.R1.H2.R1`:
  `{p : ℕ | (∃ k : ℕ, lucas k = p) ∧ p.Prime ∧ p % 10 = 7} ⊆ {7, 47, 2207}`.

We prove:
1. Periodicity modulo 10 (period 12) forces `k % 12 ∈ {4, 8}`, hence `4 ∣ k`.
2. For even `m`, `lucas m ∣ lucas (m * (2 * q + 1))`. Combined with strict monotonicity of
   `lucas` on `[1, ∞)` and `lucas (2^t) ≥ 7` for `t ≥ 2`, primality of `lucas k` forces `k = 2^t`.
3. `t = 2, 3, 4` give `7, 47, 2207`.
4. `t = 5, 6, 7, 8, 9` (`k = 32, 64, 128, 256, 512`) are discharged as composite using the
   recurrence `lucas (2^(t+1)) = lucas (2^t)^2 - 2` and explicit prime divisors
   `1087, 127, 119809, 34303, 21503`.
5. For all `t ≥ 10`, we prove `lucas (2^t) % 210 = 107`, `lucas (2^t) % 11 = 7` (even `t`) or `3`
   (odd `t`), and `2^(t+1) ∣ lucas (2^t) + 1`, and split the remaining open conjecture across
   the four residue classes `t % 4 = 0, 1, 2, 3` (`H1..H4`).
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1

open OMA.S_oeis_a005479

/-- Remaining `t ≥ 12` with `t % 4 = 0`: `lucas (2^t)` is composite. -/
def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t % 4 = 0 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

/-- Remaining `t ≥ 13` with `t % 4 = 1`: `lucas (2^t)` is composite. -/
def H2 : Prop :=
  ∀ t : ℕ, 13 ≤ t → t % 4 = 1 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

/-- Remaining `t ≥ 10` with `t % 4 = 2`: `lucas (2^t)` is composite. -/
def H3 : Prop :=
  ∀ t : ℕ, 10 ≤ t → t % 4 = 2 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

/-- Remaining `t ≥ 11` with `t % 4 = 3`: `lucas (2^t)` is composite. -/
def H4 : Prop :=
  ∀ t : ℕ, 11 ≤ t → t % 4 = 3 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

section Helpers

private lemma lucas_step (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

private lemma lucas_pair_mod10 :
    ∀ k : ℕ, (lucas (k + 12) % 10, lucas (k + 13) % 10) = (lucas k % 10, lucas (k + 1) % 10)
  | 0 => by decide
  | k + 1 => by
    have ih := lucas_pair_mod10 k
    have h1 : lucas (k + 1 + 12) % 10 = lucas (k + 1) % 10 := by
      simpa only [show k + 1 + 12 = k + 13 by omega] using congrArg Prod.snd ih
    have h2 : lucas (k + 1 + 13) % 10 = lucas (k + 1 + 1) % 10 := by
      have ha : lucas (k + 12) % 10 = lucas k % 10 := congrArg Prod.fst ih
      have hb : lucas (k + 13) % 10 = lucas (k + 1) % 10 := congrArg Prod.snd ih
      rw [show k + 1 + 13 = (k + 12) + 2 by omega, show k + 1 + 1 = k + 2 by omega,
        lucas_step (k + 12), lucas_step k, show k + 12 + 1 = k + 13 by omega]
      rw [Nat.add_mod (lucas (k + 13)), Nat.add_mod (lucas (k + 1)), hb, ha]
    exact Prod.ext h1 h2

private lemma lucas_mod10_periodic (k : ℕ) : lucas (k + 12) % 10 = lucas k % 10 :=
  congrArg Prod.fst (lucas_pair_mod10 k)

private lemma lucas_mod10_eq (k : ℕ) : lucas k % 10 = lucas (k % 12) % 10 := by
  if hk : k < 12 then
    rw [Nat.mod_eq_of_lt hk]
  else
    have hlt : k - 12 < k := by omega
    calc lucas k % 10 = lucas ((k - 12) + 12) % 10 := by rw [Nat.sub_add_cancel (by omega)]
      _ = lucas (k - 12) % 10 := lucas_mod10_periodic (k - 12)
      _ = lucas ((k - 12) % 12) % 10 := lucas_mod10_eq (k - 12)
      _ = lucas (k % 12) % 10 := by
        conv_rhs => rw [show k = (k - 12) + 12 by omega, Nat.add_mod_right]
termination_by k

private lemma four_dvd_of_lucas_mod10_eq_7 {k : ℕ} (h : lucas k % 10 = 7) : 4 ∣ k := by
  rw [lucas_mod10_eq] at h
  have hlt : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  set r := k % 12 with hr_def
  have hr : r = 4 ∨ r = 8 := by
    interval_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert h; decide)
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma lucas_pos : ∀ n : ℕ, 1 ≤ lucas n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n + 2 => by
    rw [lucas]
    have h1 := lucas_pos (n + 1)
    omega

private lemma lucas_lt_succ {n : ℕ} (hn : 1 ≤ n) : lucas n < lucas (n + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [show r + 1 + 1 = r + 2 by omega, lucas]
  have hpos := lucas_pos r
  omega

private lemma lucas_strict_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : lucas a < lucas b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact lt_trans (ih hlt) (lucas_lt_succ (by omega))
    · exact lucas_lt_succ ha

private lemma lucas_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (lucas_strict_mono ha hlt)

private def fib : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

private lemma fib_step (n : ℕ) : fib (n + 2) = fib (n + 1) + fib n := rfl

private lemma fib_add : ∀ a b : ℕ, fib (a + b + 1) = fib a * fib b + fib (a + 1) * fib (b + 1)
  | 0, b => by simp [fib]
  | 1, b => by
    rw [show 1 + b + 1 = b + 2 by omega, fib_step,
      show fib 1 = 1 by decide, show fib (1 + 1) = 1 by decide]
    ring
  | a + 2, b => by
    have ih1 := fib_add (a + 1) b
    have ih0 := fib_add a b
    rw [show a + 2 + b + 1 = (a + b + 1) + 2 by omega, fib_step,
      show a + b + 1 + 1 = (a + 1) + b + 1 by omega, ih1, ih0,
      show a + 2 + 1 = (a + 1) + 2 by omega, fib_step (a + 1),
      show a + 1 + 1 = a + 2 by omega, fib_step a]
    ring

private lemma fib_cassini : ∀ m : ℕ, fib (m + 1) ^ 2 - fib m * fib (m + 2) = (-1 : ℤ) ^ m
  | 0 => by simp [fib]
  | m + 1 => by
    have ih := fib_cassini m
    rw [fib_step m] at ih
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = (m + 1) + 2 by omega,
      fib_step (m + 1), fib_step m, pow_succ]
    linear_combination -ih

private lemma lucas_eq_fib : ∀ n : ℕ, (lucas n : ℤ) = 2 * fib (n + 1) - fib n
  | 0 => by simp [lucas, fib]
  | 1 => by simp [lucas, fib]
  | n + 2 => by
    have ih1 := lucas_eq_fib (n + 1)
    have ih0 := lucas_eq_fib n
    rw [show n + 1 + 1 = n + 2 by omega, fib_step n] at ih1
    rw [lucas_step, Nat.cast_add, show n + 2 + 1 = (n + 1) + 2 by omega,
      fib_step (n + 1), fib_step n]
    linear_combination ih1 + ih0

private lemma lucas_step2_mod (m : ℕ) :
    ∀ a : ℕ, (lucas (a + 2 * m) : ℤ) + (-1 : ℤ) ^ m * lucas a = lucas m * lucas (a + m)
  | 0 => by
    rw [zero_add, zero_add, lucas]
    have h1 := lucas_eq_fib (2 * m)
    have h2 := lucas_eq_fib m
    have hf1 : fib (2 * m + 1) = fib m ^ 2 + fib (m + 1) ^ 2 := by
      simpa [two_mul, sq] using fib_add m m
    have hf2 : fib (2 * m + 2) = fib m * fib (m + 1) + fib (m + 1) * fib (m + 2) := by
      simpa [show 2 * m + 2 = m + (m + 1) + 1 by omega] using fib_add m (m + 1)
    have hfd : fib (2 * m) = fib (2 * m + 2) - fib (2 * m + 1) := by
      rw [fib_step (2 * m)]
      omega
    have hc := fib_cassini m
    have hf3 : fib (m + 2) = fib (m + 1) + fib m := fib_step m
    rw [hf3] at hf2 hc
    rw [hf1, hf2] at hfd
    rw [hfd, hf1] at h1
    rw [h1, h2]
    linear_combination -2 * hc
  | 1 => by
    have h1 := lucas_eq_fib (1 + 2 * m)
    have h2 := lucas_eq_fib m
    have h3 := lucas_eq_fib (1 + m)
    have hf1 : fib (2 * m + 1) = fib m ^ 2 + fib (m + 1) ^ 2 := by
      simpa [two_mul, sq] using fib_add m m
    have hf2 : fib (2 * m + 2) = fib m * fib (m + 1) + fib (m + 1) * fib (m + 2) := by
      simpa [show 2 * m + 2 = m + (m + 1) + 1 by omega] using fib_add m (m + 1)
    have hc := fib_cassini m
    have hf3 : fib (m + 2) = fib (m + 1) + fib m := fib_step m
    rw [show 1 + 2 * m + 1 = 2 * m + 2 by omega, show 1 + 2 * m = 2 * m + 1 by omega] at h1
    rw [show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega] at h3
    rw [hf3] at hf2 hc h3
    rw [hf1, hf2] at h1
    rw [add_comm 1 (2 * m), add_comm 1 m, show (lucas 1 : ℤ) = 1 by decide, h1, h2, h3]
    linear_combination -hc
  | a + 2 => by
    have ih1 := lucas_step2_mod m (a + 1)
    have ih0 := lucas_step2_mod m a
    rw [show a + 2 + 2 * m = (a + 2 * m) + 2 by omega,
      show a + 2 + m = (a + m) + 2 by omega,
      lucas_step (a + 2 * m), lucas_step a, lucas_step (a + m),
      show a + 2 * m + 1 = a + 1 + 2 * m by omega,
      show a + m + 1 = a + 1 + m by omega]
    push_cast
    linear_combination ih1 + ih0

private lemma lucas_dvd_mul_odd {m : ℕ} (hm : Even m) :
    ∀ q : ℕ, lucas m ∣ lucas (m * (2 * q + 1))
  | 0 => by simp
  | q + 1 => by
    have ih := lucas_dvd_mul_odd hm q
    have hstep := lucas_step2_mod m (m * (2 * q + 1))
    rw [hm.neg_one_pow, one_mul] at hstep
    have hdvd1 : (lucas m : ℤ) ∣ lucas (m * (2 * q + 1)) := Int.natCast_dvd_natCast.mpr ih
    have hdvd2 : (lucas m : ℤ) ∣ lucas m * lucas (m * (2 * q + 1) + m) := dvd_mul_right _ _
    have hsum : (lucas m : ℤ) ∣ lucas (m * (2 * q + 1) + 2 * m) := by
      have heq : (lucas (m * (2 * q + 1) + 2 * m) : ℤ) =
          lucas m * lucas (m * (2 * q + 1) + m) - lucas (m * (2 * q + 1)) := by omega
      rw [heq]
      exact dvd_sub hdvd2 hdvd1
    rw [show m * (2 * (q + 1) + 1) = m * (2 * q + 1) + 2 * m by ring]
    exact Int.natCast_dvd_natCast.mp hsum

private lemma lucas_two_mul_even {m : ℕ} (hm : Even m) : lucas (2 * m) = lucas m ^ 2 - 2 := by
  have h := lucas_step2_mod m 0
  rw [zero_add, zero_add, hm.neg_one_pow, lucas] at h
  have hsq : 2 ≤ lucas m ^ 2 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · decide
    · obtain ⟨r, hr⟩ := hm
      have hm2 : 2 ≤ m := by omega
      have h3 : 3 ≤ lucas m := calc 3 = lucas 2 := by decide
        _ ≤ lucas m := lucas_le_of_le (by norm_num) hm2
      nlinarith
  zify [hsq]
  linear_combination h

private lemma lucas_pow2_step {t : ℕ} (ht : 1 ≤ t) :
    lucas (2 ^ (t + 1)) = lucas (2 ^ t) ^ 2 - 2 := by
  have hev : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rw [pow_succ', lucas_two_mul_even hev]

private lemma lucas_pow2_ge_3 {t : ℕ} (ht : 1 ≤ t) : 3 ≤ lucas (2 ^ t) := by
  have h2 : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
  calc 3 = lucas 2 := by decide
    _ ≤ lucas (2 ^ t) := lucas_le_of_le (by norm_num) h2

private lemma lucas_pow2_zmod_step (q t : ℕ) (ht : 1 ≤ t) :
    (lucas (2 ^ (t + 1)) : ZMod q) = (lucas (2 ^ t) : ZMod q) ^ 2 - 2 := by
  have h3 := lucas_pow2_ge_3 ht
  have h2sq : 2 ≤ lucas (2 ^ t) ^ 2 := by nlinarith
  rw [lucas_pow2_step ht, Nat.cast_sub h2sq, Nat.cast_pow, Nat.cast_ofNat]

private lemma lucas_pow2_mod210 (t : ℕ) (ht : 4 ≤ t) : lucas (2 ^ t) % 210 = 107 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht4 ih =>
    have h3 := lucas_pow2_ge_3 (by omega : 1 ≤ t)
    have h2sq : 2 ≤ lucas (2 ^ t) ^ 2 := by nlinarith
    rw [lucas_pow2_step (by omega : 1 ≤ t)]
    have hz : ((lucas (2 ^ t) : ZMod 210)) = 107 := by
      rw [← ZMod.natCast_mod]
      simp [ih]
    have hz2 : ((lucas (2 ^ t) ^ 2 - 2 : ℕ) : ZMod 210) = 107 := by
      rw [Nat.cast_sub h2sq, Nat.cast_pow, hz]
      decide
    have hval := congrArg ZMod.val hz2
    rw [ZMod.val_natCast] at hval
    simpa [show ZMod.val (107 : ZMod 210) = 107 by decide] using hval

private lemma lucas_pow2_mod11 :
    ∀ t : ℕ, 2 ≤ t → lucas (2 ^ t) % 11 = if t % 2 = 0 then 7 else 3
  | 2, _ => by decide
  | 3, _ => by decide
  | t + 1, ht => by
    rcases eq_or_lt_of_le ht with h2 | hgt
    · have : t = 1 := by omega
      subst this; decide
    have ht2 : 2 ≤ t := by omega
    have ih := lucas_pow2_mod11 t ht2
    have h3 := lucas_pow2_ge_3 (by omega : 1 ≤ t)
    have h2sq : 2 ≤ lucas (2 ^ t) ^ 2 := by nlinarith
    rw [lucas_pow2_step (by omega : 1 ≤ t)]
    have hz : ((lucas (2 ^ t) : ZMod 11)) = if t % 2 = 0 then 7 else 3 := by
      rw [← ZMod.natCast_mod, ih]
      split_ifs <;> rfl
    have hstep : ((lucas (2 ^ t) ^ 2 - 2 : ℕ) : ZMod 11) = if (t + 1) % 2 = 0 then 7 else 3 := by
      rw [Nat.cast_sub h2sq, Nat.cast_pow, hz]
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp [h0, show (t + 1) % 2 = 1 by omega]; decide
      · simp [h1, show (t + 1) % 2 = 0 by omega]; decide
    have hval := congrArg ZMod.val hstep
    rw [ZMod.val_natCast] at hval
    rcases Nat.mod_two_eq_zero_or_one (t + 1) with ho | he
    · simp [ho] at hval ⊢; simpa [show ZMod.val (7 : ZMod 11) = 7 by decide] using hval
    · simp [he] at hval ⊢; simpa [show ZMod.val (3 : ZMod 11) = 3 by decide] using hval

private lemma lucas_pow2_add_one_dvd (t : ℕ) (ht : 2 ≤ t) : 2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht2 ih =>
    obtain ⟨c, hc⟩ := ih
    have h3 := lucas_pow2_ge_3 (by omega : 1 ≤ t)
    have h2sq : 2 ≤ lucas (2 ^ t) ^ 2 := by nlinarith
    have heq : lucas (2 ^ (t + 1)) + 1 = (lucas (2 ^ t) - 1) * (lucas (2 ^ t) + 1) := by
      rw [lucas_pow2_step (by omega : 1 ≤ t)]
      zify [h2sq, show 1 ≤ lucas (2 ^ t) by omega]
      ring
    have hev_add : 2 ∣ lucas (2 ^ t) + 1 := dvd_trans (dvd_pow_self 2 (by omega)) ⟨c, hc⟩
    have hev_sub : 2 ∣ lucas (2 ^ t) - 1 := by omega
    obtain ⟨d, hd⟩ := hev_sub
    rw [heq, hd, hc, show 2 * d * (2 ^ (t + 1) * c) = 2 ^ (t + 1 + 1) * (d * c) by rw [pow_succ']; ring]
    exact dvd_mul_right _ _

private lemma lucas_pow2_not_prime_of_dvd {t q : ℕ} (ht : 5 ≤ t) (hq1 : 1 < q) (hqlt : q < 4870847)
    (hdvd : (lucas (2 ^ t) : ZMod q) = 0) : ¬ (lucas (2 ^ t)).Prime := by
  intro hp
  have hd : q ∣ lucas (2 ^ t) := (ZMod.natCast_eq_zero_iff _ q).mp hdvd
  have hle : 4870847 ≤ lucas (2 ^ t) := by
    calc 4870847 = lucas (2 ^ 5) := by decide
      _ ≤ lucas (2 ^ t) := lucas_le_of_le (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) ht)
  rcases hp.eq_one_or_self_of_dvd q hd with rfl | rfl <;> omega

private lemma l16_zmod (q : ℕ) : (lucas (2 ^ 4) : ZMod q) = 2207 := by
  rw [show lucas (2 ^ 4) = 2207 by decide, Nat.cast_ofNat]

private lemma lucas_t5_not_prime : ¬ (lucas (2 ^ 5)).Prime := by
  apply lucas_pow2_not_prime_of_dvd (by norm_num) (by norm_num : 1 < 1087) (by norm_num : 1087 < 4870847)
  rw [lucas_pow2_zmod_step 1087 4 (by norm_num), l16_zmod]
  decide

private lemma lucas_t6_not_prime : ¬ (lucas (2 ^ 6)).Prime := by
  apply lucas_pow2_not_prime_of_dvd (by norm_num) (by norm_num : 1 < 127) (by norm_num : 127 < 4870847)
  rw [lucas_pow2_zmod_step 127 5 (by norm_num), lucas_pow2_zmod_step 127 4 (by norm_num), l16_zmod]
  decide

private lemma lucas_t7_not_prime : ¬ (lucas (2 ^ 7)).Prime := by
  apply lucas_pow2_not_prime_of_dvd (by norm_num) (by norm_num : 1 < 119809) (by norm_num : 119809 < 4870847)
  rw [lucas_pow2_zmod_step 119809 6 (by norm_num), lucas_pow2_zmod_step 119809 5 (by norm_num),
    lucas_pow2_zmod_step 119809 4 (by norm_num), l16_zmod]
  decide

private lemma lucas_t8_not_prime : ¬ (lucas (2 ^ 8)).Prime := by
  apply lucas_pow2_not_prime_of_dvd (by norm_num) (by norm_num : 1 < 34303) (by norm_num : 34303 < 4870847)
  rw [lucas_pow2_zmod_step 34303 7 (by norm_num), lucas_pow2_zmod_step 34303 6 (by norm_num),
    lucas_pow2_zmod_step 34303 5 (by norm_num), lucas_pow2_zmod_step 34303 4 (by norm_num), l16_zmod]
  decide

private lemma lucas_t9_not_prime : ¬ (lucas (2 ^ 9)).Prime := by
  apply lucas_pow2_not_prime_of_dvd (by norm_num) (by norm_num : 1 < 21503) (by norm_num : 21503 < 4870847)
  rw [lucas_pow2_zmod_step 21503 8 (by norm_num), lucas_pow2_zmod_step 21503 7 (by norm_num),
    lucas_pow2_zmod_step 21503 6 (by norm_num), lucas_pow2_zmod_step 21503 5 (by norm_num),
    lucas_pow2_zmod_step 21503 4 (by norm_num), l16_zmod]
  decide

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005479_R1_H2_R1.H1 := by
  intro h0 h1 h2 h3 p hp
  rcases hp with ⟨⟨k, rfl⟩, hprime, hmod10⟩
  have hk4 : 4 ∣ k := four_dvd_of_lucas_mod10_eq_7 hmod10
  have hk0 : k ≠ 0 := by
    intro h0k
    subst h0k
    norm_num [lucas] at hmod10
  obtain ⟨t, u, hu_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have ht2 : 2 ≤ t := by
    by_contra htlt
    have ht1 : t ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht1 with rfl | rfl
    · simp only [pow_zero, one_mul] at hk_eq
      subst hk_eq
      obtain ⟨j, hj⟩ := hu_odd
      omega
    · simp only [pow_one] at hk_eq
      obtain ⟨j, hj⟩ := hu_odd
      obtain ⟨w, hw⟩ := hk4
      omega
  have hev : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨q, hq⟩ := hu_odd
  have hdvd : lucas (2 ^ t) ∣ lucas k := by
    rw [hk_eq, hq]
    exact lucas_dvd_mul_odd hev q
  have hge7 : 7 ≤ lucas (2 ^ t) := by
    calc 7 = lucas 4 := by decide
      _ ≤ lucas (2 ^ t) := lucas_le_of_le (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) ht2)
  have heq_lk : lucas (2 ^ t) = lucas k := by
    rcases hprime.eq_one_or_self_of_dvd (lucas (2 ^ t)) hdvd with h1' | heq'
    · omega
    · exact heq'
  have hk_pow : k = 2 ^ t := by
    by_contra hne
    have h1pow : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have h1k : 1 ≤ k := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq_lk (ne_of_gt (lucas_strict_mono h1k hlt))
    · exact absurd heq_lk (ne_of_lt (lucas_strict_mono h1pow hgt))
  rw [hk_pow] at hprime ⊢
  by_cases ht5 : t < 5
  · interval_cases t
    · rw [show lucas (2 ^ 2) = 7 by decide]; simp
    · rw [show lucas (2 ^ 3) = 47 by decide]; simp
    · rw [show lucas (2 ^ 4) = 2207 by decide]; simp
  · have ht5ge : 5 ≤ t := by omega
    by_cases ht10 : t < 10
    · interval_cases t
      · exact absurd hprime lucas_t5_not_prime
      · exact absurd hprime lucas_t6_not_prime
      · exact absurd hprime lucas_t7_not_prime
      · exact absurd hprime lucas_t8_not_prime
      · exact absurd hprime lucas_t9_not_prime
    · have ht10ge : 10 ≤ t := by omega
      have h210 := lucas_pow2_mod210 t (by omega)
      have h11 := lucas_pow2_mod11 t ht2
      have h2div := lucas_pow2_add_one_dvd t ht2
      rcases Nat.lt_or_ge (t % 4) 4 with hlt4 | hge4
      · interval_cases hm4 : t % 4
        · exact absurd hprime (h0 t (by omega) hm4 h210 (by simp [show t % 2 = 0 by omega] at h11; exact h11) h2div)
        · exact absurd hprime (h1 t (by omega) hm4 h210 (by simp [show t % 2 = 1 by omega] at h11; exact h11) h2div)
        · exact absurd hprime (h2 t (by omega) hm4 h210 (by simp [show t % 2 = 0 by omega] at h11; exact h11) h2div)
        · exact absurd hprime (h3 t (by omega) hm4 h210 (by simp [show t % 2 = 1 by omega] at h11; exact h11) h2div)
      · omega

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1
