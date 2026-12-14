import OMAReductions.R_oeis_a103785_R1

-- Step oeis-a103785.R1.H1: hypothesis H1 of reduction oeis-a103785.R1
-- Credit: @sdphadke
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ k : ℕ, k < 2 ^ n ∧ (a019565 (2 ^ n - 1 - k) + a019565 k).Prime
--
-- Finite range n = 1..20. For each n a witness k is chosen with
-- a019565(k) near sqrt(primorial n), so that S := a019565(2^n-1-k)+a019565(k)
-- is prime and S-1 factors into small primes. Primality of each S is proved
-- by the Lucas criterion: a unit of ZMod S whose order is S-1 forces
-- S-1 ∣ φ(S), hence φ(S) = S-1. The modular powers are evaluated by a
-- fuel-bounded binary powmod that the kernel can compute directly.

open OMA.S_oeis_a103785

/-- Binary modular exponentiation with fuel: `powmodFuel fuel b e m = b ^ e % m`
whenever `e < 2 ^ fuel` and `0 < m`. -/
def powmodFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then powmodFuel fuel (b * b % m) (e / 2) m
      else b * powmodFuel fuel (b * b % m) (e / 2) m % m

theorem powmodFuel_eq (m : ℕ) (hm : 0 < m) :
    ∀ (fuel b e : ℕ), e < 2 ^ fuel → powmodFuel fuel b e m = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e he
      simp at he
      subst he
      simp [powmodFuel]
  | succ fuel ih =>
      intro b e he
      rw [powmodFuel]
      by_cases he0 : e = 0
      · simp [he0]
      · have hlt : e / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
          calc e < 2 ^ (fuel + 1) := he
          _ = 2 ^ fuel * 2 := by ring
        have hrec := ih (b * b % m) (e / 2) hlt
        by_cases hpar : e % 2 = 0
        · rw [if_neg he0, if_pos hpar, hrec]
          have h2 : e = 2 * (e / 2) := by omega
          have hmodeq : (b * b % m) ^ (e / 2) ≡ b ^ e [MOD m] := by
            calc (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
                  (Nat.mod_modEq (b * b) m).pow _
              _ = b ^ (2 * (e / 2)) := by rw [mul_pow, ← pow_add]; congr 1; omega
              _ = b ^ e := by congr 1; omega
          exact hmodeq
        · rw [if_neg he0, if_neg hpar, hrec]
          have h2 : e = 2 * (e / 2) + 1 := by omega
          have hmodeq : b * ((b * b % m) ^ (e / 2) % m) ≡ b ^ e [MOD m] := by
            calc b * ((b * b % m) ^ (e / 2) % m)
                ≡ b * (b * b) ^ (e / 2) [MOD m] :=
                  Nat.ModEq.mul_left b
                    ((Nat.mod_modEq _ m).trans ((Nat.mod_modEq (b * b) m).pow (e / 2)))
              _ = b ^ (2 * (e / 2) + 1) := by rw [mul_pow, ← pow_add, ← pow_succ']; congr 1; omega
              _ = b ^ e := by congr 1; omega
          exact hmodeq

/-- Lucas primality criterion, certificate form: if `g ^ (S-1) ≡ 1 [MOD S]`
(computed by `powmodFuel`) and `g ^ ((S-1)/p) ≢ 1 [MOD S]` for every prime
`p ∣ S - 1`, then `S` is prime. -/
theorem prime_of_powmod {S g : ℕ} (hS : 1 < S) (hS64 : S < 2 ^ 64)
    (hg : Nat.Coprime g S)
    (hpow : powmodFuel 64 g (S - 1) S = 1)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ S - 1 →
      powmodFuel 64 g ((S - 1) / p) S ≠ 1) : S.Prime := by
  have hm : 0 < S := by omega
  have key : ∀ e : ℕ, e ≤ S - 1 → powmodFuel 64 g e S = g ^ e % S :=
    fun e he => powmodFuel_eq S hm 64 g e (by omega)
  have hcast : ∀ e : ℕ, e ≤ S - 1 →
      ((g : ZMod S) ^ e = 1 ↔ powmodFuel 64 g e S = 1) := by
    intro e he
    rw [key e he]
    have h1 : (1 : ℕ) % S = 1 := Nat.mod_eq_of_lt hS
    constructor
    · intro h
      have hmodeq : g ^ e ≡ 1 [MOD S] := by
        have h' : ((g ^ e : ℕ) : ZMod S) = ((1 : ℕ) : ZMod S) := by
          push_cast
          push_cast at h
          exact h
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
      rw [Nat.ModEq, h1] at hmodeq
      exact hmodeq
    · intro h
      have hmodeq : g ^ e ≡ 1 [MOD S] := by rw [Nat.ModEq, h, h1]
      have h' := (ZMod.natCast_eq_natCast_iff (g ^ e) 1 S).mpr hmodeq
      push_cast at h'
      exact h'
  have hpow' : (g : ZMod S) ^ (S - 1) = 1 := (hcast _ le_rfl).mpr hpow
  have hdiv' : ∀ p : ℕ, p.Prime → p ∣ S - 1 → (g : ZMod S) ^ ((S - 1) / p) ≠ 1 :=
    fun p hp hd hcon =>
      hdiv p hp hd ((hcast _ (Nat.div_le_self _ _)).mp hcon)
  haveI : NeZero S := ⟨by omega⟩
  set u := ZMod.unitOfCoprime g hg with hu_def
  have hu : (u : ZMod S) = (g : ZMod S) := ZMod.coe_unitOfCoprime g hg
  have hord : orderOf u = S - 1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · apply Units.ext
      simp [hu, hpow']
    · intro p hp hd hcon
      apply hdiv' p hp hd
      have h' := congrArg Units.val hcon
      simp [hu] at h'
      exact h'
  have hdvd : S - 1 ∣ Nat.totient S := by
    have h1 : orderOf u ∣ Fintype.card (ZMod S)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, hord] at h1
    exact h1
  have htot : Nat.totient S = S - 1 := by
    have hle : Nat.totient S ≤ S - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt S hS)
    have hpos : 0 < Nat.totient S := Nat.totient_pos.mpr hm
    exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  exact (Nat.totient_eq_iff_prime hm).mp htot

/-- For `m < 2 ^ 20`, only the first 20 binary digits can contribute. -/
theorem a019565_eq_of_lt {m : ℕ} (hm : m < 2 ^ 20) :
    a019565 m = ∏ i ∈ (Finset.range 20).filter (fun i => m / 2 ^ i % 2 = 1),
      Nat.nth Nat.Prime i := by
  unfold a019565
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have hle_of_bit : m / 2 ^ i % 2 = 1 → 2 ^ i ≤ m := by
    intro hbit
    by_contra h
    push_neg at h
    rw [Nat.div_eq_of_lt h] at hbit
    simp at hbit
  constructor
  · rintro ⟨hi, hbit⟩
    refine ⟨?_, hbit⟩
    by_contra hge
    push_neg at hge
    have h1 : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
    have h2 := hle_of_bit hbit
    omega
  · rintro ⟨hi, hbit⟩
    refine ⟨?_, hbit⟩
    have h2 := hle_of_bit hbit
    have h3 : i < 2 ^ i := Nat.lt_two_pow_self
    omega


theorem nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have h : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_7 : Nat.nth Nat.Prime 7 = 19 := by
  have h : Nat.count Nat.Prime 19 = 7 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_8 : Nat.nth Nat.Prime 8 = 23 := by
  have h : Nat.count Nat.Prime 23 = 8 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h : Nat.count Nat.Prime 31 = 10 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_11 : Nat.nth Nat.Prime 11 = 37 := by
  have h : Nat.count Nat.Prime 37 = 11 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_12 : Nat.nth Nat.Prime 12 = 41 := by
  have h : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_13 : Nat.nth Nat.Prime 13 = 43 := by
  have h : Nat.count Nat.Prime 43 = 13 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_14 : Nat.nth Nat.Prime 14 = 47 := by
  have h : Nat.count Nat.Prime 47 = 14 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_15 : Nat.nth Nat.Prime 15 = 53 := by
  have h : Nat.count Nat.Prime 53 = 15 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_16 : Nat.nth Nat.Prime 16 = 59 := by
  have h : Nat.count Nat.Prime 59 = 16 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_17 : Nat.nth Nat.Prime 17 = 61 := by
  have h : Nat.count Nat.Prime 61 = 17 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_18 : Nat.nth Nat.Prime 18 = 67 := by
  have h : Nat.count Nat.Prime 67 = 18 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem nth_prime_19 : Nat.nth Nat.Prime 19 = 71 := by
  have h : Nat.count Nat.Prime 71 = 19 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem a_comp_1 : a019565 1 = 2 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 1 / 2 ^ i % 2 = 1) = {0} from by decide]
  norm_num [nth_prime_0]

theorem a_k_1 : a019565 0 = 1 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 0 / 2 ^ i % 2 = 1) = ∅ from by decide]
  norm_num

theorem prime_1 : Nat.Prime 3 := by
  apply prime_of_powmod (S := 3) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 3 - 1 = 2 := by norm_num
  rw [hfact] at hd
  have hd' : p ∣ 2 := hd
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
  · norm_num at hp
  · decide

theorem a_comp_2 : a019565 2 = 3 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 2 / 2 ^ i % 2 = 1) = {1} from by decide]
  norm_num [nth_prime_1]

theorem a_k_2 : a019565 1 = 2 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 1 / 2 ^ i % 2 = 1) = {0} from by decide]
  norm_num [nth_prime_0]

theorem prime_2 : Nat.Prime 5 := by
  apply prime_of_powmod (S := 5) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 5 - 1 = 2 ^ 2 := by norm_num
  rw [hfact] at hd
  have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
  · norm_num at hp
  · decide

theorem a_comp_3 : a019565 4 = 5 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 4 / 2 ^ i % 2 = 1) = {2} from by decide]
  norm_num [nth_prime_2]

theorem a_k_3 : a019565 3 = 6 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 3 / 2 ^ i % 2 = 1) = {0, 1} from by decide]
  norm_num [nth_prime_0, nth_prime_1]

theorem prime_3 : Nat.Prime 11 := by
  apply prime_of_powmod (S := 11) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 11 - 1 = 2 * 5 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    have hd' : p ∣ 2 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide
  ·
    have hd' : p ∣ 5 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_4 : a019565 9 = 14 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 9 / 2 ^ i % 2 = 1) = {0, 3} from by decide]
  norm_num [nth_prime_0, nth_prime_3]

theorem a_k_4 : a019565 6 = 15 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 6 / 2 ^ i % 2 = 1) = {1, 2} from by decide]
  norm_num [nth_prime_1, nth_prime_2]

theorem prime_4 : Nat.Prime 29 := by
  apply prime_of_powmod (S := 29) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 29 - 1 = 2 ^ 2 * 7 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide
  ·
    have hd' : p ∣ 7 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_5 : a019565 20 = 55 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 20 / 2 ^ i % 2 = 1) = {2, 4} from by decide]
  norm_num [nth_prime_2, nth_prime_4]

theorem a_k_5 : a019565 11 = 42 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 11 / 2 ^ i % 2 = 1) = {0, 1, 3} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_3]

theorem prime_5 : Nat.Prime 97 := by
  apply prime_of_powmod (S := 97) (g := 5) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 97 - 1 = 2 ^ 5 * 3 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide
  ·
    have hd' : p ∣ 3 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_6 : a019565 41 = 182 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 41 / 2 ^ i % 2 = 1) = {0, 3, 5} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_5]

theorem a_k_6 : a019565 22 = 165 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 22 / 2 ^ i % 2 = 1) = {1, 2, 4} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_4]

theorem prime_6 : Nat.Prime 347 := by
  apply prime_of_powmod (S := 347) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 347 - 1 = 2 * 173 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    have hd' : p ∣ 2 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide
  ·
    have hd' : p ∣ 173 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 173)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_7 : a019565 75 = 714 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 75 / 2 ^ i % 2 = 1) = {0, 1, 3, 6} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_3, nth_prime_6]

theorem a_k_7 : a019565 52 = 715 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 52 / 2 ^ i % 2 = 1) = {2, 4, 5} from by decide]
  norm_num [nth_prime_2, nth_prime_4, nth_prime_5]

theorem prime_7 : Nat.Prime 1429 := by
  apply prime_of_powmod (S := 1429) (g := 6) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 1429 - 1 = 2 ^ 2 * 3 * 7 * 17 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
      ·
        have hd' : p ∣ 3 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 7 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 17 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_8 : a019565 150 = 3135 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 150 / 2 ^ i % 2 = 1) = {1, 2, 4, 7} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_4, nth_prime_7]

theorem a_k_8 : a019565 105 = 3094 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 105 / 2 ^ i % 2 = 1) = {0, 3, 5, 6} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_5, nth_prime_6]

theorem prime_8 : Nat.Prime 6229 := by
  apply prime_of_powmod (S := 6229) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 6229 - 1 = 2 ^ 2 * 3 ^ 2 * 173 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
    ·
      have hd' : p ∣ 3 := hp.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 173 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 173)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_9 : a019565 449 = 14858 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 449 / 2 ^ i % 2 = 1) = {0, 6, 7, 8} from by decide]
  norm_num [nth_prime_0, nth_prime_6, nth_prime_7, nth_prime_8]

theorem a_k_9 : a019565 62 = 15015 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 62 / 2 ^ i % 2 = 1) = {1, 2, 3, 4, 5} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_5]

theorem prime_9 : Nat.Prime 29873 := by
  apply prime_of_powmod (S := 29873) (g := 3) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 29873 - 1 = 2 ^ 4 * 1867 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide
  ·
    have hd' : p ∣ 1867 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1867)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_10 : a019565 598 = 81345 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 598 / 2 ^ i % 2 = 1) = {1, 2, 4, 6, 9} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_4, nth_prime_6, nth_prime_9]

theorem a_k_10 : a019565 425 = 79534 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 425 / 2 ^ i % 2 = 1) = {0, 3, 5, 7, 8} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_5, nth_prime_7, nth_prime_8]

theorem prime_10 : Nat.Prime 160879 := by
  apply prime_of_powmod (S := 160879) (g := 3) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 160879 - 1 = 2 * 3 * 26813 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      have hd' : p ∣ 2 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
    ·
      have hd' : p ∣ 3 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 26813 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 26813)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_11 : a019565 1426 = 447051 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 1426 / 2 ^ i % 2 = 1) = {1, 4, 7, 8, 10} from by decide]
  norm_num [nth_prime_1, nth_prime_4, nth_prime_7, nth_prime_8, nth_prime_10]

theorem a_k_11 : a019565 621 = 448630 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 621 / 2 ^ i % 2 = 1) = {0, 2, 3, 5, 6, 9} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_3, nth_prime_5, nth_prime_6, nth_prime_9]

theorem prime_11 : Nat.Prime 895681 := by
  apply prime_of_powmod (S := 895681) (g := 11) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 895681 - 1 = 2 ^ 6 * 3 ^ 2 * 5 * 311 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
      ·
        have hd' : p ∣ 3 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 5 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 311 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 311)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_12 : a019565 2167 = 2698410 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 2167 / 2 ^ i % 2 = 1) = {0, 1, 2, 4, 5, 6, 11} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_11]

theorem a_k_12 : a019565 1928 = 2750041 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 1928 / 2 ^ i % 2 = 1) = {3, 7, 8, 9, 10} from by decide]
  norm_num [nth_prime_3, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_10]

theorem prime_12 : Nat.Prime 5448451 := by
  apply prime_of_powmod (S := 5448451) (g := 2) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 5448451 - 1 = 2 * 3 * 5 ^ 2 * 7 * 5189 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        rcases (hp.dvd_mul).mp hd with hd | hd
        ·
          have hd' : p ∣ 2 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
        ·
          have hd' : p ∣ 3 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
      ·
        have hd' : p ∣ 5 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 7 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 5189 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5189)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_13 : a019565 4765 = 17395070 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 4765 / 2 ^ i % 2 = 1) = {0, 2, 3, 4, 7, 9, 12} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_7, nth_prime_9, nth_prime_12]

theorem a_k_13 : a019565 3426 = 17490603 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 3426 / 2 ^ i % 2 = 1) = {1, 5, 6, 8, 10, 11} from by decide]
  norm_num [nth_prime_1, nth_prime_5, nth_prime_6, nth_prime_8, nth_prime_10, nth_prime_11]

theorem prime_13 : Nat.Prime 34885673 := by
  apply prime_of_powmod (S := 34885673) (g := 3) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 34885673 - 1 = 2 ^ 3 * 19 * 37 * 6203 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
      ·
        have hd' : p ∣ 19 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 37 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 6203 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6203)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_14 : a019565 13461 = 114224770 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 13461 / 2 ^ i % 2 = 1) = {0, 2, 4, 7, 10, 12, 13} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_4, nth_prime_7, nth_prime_10, nth_prime_12, nth_prime_13]

theorem a_k_14 : a019565 2922 = 114535239 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 2922 / 2 ^ i % 2 = 1) = {1, 3, 5, 6, 8, 9, 11} from by decide]
  norm_num [nth_prime_1, nth_prime_3, nth_prime_5, nth_prime_6, nth_prime_8, nth_prime_9, nth_prime_11]

theorem prime_14 : Nat.Prime 228760009 := by
  apply prime_of_powmod (S := 228760009) (g := 47) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 228760009 - 1 = 2 ^ 3 * 3 * 107 * 229 * 389 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        rcases (hp.dvd_mul).mp hd with hd | hd
        ·
          have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
        ·
          have hd' : p ∣ 3 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
      ·
        have hd' : p ∣ 107 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 107)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 229 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 229)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 389 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 389)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_15 : a019565 21895 = 783152070 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 21895 / 2 ^ i % 2 = 1) = {0, 1, 2, 7, 8, 10, 12, 14} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_7, nth_prime_8, nth_prime_10, nth_prime_12, nth_prime_14]

theorem a_k_15 : a019565 10872 = 785147363 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 10872 / 2 ^ i % 2 = 1) = {3, 4, 5, 6, 9, 11, 13} from by decide]
  norm_num [nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_9, nth_prime_11, nth_prime_13]

theorem prime_15 : Nat.Prime 1568299433 := by
  apply prime_of_powmod (S := 1568299433) (g := 3) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 1568299433 - 1 = 2 ^ 3 * 7 * 28005347 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
    ·
      have hd' : p ∣ 7 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 28005347 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 28005347)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_16 : a019565 43215 = 5719629090 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 43215 / 2 ^ i % 2 = 1) = {0, 1, 2, 3, 6, 7, 11, 13, 15} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_6, nth_prime_7, nth_prime_11, nth_prime_13, nth_prime_15]

theorem a_k_16 : a019565 22320 = 5697774797 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 22320 / 2 ^ i % 2 = 1) = {4, 5, 8, 9, 10, 12, 14} from by decide]
  norm_num [nth_prime_4, nth_prime_5, nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_12, nth_prime_14]

theorem prime_16 : Nat.Prime 11417403887 := by
  apply prime_of_powmod (S := 11417403887) (g := 5) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 11417403887 - 1 = 2 * 7 * 19 * 127 * 337973 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        rcases (hp.dvd_mul).mp hd with hd | hd
        ·
          have hd' : p ∣ 2 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
        ·
          have hd' : p ∣ 7 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
      ·
        have hd' : p ∣ 19 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 127 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 127)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 337973 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 337973)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_17 : a019565 94503 = 43852527030 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 94503 / 2 ^ i % 2 = 1) = {0, 1, 2, 5, 8, 12, 13, 14, 16} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_5, nth_prime_8, nth_prime_12, nth_prime_13, nth_prime_14, nth_prime_16]

theorem a_k_17 : a019565 36568 = 43846055869 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 36568 / 2 ^ i % 2 = 1) = {3, 4, 6, 7, 9, 10, 11, 15} from by decide]
  norm_num [nth_prime_3, nth_prime_4, nth_prime_6, nth_prime_7, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_15]

theorem prime_17 : Nat.Prime 87698582899 := by
  apply prime_of_powmod (S := 87698582899) (g := 3) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 87698582899 - 1 = 2 * 3 * 743 * 19672181 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        have hd' : p ∣ 2 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
      ·
        have hd' : p ∣ 3 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 743 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 743)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 19672181 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19672181)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_18 : a019565 219905 = 342311204734 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 219905 / 2 ^ i % 2 = 1) = {0, 8, 9, 11, 12, 14, 16, 17} from by decide]
  norm_num [nth_prime_0, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_12, nth_prime_14, nth_prime_16, nth_prime_17]

theorem a_k_18 : a019565 42238 = 342636699405 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 42238 / 2 ^ i % 2 = 1) = {1, 2, 3, 4, 5, 6, 7, 10, 13, 15} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_7, nth_prime_10, nth_prime_13, nth_prime_15]

theorem prime_18 : Nat.Prime 684947904139 := by
  apply prime_of_powmod (S := 684947904139) (g := 7) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 684947904139 - 1 = 2 * 3 ^ 3 * 509 * 24919883 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        have hd' : p ∣ 2 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
      ·
        have hd' : p ∣ 3 := hp.dvd_of_dvd_pow hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 509 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 509)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 24919883 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 24919883)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_19 : a019565 373015 = 2803475545530 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 373015 / 2 ^ i % 2 = 1) = {0, 1, 2, 4, 8, 12, 13, 15, 16, 18} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_4, nth_prime_8, nth_prime_12, nth_prime_13, nth_prime_15, nth_prime_16, nth_prime_18]

theorem a_k_19 : a019565 151272 = 2803064062253 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 151272 / 2 ^ i % 2 = 1) = {3, 5, 6, 7, 9, 10, 11, 14, 17} from by decide]
  norm_num [nth_prime_3, nth_prime_5, nth_prime_6, nth_prime_7, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_14, nth_prime_17]

theorem prime_19 : Nat.Prime 5606539607783 := by
  apply prime_of_powmod (S := 5606539607783) (g := 5) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 5606539607783 - 1 = 2 * 163 * 211 * 10459 * 7793 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        rcases (hp.dvd_mul).mp hd with hd | hd
        ·
          have hd' : p ∣ 2 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
        ·
          have hd' : p ∣ 163 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
      ·
        have hd' : p ∣ 211 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 211)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 10459 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 10459)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 7793 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7793)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem a_comp_20 : a019565 609137 = 23623852958134 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 609137 / 2 ^ i % 2 = 1) = {0, 4, 5, 6, 8, 9, 11, 14, 16, 19} from by decide]
  norm_num [nth_prime_0, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_14, nth_prime_16, nth_prime_19]

theorem a_k_20 : a019565 439438 = 23617689761085 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 20).filter (fun i => 439438 / 2 ^ i % 2 = 1) = {1, 2, 3, 7, 10, 12, 13, 15, 17, 18} from by decide]
  norm_num [nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_7, nth_prime_10, nth_prime_12, nth_prime_13, nth_prime_15, nth_prime_17, nth_prime_18]

theorem prime_20 : Nat.Prime 47241542719219 := by
  apply prime_of_powmod (S := 47241542719219) (g := 7) (by norm_num) (by norm_num) (by decide) (by decide)
  intro p hp hd
  have hfact : 47241542719219 - 1 = 2 * 3 * 19 * 31 * 6163 * 2169029 := by norm_num
  rw [hfact] at hd
  rcases (hp.dvd_mul).mp hd with hd | hd
  ·
    rcases (hp.dvd_mul).mp hd with hd | hd
    ·
      rcases (hp.dvd_mul).mp hd with hd | hd
      ·
        rcases (hp.dvd_mul).mp hd with hd | hd
        ·
          rcases (hp.dvd_mul).mp hd with hd | hd
          ·
            have hd' : p ∣ 2 := hd
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd' with rfl | rfl
            · norm_num at hp
            · decide
          ·
            have hd' : p ∣ 3 := hd
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with rfl | rfl
            · norm_num at hp
            · decide
        ·
          have hd' : p ∣ 19 := hd
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hd' with rfl | rfl
          · norm_num at hp
          · decide
      ·
        have hd' : p ∣ 31 := hd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp hd' with rfl | rfl
        · norm_num at hp
        · decide
    ·
      have hd' : p ∣ 6163 := hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6163)).mp hd' with rfl | rfl
      · norm_num at hp
      · decide
  ·
    have hd' : p ∣ 2169029 := hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2169029)).mp hd' with rfl | rfl
    · norm_num at hp
    · decide

theorem OMA.solution : OMA.R_oeis_a103785_R1.H1 := by
  intro n hn1 hn20
  interval_cases n
  · refine ⟨0, by norm_num, ?_⟩
    rw [show 2 ^ 1 - 1 - 0 = 1 from by norm_num, a_comp_1, a_k_1]
    exact prime_1
  · refine ⟨1, by norm_num, ?_⟩
    rw [show 2 ^ 2 - 1 - 1 = 2 from by norm_num, a_comp_2, a_k_2]
    exact prime_2
  · refine ⟨3, by norm_num, ?_⟩
    rw [show 2 ^ 3 - 1 - 3 = 4 from by norm_num, a_comp_3, a_k_3]
    exact prime_3
  · refine ⟨6, by norm_num, ?_⟩
    rw [show 2 ^ 4 - 1 - 6 = 9 from by norm_num, a_comp_4, a_k_4]
    exact prime_4
  · refine ⟨11, by norm_num, ?_⟩
    rw [show 2 ^ 5 - 1 - 11 = 20 from by norm_num, a_comp_5, a_k_5]
    exact prime_5
  · refine ⟨22, by norm_num, ?_⟩
    rw [show 2 ^ 6 - 1 - 22 = 41 from by norm_num, a_comp_6, a_k_6]
    exact prime_6
  · refine ⟨52, by norm_num, ?_⟩
    rw [show 2 ^ 7 - 1 - 52 = 75 from by norm_num, a_comp_7, a_k_7]
    exact prime_7
  · refine ⟨105, by norm_num, ?_⟩
    rw [show 2 ^ 8 - 1 - 105 = 150 from by norm_num, a_comp_8, a_k_8]
    exact prime_8
  · refine ⟨62, by norm_num, ?_⟩
    rw [show 2 ^ 9 - 1 - 62 = 449 from by norm_num, a_comp_9, a_k_9]
    exact prime_9
  · refine ⟨425, by norm_num, ?_⟩
    rw [show 2 ^ 10 - 1 - 425 = 598 from by norm_num, a_comp_10, a_k_10]
    exact prime_10
  · refine ⟨621, by norm_num, ?_⟩
    rw [show 2 ^ 11 - 1 - 621 = 1426 from by norm_num, a_comp_11, a_k_11]
    exact prime_11
  · refine ⟨1928, by norm_num, ?_⟩
    rw [show 2 ^ 12 - 1 - 1928 = 2167 from by norm_num, a_comp_12, a_k_12]
    exact prime_12
  · refine ⟨3426, by norm_num, ?_⟩
    rw [show 2 ^ 13 - 1 - 3426 = 4765 from by norm_num, a_comp_13, a_k_13]
    exact prime_13
  · refine ⟨2922, by norm_num, ?_⟩
    rw [show 2 ^ 14 - 1 - 2922 = 13461 from by norm_num, a_comp_14, a_k_14]
    exact prime_14
  · refine ⟨10872, by norm_num, ?_⟩
    rw [show 2 ^ 15 - 1 - 10872 = 21895 from by norm_num, a_comp_15, a_k_15]
    exact prime_15
  · refine ⟨22320, by norm_num, ?_⟩
    rw [show 2 ^ 16 - 1 - 22320 = 43215 from by norm_num, a_comp_16, a_k_16]
    exact prime_16
  · refine ⟨36568, by norm_num, ?_⟩
    rw [show 2 ^ 17 - 1 - 36568 = 94503 from by norm_num, a_comp_17, a_k_17]
    exact prime_17
  · refine ⟨42238, by norm_num, ?_⟩
    rw [show 2 ^ 18 - 1 - 42238 = 219905 from by norm_num, a_comp_18, a_k_18]
    exact prime_18
  · refine ⟨151272, by norm_num, ?_⟩
    rw [show 2 ^ 19 - 1 - 151272 = 373015 from by norm_num, a_comp_19, a_k_19]
    exact prime_19
  · refine ⟨439438, by norm_num, ?_⟩
    rw [show 2 ^ 20 - 1 - 439438 = 609137 from by norm_num, a_comp_20, a_k_20]
    exact prime_20
