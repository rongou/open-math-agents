import OMAStatements.S_oeis_a247284
import Mathlib
namespace OMA.P_a247284

def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

def q0 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, nextPrime p ^ m.factorization p

def f (n : ℕ) : ℕ := (q0 n + 1) / 2

def q8 (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j < n → f j < f n

theorem q11 (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2
theorem q20 (p : ℕ) : p < nextPrime p :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
theorem q9 (p : ℕ) (hp : 1 ≤ p) : nextPrime p ≤ 2 * p := by
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  exact (Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hq⟩).trans hq2
theorem q28 : nextPrime 2 = 3 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
theorem q22 : nextPrime 3 = 5 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
  all_goals norm_num at h2
theorem q26 : nextPrime 5 = 7 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
  all_goals norm_num at h2
theorem q23 : nextPrime 7 = 11 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
  all_goals norm_num at h2
theorem q18 : nextPrime 11 = 13 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
  all_goals norm_num at h2
theorem q14 : nextPrime 13 = 17 := by
  rw [nextPrime, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨h1, h2⟩
  interval_cases n
  all_goals norm_num at h2

theorem q21 (m : ℕ) : q0 m = m.factorization.prod (fun p e => nextPrime p ^ e) := rfl

theorem q13 : q0 1 = 1 := by simp [q0]
theorem q5 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : q0 (a * b) = q0 a * q0 b := by
  rw [q21, q21, q21, Nat.factorization_mul ha hb,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
theorem q2 {p : ℕ} (hp : p.Prime) : q0 p = nextPrime p := by
  simp [q0, hp.primeFactors, hp.factorization_self]
theorem q17 (n : ℕ) : q0 n % 2 = 1 := by
  rw [← Nat.odd_iff, q0]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine Odd.pow ((q11 p).odd_of_ne_two ?_)
  have := q20 p
  have := hpp.two_le
  omega
theorem q1 (k m : ℕ) (hm : m ≠ 0) : q0 (2 ^ k * m) = 3 ^ k * q0 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, q5 two_ne_zero (by positivity), ih,
      q2 Nat.prime_two, q28, pow_succ', mul_assoc]
theorem q12 (k m : ℕ) (hm : m ≠ 0) : q0 (3 ^ k * m) = 5 ^ k * q0 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, q5 three_ne_zero (by positivity), ih,
      q2 Nat.prime_three, q22, pow_succ', mul_assoc]

theorem q19 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    nextPrime p ^ 4 ≤ p ^ 5 := by
  by_cases h16 : 16 ≤ p
  · have h := q9 p (by omega)
    calc nextPrime p ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left h 4
      _ = 16 * p ^ 4 := by ring
      _ ≤ p * p ^ 4 := Nat.mul_le_mul_right _ h16
      _ = p ^ 5 := by ring
  · rw [Nat.not_le] at h16
    interval_cases p
    all_goals first
      | omega
      | (norm_num at hp; done)
      | norm_num [q26, q23, q18, q14]

theorem q31 (s : ℕ) (hs : s ≠ 0) (h2 : ¬ 2 ∣ s) (h3 : ¬ 3 ∣ s) : q0 s ^ 4 ≤ s ^ 5 := by
  induction s using Nat.recOnMul with
  | zero => exact absurd rfl hs
  | one => simp [q13]
  | prime p hp =>
    rw [q2 hp]
    refine q19 hp ?_ ?_
    · rintro rfl; exact h2 dvd_rfl
    · rintro rfl; exact h3 dvd_rfl
  | mul a b iha ihb =>
    have ha : a ≠ 0 := left_ne_zero_of_mul hs
    have hb : b ≠ 0 := right_ne_zero_of_mul hs
    rw [q5 ha hb, mul_pow, mul_pow]
    exact Nat.mul_le_mul
      (iha ha (fun h => h2 (h.mul_right b)) (fun h => h3 (h.mul_right b)))
      (ihb hb (fun h => h2 (h.mul_left a)) (fun h => h3 (h.mul_left a)))


theorem q63 (n : ℕ) (hn : 10 ≤ n) : 3 ^ 136 * 2 ^ 7 * (2 ^ 47) ^ n ≤ 25 ^ 32 * 2 ^ 40 * (3 ^ 32) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ (2 ^ 47) n, pow_succ (3 ^ 32) n, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul ih (by norm_num)

theorem q62 (n : ℕ) (hn : 8 ≤ n) : 81 ^ 32 * 2 ^ 47 * (2 ^ 47) ^ n ≤ 125 ^ 32 * (3 ^ 32) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ (2 ^ 47) n, pow_succ (3 ^ 32) n, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul ih (by norm_num)

theorem q36 (e : ℕ) : 5 ^ (32 * e) ≤ 3 ^ (47 * e) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) e

theorem q50 (k e s : ℕ) (hk : 5 ≤ k) (hs2 : ¬ 2 ∣ s) (hs3 : ¬ 3 ∣ s)
    (hlo : 2 ^ k ≤ 3 ^ e * s) (hhi : 2 * (3 ^ e * s) < 3 * 2 ^ k) :
    (27 * 5 ^ e) ^ 4 * s ^ 5 < (25 * 3 ^ k) ^ 4 := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs2)
  have h3e : 3 ^ e ≤ 3 ^ e * s := Nat.le_mul_of_pos_right _ hs1
  have hA : 3 ^ e * s < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rcases Nat.lt_or_ge k 10 with hk10 | hk10
  · have he : e < 7 := by
      have h1 : 3 ^ e < 3 ^ 7 := by
        have : 2 ^ (k + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2:ℕ) ^ 10 < 3 ^ 7 := by norm_num
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    have hpos3 : 0 < 2 * 3 ^ e := by positivity
    have key : s ≤ (3 * 2 ^ k - 1) / (2 * 3 ^ e) := by
      rw [Nat.le_div_iff_mul_le hpos3]
      have : s * (2 * 3 ^ e) = 2 * (3 ^ e * s) := by ring
      omega
    have hpos : 1 ≤ (3 * 2 ^ k - 1) / (2 * 3 ^ e) := le_trans hs1 key
    have hb : (27 * 5 ^ e) ^ 4 * s ^ 5 ≤ (27 * 5 ^ e) ^ 4 * ((3 * 2 ^ k - 1) / (2 * 3 ^ e)) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key 5)
    refine lt_of_le_of_lt hb ?_
    clear hb key hA h3e hlo hhi hs2 hs3 hs1 hpos3
    revert hpos
    interval_cases k <;> interval_cases e <;> norm_num
  · have hX : ((27 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 * 2 ^ 40 ≤ 27 ^ 32 * (3 ^ e) ^ 7 * (2 * (3 ^ e * s)) ^ 40 := by
      have h1 : ((27 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 * 2 ^ 40 = 27 ^ 32 * 5 ^ (32 * e) * (2 ^ 40 * s ^ 40) := by ring
      have h2 : 27 ^ 32 * (3 ^ e) ^ 7 * (2 * (3 ^ e * s)) ^ 40 = 27 ^ 32 * 3 ^ (47 * e) * (2 ^ 40 * s ^ 40) := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (q36 e))
    have hY : 27 ^ 32 * (3 ^ e) ^ 7 * (2 * (3 ^ e * s)) ^ 40
        < 27 ^ 32 * (2 ^ (k + 1)) ^ 7 * (3 * 2 ^ k) ^ 40 := by
      have hp7 : (3 ^ e) ^ 7 ≤ (2 ^ (k + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have hp40 : (2 * (3 ^ e * s)) ^ 40 < (3 * 2 ^ k) ^ 40 :=
        Nat.pow_lt_pow_left hhi (by norm_num)
      have hpos : 0 < 27 ^ 32 * (2 ^ (k + 1)) ^ 7 := by positivity
      calc 27 ^ 32 * (3 ^ e) ^ 7 * (2 * (3 ^ e * s)) ^ 40
          ≤ 27 ^ 32 * (2 ^ (k + 1)) ^ 7 * (2 * (3 ^ e * s)) ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp7)
        _ < 27 ^ 32 * (2 ^ (k + 1)) ^ 7 * (3 * 2 ^ k) ^ 40 :=
            Nat.mul_lt_mul_of_pos_left hp40 hpos
    have hZ : 27 ^ 32 * (2 ^ (k + 1)) ^ 7 * (3 * 2 ^ k) ^ 40
        ≤ ((25 * 3 ^ k) ^ 4) ^ 8 * 2 ^ 40 := by
      have h1 : 27 ^ 32 * (2 ^ (k + 1)) ^ 7 * (3 * 2 ^ k) ^ 40
          = 3 ^ 136 * 2 ^ 7 * (2 ^ k) ^ 47 := by ring
      have h2 : ((25 * 3 ^ k) ^ 4) ^ 8 * 2 ^ 40 = 25 ^ 32 * 2 ^ 40 * (3 ^ k) ^ 32 := by ring
      rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm k 47, mul_comm k 32, pow_mul, pow_mul]
      exact q63 k hk10
    have h8 : ((27 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 < ((25 * 3 ^ k) ^ 4) ^ 8 := by
      have := lt_of_le_of_lt hX (lt_of_lt_of_le hY hZ)
      exact Nat.lt_of_mul_lt_mul_right this
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h8

theorem q48 (k e s : ℕ) (hk : 5 ≤ k) (hs2 : ¬ 2 ∣ s) (hs3 : ¬ 3 ∣ s)
    (hlo : 3 * 2 ^ k ≤ 2 * (3 ^ e * s)) (hhi : 3 ^ e * s < 2 ^ (k + 1)) :
    (81 * 5 ^ e) ^ 4 * s ^ 5 < (125 * 3 ^ k) ^ 4 := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs2)
  have h3e : 3 ^ e ≤ 3 ^ e * s := Nat.le_mul_of_pos_right _ hs1
  rcases Nat.lt_or_ge k 8 with hk8 | hk8
  · have he : e < 6 := by
      have h1 : 3 ^ e < 3 ^ 6 := by
        have : 2 ^ (k + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2:ℕ) ^ 8 < 3 ^ 6 := by norm_num
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    have hpos3 : 0 < 3 ^ e := by positivity
    have key : s ≤ (2 ^ (k + 1) - 1) / 3 ^ e := by
      rw [Nat.le_div_iff_mul_le hpos3]
      have : s * 3 ^ e = 3 ^ e * s := by ring
      omega
    have hpos : 1 ≤ (2 ^ (k + 1) - 1) / 3 ^ e := le_trans hs1 key
    have hb : (81 * 5 ^ e) ^ 4 * s ^ 5 ≤ (81 * 5 ^ e) ^ 4 * ((2 ^ (k + 1) - 1) / 3 ^ e) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key 5)
    refine lt_of_le_of_lt hb ?_
    clear hb key h3e hlo hhi hs2 hs3 hs1 hpos3
    revert hpos
    interval_cases k <;> interval_cases e <;> norm_num
  · have hX : ((81 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 ≤ 81 ^ 32 * (3 ^ e) ^ 7 * (3 ^ e * s) ^ 40 := by
      have h1 : ((81 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 = 81 ^ 32 * 5 ^ (32 * e) * s ^ 40 := by ring
      have h2 : 81 ^ 32 * (3 ^ e) ^ 7 * (3 ^ e * s) ^ 40 = 81 ^ 32 * 3 ^ (47 * e) * s ^ 40 := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (q36 e))
    have hY : 81 ^ 32 * (3 ^ e) ^ 7 * (3 ^ e * s) ^ 40
        < 81 ^ 32 * (2 ^ (k + 1)) ^ 7 * (2 ^ (k + 1)) ^ 40 := by
      have hp7 : (3 ^ e) ^ 7 ≤ (2 ^ (k + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have hp40 : (3 ^ e * s) ^ 40 < (2 ^ (k + 1)) ^ 40 :=
        Nat.pow_lt_pow_left hhi (by norm_num)
      have hpos : 0 < 81 ^ 32 * (2 ^ (k + 1)) ^ 7 := by positivity
      calc 81 ^ 32 * (3 ^ e) ^ 7 * (3 ^ e * s) ^ 40
          ≤ 81 ^ 32 * (2 ^ (k + 1)) ^ 7 * (3 ^ e * s) ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp7)
        _ < 81 ^ 32 * (2 ^ (k + 1)) ^ 7 * (2 ^ (k + 1)) ^ 40 :=
            Nat.mul_lt_mul_of_pos_left hp40 hpos
    have hZ : 81 ^ 32 * (2 ^ (k + 1)) ^ 7 * (2 ^ (k + 1)) ^ 40
        ≤ ((125 * 3 ^ k) ^ 4) ^ 8 := by
      have h1 : 81 ^ 32 * (2 ^ (k + 1)) ^ 7 * (2 ^ (k + 1)) ^ 40
          = 81 ^ 32 * 2 ^ 47 * (2 ^ k) ^ 47 := by ring
      have h2 : ((125 * 3 ^ k) ^ 4) ^ 8 = 125 ^ 32 * (3 ^ k) ^ 32 := by ring
      rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm k 47, mul_comm k 32, pow_mul, pow_mul]
      exact q62 k hk8
    have h8 : ((81 * 5 ^ e) ^ 4 * s ^ 5) ^ 8 < ((125 * 3 ^ k) ^ 4) ^ 8 :=
      lt_of_le_of_lt hX (lt_of_lt_of_le hY hZ)
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h8

theorem q38 (k m : ℕ) (hk : 5 ≤ k) (hm : m % 2 = 1) (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    (2 * m < 3 * 2 ^ k → 27 * q0 m < 25 * 3 ^ k) ∧
    (3 * 2 ^ k ≤ 2 * m → 81 * q0 m < 125 * 3 ^ k) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨e, s, hs3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hm
  have hs2 : ¬ 2 ∣ s := by
    rintro ⟨t, rfl⟩
    have : 3 ^ e * (2 * t) = 2 * (3 ^ e * t) := by ring
    omega
  have hsh : q0 (3 ^ e * s) = 5 ^ e * q0 s := q12 e s hs0
  have h4 := q31 s hs0 hs2 hs3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hn := q50 k e s hk hs2 hs3 hlo h
    have : (27 * q0 (3 ^ e * s)) ^ 4 < (25 * 3 ^ k) ^ 4 := by
      calc (27 * q0 (3 ^ e * s)) ^ 4 = (27 * 5 ^ e) ^ 4 * q0 s ^ 4 := by rw [hsh]; ring
        _ ≤ (27 * 5 ^ e) ^ 4 * s ^ 5 := Nat.mul_le_mul_left _ h4
        _ < _ := hn
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp this
  · have hn := q48 k e s hk hs2 hs3 h hhi
    have : (81 * q0 (3 ^ e * s)) ^ 4 < (125 * 3 ^ k) ^ 4 := by
      calc (81 * q0 (3 ^ e * s)) ^ 4 = (81 * 5 ^ e) ^ 4 * q0 s ^ 4 := by rw [hsh]; ring
        _ ≤ (81 * 5 ^ e) ^ 4 * s ^ 5 := Nat.mul_le_mul_left _ h4
        _ < _ := hn
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp this



theorem shift_small : q0 2 = 3 ∧ q0 3 = 5 ∧ q0 4 = 9 ∧ q0 5 = 7 ∧ q0 6 = 15 ∧
    q0 7 = 11 ∧ q0 8 = 27 ∧ q0 9 = 25 ∧ q0 10 = 21 ∧ q0 11 = 13 ∧ q0 12 = 45 ∧
    q0 13 = 17 ∧ q0 14 = 33 ∧ q0 15 = 35 ∧ q0 16 = 81 := by
  have h2 : q0 2 = 3 := by rw [q2 Nat.prime_two, q28]
  have h3 : q0 3 = 5 := by rw [q2 Nat.prime_three, q22]
  have h5 : q0 5 = 7 := by rw [q2 (by norm_num), q26]
  have h7 : q0 7 = 11 := by rw [q2 (by norm_num), q23]
  have h11 : q0 11 = 13 := by rw [q2 (by norm_num), q18]
  have h13 : q0 13 = 17 := by rw [q2 (by norm_num), q14]
  have p2 : ∀ k, q0 (2 ^ k) = 3 ^ k := fun k => by
    have := q1 k 1 one_ne_zero
    rwa [mul_one, q13, mul_one] at this
  have h4 : q0 4 = 9 := by simpa using p2 2
  have h8 : q0 8 = 27 := by simpa using p2 3
  have h16 : q0 16 = 81 := by simpa using p2 4
  have h6 : q0 6 = 15 := by
    rw [show (6:ℕ) = 2 * 3 by rfl, q5 (by norm_num) (by norm_num), h2, h3]
  have h9 : q0 9 = 25 := by
    rw [show (9:ℕ) = 3 * 3 by rfl, q5 (by norm_num) (by norm_num), h3]
  have h10 : q0 10 = 21 := by
    rw [show (10:ℕ) = 2 * 5 by rfl, q5 (by norm_num) (by norm_num), h2, h5]
  have h12 : q0 12 = 45 := by
    rw [show (12:ℕ) = 4 * 3 by rfl, q5 (by norm_num) (by norm_num), h4, h3]
  have h14 : q0 14 = 33 := by
    rw [show (14:ℕ) = 2 * 7 by rfl, q5 (by norm_num) (by norm_num), h2, h7]
  have h15 : q0 15 = 35 := by
    rw [show (15:ℕ) = 3 * 5 by rfl, q5 (by norm_num) (by norm_num), h3, h5]
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

theorem q15 {p : ℕ} (hp : p.Prime) : q0 p ≤ 2 * p := by
  rw [q2 hp]; exact q9 p hp.one_lt.le

theorem q3 {a b x y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : q0 a = x) (hy : q0 b = y) :
    q0 (a * b) = x * y := by
  rw [q5 ha hb, hx, hy]

theorem q42 (m : ℕ) (hlo : 16 < m) (hhi : m < 24) (hne : m ≠ 18) : q0 m < 75 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := shift_small
  interval_cases m
  · have := q15 (p := 17) (by norm_num); omega
  · exact absurd rfl hne
  · have := q15 (p := 19) (by norm_num); omega
  · rw [show (20:ℕ) = 4 * 5 by rfl, q3 (by norm_num) (by norm_num) h4 h5]; norm_num
  · rw [show (21:ℕ) = 3 * 7 by rfl, q3 (by norm_num) (by norm_num) h3 h7]; norm_num
  · rw [show (22:ℕ) = 2 * 11 by rfl, q3 (by norm_num) (by norm_num) h2 h11]; norm_num
  · have := q15 (p := 23) (by norm_num); omega

theorem q37 (m : ℕ) (hlo : 24 < m) (hhi : m < 32) (hne : m ≠ 27) : q0 m < 125 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := shift_small
  interval_cases m
  · rw [show (25:ℕ) = 5 * 5 by rfl, q3 (by norm_num) (by norm_num) h5 h5]; norm_num
  · rw [show (26:ℕ) = 2 * 13 by rfl, q3 (by norm_num) (by norm_num) h2 h13]; norm_num
  · exact absurd rfl hne
  · rw [show (28:ℕ) = 4 * 7 by rfl, q3 (by norm_num) (by norm_num) h4 h7]; norm_num
  · have := q15 (p := 29) (by norm_num); omega
  · rw [show (30:ℕ) = 2 * 15 by rfl, q3 (by norm_num) (by norm_num) h2 h15]; norm_num
  · have := q15 (p := 31) (by norm_num); omega

theorem q47 (m : ℕ) (hm : m ≠ 0) : q0 (2 * m) = 3 * q0 m := by
  have := q1 1 m hm
  simpa using this

theorem q51 (t m : ℕ) (hlo : 16 * 2 ^ t < m) (hhi : m < 24 * 2 ^ t) (hne : m ≠ 18 * 2 ^ t) :
    q0 m < 75 * 3 ^ t := by
  induction t generalizing m with
  | zero => simp at hlo hhi hne ⊢; exact q42 m hlo hhi hne
  | succ t ih =>
    rw [pow_succ] at hlo hhi hne ⊢
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hodd
    · have h := ih m' (by omega) (by omega) (by omega)
      rw [← two_mul, q47 m' (by omega)]
      omega
    · have hk : (2:ℕ) ^ (t + 5) = 32 * 2 ^ t := by ring
      have hk1 : (2:ℕ) ^ (t + 5 + 1) = 64 * 2 ^ t := by ring
      have h3 : (3:ℕ) ^ (t + 5) = 243 * 3 ^ t := by ring
      have hb := (q38 (t + 5) m (by omega) (Nat.odd_iff.mp hodd) (by omega) (by omega)).1
        (by omega)
      rw [h3] at hb
      omega

theorem q49 (t m : ℕ) (hlo : 24 * 2 ^ t < m) (hhi : m < 32 * 2 ^ t) (hne : m ≠ 27 * 2 ^ t) :
    q0 m < 125 * 3 ^ t := by
  induction t generalizing m with
  | zero => simp at hlo hhi hne ⊢; exact q37 m hlo hhi hne
  | succ t ih =>
    rw [pow_succ] at hlo hhi hne ⊢
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hodd
    · have h := ih m' (by omega) (by omega) (by omega)
      rw [← two_mul, q47 m' (by omega)]
      omega
    · have hk : (2:ℕ) ^ (t + 5) = 32 * 2 ^ t := by ring
      have hk1 : (2:ℕ) ^ (t + 5 + 1) = 64 * 2 ^ t := by ring
      have h3 : (3:ℕ) ^ (t + 5) = 243 * 3 ^ t := by ring
      have hb := (q38 (t + 5) m (by omega) (Nat.odd_iff.mp hodd) (by omega) (by omega)).2
        (by omega)
      rw [h3] at hb
      omega

theorem q30 (t : ℕ) : q0 (16 * 2 ^ t) = 81 * 3 ^ t := by
  have := q1 (t + 4) 1 one_ne_zero
  rw [mul_one, q13, mul_one] at this
  rw [show 16 * 2 ^ t = 2 ^ (t + 4) by ring, this]; ring

theorem q25 (t : ℕ) : q0 (18 * 2 ^ t) = 75 * 3 ^ t := by
  have := q1 (t + 1) 9 (by norm_num)
  rw [show 18 * 2 ^ t = 2 ^ (t + 1) * 9 by ring, this, shift_small.2.2.2.2.2.2.2.1]; ring

theorem q29 (t : ℕ) : q0 (24 * 2 ^ t) = 135 * 3 ^ t := by
  have := q1 (t + 3) 3 (by norm_num)
  rw [show 24 * 2 ^ t = 2 ^ (t + 3) * 3 by ring, this, shift_small.2.1]; ring

theorem q24 (t : ℕ) : q0 (27 * 2 ^ t) = 125 * 3 ^ t := by
  have h := q12 3 1 one_ne_zero
  rw [mul_one, q13, mul_one] at h
  have := q1 t 27 (by norm_num)
  rw [mul_comm, this, show (27:ℕ) = 3 ^ 3 by rfl, h]; ring


def IsR (n : ℕ) : Prop := n = 1 ∨ n = 2 ∨ n = 3 ∨ ∃ t : ℕ, n = 4 * 2 ^ t ∨ n = 6 * 2 ^ t

theorem q41 (a b : ℕ) : f a < f b ↔ q0 a < q0 b := by
  have ha := q17 a
  have hb := q17 b
  unfold f
  omega

theorem q67 (a b : ℕ) : f a ≤ f b ↔ q0 a ≤ q0 b := by
  have ha := q17 a
  have hb := q17 b
  unfold f
  omega

theorem q6 (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n) (h : q0 n ≤ q0 j) :
    ¬ q8 n := fun hr => by
  have := (q41 j n).1 (hr.2 j hj hjn)
  omega

theorem q27 (t m : ℕ) (a : 16 * 2 ^ t < m) (b : m < 24 * 2 ^ t) : q0 m ≤ 75 * 3 ^ t := by
  by_cases h : m = 18 * 2 ^ t
  · rw [h, q25]
  · exact (q51 t m a b h).le

theorem q33 (t m : ℕ) (a : 24 * 2 ^ t < m) (b : m < 32 * 2 ^ t) : q0 m ≤ 125 * 3 ^ t := by
  by_cases h : m = 27 * 2 ^ t
  · rw [h, q24]
  · exact (q49 t m a b h).le

theorem q46 (t i : ℕ) (a : 16 * 2 ^ t < i) (b : i < 24 * 2 ^ t) : ¬ q8 i := by
  have h2 := Nat.one_le_two_pow (n := t)
  have h3 := q27 t i a b
  have h4 := q30 t
  exact q6 i (16 * 2 ^ t) (by omega) a (by omega)

theorem q45 (t i : ℕ) (a : 24 * 2 ^ t < i) (b : i < 32 * 2 ^ t) : ¬ q8 i := by
  have h2 := Nat.one_le_two_pow (n := t)
  have h3 := q33 t i a b
  have h4 := q29 t
  exact q6 i (24 * 2 ^ t) (by omega) a (by omega)

theorem q65 (t : ℕ) : (∀ j, 1 ≤ j → j < 16 * 2 ^ t → q0 j < 81 * 3 ^ t) ∧
    (∀ j, 1 ≤ j → j < 24 * 2 ^ t → q0 j < 135 * 3 ^ t) := by
  induction t with
  | zero =>
    obtain ⟨s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := shift_small
    have s1 := q13
    have hA : ∀ j, 1 ≤ j → j < 16 → q0 j < 81 := by
      intro j hj hj'
      interval_cases j <;> omega
    refine ⟨fun j hj hj' => by simpa using hA j hj (by simpa using hj'), fun j hj hj' => ?_⟩
    simp only [pow_zero, mul_one] at hj' ⊢
    by_cases h16 : j < 16
    · have := hA j hj h16
      omega
    · by_cases h : j = 16
      · subst h
        omega
      · have := q27 0 j (by simp; omega) (by simpa using hj')
        simp at this
        omega
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have p2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
    have p3 : 3 ^ (t + 1) = 3 ^ t * 3 := pow_succ 3 t
    have h3 := Nat.one_le_pow t 3 (by norm_num)
    have r1 := q30 (t + 1)
    have r2 := q29 t
    have hB : ∀ j, 1 ≤ j → j < 16 * 2 ^ (t + 1) → q0 j < 81 * 3 ^ (t + 1) := by
      intro j hj hj'
      rw [p3]
      rw [p2] at hj'
      by_cases ha : j < 24 * 2 ^ t
      · have := ih2 j hj ha
        omega
      · by_cases hb : j = 24 * 2 ^ t
        · rw [hb]
          omega
        · have := q33 t j (by omega) (by omega)
          omega
    refine ⟨hB, fun j hj hj' => ?_⟩
    by_cases ha : j < 16 * 2 ^ (t + 1)
    · have := hB j hj ha
      omega
    · by_cases hb : j = 16 * 2 ^ (t + 1)
      · rw [hb, r1]
        omega
      · have := q27 (t + 1) j (by omega) hj'
        omega

theorem q59 (t : ℕ) : q8 (16 * 2 ^ t) := by
  have h2 := Nat.one_le_two_pow (n := t)
  refine ⟨by omega, fun j hj hjn => ?_⟩
  rw [q41, q30]
  exact (q65 t).1 j hj hjn

theorem q58 (t : ℕ) : q8 (24 * 2 ^ t) := by
  have h2 := Nat.one_le_two_pow (n := t)
  refine ⟨by omega, fun j hj hjn => ?_⟩
  rw [q41, q29]
  exact (q65 t).2 j hj hjn

theorem q7 (n : ℕ) (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12) :
    q8 n := by
  obtain ⟨s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := shift_small
  have s1 := q13
  refine ⟨by omega, fun j hj hjn => ?_⟩
  rw [q41]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases j <;> omega

theorem q4 (n : ℕ)
    (h : n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) : ¬ q8 n := by
  obtain ⟨s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := shift_small
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q6 5 4 (by norm_num) (by norm_num) (by omega)
  · exact q6 7 6 (by norm_num) (by norm_num) (by omega)
  · exact q6 9 8 (by norm_num) (by norm_num) (by omega)
  · exact q6 10 8 (by norm_num) (by norm_num) (by omega)
  · exact q6 11 8 (by norm_num) (by norm_num) (by omega)
  · exact q6 13 12 (by norm_num) (by norm_num) (by omega)
  · exact q6 14 12 (by norm_num) (by norm_num) (by omega)
  · exact q6 15 12 (by norm_num) (by norm_num) (by omega)

theorem q60 (n : ℕ) (h : 16 ≤ n) : ∃ t, 16 * 2 ^ t ≤ n ∧ n < 32 * 2 ^ t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 32
    · exact ⟨0, by simp; omega⟩
    · obtain ⟨t, ht1, ht2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

theorem q61 (n : ℕ) (h : 16 ≤ n) : ∃ t, n = 16 * 2 ^ t ∨ (16 * 2 ^ t < n ∧ n < 24 * 2 ^ t) ∨
    n = 24 * 2 ^ t ∨ (24 * 2 ^ t < n ∧ n < 32 * 2 ^ t) := by
  obtain ⟨t, h1, h2⟩ := q60 n h
  exact ⟨t, by omega⟩

theorem q40 (n : ℕ) : q8 n ↔ IsR n := by
  constructor
  · intro h
    have h1 := h.1
    by_cases hn : n ≤ 15
    · interval_cases n
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨0, Or.inl (by norm_num)⟩))
      · exact absurd h (q4 5 (by norm_num))
      · exact Or.inr (Or.inr (Or.inr ⟨0, Or.inr (by norm_num)⟩))
      · exact absurd h (q4 7 (by norm_num))
      · exact Or.inr (Or.inr (Or.inr ⟨1, Or.inl (by norm_num)⟩))
      · exact absurd h (q4 9 (by norm_num))
      · exact absurd h (q4 10 (by norm_num))
      · exact absurd h (q4 11 (by norm_num))
      · exact Or.inr (Or.inr (Or.inr ⟨1, Or.inr (by norm_num)⟩))
      · exact absurd h (q4 13 (by norm_num))
      · exact absurd h (q4 14 (by norm_num))
      · exact absurd h (q4 15 (by norm_num))
    · obtain ⟨t, ht⟩ := q61 n (by omega)
      rcases ht with rfl | ⟨a, b⟩ | rfl | ⟨a, b⟩
      · exact Or.inr (Or.inr (Or.inr ⟨t + 2, Or.inl (by ring)⟩))
      · exact absurd h (q46 t n a b)
      · exact Or.inr (Or.inr (Or.inr ⟨t + 2, Or.inr (by ring)⟩))
      · exact absurd h (q45 t n a b)
  · intro h
    rcases h with rfl | rfl | rfl | ⟨t, rfl | rfl⟩
    · exact q7 1 (by norm_num)
    · exact q7 2 (by norm_num)
    · exact q7 3 (by norm_num)
    · rcases t with _ | _ | s
      · exact q7 _ (by norm_num)
      · exact q7 _ (by norm_num)
      · have : 4 * 2 ^ (s + 2) = 16 * 2 ^ s := by ring
        rw [this]
        exact q59 s
    · rcases t with _ | _ | s
      · exact q7 _ (by norm_num)
      · exact q7 _ (by norm_num)
      · have : 6 * 2 ^ (s + 2) = 24 * 2 ^ s := by ring
        rw [this]
        exact q58 s


theorem q57 (p : ℕ) : OMA.S_oeis_a247284.nextPrime p = nextPrime p := by
  have hne : ({q | q.Prime ∧ p < q} : Set ℕ).Nonempty :=
    ⟨nextPrime p, q11 p, q20 p⟩
  have hmem : sInf {q | q.Prime ∧ p < q} ∈ ({q | q.Prime ∧ p < q} : Set ℕ) := Nat.sInf_mem hne
  unfold OMA.S_oeis_a247284.nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨q11 p, q20 p⟩
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨Nat.succ_le_of_lt hmem.2, hmem.1⟩

theorem q55 (n : ℕ) : OMA.S_oeis_a247284.f n = f n := by
  have h : OMA.S_oeis_a247284.nextPrime = nextPrime := funext q57
  unfold OMA.S_oeis_a247284.f OMA.S_oeis_a247284.A003961 f
  rw [h, q21]

theorem q52 (k : ℕ) : OMA.S_oeis_a247284.IsRecordPos k ↔ q8 k := by
  unfold OMA.S_oeis_a247284.IsRecordPos q8
  simp only [q55]

def r (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3
  else if i % 2 = 1 then 4 * 2 ^ ((i - 3) / 2) else 6 * 2 ^ ((i - 4) / 2)

theorem q16 (t : ℕ) : r (3 + 2 * t) = 4 * 2 ^ t := by
  unfold r
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2
  omega

theorem q10 (t : ℕ) : r (4 + 2 * t) = 6 * 2 ^ t := by
  unfold r
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 2
  omega

theorem q32 (i : ℕ) (hi : 3 ≤ i) : ∃ t, i = 3 + 2 * t ∨ i = 4 + 2 * t := by
  rcases Nat.even_or_odd (i - 3) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, Or.inl (by omega)⟩
  · exact ⟨t, Or.inr (by omega)⟩

theorem q35 : StrictMono r := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.lt_or_ge i 3 with h | h
  · interval_cases i <;> decide
  · obtain ⟨t, rfl | rfl⟩ := q32 i h
    · rw [q16, show 3 + 2 * t + 1 = 4 + 2 * t by omega, q10]
      have := Nat.two_pow_pos t
      omega
    · rw [q10, show 4 + 2 * t + 1 = 3 + 2 * (t + 1) by omega, q16, pow_succ]
      have := Nat.two_pow_pos t
      omega

theorem q44 (p : ℕ → Prop) (g : ℕ → ℕ) (hg : StrictMono g)
    (hp : ∀ k, p k ↔ k ∈ Set.range g) (i : ℕ) : Nat.nth p i = g i := by
  have hinf : (Set.ofPred p).Infinite := by
    have : Set.range g ⊆ Set.ofPred p := by
      rintro _ ⟨j, rfl⟩
      exact (hp _).2 ⟨j, rfl⟩
    exact Set.Infinite.mono this (Set.infinite_range_of_injective hg.injective)
  have h := Nat.nth_comp_of_strictMono (p := p) (n := i) hg
    (fun k hk => (hp k).1 hk) (fun hf => absurd hf hinf)
  rw [← h]
  have : (fun j => p (g j)) = fun _ => True := by
    funext j
    simp only [eq_iff_iff, iff_true]
    exact (hp _).2 ⟨j, rfl⟩
  rw [this, Nat.nth_true]

theorem q43 (k : ℕ) : OMA.S_oeis_a247284.IsRecordPos k ↔ k ∈ Set.range r := by
  rw [q52, q40]
  constructor
  · rintro (rfl | rfl | rfl | ⟨t, rfl | rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3 + 2 * t, q16 t⟩
    · exact ⟨4 + 2 * t, q10 t⟩
  · rintro ⟨i, rfl⟩
    rcases Nat.lt_or_ge i 3 with h | h
    · interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨t, rfl | rfl⟩ := q32 i h
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inl (q16 t)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inr (q10 t)⟩))

theorem q34 (i : ℕ) : OMA.S_oeis_a247284.recPos i = r i := by
  unfold OMA.S_oeis_a247284.recPos
  exact q44 _ r q35 q43 i

theorem q54 (i : ℕ) :
    OMA.S_oeis_a247284.HasGap i ↔ i ∈ Set.range (fun j : ℕ => j + 3) := by
  unfold OMA.S_oeis_a247284.HasGap
  rw [q34, q34]
  constructor
  · intro h
    by_cases hi : 3 ≤ i
    · exact ⟨i - 3, by show i - 3 + 3 = i; omega⟩
    · exfalso
      have hi' : i < 3 := by omega
      interval_cases i <;> revert h <;> decide
  · rintro ⟨j, rfl⟩
    show r (j + 3) + 1 < r (j + 3 + 1)
    obtain ⟨t, h | h⟩ := q32 (j + 3) (by omega)
    · rw [h, q16, show 3 + 2 * t + 1 = 4 + 2 * t by omega, q10]
      have := Nat.two_pow_pos t
      omega
    · rw [h, q10, show 4 + 2 * t + 1 = 3 + 2 * (t + 1) by omega, q16, pow_succ]
      have := Nat.two_pow_pos t
      omega

theorem q53 (m : ℕ) : Nat.nth OMA.S_oeis_a247284.HasGap m = m + 3 :=
  q44 _ (fun j : ℕ => j + 3) (fun _ _ h => Nat.add_lt_add_right h 3) q54 m

theorem q66 (n lo hi : ℕ) (hn : 1 ≤ n) (hlo : r (n + 2) = lo) (hhi : r (n + 3) = hi) :
    OMA.S_oeis_a247284.a n = (Finset.Ioo lo hi).sup f := by
  have hf : OMA.S_oeis_a247284.f = f := funext q55
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hlo hhi
  unfold OMA.S_oeis_a247284.a
  simp only [q53, q34, hf, Nat.add_sub_cancel]

theorem q68 (lo hi c : ℕ) (h1 : lo < c) (h2 : c < hi)
    (h : ∀ m, lo < m → m < hi → q0 m ≤ q0 c) : (Finset.Ioo lo hi).sup f = f c := by
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_Ioo] at hm
    exact (q67 m c).2 (h m hm.1 hm.2)
  · exact Finset.le_sup (f := f) (Finset.mem_Ioo.2 ⟨h1, h2⟩)

theorem q39 (n lo hi c : ℕ) (hn : 1 ≤ n) (hlo : r (n + 2) = lo) (hhi : r (n + 3) = hi)
    (h1 : lo < c) (h2 : c < hi) (h : ∀ m, lo < m → m < hi → q0 m ≤ q0 c) :
    2 * OMA.S_oeis_a247284.a n = q0 c + 1 := by
  rw [q66 n lo hi hn hlo hhi, q68 lo hi c h1 h2 h]
  have := q17 c
  unfold f
  omega

theorem q56 : OMA.S_oeis_a247284.a 1 = 4 ∧ OMA.S_oeis_a247284.a 2 = 6 ∧
    OMA.S_oeis_a247284.a 3 = 13 ∧ OMA.S_oeis_a247284.a 4 = 18 := by
  obtain ⟨s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := shift_small
  have e1 := q39 1 4 6 5 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m a b => by interval_cases m; omega)
  have e2 := q39 2 6 8 7 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m a b => by interval_cases m; omega)
  have e3 := q39 3 8 12 9 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m a b => by interval_cases m <;> omega)
  have e4 := q39 4 12 16 15 (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
    (fun m a b => by interval_cases m <;> omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem H_A (t : ℕ) : 2 * OMA.S_oeis_a247284.a (5 + 2 * t) = 75 * 3 ^ t + 1 := by
  have hp := Nat.two_pow_pos t
  have e := q39 (5 + 2 * t) (16 * 2 ^ t) (24 * 2 ^ t) (18 * 2 ^ t) (by omega)
    (by rw [show 5 + 2 * t + 2 = 3 + 2 * (t + 2) by omega, q16]; ring)
    (by rw [show 5 + 2 * t + 3 = 4 + 2 * (t + 2) by omega, q10]; ring)
    (by omega) (by omega)
    (fun m a b => by rw [q25]; exact q27 t m a b)
  rw [e, q25]

theorem H_B (t : ℕ) : 2 * OMA.S_oeis_a247284.a (6 + 2 * t) = 125 * 3 ^ t + 1 := by
  have hp := Nat.two_pow_pos t
  have e := q39 (6 + 2 * t) (24 * 2 ^ t) (32 * 2 ^ t) (27 * 2 ^ t) (by omega)
    (by rw [show 6 + 2 * t + 2 = 4 + 2 * (t + 2) by omega, q10]; ring)
    (by rw [show 6 + 2 * t + 3 = 3 + 2 * (t + 3) by omega, q16]; ring)
    (by omega) (by omega)
    (fun m a b => by rw [q24]; exact q33 t m a b)
  rw [e, q24]

theorem q64 (n : ℕ) (hn : 7 < n) :
    (OMA.S_oeis_a247284.a n : ℤ) = OMA.S_oeis_a247284.a (n - 1)
      + 3 * OMA.S_oeis_a247284.a (n - 2) - 3 * OMA.S_oeis_a247284.a (n - 3) := by
  rcases Nat.even_or_odd n with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨s, rfl⟩ : ∃ s, u = s + 4 := ⟨u - 4, by omega⟩
    subst hu
    have e0 := H_B (s + 1)
    have e1 := H_A (s + 1)
    have e2 := H_B s
    have e3 := H_A s
    rw [show s + 4 + (s + 4) - 1 = 5 + 2 * (s + 1) by omega,
      show s + 4 + (s + 4) - 2 = 6 + 2 * s by omega,
      show s + 4 + (s + 4) - 3 = 5 + 2 * s by omega,
      show s + 4 + (s + 4) = 6 + 2 * (s + 1) by omega]
    rw [pow_succ] at e0 e1
    generalize 3 ^ s = x at e0 e1 e2 e3
    omega
  · obtain ⟨s, rfl⟩ : ∃ s, u = s + 4 := ⟨u - 4, by omega⟩
    subst hu
    have e0 := H_A (s + 2)
    have e1 := H_B (s + 1)
    have e2 := H_A (s + 1)
    have e3 := H_B s
    rw [show 2 * (s + 4) + 1 - 1 = 6 + 2 * (s + 1) by omega,
      show 2 * (s + 4) + 1 - 2 = 5 + 2 * (s + 1) by omega,
      show 2 * (s + 4) + 1 - 3 = 6 + 2 * s by omega,
      show 2 * (s + 4) + 1 = 5 + 2 * (s + 2) by omega]
    rw [pow_succ, pow_succ] at e0
    rw [pow_succ] at e1 e2
    generalize 3 ^ s = x at e0 e1 e2 e3
    omega

theorem H_main :
    (∀ n : ℕ, 7 < n →
      (OMA.S_oeis_a247284.a n : ℤ) = OMA.S_oeis_a247284.a (n - 1)
        + 3 * OMA.S_oeis_a247284.a (n - 2) - 3 * OMA.S_oeis_a247284.a (n - 3)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a247284.a n : ℚ)) *
        ((PowerSeries.X - 1) * (3 * PowerSeries.X ^ 2 - 1)) =
      PowerSeries.X * (-10 * PowerSeries.X ^ 6 + 10 * PowerSeries.X ^ 5 - PowerSeries.X ^ 4
        - PowerSeries.X ^ 3 - 5 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 4) := by
  refine ⟨q64, ?_⟩
  have hR : (PowerSeries.X : PowerSeries ℚ) * (-10 * PowerSeries.X ^ 6 + 10 * PowerSeries.X ^ 5
      - PowerSeries.X ^ 4 - PowerSeries.X ^ 3 - 5 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 4)
      = PowerSeries.C (10 : ℚ) * PowerSeries.X ^ 6 - PowerSeries.C (10 : ℚ) * PowerSeries.X ^ 7
        - PowerSeries.X ^ 5 - PowerSeries.X ^ 4 - PowerSeries.C (5 : ℚ) * PowerSeries.X ^ 3
        + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 1 := by
    simp only [map_ofNat]
    ring
  have hL : ∀ p : PowerSeries ℚ, p * ((PowerSeries.X - 1) * (3 * PowerSeries.X ^ 2 - 1))
      = PowerSeries.C (3 : ℚ) * (p * PowerSeries.X ^ 3) - PowerSeries.C (3 : ℚ) * (p * PowerSeries.X ^ 2)
        - p * PowerSeries.X ^ 1 + p := by
    intro p
    simp only [map_ofNat]
    ring
  rw [hR, hL]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
  rcases Nat.lt_or_ge n 8 with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := q56
    have h5 : OMA.S_oeis_a247284.a 5 = 38 := by
      have := H_A 0
      norm_num at this
      omega
    have h6 : OMA.S_oeis_a247284.a 6 = 63 := by
      have := H_B 0
      norm_num at this
      omega
    have h7 : OMA.S_oeis_a247284.a 7 = 113 := by
      have := H_A 1
      norm_num at this
      omega
    interval_cases n <;> simp [h1, h2, h3, h4, h5, h6, h7] <;> norm_num
  · have hr := q64 n (by omega)
    have hq : (OMA.S_oeis_a247284.a n : ℚ) = OMA.S_oeis_a247284.a (n - 1)
        + 3 * OMA.S_oeis_a247284.a (n - 2) - 3 * OMA.S_oeis_a247284.a (n - 3) := by
      exact_mod_cast hr
    simp only [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega,
      show 6 ≤ n by omega, show 7 ≤ n by omega, show n - 6 ≠ 0 by omega, show n - 7 ≠ 0 by omega,
      show n - 3 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega,
      show n ≠ 0 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega,
      if_true, if_false, sub_zero, add_zero]
    linarith

end OMA.P_a247284

theorem OMA.solution : type_of% @OMA.S_oeis_a247284.main := OMA.P_a247284.H_main
