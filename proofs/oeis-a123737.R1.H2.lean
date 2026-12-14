import OMAReductions.R_oeis_a123737_R1
-- oeis-a123737.R1.H2
-- Credit: @moopmopper

namespace OMA.P_oeis_a123737_R1

open OMA.S_oeis_a123737

/-- Pell numbers 0, 1, 2, 5, 12, 29, ... -/
def Pe : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * Pe (n + 1) + Pe n

/-- 1, 1, 3, 7, 17, 41, 99, ... (He k ^ 2 - 2 * Pe k ^ 2 = (-1) ^ k). -/
def He : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * He (n + 1) + He n

/-- rr j = floor (j * sqrt 2). -/
noncomputable def rr (j : ℕ) : ℕ := ⌊(j : ℝ) * Real.sqrt 2⌋₊

-- Basics (two-step induction)

theorem c_pair (k : ℕ) :
    (Pe (k + 1) = Pe k + He k ∧ He (k + 1) = He k + 2 * Pe k) ∧
    (Pe (k + 2) = Pe (k + 1) + He (k + 1) ∧ He (k + 2) = He (k + 1) + 2 * Pe (k + 1)) := by
  induction k with
  | zero => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
    have e1 : Pe (n + 3) = 2 * Pe (n + 2) + Pe (n + 1) := rfl
    have e2 : He (n + 3) = 2 * He (n + 2) + He (n + 1) := rfl
    have e4 : He (n + 2) = 2 * He (n + 1) + He n := rfl
    refine ⟨⟨b1, b2⟩, ?_, ?_⟩
    · show Pe (n + 3) = Pe (n + 2) + He (n + 2)
      omega
    · show He (n + 3) = He (n + 2) + 2 * Pe (n + 2)
      omega

theorem Pe_succ (k : ℕ) : Pe (k + 1) = Pe k + He k := (c_pair k).1.1

theorem He_succ (k : ℕ) : He (k + 1) = He k + 2 * Pe k := (c_pair k).1.2

theorem He_odd (k : ℕ) : He k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [He_succ]
    omega

-- q29 helper lemmas (prefix c_)

theorem c_He_pos (k : ℕ) : 1 ≤ He k := by
  have := He_odd k
  omega

theorem c_Pe_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ Pe k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Pe_succ]
  have := c_He_pos m
  omega

theorem c_Pe_le_He (k : ℕ) : Pe k ≤ He k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [Pe_succ, He_succ]
    omega

theorem c_Pe_mono : Monotone Pe := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Pe_succ]
  omega

theorem c_idx_He (l k : ℕ) (h : Pe l < He k) : l ≤ k := by
  by_contra hc
  have h1 : Pe (k + 1) ≤ Pe l := c_Pe_mono (by omega)
  rw [Pe_succ] at h1
  omega

theorem c_idx_Pe (l k : ℕ) (h : Pe l < Pe k) : l < k := by
  by_contra hc
  have h1 : Pe k ≤ Pe l := c_Pe_mono (by omega)
  omega

theorem c_pell (k : ℕ) : (He k : ℤ) ^ 2 - 2 * (Pe k : ℤ) ^ 2 = (-1) ^ k := by
  induction k with
  | zero => simp [He, Pe]
  | succ k ih =>
    rw [He_succ, Pe_succ, pow_succ (-1 : ℤ) k]
    push_cast
    linear_combination (-1 : ℤ) * ih

-- Pell descent: every solution of r^2 - 2 j^2 = 1 or -1 with j >= 1 is (He l, Pe l).
theorem c_descent (N : ℕ) : ∀ j r : ℕ, j ≤ N → 1 ≤ j →
    ((r : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 = 1 ∨ (r : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 = -1) →
    ∃ l, 1 ≤ l ∧ Pe l = j ∧ He l = r := by
  induction N with
  | zero =>
    intro j r hjN hj _
    exfalso
    omega
  | succ N ih =>
    intro j r hjN hj h
    have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hlo : -1 ≤ (r : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 := by
      rcases h with h | h <;> linarith
    have hhi : (r : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 ≤ 1 := by
      rcases h with h | h <;> linarith
    have hjj : (1 : ℤ) * 1 ≤ (j : ℤ) * j := mul_le_mul hj' hj' zero_le_one (by linarith)
    have h1 : j ≤ r := by
      by_contra hc
      have hc' : (r : ℤ) + 1 ≤ j := by omega
      nlinarith [mul_le_mul hc' hc' (by positivity) (by positivity)]
    have h2 : r < 2 * j := by
      by_contra hc
      have hc' : 2 * (j : ℤ) ≤ r := by omega
      nlinarith [mul_le_mul hc' hc' (by positivity) (by positivity)]
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · have hjr : (r : ℤ) = j := by exact_mod_cast h3.symm
      rw [hjr] at hlo
      have hj1 : (j : ℤ) ≤ 1 := by nlinarith
      have hj2 : j = 1 := by omega
      have e1 : Pe 1 = 1 := rfl
      have e2 : He 1 = 1 := rfl
      exact ⟨1, le_refl 1, by omega, by omega⟩
    · obtain ⟨a, b, hja, hrb⟩ : ∃ a b : ℕ, j = a + b ∧ r = b + 2 * a :=
        ⟨r - j, 2 * j - r, by omega, by omega⟩
      have hja' : (j : ℤ) = a + b := by exact_mod_cast hja
      have hrb' : (r : ℤ) = b + 2 * a := by exact_mod_cast hrb
      rw [hja', hrb'] at h
      have h' : (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2 = 1 ∨ (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2 = -1 := by
        rcases h with h | h
        · right
          linear_combination (-1 : ℤ) * h
        · left
          linear_combination (-1 : ℤ) * h
      obtain ⟨l, _, hPl, hHl⟩ := ih a b (by omega) (by omega) h'
      refine ⟨l + 1, by omega, ?_, ?_⟩
      · rw [Pe_succ]
        omega
      · rw [He_succ]
        omega

-- Real quantities: u k = (sqrt 2 - 1) ^ k, delta k = sqrt 2 * u k.

theorem c_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem c_lo : (7 : ℝ) / 5 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem c_hi : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem c_conj (k : ℕ) : (He k : ℝ) - Pe k * Real.sqrt 2 = (1 - Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp [He, Pe]
  | succ k ih =>
    rw [He_succ, Pe_succ, pow_succ (1 - Real.sqrt 2) k]
    push_cast
    linear_combination (1 - Real.sqrt 2) * ih - (Pe k : ℝ) * c_sq

theorem c_plus (k : ℕ) : (He k : ℝ) + Pe k * Real.sqrt 2 = (1 + Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp [He, Pe]
  | succ k ih =>
    rw [He_succ, Pe_succ, pow_succ (1 + Real.sqrt 2) k]
    push_cast
    linear_combination (1 + Real.sqrt 2) * ih - (Pe k : ℝ) * c_sq

theorem c_UW (k : ℕ) : (Real.sqrt 2 - 1) ^ k * ((He k : ℝ) + Pe k * Real.sqrt 2) = 1 := by
  rw [c_plus, ← mul_pow]
  have h : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by
    linear_combination c_sq
  rw [h, one_pow]

theorem c_conj_even (k : ℕ) (hk : Even k) :
    (He k : ℝ) - Pe k * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ k := by
  rw [c_conj, show (1 : ℝ) - Real.sqrt 2 = -(Real.sqrt 2 - 1) by ring, hk.neg_pow]

theorem c_conj_odd (k : ℕ) (hk : Odd k) :
    (He k : ℝ) - Pe k * Real.sqrt 2 = -(Real.sqrt 2 - 1) ^ k := by
  rw [c_conj, show (1 : ℝ) - Real.sqrt 2 = -(Real.sqrt 2 - 1) by ring, hk.neg_pow]

theorem c_t (k : ℕ) (hk : 1 ≤ k) :
    0 < (Real.sqrt 2 - 1) ^ k ∧ (Real.sqrt 2 - 1) ^ k ≤ Real.sqrt 2 - 1 := by
  have hlo := c_lo
  have hhi := c_hi
  exact ⟨pow_pos (by linarith) k, pow_le_of_le_one (by linarith) (by linarith) (by omega)⟩

theorem c_D0 (k : ℕ) : 0 < Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
  have hlo := c_lo
  exact mul_pos (by linarith) (pow_pos (by linarith) k)

theorem c_Ps (k : ℕ) (hk : 1 ≤ k) : (He k : ℝ) - 1 < Pe k * Real.sqrt 2 := by
  have hhi := c_hi
  obtain ⟨hT0, hT1⟩ := c_t k hk
  rcases Nat.even_or_odd k with he | ho
  · have := c_conj_even k he
    linarith
  · have := c_conj_odd k ho
    linarith

theorem c_key_u (l k : ℕ) (hlk : l + 1 ≤ k) :
    Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k < (Real.sqrt 2 - 1) ^ l := by
  have hlo := c_lo
  have hhi := c_hi
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have ht0 : 0 < Real.sqrt 2 - 1 := by linarith
  have hml : (Real.sqrt 2 - 1) ^ m ≤ (Real.sqrt 2 - 1) ^ l :=
    pow_le_pow_of_le_one ht0.le (by linarith) (by omega)
  have hpos : 0 < (Real.sqrt 2 - 1) ^ m := pow_pos ht0 m
  have e : Real.sqrt 2 * (Real.sqrt 2 - 1) ^ (m + 1) =
      (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) ^ m := by
    rw [pow_succ (Real.sqrt 2 - 1) m]
    linear_combination (Real.sqrt 2 - 1) ^ m * c_sq
  rw [e]
  nlinarith [mul_pos ht0 hpos]

-- Floor facts

theorem c_rr_eq (j m : ℕ) (h1 : (m : ℝ) ≤ j * Real.sqrt 2)
    (h2 : (j : ℝ) * Real.sqrt 2 < m + 1) : rr j = m := by
  unfold rr
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩

theorem c_fl_le (j : ℕ) : (rr j : ℝ) ≤ j * Real.sqrt 2 := by
  unfold rr
  exact Nat.floor_le (by positivity)

theorem c_fl_lt (j : ℕ) : (j : ℝ) * Real.sqrt 2 < rr j + 1 := by
  unfold rr
  exact Nat.lt_floor_add_one _

theorem c_fl_strict (j : ℕ) (hj : 1 ≤ j) : (rr j : ℝ) < j * Real.sqrt 2 := by
  rcases (c_fl_le j).lt_or_eq with h | h
  · exact h
  · exfalso
    have hirr : Irrational ((j : ℝ) * Real.sqrt 2) :=
      irrational_sqrt_two.natCast_mul (by omega)
    exact hirr.ne_nat (rr j) h.symm

theorem c_N (j : ℕ) (hj : 1 ≤ j) : rr j ^ 2 < 2 * j ^ 2 := by
  have h := c_fl_strict j hj
  have h0 : (0 : ℝ) ≤ rr j := Nat.cast_nonneg _
  have e : ((j : ℝ) * Real.sqrt 2) * ((j : ℝ) * Real.sqrt 2) = 2 * (j : ℝ) ^ 2 := by
    linear_combination (j : ℝ) ^ 2 * c_sq
  have h3 : (rr j : ℝ) ^ 2 < 2 * (j : ℝ) ^ 2 := by
    nlinarith [mul_self_lt_mul_self h0 h]
  exact_mod_cast h3

theorem c_N' (j : ℕ) : 2 * j ^ 2 < (rr j + 1) ^ 2 := by
  have h := c_fl_lt j
  have h0 : (0 : ℝ) ≤ (j : ℝ) * Real.sqrt 2 := by positivity
  have e : ((j : ℝ) * Real.sqrt 2) * ((j : ℝ) * Real.sqrt 2) = 2 * (j : ℝ) ^ 2 := by
    linear_combination (j : ℝ) ^ 2 * c_sq
  have h3 : 2 * (j : ℝ) ^ 2 < ((rr j : ℝ) + 1) ^ 2 := by
    nlinarith [mul_self_lt_mul_self h0 h]
  exact_mod_cast h3

-- Lemma E: j * sqrt 2 - rr j > delta k.
theorem c_E (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < He k) (hc : j < Pe k ∨ Even k) :
    Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k < (j : ℝ) * Real.sqrt 2 - rr j := by
  have hs := c_sq
  have hr := c_fl_strict j hj
  have hN := c_N j hj
  have hD0 := c_D0 k
  obtain ⟨hT0, _⟩ := c_t k hk
  have hUW := c_UW k
  have hPs := c_Ps k hk
  have hjk' : j + 1 ≤ He k := hjk
  have hjH : (j : ℝ) + 1 ≤ He k := by exact_mod_cast hjk'
  rcases Nat.lt_or_ge (rr j ^ 2 + 1) (2 * j ^ 2) with h2 | h2
  · -- case N >= 2
    by_contra hcon
    have hle := not_lt.mp hcon
    have h2' : rr j ^ 2 + 2 ≤ 2 * j ^ 2 := by omega
    have hN2 : (rr j : ℝ) ^ 2 + 2 ≤ 2 * (j : ℝ) ^ 2 := by exact_mod_cast h2'
    have hprod : ((j : ℝ) * Real.sqrt 2 - rr j) * ((j : ℝ) * Real.sqrt 2 + rr j) =
        2 * (j : ℝ) ^ 2 - (rr j : ℝ) ^ 2 := by
      linear_combination (j : ℝ) ^ 2 * hs
    have hX0 : 0 ≤ (j : ℝ) * Real.sqrt 2 + rr j := by positivity
    have hjs : (j : ℝ) * Real.sqrt 2 ≤ ((He k : ℝ) - 1) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg 2)
    have hXle : (j : ℝ) * Real.sqrt 2 + rr j ≤ 2 * ((He k : ℝ) - 1) * Real.sqrt 2 := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hle hX0
    have h3 := mul_le_mul_of_nonneg_left hXle hD0.le
    have h4 : Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k * (2 * ((He k : ℝ) - 1) * Real.sqrt 2) =
        4 * ((He k : ℝ) - 1) * (Real.sqrt 2 - 1) ^ k := by
      linear_combination 2 * ((He k : ℝ) - 1) * (Real.sqrt 2 - 1) ^ k * hs
    have h5 : 4 * ((He k : ℝ) - 1) * (Real.sqrt 2 - 1) ^ k <
        2 * ((He k : ℝ) + Pe k * Real.sqrt 2) * (Real.sqrt 2 - 1) ^ k :=
      mul_lt_mul_of_pos_right (by linarith) hT0
    linarith
  · -- case N = 1: j = Pe l, rr j = He l with l odd
    have hN1 : rr j ^ 2 + 1 = 2 * j ^ 2 := by omega
    have hz' : (rr j : ℤ) ^ 2 + 1 = 2 * (j : ℤ) ^ 2 := by exact_mod_cast hN1
    have hz : (rr j : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 = -1 := by linarith
    obtain ⟨l, _, hPl, hHl⟩ := c_descent j j (rr j) le_rfl hj (Or.inr hz)
    have hpl := c_pell l
    rw [hPl, hHl] at hpl
    have hodd : Odd l := by
      rcases Nat.even_or_odd l with he | ho
      · rw [he.neg_one_pow] at hpl
        exfalso
        linarith
      · exact ho
    have hlk : l + 1 ≤ k := by
      have h1 : l ≤ k := c_idx_He l k (by omega)
      have h5 := Nat.odd_iff.mp hodd
      rcases hc with hc | hc
      · have := c_idx_Pe l k (by omega)
        omega
      · have := Nat.even_iff.mp hc
        omega
    have he : (j : ℝ) * Real.sqrt 2 - rr j = (Real.sqrt 2 - 1) ^ l := by
      have := c_conj_odd l hodd
      rw [hPl, hHl] at this
      linarith
    rw [he]
    exact c_key_u l k hlk

-- Lemma E': rr j + 1 - j * sqrt 2 > delta k.
theorem c_E' (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < He k) (hc : j < Pe k ∨ Odd k) :
    Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k < (rr j : ℝ) + 1 - j * Real.sqrt 2 := by
  have hs := c_sq
  have hhi := c_hi
  have hr := c_fl_strict j hj
  have hN := c_N' j
  have hD0 := c_D0 k
  obtain ⟨hT0, _⟩ := c_t k hk
  have hUW := c_UW k
  have hPs := c_Ps k hk
  have hjk' : j + 1 ≤ He k := hjk
  have hjH : (j : ℝ) + 1 ≤ He k := by exact_mod_cast hjk'
  rcases Nat.lt_or_ge (2 * j ^ 2 + 1) ((rr j + 1) ^ 2) with h2 | h2
  · -- case N' >= 2
    by_contra hcon
    have hle := not_lt.mp hcon
    have h2' : 2 * j ^ 2 + 2 ≤ (rr j + 1) ^ 2 := by omega
    have hN2 : 2 * (j : ℝ) ^ 2 + 2 ≤ ((rr j : ℝ) + 1) ^ 2 := by exact_mod_cast h2'
    have hprod : ((rr j : ℝ) + 1 - j * Real.sqrt 2) * ((rr j : ℝ) + 1 + j * Real.sqrt 2) =
        ((rr j : ℝ) + 1) ^ 2 - 2 * (j : ℝ) ^ 2 := by
      linear_combination (-(j : ℝ) ^ 2) * hs
    have hY0 : 0 ≤ (rr j : ℝ) + 1 + j * Real.sqrt 2 := by positivity
    have hjs : (j : ℝ) * Real.sqrt 2 ≤ ((He k : ℝ) - 1) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg 2)
    have hYle : (rr j : ℝ) + 1 + j * Real.sqrt 2 ≤ 2 * ((He k : ℝ) - 1) * Real.sqrt 2 + 1 := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hle hY0
    have h3 := mul_le_mul_of_nonneg_left hYle hD0.le
    have h4 : Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k * (2 * ((He k : ℝ) - 1) * Real.sqrt 2 + 1) =
        (4 * ((He k : ℝ) - 1) + Real.sqrt 2) * (Real.sqrt 2 - 1) ^ k := by
      linear_combination 2 * ((He k : ℝ) - 1) * (Real.sqrt 2 - 1) ^ k * hs
    have h5 : (4 * ((He k : ℝ) - 1) + Real.sqrt 2) * (Real.sqrt 2 - 1) ^ k <
        2 * ((He k : ℝ) + Pe k * Real.sqrt 2) * (Real.sqrt 2 - 1) ^ k :=
      mul_lt_mul_of_pos_right (by linarith) hT0
    linarith
  · -- case N' = 1: j = Pe l, rr j + 1 = He l with l even
    have hN1 : (rr j + 1) ^ 2 = 2 * j ^ 2 + 1 := by omega
    have hz' : ((rr j + 1 : ℕ) : ℤ) ^ 2 = 2 * (j : ℤ) ^ 2 + 1 := by exact_mod_cast hN1
    have hz : ((rr j + 1 : ℕ) : ℤ) ^ 2 - 2 * (j : ℤ) ^ 2 = 1 := by linarith
    obtain ⟨l, _, hPl, hHl⟩ := c_descent j j (rr j + 1) le_rfl hj (Or.inl hz)
    have hpl := c_pell l
    rw [hPl, hHl] at hpl
    have heven : Even l := by
      rcases Nat.even_or_odd l with he | ho
      · exact he
      · rw [ho.neg_one_pow] at hpl
        exfalso
        linarith
    have hlk : l + 1 ≤ k := by
      have h1 : l ≤ k := c_idx_He l k (by omega)
      have h5 := Nat.even_iff.mp heven
      rcases hc with hc | hc
      · have := c_idx_Pe l k (by omega)
        omega
      · have := Nat.odd_iff.mp hc
        omega
    have he : (rr j : ℝ) + 1 - j * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ l := by
      have := c_conj_even l heven
      rw [hPl, hHl] at this
      push_cast at this
      linarith
    rw [he]
    exact c_key_u l k hlk

-- Interface theorems

theorem rr_reflect (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < He k) :
    rr j + rr (He k - j) + 1 = 2 * Pe k := by
  have hs := c_sq
  have hD0 := c_D0 k
  have hA1 := c_fl_strict j hj
  have hA2 := c_fl_lt j
  have hB1 := c_fl_le (He k - j)
  have hB2 := c_fl_lt (He k - j)
  have hcast : ((He k - j : ℕ) : ℝ) = (He k : ℝ) - j := Nat.cast_sub hjk.le
  rw [hcast] at hB1 hB2
  have key : (rr j : ℝ) + rr (He k - j) < 2 * Pe k ∧
      2 * (Pe k : ℝ) < rr j + rr (He k - j) + 2 := by
    rcases Nat.even_or_odd k with he | ho
    · have hx : (He k : ℝ) * Real.sqrt 2 =
          2 * Pe k + Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
        linear_combination Real.sqrt 2 * c_conj_even k he + (Pe k : ℝ) * hs
      have hE := c_E k j hk hj hjk (Or.inr he)
      constructor <;> linarith
    · have hx : (He k : ℝ) * Real.sqrt 2 =
          2 * Pe k - Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
        linear_combination Real.sqrt 2 * c_conj_odd k ho + (Pe k : ℝ) * hs
      have hE := c_E' k j hk hj hjk (Or.inr ho)
      constructor <;> linarith
  have k1 : rr j + rr (He k - j) < 2 * Pe k := by exact_mod_cast key.1
  have k2 : 2 * Pe k < rr j + rr (He k - j) + 2 := by exact_mod_cast key.2
  omega

theorem rr_shift (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < Pe k) :
    rr (He k + j) = 2 * Pe k + rr j := by
  have hs := c_sq
  have hD0 := c_D0 k
  have hjH : j < He k := lt_of_lt_of_le hjk (c_Pe_le_He k)
  have hr1 := c_fl_le j
  have hr2 := c_fl_lt j
  rcases Nat.even_or_odd k with he | ho
  · have hx : (He k : ℝ) * Real.sqrt 2 = 2 * Pe k + Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
      linear_combination Real.sqrt 2 * c_conj_even k he + (Pe k : ℝ) * hs
    have hE := c_E' k j hk hj hjH (Or.inl hjk)
    apply c_rr_eq
    · push_cast
      linarith
    · push_cast
      linarith
  · have hx : (He k : ℝ) * Real.sqrt 2 = 2 * Pe k - Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
      linear_combination Real.sqrt 2 * c_conj_odd k ho + (Pe k : ℝ) * hs
    have hE := c_E k j hk hj hjH (Or.inl hjk)
    apply c_rr_eq
    · push_cast
      linarith
    · push_cast
      linarith

theorem rr_He (k : ℕ) (hk : 1 ≤ k) : rr (He k) + k % 2 = 2 * Pe k := by
  have hs := c_sq
  have hlo := c_lo
  have hD0 := c_D0 k
  obtain ⟨_, hT1⟩ := c_t k hk
  have hD1 : Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k < 1 := by
    have h := mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg 2)
    linarith
  have hP := c_Pe_pos k hk
  rcases Nat.even_or_odd k with he | ho
  · have hx : (He k : ℝ) * Real.sqrt 2 = 2 * Pe k + Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
      linear_combination Real.sqrt 2 * c_conj_even k he + (Pe k : ℝ) * hs
    have h1 : rr (He k) = 2 * Pe k := by
      apply c_rr_eq
      · push_cast
        linarith
      · push_cast
        linarith
    have h2 := Nat.even_iff.mp he
    omega
  · have hx : (He k : ℝ) * Real.sqrt 2 = 2 * Pe k - Real.sqrt 2 * (Real.sqrt 2 - 1) ^ k := by
      linear_combination Real.sqrt 2 * c_conj_odd k ho + (Pe k : ℝ) * hs
    obtain ⟨m, hm⟩ : ∃ m, 2 * Pe k = m + 1 := ⟨2 * Pe k - 1, by omega⟩
    have hm' : 2 * (Pe k : ℝ) = m + 1 := by exact_mod_cast hm
    have h1 : rr (He k) = m := by
      apply c_rr_eq
      · linarith
      · linarith
    have h2 := Nat.odd_iff.mp ho
    omega

-- Walk part (partial sums of the signs)

theorem w_Pe2 (n : ℕ) : Pe (n + 2) = 2 * Pe (n + 1) + Pe n := rfl

theorem w_He2 (n : ℕ) : He (n + 2) = 2 * He (n + 1) + He n := rfl

theorem w_basics (k : ℕ) : Pe (k + 1) = Pe k + He k ∧ He (k + 1) = He k + 2 * Pe k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : Pe (k + 1 + 1) = 2 * Pe (k + 1) + Pe k := w_Pe2 k
    have e2 : He (k + 1 + 1) = 2 * He (k + 1) + He k := w_He2 k
    constructor <;> omega

def w_S (s : ℕ → ℤ) (m : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 m, s j

def w_mm (k : ℕ) : ℕ := (He k - 1) / 2

noncomputable def w_sg (j : ℕ) : ℤ := (-1 : ℤ) ^ rr j

theorem w_S_zero (s : ℕ → ℤ) : w_S s 0 = 0 := by
  unfold w_S
  rw [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num), Finset.sum_empty]

theorem w_S_succ (s : ℕ → ℤ) (m : ℕ) : w_S s (m + 1) = w_S s m + s (m + 1) := by
  unfold w_S
  exact Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega) s

theorem w_He_one : He 1 = 1 := rfl

theorem w_He_two : He 2 = 3 := rfl

theorem w_He_mm (k : ℕ) : He k = 2 * w_mm k + 1 := by
  have h := He_odd k
  unfold w_mm
  omega

theorem w_mm_lt_Pe (a : ℕ) : w_mm a < Pe (a + 1) := by
  have h1 := Pe_succ a
  have h2 := w_He_mm a
  omega

theorem w_mm_rec (a b c : ℕ) (hb : b = a + 1) (hc : c = a + 2) : w_mm c = He b + w_mm a := by
  subst hb hc
  have h1 := w_He2 a
  have h2 := w_He_mm a
  have h3 := w_He_mm (a + 2)
  omega

theorem w_mm4 (a b c : ℕ) (hb : b = a + 2) (hc : c = a + 4) :
    w_mm c + w_mm a = 6 * w_mm b + 2 := by
  subst hb hc
  have h1 : He (a + 4) = 2 * He (a + 3) + He (a + 2) := w_He2 (a + 2)
  have h2 : He (a + 3) = 2 * He (a + 2) + He (a + 1) := w_He2 (a + 1)
  have h3 := w_He2 a
  have e0 := w_He_mm a
  have e2 := w_He_mm (a + 2)
  have e4 := w_He_mm (a + 4)
  omega

theorem w_refl_gen (s : ℕ → ℤ) (N : ℕ) (h : ∀ j, 1 ≤ j → j ≤ N → s (N + 1 - j) = -s j) :
    ∀ m, m ≤ N → w_S s (N - m) - w_S s m = w_S s N := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [w_S_zero]
  | succ m ih =>
    intro hm
    have e1 : N - m = N - (m + 1) + 1 := by omega
    have e2 := w_S_succ s (N - (m + 1))
    rw [← e1] at e2
    have e3 := h (m + 1) (by omega) hm
    have e4 : N + 1 - (m + 1) = N - m := by omega
    rw [e4] at e3
    have e5 := w_S_succ s m
    have e6 := ih (by omega)
    linarith

theorem w_refl (s : ℕ → ℤ) (N : ℕ) (h : ∀ j, 1 ≤ j → j ≤ N → s (N + 1 - j) = -s j)
    (m : ℕ) (hm : m ≤ N) : w_S s (N - m) = w_S s m := by
  have h1 := w_refl_gen s N h m hm
  have h2 := w_refl_gen s N h N le_rfl
  rw [Nat.sub_self, w_S_zero] at h2
  linarith

theorem w_refl_k (s : ℕ → ℤ) (F1 : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → s (He k - j) = -s j)
    (k : ℕ) (hk : 1 ≤ k) : ∀ m, m ≤ 2 * w_mm k → w_S s (2 * w_mm k - m) = w_S s m := by
  have hH := w_He_mm k
  have h : ∀ j, 1 ≤ j → j ≤ 2 * w_mm k → s (2 * w_mm k + 1 - j) = -s j := by
    intro j hj hjN
    rw [← hH]
    exact F1 k j hk hj (by omega)
  exact fun m hm => w_refl s (2 * w_mm k) h m hm

theorem w_S_He (s : ℕ → ℤ) (F1 : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → s (He k - j) = -s j)
    (F3 : ∀ k, 1 ≤ k → s (He k) = (-1) ^ k) (k : ℕ) (hk : 1 ≤ k) :
    w_S s (He k) = (-1) ^ k := by
  have hH := w_He_mm k
  have h0 := w_refl_k s F1 k hk (2 * w_mm k) le_rfl
  rw [Nat.sub_self, w_S_zero] at h0
  have h1 := w_S_succ s (2 * w_mm k)
  rw [← hH] at h1
  have h3 := F3 k hk
  linarith

theorem w_shift (s : ℕ → ℤ) (F1 : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → s (He k - j) = -s j)
    (F2 : ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → s (He k + j) = s j)
    (F3 : ∀ k, 1 ≤ k → s (He k) = (-1) ^ k) (a b : ℕ) (hb : b = a + 1) :
    ∀ j, j ≤ w_mm a → w_S s (He b + j) = (-1) ^ b + w_S s j := by
  subst hb
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, w_S_He s F1 F3 (a + 1) (by omega), w_S_zero, add_zero]
  | succ j ih =>
    intro hj
    have hP := w_mm_lt_Pe a
    have e1 : w_S s (He (a + 1) + (j + 1)) =
        w_S s (He (a + 1) + j) + s (He (a + 1) + (j + 1)) := w_S_succ s (He (a + 1) + j)
    have e2 := F2 (a + 1) (j + 1) (by omega) (by omega) (by omega)
    have e3 := ih (by omega)
    have e4 := w_S_succ s j
    linarith

theorem w_step (s : ℕ → ℤ) (al hh ga : ℕ) (sg ta loa hia lob hib tc loc hic : ℤ)
    (hga : ga = hh + al)
    (hrefl : ∀ m, m ≤ 2 * ga → w_S s (2 * ga - m) = w_S s m)
    (hsh : ∀ j, j ≤ al → w_S s (hh + j) = sg + w_S s j)
    (ha1 : w_S s al = ta)
    (ha2 : ∀ m, m ≤ 2 * al → loa ≤ w_S s m ∧ w_S s m ≤ hia)
    (ha3 : ∀ m, m < al → w_S s m ≠ ta)
    (hb2 : ∀ m, m < hh → lob ≤ w_S s m ∧ w_S s m ≤ hib)
    (htc : sg + ta = tc) (c1 : tc < lob ∨ hib < tc)
    (c2 : loc ≤ lob) (c3 : loc ≤ sg + loa) (c4 : hib ≤ hic) (c5 : sg + hia ≤ hic) :
    w_S s ga = tc ∧ (∀ m, m ≤ 2 * ga → loc ≤ w_S s m ∧ w_S s m ≤ hic) ∧
      (∀ m, m < ga → w_S s m ≠ tc) := by
  have low : ∀ m, m ≤ ga → loc ≤ w_S s m ∧ w_S s m ≤ hic := by
    intro m hm
    by_cases h : m < hh
    · obtain ⟨h1, h2⟩ := hb2 m h
      exact ⟨le_trans c2 h1, le_trans h2 c4⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = hh + j := ⟨m - hh, by omega⟩
      rw [hsh j (by omega)]
      obtain ⟨h1, h2⟩ := ha2 j (by omega)
      constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hga, hsh al le_rfl, ha1, htc]
  · intro m hm
    by_cases h : m ≤ ga
    · exact low m h
    · rw [← hrefl m hm]
      exact low (2 * ga - m) (by omega)
  · intro m hm he
    by_cases h : m < hh
    · obtain ⟨h1, h2⟩ := hb2 m h
      rcases c1 with c1 | c1 <;> linarith
    · obtain ⟨j, rfl⟩ : ∃ j, m = hh + j := ⟨m - hh, by omega⟩
      rw [hsh j (by omega)] at he
      exact ha3 j (by omega) (by linarith)

theorem w_main (s : ℕ → ℤ)
    (F1 : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → s (He k - j) = -s j)
    (F2 : ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → s (He k + j) = s j)
    (F3 : ∀ k, 1 ≤ k → s (He k) = (-1) ^ k) (n : ℕ) :
    (w_S s (w_mm (2 * n + 1)) = (n : ℤ) ∧
      (∀ m, m ≤ 2 * w_mm (2 * n + 1) → -(n : ℤ) ≤ w_S s m ∧ w_S s m ≤ (n : ℤ)) ∧
      (∀ m, m < w_mm (2 * n + 1) → w_S s m ≠ (n : ℤ))) ∧
    (w_S s (w_mm (2 * n + 2)) = -((n : ℤ) + 1) ∧
      (∀ m, m ≤ 2 * w_mm (2 * n + 2) → -((n : ℤ) + 1) ≤ w_S s m ∧ w_S s m ≤ (n : ℤ)) ∧
      (∀ m, m < w_mm (2 * n + 2) → w_S s m ≠ -((n : ℤ) + 1))) := by
  induction n with
  | zero =>
    have m1 : w_mm (2 * 0 + 1) = 0 := by decide
    have m2 : w_mm (2 * 0 + 2) = 1 := by decide
    have hs1 : s 1 = -1 := by
      have h := F3 1 le_rfl
      rw [w_He_one, pow_one] at h
      exact h
    have hs2 : s 2 = 1 := by
      have h := F1 2 1 (by norm_num) le_rfl (by decide)
      rw [w_He_two] at h
      have h' : s 2 = -s 1 := h
      linarith
    have S0 : w_S s 0 = 0 := w_S_zero s
    have S1 : w_S s 1 = -1 := by
      have h : w_S s 1 = w_S s 0 + s 1 := w_S_succ s 0
      linarith
    have S2 : w_S s 2 = 0 := by
      have h : w_S s 2 = w_S s 1 + s 2 := w_S_succ s 1
      linarith
    rw [m1, m2]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp [S0]
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [S0]
    · intro m hm
      omega
    · simp [S1]
    · intro m hm
      have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm3 with rfl | rfl | rfl
      · norm_num [S0]
      · norm_num [S1]
      · norm_num [S2]
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      norm_num [S0]
  | succ n ih =>
    obtain ⟨⟨oa, ob, oc⟩, ⟨ea, eb, ec⟩⟩ := ih
    have hO : w_S s (w_mm (2 * (n + 1) + 1)) = ((n + 1 : ℕ) : ℤ) ∧
        (∀ m, m ≤ 2 * w_mm (2 * (n + 1) + 1) →
          -((n + 1 : ℕ) : ℤ) ≤ w_S s m ∧ w_S s m ≤ ((n + 1 : ℕ) : ℤ)) ∧
        (∀ m, m < w_mm (2 * (n + 1) + 1) → w_S s m ≠ ((n + 1 : ℕ) : ℤ)) := by
      have hsg : (-1 : ℤ) ^ (2 * n + 2) = 1 := Even.neg_one_pow ⟨n + 1, by omega⟩
      have hH := w_He_mm (2 * n + 2)
      refine w_step s (w_mm (2 * n + 1)) (He (2 * n + 2)) (w_mm (2 * (n + 1) + 1))
        ((-1 : ℤ) ^ (2 * n + 2)) (n : ℤ) (-(n : ℤ)) (n : ℤ) (-((n : ℤ) + 1)) (n : ℤ)
        ((n + 1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        (w_mm_rec (2 * n + 1) (2 * n + 2) (2 * (n + 1) + 1) (by omega) (by omega))
        (w_refl_k s F1 (2 * (n + 1) + 1) (by omega))
        (w_shift s F1 F2 F3 (2 * n + 1) (2 * n + 2) (by omega))
        oa ob oc ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro m hm
        exact eb m (by omega)
      · rw [hsg]
        omega
      · omega
      · omega
      · rw [hsg]
        omega
      · omega
      · rw [hsg]
        omega
    have hE : w_S s (w_mm (2 * (n + 1) + 2)) = -(((n + 1 : ℕ) : ℤ) + 1) ∧
        (∀ m, m ≤ 2 * w_mm (2 * (n + 1) + 2) →
          -(((n + 1 : ℕ) : ℤ) + 1) ≤ w_S s m ∧ w_S s m ≤ ((n + 1 : ℕ) : ℤ)) ∧
        (∀ m, m < w_mm (2 * (n + 1) + 2) → w_S s m ≠ -(((n + 1 : ℕ) : ℤ) + 1)) := by
      have hsg : (-1 : ℤ) ^ (2 * (n + 1) + 1) = -1 := Odd.neg_one_pow ⟨n + 1, rfl⟩
      have hH := w_He_mm (2 * (n + 1) + 1)
      refine w_step s (w_mm (2 * n + 2)) (He (2 * (n + 1) + 1)) (w_mm (2 * (n + 1) + 2))
        ((-1 : ℤ) ^ (2 * (n + 1) + 1)) (-((n : ℤ) + 1)) (-((n : ℤ) + 1)) (n : ℤ)
        (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        (-(((n + 1 : ℕ) : ℤ) + 1)) (-(((n + 1 : ℕ) : ℤ) + 1)) ((n + 1 : ℕ) : ℤ)
        (w_mm_rec (2 * n + 2) (2 * (n + 1) + 1) (2 * (n + 1) + 2) (by omega) (by omega))
        (w_refl_k s F1 (2 * (n + 1) + 2) (by omega))
        (w_shift s F1 F2 F3 (2 * n + 2) (2 * (n + 1) + 1) (by omega))
        ea eb ec ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro m hm
        exact hO.2.1 m (by omega)
      · rw [hsg]
        omega
      · omega
      · omega
      · rw [hsg]
        omega
      · omega
      · rw [hsg]
        omega
    exact ⟨hO, hE⟩

theorem w_negpow (a b : ℕ) (h : (a + b) % 2 = 1) : (-1 : ℤ) ^ a = -(-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exfalso
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    omega
  · rw [Even.neg_one_pow ha, Odd.neg_one_pow hb, neg_neg]
  · rw [Odd.neg_one_pow ha, Even.neg_one_pow hb]
  · exfalso
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    omega

theorem w_pospow (a b : ℕ) (h : (a + b) % 2 = 0) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [Even.neg_one_pow ha, Even.neg_one_pow hb]
  · exfalso
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    omega
  · exfalso
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    omega
  · rw [Odd.neg_one_pow ha, Odd.neg_one_pow hb]

theorem w_F1 (hR : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → rr j + rr (He k - j) + 1 = 2 * Pe k) :
    ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → w_sg (He k - j) = -w_sg j := by
  intro k j hk hj hjk
  have h := hR k j hk hj hjk
  unfold w_sg
  exact w_negpow (rr (He k - j)) (rr j) (by omega)

theorem w_F2 (hS : ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → rr (He k + j) = 2 * Pe k + rr j) :
    ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → w_sg (He k + j) = w_sg j := by
  intro k j hk hj hjk
  unfold w_sg
  rw [hS k j hk hj hjk, pow_add, Even.neg_one_pow (even_two_mul (Pe k)), one_mul]

theorem w_F3 (hH : ∀ k, 1 ≤ k → rr (He k) + k % 2 = 2 * Pe k) :
    ∀ k, 1 ≤ k → w_sg (He k) = (-1) ^ k := by
  intro k hk
  have h := hH k hk
  unfold w_sg
  exact w_pospow (rr (He k)) k (by omega)

theorem w_a_eq (m : ℕ) : a m = w_S w_sg m := rfl

theorem w_A001652 (n : ℕ) :
    A001652 n = ((w_mm (2 * n + 1) : ℕ) : ℤ) ∧
      A001652 (n + 1) = ((w_mm (2 * (n + 1) + 1) : ℕ) : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have e : A001652 (n + 1 + 1) = 6 * A001652 (n + 1) - A001652 n + 2 := rfl
    have m4 := w_mm4 (2 * n + 1) (2 * (n + 1) + 1) (2 * (n + 1 + 1) + 1) (by omega) (by omega)
    omega

theorem w_A001108 (n : ℕ) :
    A001108 n = ((w_mm (2 * n) : ℕ) : ℤ) ∧
      A001108 (n + 1) = ((w_mm (2 * (n + 1)) : ℕ) : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have e : A001108 (n + 1 + 1) = 6 * A001108 (n + 1) - A001108 n + 2 := rfl
    have m4 := w_mm4 (2 * n) (2 * (n + 1)) (2 * (n + 1 + 1)) (by omega) (by omega)
    omega

theorem final_H1
    (hR : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → rr j + rr (He k - j) + 1 = 2 * Pe k)
    (hS : ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → rr (He k + j) = 2 * Pe k + rr j)
    (hH : ∀ k, 1 ≤ k → rr (He k) + k % 2 = 2 * Pe k) : OMA.R_oeis_a123737_R1.H1 := by
  intro n hn
  obtain ⟨ea, -, ec⟩ := (w_main w_sg (w_F1 hR) (w_F2 hS) (w_F3 hH) n).1
  have hA : (A001652 n).toNat = w_mm (2 * n + 1) := by
    have h := (w_A001652 n).1
    omega
  rw [hA]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have h0 : w_mm (2 * n + 1) = 0 := by omega
    rw [h0, w_S_zero] at ea
    omega
  · have e := w_a_eq (w_mm (2 * n + 1))
    omega
  · intro m hm
    obtain ⟨_, hm2⟩ := hm
    by_contra h
    have e := w_a_eq m
    exact ec m (by omega) (by omega)

theorem final_H2
    (hR : ∀ k j, 1 ≤ k → 1 ≤ j → j < He k → rr j + rr (He k - j) + 1 = 2 * Pe k)
    (hS : ∀ k j, 1 ≤ k → 1 ≤ j → j < Pe k → rr (He k + j) = 2 * Pe k + rr j)
    (hH : ∀ k, 1 ≤ k → rr (He k) + k % 2 = 2 * Pe k) : OMA.R_oeis_a123737_R1.H2 := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ea, -, ec⟩ := (w_main w_sg (w_F1 hR) (w_F2 hS) (w_F3 hH) n).2
  have hA : (A001108 (n + 1)).toNat = w_mm (2 * n + 2) := by
    have h := (w_A001108 n).2
    have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h2] at h
    omega
  rw [hA]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have h0 : w_mm (2 * n + 2) = 0 := by omega
    rw [h0, w_S_zero] at ea
    omega
  · have e := w_a_eq (w_mm (2 * n + 2))
    omega
  · intro m hm
    obtain ⟨_, hm2⟩ := hm
    by_contra h
    have e := w_a_eq m
    exact ec m (by omega) (by omega)

end OMA.P_oeis_a123737_R1

theorem OMA.solution : OMA.R_oeis_a123737_R1.H2 :=
  OMA.P_oeis_a123737_R1.final_H2 OMA.P_oeis_a123737_R1.rr_reflect
    OMA.P_oeis_a123737_R1.rr_shift OMA.P_oeis_a123737_R1.rr_He
