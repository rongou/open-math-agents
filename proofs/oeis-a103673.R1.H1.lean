import OMAReductions.R_oeis_a103673_R1

namespace A103673H1

theorem infix_of : ∀ k N : ℕ, N / 2 ^ k % 128 = 120 →
    (Nat.digits 2 120).IsInfix (Nat.digits 2 N) := by
  intro k
  induction k with
  | zero =>
    intro N h
    rw [pow_zero, Nat.div_one] at h
    have hl : (Nat.digits 2 120).length = 7 := by norm_num
    have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
    have hN : N = 120 + 2 ^ (Nat.digits 2 120).length * (N / 128) := by
      rw [hl, h7]
      omega
    rw [hN, ← Nat.digits_append_digits (by norm_num)]
    exact (List.prefix_append _ _).isInfix
  | succ k ih =>
    intro N h
    have hpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.zero_div, Nat.zero_mod] at h
        omega
      · exact h0
    have h2 : N / 2 / 2 ^ k % 128 = 120 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h
    rw [Nat.digits_def' (by norm_num) hpos]
    exact (ih (N / 2) h2).trans (List.suffix_cons _ _).isInfix

def findK (N : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | k, fuel + 1 => N / 2 ^ k % 128 == 120 || findK N (k + 1) fuel

theorem findK_sound (N : ℕ) : ∀ fuel k, findK N k fuel = true →
    ∃ j, N / 2 ^ j % 128 = 120 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k h
    simp [findK] at h
  | succ fuel ih =>
    intro k h
    simp only [findK, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨k, h⟩
    · exact ih (k + 1) h

def chk (n f : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => findK f (n - 20) 1000 && chk (n + 1) (f * (n + 1)) c

theorem chk_sound : ∀ c n f, chk n f c = true → f = n.factorial →
    ∀ m, n ≤ m → m < n + c → ∃ j, m.factorial / 2 ^ j % 128 = 120 := by
  intro c
  induction c with
  | zero =>
    intro n f _ _ m h1 h2
    omega
  | succ c ih =>
    intro n f h hf m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3, ← hf]
      exact findK_sound f 1000 (n - 20) h.1
    · exact ih (n + 1) (f * (n + 1)) h.2 (by rw [hf, Nat.factorial_succ, Nat.mul_comm]) m h3
        (by omega)

theorem c1 : chk 66 (Nat.factorial 66) 235 = true := by decide +kernel

theorem c2 : chk 301 (Nat.factorial 301) 200 = true := by decide +kernel

theorem c3 : chk 501 (Nat.factorial 501) 250 = true := by decide +kernel

theorem c4 : chk 751 (Nat.factorial 751) 250 = true := by decide +kernel

end A103673H1

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n h1 h2
  have key : ∃ j, n.factorial / 2 ^ j % 128 = 120 := by
    rcases Nat.lt_or_ge n 301 with h3 | h3
    · exact A103673H1.chk_sound 235 66 (Nat.factorial 66) A103673H1.c1 rfl n (by omega) (by omega)
    rcases Nat.lt_or_ge n 501 with h4 | h4
    · exact A103673H1.chk_sound 200 301 (Nat.factorial 301) A103673H1.c2 rfl n h3 (by omega)
    rcases Nat.lt_or_ge n 751 with h5 | h5
    · exact A103673H1.chk_sound 250 501 (Nat.factorial 501) A103673H1.c3 rfl n h4 (by omega)
    · exact A103673H1.chk_sound 250 751 (Nat.factorial 751) A103673H1.c4 rfl n h5 (by omega)
  obtain ⟨j, hj⟩ := key
  unfold OMA.S_oeis_a103673.a
  rw [if_pos (A103673H1.infix_of j _ hj)]
