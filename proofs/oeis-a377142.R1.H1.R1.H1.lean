import OMAReductions.R_oeis_a377142_R1_H1_R1

-- Credit: @The-Little-Bee for the statement and earlier proof.
-- Induct on prime-power blocks. Two coprime odd blocks each contribute a 2.
private lemma classify (n : ℕ) (hn : 1 < n) (ho : ¬ 2 ∣ n) (h : ¬ 4 ∣ n.totient) :
    ∃ p e : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < e ∧ n = p ^ e := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p e hp he =>
    have odd : ¬ 2 ∣ p := fun d => ho (d.trans (dvd_pow_self p he.ne'))
    rw [Nat.totient_prime_pow hp he] at h
    have : ¬ 4 ∣ p - 1 := fun d => h (dvd_mul_of_dvd_right d _)
    exact ⟨p,e,hp,by omega,he,rfl⟩
  | coprime a b ha hb hab _ _ =>
    rw [Nat.totient_mul hab] at h
    have x : ¬ 2 ∣ a := fun d => ho (dvd_mul_of_dvd_left d _)
    have y : ¬ 2 ∣ b := fun d => ho (dvd_mul_of_dvd_right d _)
    exact (h (mul_dvd_mul (Nat.totient_even (by omega : 2 < a)).two_dvd
      (Nat.totient_even (by omega : 2 < b)).two_dvd)).elim

theorem OMA.solution : OMA.R_oeis_a377142_R1_H1_R1.H1 := by
  rintro m ⟨hm,eq⟩
  by_cases h : m = 1
  · subst m
    norm_num at eq
  obtain ⟨a,ha⟩ := Nat.totient_even (by omega : 2 < 2*m)
  exact classify _ (by omega) (by omega) (by omega)
