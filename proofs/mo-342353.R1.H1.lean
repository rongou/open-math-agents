import OMAReductions.R_mo_342353_R1

-- Lucas: if p does not divide C(a, b) then every base-p digit of b is at most that of a.
lemma digit_le_of_not_dvd_choose (p : ℕ) [Fact p.Prime] :
    ∀ (i a b : ℕ), ¬ p ∣ Nat.choose a b → b / p ^ i % p ≤ a / p ^ i % p := by
  intro i; induction i with
  | zero =>
    intro a b hnd; simp only [pow_zero, Nat.div_one]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
    by_contra hgt
    have : Nat.choose (a % p) (b % p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, zero_mul] at hluc; exact hnd (Nat.modEq_zero_iff_dvd.mp hluc)
  | succ i ih =>
    intro a b hnd
    have hrec := ih (a / p) (b / p) fun hd => hnd (Nat.modEq_zero_iff_dvd.1
      ((Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)).trans
        (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hd _))))
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at hrec

-- p ∣ n divides the central binomial coefficient only if it divides 4^(n-1), impossible as n is odd.
theorem OMA.solution : OMA.R_mo_342353_R1.H1 := by
  intro n hn1 hodd hcong p hp hpn i
  have : Fact p.Prime := ⟨hp⟩
  refine digit_le_of_not_dvd_choose p i _ _ fun h => ?_
  have h4 : p ∣ 4 ^ (n - 1) := by
    exact_mod_cast (isUnit_neg_one.pow _).dvd_mul_left.1 (Int.modEq_zero_iff_dvd.1
      ((hcong.of_dvd ((Int.natCast_dvd_natCast.2 hpn).trans (dvd_pow_self _ three_ne_zero))).symm.trans
        (Int.modEq_zero_iff_dvd.2 (by exact_mod_cast h))))
  exact hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left h4
    (((Nat.coprime_two_left.2 hodd).pow_left 2).pow_left _)).eq_one_of_dvd hpn)
