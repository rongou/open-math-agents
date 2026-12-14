import OMAStatements.S_oeis_a328033

namespace OMA.R_oeis_a328033_R1

private theorem threePower (n : ℕ) :
    (3 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (3 ^ n : ℕ) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let x := (2 : ℤ) ^ (3 ^ n : ℕ)
    have hx : (3 : ℤ) ^ (n + 1) ∣ x + 1 := ih
    have h3 : (3 : ℤ) ∣ x + 1 :=
      dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hx
    have hf : (3 : ℤ) ∣ (x + 1) * (x - 2) + 3 :=
      dvd_add (dvd_mul_of_dvd_left h3 _) dvd_rfl
    rw [pow_succ (3 : ℕ) n, pow_mul, pow_succ (3 : ℤ) (n + 1)]
    change (3 : ℤ) ^ (n + 1) * 3 ∣ x ^ 3 + 1
    rw [show x ^ 3 + 1 = (x + 1) * ((x + 1) * (x - 2) + 3) by ring]
    exact mul_dvd_mul hx hf

/-- Local lift from the prime residue and the power condition on k - 1. -/
def H1 : Prop :=
  ∀ k m p a : ℕ, 2 < k → 0 < m → p.Prime → 2 < p → 0 < a → p ^ a ∣ m →
    p ∣ k ^ m + (k - 1) → p ^ a ∣ (k - 1) ^ (p - 1) - 1 →
    p ^ a ∣ k ^ m + (k - 1)

/-- Find arbitrarily large odd exponents passing the two local tests. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 < k → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧
    ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m →
      p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328033.main := by
  intro lift supply k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases h : k = 2
  · subst k
    refine ⟨3 ^ B, ⟨by positivity, ?_⟩, Nat.lt_pow_self (by decide)⟩
    have hd : (3 : ℤ) ^ B ∣ (2 : ℤ) ^ (3 ^ B : ℕ) + 1 :=
      dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) (threePower B)
    change (3 : ℕ) ^ B ∣ 2 ^ (3 ^ B : ℕ) + 1
    exact_mod_cast hd
  · have hk' : 2 < k := by omega
    obtain ⟨m, hm, odd, tests⟩ := supply k hk' B
    refine ⟨m, ⟨by omega, ?_⟩, hm⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p a hp hd
    by_cases ha : a = 0
    · simp [ha]
    have hpa : p ∣ p ^ a := dvd_pow_self p ha
    have hp2 : p ≠ 2 := by
      intro he
      exact odd (he ▸ dvd_trans hpa hd)
    have hgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    obtain ⟨hr, hu⟩ := tests p a hp (by omega) hd
    exact lift k m p a hk' (by omega) hp hgt (by omega) hd hr hu

end OMA.R_oeis_a328033_R1
