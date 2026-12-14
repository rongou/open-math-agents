import OMAReductions.R_oeis_a341861_R1

-- Step oeis-a341861.R1.H1: hypothesis H1 of reduction oeis-a341861.R1
-- Credit: @58trgrgy2s-oss
-- For each p ≤ 300: Bool check (decide +kernel) that p is composite or some k < p has 2kp+1 prime (sound trial-division test) and < p^2.

namespace OMA.P_oeis_a341861_R1_H1

/-- Trial division primality test: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

/-- Bool primality test. -/
def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Trial division: some `d' ∈ [d, d + f)` is a proper divisor of `q`. -/
def hf (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (q % d == 0 && d < q) || hf q f (d + 1)

theorem hf_sound (q : ℕ) : ∀ (f d : ℕ), 2 ≤ d → hf q f d = true → ¬ q.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [hf] at h
  | succ f ih =>
    intro d hd h
    simp only [hf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) hd h2
    · exact ih (d + 1) (by omega) h

/-- `p` is composite or some `k ∈ [1, p)` works. -/
def good (p : ℕ) : Bool :=
  hf p p 2 ||
    (List.range p).any fun k => decide (1 ≤ k) && ptest (2 * k * p + 1) && decide (2 * k * p + 1 < p ^ 2)

theorem good_sound (p : ℕ) (hp : p.Prime) (h : good p = true) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2 := by
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨k, _, ⟨hk1, hk2⟩, hk3⟩
  · exact absurd hp (hf_sound p p 2 le_rfl h)
  · exact ⟨k, hk1, ptest_sound _ hk2, hk3⟩

theorem check : ∀ p, p ≤ 300 → 3 ≤ p → good p = true := by decide +kernel

theorem main : OMA.R_oeis_a341861_R1.H1 := fun p h300 hp h3 => good_sound p hp (check p h300 h3)

end OMA.P_oeis_a341861_R1_H1

theorem OMA.solution : OMA.R_oeis_a341861_R1.H1 := OMA.P_oeis_a341861_R1_H1.main

