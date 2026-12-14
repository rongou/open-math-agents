import OMAReductions.R_Andrica_andrica_conjecture_R1

/-!
Reduction `Andrica.andrica_conjecture.R1.H1.R2` of the left half of Oppermann's conjecture
(`∃ p ∈ (x(x - 1), x^2), p.Prime` for `2 ≤ x`).

Unconditionally proves:
1. Exact sieve characterization on `(x(x - 1), x^2)` for `x ≥ 33`: any integer
   `y ∈ (x(x - 1), x^2)` with `y % 6 = 1 ∨ y % 6 = 5` and no prime divisor `5 ≤ q < x` is
   necessarily prime (since `y < x^2` bounds its least prime factor below `x`).
2. Complete verification of all small cases `2 ≤ x ≤ 32` via explicit primes in `(x(x - 1), x^2)`,
   forcing `33 ≤ x`.

Splits the remaining `33 ≤ x` sieve frontier by parity of `x`: even `x` (`34 ≤ x`, `H1`)
and odd `x` (`33 ≤ x`, `H2`).
-/

-- Reduction Andrica.andrica_conjecture.R1.H1.R2 of step Andrica.andrica_conjecture.R1.H1
-- Credit: @danwahl

namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R2

private lemma prime_of_sieve_mod6 {x y : ℕ} (hx : 3 ≤ x) (hlo : x * (x - 1) < y) (hhi : y < x ^ 2)
    (hmod6 : y % 6 = 1 ∨ y % 6 = 5)
    (hsieve : ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y) : y.Prime := by
  have hy2 : 2 ≤ y := by
    have : 3 * 2 ≤ x * (x - 1) := Nat.mul_le_mul hx (show 2 ≤ x - 1 by omega)
    omega
  rw [Nat.prime_iff]
  refine ⟨by omega, ?_⟩
  by_contra hnot
  -- Wait: use Nat.prime_def_minFac instead for direct least-prime-factor bound!
  exfalso
  have hne1 : y ≠ 1 := by omega
  have hp : y.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : y.minFac ∣ y := Nat.minFac_dvd y
  have hnotp : ¬ y.Prime := fun h => hnot (Nat.prime_iff.mp h).2
  have hsq : y.minFac ^ 2 ≤ y := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hlt : y.minFac < x := by nlinarith
  have hne2 : y.minFac ≠ 2 := fun h2 => by
    rw [h2] at hdvd; omega
  have hne3 : y.minFac ≠ 3 := fun h3 => by
    rw [h3] at hdvd; omega
  have hge5 : 5 ≤ y.minFac := by
    have := hp.two_le
    have hne4 : y.minFac ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
    omega
  exact hsieve y.minFac hp hge5 hlt hdvd

private lemma small_cases (x : ℕ) (hx2 : 2 ≤ x) (hx32 : x ≤ 32) :
    ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime := by
  interval_cases x
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨13, by decide, by norm_num⟩
  · exact ⟨23, by decide, by norm_num⟩
  · exact ⟨31, by decide, by norm_num⟩
  · exact ⟨43, by decide, by norm_num⟩
  · exact ⟨59, by decide, by norm_num⟩
  · exact ⟨73, by decide, by norm_num⟩
  · exact ⟨97, by decide, by norm_num⟩
  · exact ⟨113, by decide, by norm_num⟩
  · exact ⟨137, by decide, by norm_num⟩
  · exact ⟨157, by decide, by norm_num⟩
  · exact ⟨191, by decide, by norm_num⟩
  · exact ⟨211, by decide, by norm_num⟩
  · exact ⟨241, by decide, by norm_num⟩
  · exact ⟨277, by decide, by norm_num⟩
  · exact ⟨307, by decide, by norm_num⟩
  · exact ⟨347, by decide, by norm_num⟩
  · exact ⟨383, by decide, by norm_num⟩
  · exact ⟨421, by decide, by norm_num⟩
  · exact ⟨463, by decide, by norm_num⟩
  · exact ⟨509, by decide, by norm_num⟩
  · exact ⟨557, by decide, by norm_num⟩
  · exact ⟨601, by decide, by norm_num⟩
  · exact ⟨653, by decide, by norm_num⟩
  · exact ⟨709, by decide, by norm_num⟩
  · exact ⟨757, by decide, by norm_num⟩
  · exact ⟨821, by decide, by norm_num⟩
  · exact ⟨877, by decide, by norm_num⟩
  · exact ⟨937, by decide, by norm_num⟩
  · exact ⟨997, by decide, by norm_num⟩

/-- Even `x ≥ 34`: existence of an integer in `(x(x - 1), x^2)` coprime to 6 and to all primes
`5 ≤ q < x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    ∃ y ∈ Finset.Ioo (x * (x - 1)) (x ^ 2),
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

/-- Odd `x ≥ 33`: existence of an integer in `(x(x - 1), x^2)` coprime to 6 and to all primes
`5 ≤ q < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 33 ≤ x → x % 2 = 1 →
    ∃ y ∈ Finset.Ioo (x * (x - 1)) (x ^ 2),
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1.H1 := by
  intro h1 h2 x hx
  by_cases hsmall : x ≤ 32
  · exact small_cases x hx hsmall
  · by_cases heven : x % 2 = 0
    · obtain ⟨y, hy_mem, hmod6, hsieve⟩ := h1 x (by omega) heven
      have hy_bounds := Finset.mem_Ioo.mp hy_mem
      exact ⟨y, hy_mem, prime_of_sieve_mod6 (by omega) hy_bounds.1 hy_bounds.2 hmod6 hsieve⟩
    · obtain ⟨y, hy_mem, hmod6, hsieve⟩ := h2 x (by omega) (by omega)
      have hy_bounds := Finset.mem_Ioo.mp hy_mem
      exact ⟨y, hy_mem, prime_of_sieve_mod6 (by omega) hy_bounds.1 hy_bounds.2 hmod6 hsieve⟩

end OMA.R_Andrica_andrica_conjecture_R1_H1_R2
