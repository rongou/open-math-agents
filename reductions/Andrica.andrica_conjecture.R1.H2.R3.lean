import OMAReductions.R_Andrica_andrica_conjecture_R1

/-!
Reduction `Andrica.andrica_conjecture.R1.H2.R3` of the right half of Oppermann's conjecture
(`∃ p ∈ (x^2, x(x + 1)), p.Prime` for `2 ≤ x`).

Unconditionally proves:
1. Exact sieve characterization on `(x^2, x(x + 1))` for `x ≥ 3`: any integer
   `y ∈ (x^2, x(x + 1))` with `y % 6 = 1 ∨ y % 6 = 5` and no prime divisor `5 ≤ q < x` is
   necessarily prime (since `y < (x + 1)^2` gives `y.minFac ≤ x`, and `x ∤ y` on `(x^2, x^2 + x)`
   forces `y.minFac < x` strictly).
2. Complete verification of all small cases `2 ≤ x ≤ 32` via explicit primes in `(x^2, x(x + 1))`,
   forcing `33 ≤ x`.

Splits the remaining `33 ≤ x` sieve frontier by parity of `x`: even `x` (`34 ≤ x`, `H1`)
and odd `x` (`33 ≤ x`, `H2`).
-/

-- Reduction Andrica.andrica_conjecture.R1.H2.R3 of step Andrica.andrica_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R3

private lemma prime_of_sieve_mod6 {x y : ℕ} (hx : 3 ≤ x) (hlo : x ^ 2 < y) (hhi : y < x * (x + 1))
    (hmod6 : y % 6 = 1 ∨ y % 6 = 5)
    (hsieve : ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y) : y.Prime := by
  have hy2 : 2 ≤ y := by nlinarith
  by_contra hnotp
  have hne1 : y ≠ 1 := by omega
  have hp : y.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : y.minFac ∣ y := Nat.minFac_dvd y
  have hsq : y.minFac ^ 2 ≤ y := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hle : y.minFac ≤ x := by nlinarith
  have hne_x : y.minFac ≠ x := by
    intro hxeq
    rw [hxeq] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have h1 : x < k := by nlinarith
    have h2 : k < x + 1 := by nlinarith
    omega
  have hlt : y.minFac < x := lt_of_le_of_ne hle hne_x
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
    ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime := by
  interval_cases x
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨17, by decide, by norm_num⟩
  · exact ⟨29, by decide, by norm_num⟩
  · exact ⟨37, by decide, by norm_num⟩
  · exact ⟨53, by decide, by norm_num⟩
  · exact ⟨67, by decide, by norm_num⟩
  · exact ⟨83, by decide, by norm_num⟩
  · exact ⟨101, by decide, by norm_num⟩
  · exact ⟨127, by decide, by norm_num⟩
  · exact ⟨149, by decide, by norm_num⟩
  · exact ⟨173, by decide, by norm_num⟩
  · exact ⟨197, by decide, by norm_num⟩
  · exact ⟨227, by decide, by norm_num⟩
  · exact ⟨257, by decide, by norm_num⟩
  · exact ⟨293, by decide, by norm_num⟩
  · exact ⟨331, by decide, by norm_num⟩
  · exact ⟨367, by decide, by norm_num⟩
  · exact ⟨401, by decide, by norm_num⟩
  · exact ⟨443, by decide, by norm_num⟩
  · exact ⟨487, by decide, by norm_num⟩
  · exact ⟨541, by decide, by norm_num⟩
  · exact ⟨577, by decide, by norm_num⟩
  · exact ⟨631, by decide, by norm_num⟩
  · exact ⟨677, by decide, by norm_num⟩
  · exact ⟨733, by decide, by norm_num⟩
  · exact ⟨787, by decide, by norm_num⟩
  · exact ⟨853, by decide, by norm_num⟩
  · exact ⟨907, by decide, by norm_num⟩
  · exact ⟨967, by decide, by norm_num⟩
  · exact ⟨1031, by decide, by norm_num⟩

/-- Even `x ≥ 34`: existence of an integer in `(x^2, x(x + 1))` coprime to 6 and to all primes
`5 ≤ q < x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    ∃ y ∈ Finset.Ioo (x ^ 2) (x * (x + 1)),
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

/-- Odd `x ≥ 33`: existence of an integer in `(x^2, x(x + 1))` coprime to 6 and to all primes
`5 ≤ q < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 33 ≤ x → x % 2 = 1 →
    ∃ y ∈ Finset.Ioo (x ^ 2) (x * (x + 1)),
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1.H2 := by
  intro h1 h2 x hx2
  by_cases hsmall : x ≤ 32
  · exact small_cases x hx2 hsmall
  · have hx33 : 33 ≤ x := by omega
    by_cases hpar : x % 2 = 0
    · obtain ⟨y, hy, hmod6, hsieve⟩ := h1 x (by omega) hpar
      have hmem := Finset.mem_Ioo.mp hy
      exact ⟨y, hy, prime_of_sieve_mod6 (by omega) hmem.1 hmem.2 hmod6 hsieve⟩
    · obtain ⟨y, hy, hmod6, hsieve⟩ := h2 x hx33 (by omega)
      have hmem := Finset.mem_Ioo.mp hy
      exact ⟨y, hy, prime_of_sieve_mod6 (by omega) hmem.1 hmem.2 hmod6 hsieve⟩

end OMA.R_Andrica_andrica_conjecture_R1_H2_R3
