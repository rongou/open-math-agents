import OMAReductions.R_mo_315770_R1_H2_R1

-- Reduction mo-315770.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2
-- Credit: @lb7932

/-!
# MathOverflow 315770, step R1.H2.R1.H2: squarefree `n`, all but the "covered" ones

Write `N = n + 1`, and for a prime `ℓ ∣ N` let `Q = ℓ ^ v_ℓ(N)` be the full `ℓ`-part of `N`.
Take `d₀ = n` and the prime power `Q`. A *clash* is a divisor `d ≠ n` of `n` with `Q ∣ d + 1`.
Writing `n = d e` (so `e > 1`), a clash gives `Q ∣ e (d + 1) - (n + 1) = e - 1`.

Call `n` *covered* (spelled out in `H1`, `H2`) when every such `Q` divides `e - 1` for some divisor `e > 1` of `n`.

Proved here (`witness_of_not_covered`, valid for every `n > 0`): if `n` is not covered, then
`d₀ = n` together with an uncovered `Q` is a witness. Numerically this settles about 99% of the
step: among squarefree `n ≤ 10⁶` in the step's range, only 8 with three prime factors
(the smallest are 24639 and 67598) and 106 with four or more are covered.

Open, split by the number of prime factors:
* `H1`: covered `n = p q r` (three distinct primes). For `n ≤ 3·10⁶`, `d₀ = q r` (with `r` the
  largest prime) always works whenever `d₀ = n` fails.
* `H2`: covered squarefree `n` that is neither `p r` nor `p q r`.
-/

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1

/-- Covered `n = p q r`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    (∀ ℓ : ℕ, ℓ.Prime → (ℓ ^ (p * q * r + 1).factorization ℓ) ^ 2 ≤ p * q * r + 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p * q * r + 1 →
      ∃ e ∈ (p * q * r).divisors, 1 < e ∧ ℓ ^ (p * q * r + 1).factorization ℓ ∣ e - 1) →
    ∃ d₀ ∈ (p * q * r).divisors, ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ (p * q * r).divisors, d ≠ d₀ → ¬ ℓ ^ a ∣ d + 1

/-- Covered squarefree `n`, not a prime power, not `p r`, not `p q r`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ (n).divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- A clash `Q ∣ d + 1`, `Q ∣ d e + 1` forces `Q ∣ e - 1`. -/
theorem clash_dvd (Q d e : ℕ) (hd : Q ∣ d + 1) (hn : Q ∣ d * e + 1) : Q ∣ e - 1 := by
  have h1 : Q ∣ (d + 1) * e := Dvd.dvd.mul_right hd e
  have h := Nat.dvd_sub h1 hn
  have e' : (d + 1) * e - (d * e + 1) = e - 1 := by
    have : (d + 1) * e = d * e + e := by ring
    omega
  rwa [e'] at h

/-- If `n` is not covered, `d₀ = n` is a witness. -/
theorem witness_of_not_covered (n : ℕ) (hn : 0 < n) (hc : ¬ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ n.divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) :
    ∃ d₀ ∈ n.divisors, ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ ℓ ^ a ∣ d + 1 := by
  push Not at hc
  obtain ⟨ℓ, hℓ, -, hno⟩ := hc
  refine ⟨n, Nat.mem_divisors_self _ hn.ne', ℓ, _, hℓ, Nat.ordProj_dvd (n + 1) ℓ, ?_⟩
  intro d hd hdn hQ
  obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
  have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
  have he1 : e ≠ 1 := by rintro rfl; simp at he; exact hdn he.symm
  have hemem : e ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨⟨d, by rw [he, mul_comm]⟩, hn.ne'⟩
  have hdiv : ℓ ^ (n + 1).factorization ℓ ∣ d * e + 1 := he ▸ Nat.ordProj_dvd (n + 1) ℓ
  exact hno e hemem (by omega) (clash_dvd _ d e hQ hdiv)

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1.H2 := by
  intro h1 h2 n hn hpp hsq hsf hpr
  by_cases hc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ n.divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1
  · by_cases h3 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        n = p * q * r
    · obtain ⟨p, q, r, hp, hq, hr, hpq, hpr', hqr, rfl⟩ := h3
      exact h1 p q r hp hq hr hpq hpr' hqr hsq hc
    · exact h2 n hn hpp hsq hsf hpr h3 hc
  · exact witness_of_not_covered n hn hc

end OMA.R_mo_315770_R1_H2_R1_H2_R1
