import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2.R1 of step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2
-- Credit: @idyllize

/-!
Small/medium versus large prime split at `2(k+1)`. Choose `n` with `(2(k+1))!^(k+1) ∣ n + 1`.

`H1` (primes `p ≤ 2(k+1)`, elementary): with `e = (k+1) v_p((2(k+1))!) ≥ k + 1`, `n ≡ -1 (mod p^e)`,
so for `i ≤ k` we get `v_p(n - i) = v_p(i + 1) ≤ k < e`, while the positions `j = 1, ..., e` are all
carry positions (`n % p^j = p^j - 1`), and `e < p^e ≤ n + 1` keeps them inside `Ico 1 (2n+1)`.

`H2` (primes `p > 2(k+1)`): some `n > k` with `(2(k+1))!^(k+1) ∣ n + 1` satisfying the
large-prime carry bound.

`main` derives `p^(k+1) ∣ n + 1` for `p ≤ k + 1` from `p ∣ (2(k+1))!`, and the carry bound by
splitting the primes at `2(k+1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1

/-- Primes `p ≤ 2(k+1)` are handled by the divisibility `(2(k+1))!^(k+1) ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → p ≤ 2 * (k + 1) → k < n → (2 * (k + 1)).factorial ^ (k + 1) ∣ n + 1 →
    ∀ i ≤ k, (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Primes `p > 2(k+1)`, along `n` with `(2(k+1))!^(k+1) ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (2 * (k + 1)).factorial ^ (k + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * (k + 1) < p → p ≤ n → ∀ i ≤ k,
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hdiv, hbig⟩ := h2 k
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (by omega)) (k + 1)).trans hdiv
  · intro p hp _ hpn i hi
    by_cases hp2 : p ≤ 2 * (k + 1)
    · exact h1 p k n hp hp2 hkn hdiv i hi
    · exact hbig p hp (by omega) hpn i hi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1
