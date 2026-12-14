import OMAReductions.R_mo_17058_R2
import Mathlib

/-!
# Central binomial slice of Factorials in Pascal's triangle (mo-17058.R2.H1)

We prove that for `2 ≤ k`, if `(2 * k).choose k = m.factorial`, then `k = 2`.

By Bertrand's postulate there is a prime `p` with `k < p ≤ 2 * k`; since `p` divides
`(2 * k).choose k = m.factorial`, we obtain `k + 1 ≤ p ≤ m`. Small values `k = 3, 4` are ruled out
directly by `m.factorial ≥ (k + 1).factorial > (2 * k).choose k`. For `k ≥ 5`, setting `q = m / 2`
gives `q ≥ 3` and `((2 * k).choose k).factorization 2 = (m.factorial).factorization 2 ≥ q + 1`,
contradicting `2 ^ (((2 * k).choose k).factorization 2) ≤ 2 * k ≤ 4 * q < 2 ^ (q + 1)`.
-/

-- Credit: @bigdegenenergy

private lemma four_mul_lt_two_pow_succ : ∀ q : ℕ, 3 ≤ q → 4 * q < 2 ^ (q + 1)
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => by decide
  | q + 4, _ => by
    have ih := four_mul_lt_two_pow_succ (q + 3) (by omega)
    have hpow : 2 ^ (q + 4 + 1) = 2 * 2 ^ (q + 3 + 1) := by ring
    omega

theorem OMA.solution : OMA.R_mo_17058_R2.H1 := by
  intro k m hk hc
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hdvd : p ∣ m.factorial := hc ▸ hp.dvd_choose hkp (by omega) hp2k
  have hpm : p ≤ m := hp.dvd_factorial.mp hdvd
  have hkm : k + 1 ≤ m := by omega
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | hk5
  · rfl
  · have hle : (4).factorial ≤ m.factorial := Nat.factorial_le hkm
    rw [← hc] at hle
    exact absurd hle (by decide)
  · have hle : (5).factorial ≤ m.factorial := Nat.factorial_le hkm
    rw [← hc] at hle
    exact absurd hle (by decide)
  · set q := m / 2
    have hq3 : 3 ≤ q := by omega
    have h2qm : 2 * q ≤ m := by omega
    have hk4q : 2 * k ≤ 4 * q := by omega
    have hq_fac : 1 ≤ (q.factorial).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.factorial_ne_zero q)).mp
        (Nat.dvd_factorial (by omega) (by omega))
    have h2q_fac : q + 1 ≤ ((2 * q).factorial).factorization 2 := by
      rw [Nat.factorization_factorial_mul Nat.prime_two]
      omega
    have hm_fac : ((2 * q).factorial).factorization 2 ≤ (m.factorial).factorization 2 :=
      Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial h2qm)
        (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    have hc_fac : q + 1 ≤ ((2 * k).choose k).factorization 2 := by
      rw [hc]
      omega
    have hpow_le : 2 ^ (q + 1) ≤ 2 * k :=
      le_trans (Nat.pow_le_pow_right (by omega) hc_fac)
        (Nat.pow_factorization_choose_le (p := 2) (n := 2 * k) (k := k) (by omega))
    have hlt : 4 * q < 2 ^ (q + 1) := four_mul_lt_two_pow_succ q hq3
    omega
