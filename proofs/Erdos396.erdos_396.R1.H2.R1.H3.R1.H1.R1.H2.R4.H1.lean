import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R4

open Finset

/-- A prime dividing the primorial-type product over primes at most `B` is at most `B`. -/
lemma oma_prime_dvd_primeProd_le {p B : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q) : p ≤ B := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rw [mem_filter, mem_range] at hq
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
  omega

/-- Every prime at most `B` divides the product of the primes at most `B`. -/
lemma oma_prime_dvd_primeProd {p B : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    p ∣ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q :=
  dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)

/-- Part (a) of `H1`: the primorial-lifted modulus. -/
lemma oma_part_a (k B : ℕ) (hk : 17 ≤ k) (hkB : k + 2 ≤ B) :
    let M := (k + 2).factorial ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 3 < M ∧ (k + 2).factorial ^ 2 ∣ M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p → p ≤ B →
      ¬ p ∣ M * (t + 1) - (k + 3) + j := by
  intro M
  have hP : 0 < ∏ q ∈ (range (B + 1)).filter Nat.Prime, q :=
    prod_pos (fun q hq => (mem_filter.mp hq).2.pos)
  have hF : k + 3 < (k + 2).factorial := by
    have h1 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    have h2 : 2 ≤ (k + 1).factorial := by
      have := Nat.self_le_factorial (k + 1)
      omega
    rw [h1]
    nlinarith
  have hFF : (k + 2).factorial ≤ (k + 2).factorial ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hMge : (k + 2).factorial ^ 2 ≤ M := Nat.le_mul_of_pos_right _ hP
  refine ⟨by omega, dvd_mul_right _ _, ?_, ?_⟩
  · intro p hp hpM
    rcases (Nat.Prime.dvd_mul hp).mp hpM with h | h
    · have := (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow h)
      omega
    · exact oma_prime_dvd_primeProd_le hp h
  · intro t j hj hjk p hp hkp hpB hdvd
    have hpM : p ∣ M := dvd_mul_of_dvd_right (oma_prime_dvd_primeProd hp hpB) _
    have hpMt : p ∣ M * (t + 1) := dvd_mul_of_dvd_left hpM _
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hc : M * (t + 1) - (M * (t + 1) - (k + 3) + j) = k + 3 - j := by omega
    have hd := Nat.dvd_sub hpMt hdvd
    rw [hc] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega

/-- Part (b) of `H1`: an upper-half base-`p` digit gives a carry position. -/
lemma oma_part_b (m p r : ℕ) (hp : p.Prime) (hd : p ≤ 2 * ((m / p ^ r) % p)) :
    1 ≤ ((Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  have hp2 := hp.two_le
  have hmod : m % p ^ (r + 1) = m % p ^ r + p ^ r * (m / p ^ r % p) := Nat.mod_pow_succ
  have hkey : p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
    rw [hmod, pow_succ]
    have : p ^ r * p ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ hd
    nlinarith [Nat.zero_le (m % p ^ r)]
  have hle : m % p ^ (r + 1) ≤ m := Nat.mod_le _ _
  have hlog : r + 1 ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le (by omega) (by omega)
  apply Finset.one_le_card.mpr
  exact ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hkey⟩⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H1 :=
  ⟨oma_part_a, oma_part_b⟩
