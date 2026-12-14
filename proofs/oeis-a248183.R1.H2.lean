import OMAReductions.R_oeis_a248183_R1
import Mathlib

-- Credit: @woud420
-- Original proof: @eltociear

open OMA.S_oeis_a248183

private lemma a248_tail_closed (k : ℕ) : tail k = 1 / (2 * ((k : ℚ)+1) * (k+2)) := by
  induction k with
  | zero => norm_num [tail]
  | succ k ih =>
    have ht : tail (k+1) = tail k - 1 / (((k : ℚ)+1)*(k+2)*(k+3)) := by
      simp only [tail, Finset.sum_range_succ]
      ring
    rw [ht, ih]
    push_cast
    have h1 : (k : ℚ)+1 ≠ 0 := by positivity
    have h2 : (k : ℚ)+2 ≠ 0 := by positivity
    have h3 : (k : ℚ)+3 ≠ 0 := by positivity
    field_simp
    <;> ring

private lemma a248_square_mod_four (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hs : n^2 % 4 = (n % 4)^2 % 4 := by simp [Nat.pow_mod]
  rw [hs]
  interval_cases h : n % 4 <;> norm_num [h]

private theorem a248_result (n : ℕ) (hn : 1 < n) (m : ℕ) (hm : 0 < m)
    (h : tail m < 1/(n : ℚ)^2) : proposal n ≤ m := by
  rw [a248_tail_closed] at h
  have hden1 : (0 : ℚ) < 2 * ((m : ℚ)+1) * (m+2) := by positivity
  have hden2 : (0 : ℚ) < (n : ℚ)^2 := by positivity
  have hq : (n : ℚ)^2 < 2*((m : ℚ)+1)*(m+2) := by
    apply (div_lt_div_iff₀ hden1 hden2).mp at h
    nlinarith
  have hnat : n^2 < 2*(m+1)*(m+2) := by exact_mod_cast hq
  by_contra hb
  have hroot : 2*m+3 ≤ Nat.sqrt (2*n^2+4) := by
    unfold proposal at hb
    omega
  have hsq := Nat.sqrt_le' (2*n^2+4)
  have hm4 : (2*m^2+6*m+3)%4 = 3 := by
    have hm2 : m^2 % 4 = (m%4)^2 % 4 := by simp [Nat.pow_mod]
    have hm_lt : m % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : m % 4 <;> norm_num [h] at hm2 <;> omega
  have hsqmod := a248_square_mod_four n
  have hboundary : n^2 = 2*m^2+6*m+3 := by nlinarith
  omega


theorem OMA.solution : OMA.R_oeis_a248183_R1.H2 := by
  intro n hn m hm
  exact a248_result n hn m hm.1 hm.2
