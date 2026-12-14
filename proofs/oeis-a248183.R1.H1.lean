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


private theorem a248_result1 (n : ℕ) (hn : 1 < n) : 0 < proposal n ∧ tail (proposal n) < 1/(n : ℚ)^2 := by
  have hs : 3 ≤ Nat.sqrt (2*n^2+4) := Nat.le_sqrt.mpr (by nlinarith)
  have hp : 0 < proposal n := by unfold proposal; omega
  have hb : Nat.sqrt (2*n^2+4)+1 ≤ 2*proposal n+3 := by unfold proposal; omega
  have hr := Nat.lt_succ_sqrt (2*n^2+4)
  have hm := Nat.mul_le_mul hb hb
  have hnat : n^2 < 2*(proposal n+1)*(proposal n+2) := by nlinarith
  refine ⟨hp, ?_⟩
  rw [a248_tail_closed]
  have h1 : (0 : ℚ) < 2*((proposal n : ℚ)+1)*((proposal n : ℚ)+2) := by positivity
  have h2 : (0 : ℚ) < (n : ℚ)^2 := by positivity
  apply (div_lt_div_iff₀ h1 h2).mpr
  have hq : (n : ℚ)^2 < 2*((proposal n : ℚ)+1)*((proposal n : ℚ)+2) := by exact_mod_cast hnat
  nlinarith


theorem OMA.solution : OMA.R_oeis_a248183_R1.H1 := by
  intro n hn
  exact a248_result1 n hn
