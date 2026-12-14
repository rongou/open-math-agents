-- oeis-a238736.R1.H2: the balancing Wieferich primes up to 31 are exactly 13 and 31 (finite check).
import OMAReductions.R_oeis_a238736_R1

open OMA.S_oeis_a238736

namespace OMA.P_a238736_H2

/-- Pell numbers in pairs, computed linearly. -/
def pp : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => match pp n with
    | (a, b) => (b, 2 * b + a)

theorem pp_eq (n : ℕ) : pp n = (pell n, pell (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pp, ih, pell]

theorem pell_eq (n : ℕ) : pell n = (pp n).1 := by rw [pp_eq]

end OMA.P_a238736_H2

open OMA.P_a238736_H2 in
theorem OMA.solution : OMA.R_oeis_a238736_R1.H2 := by
  intro p hp
  unfold IsBalancingWieferichPrime pellQuotient
  interval_cases p <;> norm_num [pell_eq] <;> decide
