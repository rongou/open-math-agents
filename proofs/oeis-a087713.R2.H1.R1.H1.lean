import OMAReductions.R_oeis_a087713_R2_H1_R1

-- Step oeis-a087713.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a087713.R2.H1.R1
-- Credit: @MatEE404
-- H1 := for a prime q at least 5 with 2q - 1 prime, the greatest prime factor of (2q - 2) * 2q is q.
-- Proof: (2q - 2) * 2q = 2 (q - 1) * 2q. A prime factor divides 2, q - 1 or q, so it is at most q,
-- and q itself divides the product.

namespace M7a087713a

lemma sup_eq {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) : n.primeFactors.sup id = q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    exact h r hr.1 hr.2.1
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩)

end M7a087713a

theorem OMA.solution : OMA.R_oeis_a087713_R2_H1_R1.H1 := by
  intro q hq hq5 _
  unfold OMA.S_oeis_a087713.termAtPrime
  have e1 : 2 * q - 1 - 1 = 2 * (q - 1) := by omega
  have e2 : 2 * q - 1 + 1 = 2 * q := by omega
  rw [e1, e2]
  have hq1 : 0 < q - 1 := by omega
  apply M7a087713a.sup_eq hq (dvd_mul_of_dvd_right (dvd_mul_left q 2) _) (by positivity)
  intro r hr hdvd
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hr).1 h with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
    · have := Nat.le_of_dvd hq1 h'
      omega
  · rcases (Nat.Prime.dvd_mul hr).1 h with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
    · exact Nat.le_of_dvd (by omega) h'
