import OMAReductions.R_oeis_a087713_R2_H1_R1

-- Step oeis-a087713.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a087713.R2.H1.R1
-- Credit: @MatEE404
-- H2 := for a prime q at least 5 with 2q + 1 prime, the greatest prime factor of 2q * (2q + 2) is q.
-- Proof: q is odd, so 2q * (2q + 2) = 2q * 4s with s = (q + 1) / 2 < q. A prime factor divides
-- 2, q or s, so it is at most q, and q itself divides the product.

namespace M7a087713b

lemma sup_eq {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) : n.primeFactors.sup id = q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    exact h r hr.1 hr.2.1
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩)

end M7a087713b

theorem OMA.solution : OMA.R_oeis_a087713_R2_H1_R1.H2 := by
  intro q hq hq5 _
  unfold OMA.S_oeis_a087713.termAtPrime
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h <;> omega
  have e1 : 2 * q + 1 - 1 = 2 * q := by omega
  have e2 : 2 * q + 1 + 1 = 4 * ((q + 1) / 2) := by omega
  rw [e1, e2]
  have hs : 0 < (q + 1) / 2 := by omega
  apply M7a087713b.sup_eq hq (dvd_mul_of_dvd_left (dvd_mul_left q 2) _) (by positivity)
  intro r hr hdvd
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hr).1 h with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
    · exact Nat.le_of_dvd (by omega) h'
  · rcases (Nat.Prime.dvd_mul hr).1 h with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
    · have := Nat.le_of_dvd hs h'
      omega
