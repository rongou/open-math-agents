import OMAReductions.R_oeis_a327468_R1

/-!
A prime dividing the candidate sees only the cofactor left after removing
its full power. To lift that single congruence from the prime to the prime
power, the other test involves only the base and that prime power.

The construction in the second step asks for two prime divisors above any
given threshold. This restriction is necessary: prime powers in a solution
satisfy the displayed lift condition, so the part supported on any fixed
finite prime set is bounded. If just one prime q lies outside that set,
its cofactor u is bounded and q divides k^u + (k - 1), which bounds q too.
-/

namespace OMA.R_oeis_a327468_R1_H2_R1

/-- Lift a prime congruence using a condition independent of the cofactor. -/
def H1 : Prop :=
  ∀ k p e u : ℕ, 3 ≤ k → p.Prime → Odd p → 0 < e →
    p ∣ k ^ u + (k - 1) → p ^ e ∣ (k - 1) ^ (p - 1) - 1 →
    p ^ e ∣ k ^ (p ^ e * u) + (k - 1)

/-- Construct candidates from the cofactor tests and the allowed prime powers. -/
def H2 : Prop :=
  ∀ k B : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, B < p ∧ p < q) ∧
    ∀ r ∈ m.primeFactors, Odd r ∧
      r ∣ k ^ (m / r ^ m.factorization r) + (k - 1) ∧
      r ^ m.factorization r ∣ (k - 1) ^ (r - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a327468_R1.H2 := by
  intro lift build k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm, ⟨p, _, q, hqm, hBp, hpq⟩, hlocal⟩ := build k B hk
  refine ⟨m, ⟨hm, ?_⟩, hBp.trans (hpq.trans_le (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hqm)))⟩
  rw [show k ^ m + k - 1 = k ^ m + (k - 1) by omega,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r e hr hpow
  by_cases he : e = 0
  · simp [he]
  have hrd : r ∣ m := (dvd_pow_self r he).trans hpow
  have hrm := Nat.mem_primeFactors.mpr ⟨hr, hrd, hm.ne'⟩
  obtain ⟨hodd, hbase, hunit⟩ := hlocal r hrm
  have hall := lift k r (m.factorization r) (m / r ^ m.factorization r)
    hk hr hodd (hr.factorization_pos_of_dvd hm.ne' hrd) hbase hunit
  rw [show r ^ m.factorization r * (m / r ^ m.factorization r) = m from
    Nat.ordProj_mul_ordCompl_eq_self m r] at hall
  exact (pow_dvd_pow r ((hr.pow_dvd_iff_le_factorization hm.ne').mp hpow)).trans hall

end OMA.R_oeis_a327468_R1_H2_R1
