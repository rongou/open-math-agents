import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1

open Finset

/-- Extract an integral root with exponent also dividing the endpoint.
The gcd uses precisely the nonzero prime multiplicities of the quotient. -/
def H1 : Prop :=
  ∀ X m : ℕ, 0 < X → 2 ≤ m →
    let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
    ∃ y : ℕ, 2 ≤ y ∧ m = y^g

/-- Arithmetic selection with no independent choice of roots or exponents.
For each prime divisor of a shift, compare its logarithmic size with the
budget of the maximal exponent allowed by the quotient multiplicities. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
    ∃ X : ℕ, k+1 < X ∧ M ∣ X ∧ ∀ d : ℕ, 0 < d → d ≤ k+1 →
      d ∣ X ∧ 2 ≤ X / d ∧
      let m := X / d
      let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
      let b := g / (2*g.totient) - 1
      2 ≤ b ∧ ∀ p ∈ (X-d).primeFactors, k+1 < p →
        Nat.log p (X-d) / b ≤ (X-1).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2.H2 := by
  intro root select k
  obtain ⟨X,hX,hM,windows⟩ := select k
  refine ⟨X,hX,hM,?_⟩
  intro d hd hk
  obtain ⟨divides,hm,hb,bounds⟩ := windows d hd hk
  let m := X / d
  let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
  let q := g / (2*g.totient)
  change 2 ≤ q-1 at hb
  obtain ⟨y,hy,shape⟩ := root X m (by omega) hm
  change m = y^g at shape
  refine ⟨g,y,Nat.gcd_pos_of_pos_left _ (by omega),hy,Nat.gcd_dvd_left ..,?_,by omega,?_⟩
  · rw [←shape, Nat.mul_comm, Nat.div_mul_cancel divides]
  · intro p hp high
    have bound := bounds p hp high
    change Nat.log p (X-d) / (q-1) ≤ _ at bound
    have step := (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mp (Nat.lt_succ_of_le bound)
    exact Nat.lt_pow_of_log_lt (Nat.mem_primeFactors.mp hp).1.one_lt step

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1
