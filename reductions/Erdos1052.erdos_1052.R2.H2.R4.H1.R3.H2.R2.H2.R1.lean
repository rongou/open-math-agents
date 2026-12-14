import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1

/- Recover a completion by inspecting primes in descending order. At p,
smaller odd primes have shifts whose odd prime divisors are smaller than p.
Thus an excess over the valuation in Q forces exactly the move p ↦ p+1.
The largest prime of a nonempty completion already divides A. -/
def H1 : Prop :=
  ∀ A Q x e : ℕ, 0 < A → 0 < Q → ∀ T : Finset ℕ,
    (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x) →
    A * (∏ p ∈ T, (1+p)) = Q * 2^e * ∏ p ∈ T, p →
    ((List.range (A+1)).reverse.foldl (fun (n p : ℕ) =>
      if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
      then n / p * (1+p) else n) A) = Q * 2^e

/- Near the Fermat scale, the terminal values of the descending sweep
escape every bounded collection of odd parts. The sweep only uses Q
for its odd valuation thresholds. Its output can have arbitrary residual
prime factors, and the dyadic exponent is free. -/
def H2 : Prop :=
  ∀ P Q C : ℕ, 0 < P → 0 < Q →
    {k : ℕ | let x := Nat.fermatNumber k
      let A := P * ∏ r ∈ x.primeFactors, (1+r)
      let z := (List.range (A+1)).reverse.foldl (fun (n p : ℕ) =>
        if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
        then n / p * (1+p) else n) A
      Squarefree x ∧ 2^(2^k : ℕ) ≤ C*z ∧ z ≤ C*2^(2^k : ℕ) ∧
        ∃ d ≤ C, ∃ e : ℕ, z = d*2^e}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2.H2 := by
  intro recover escape P Q hp hq
  apply (escape P Q Q hp hq).subset
  intro k hk
  obtain ⟨hs, T, primes, balance⟩ := hk
  let x := Nat.fermatNumber k
  let A := P * ∏ r ∈ x.primeFactors, (1+r)
  have pos : 0 < A := Nat.mul_pos hp (Finset.prod_pos (by intros; omega))
  have eval := recover A Q x (2^k) pos hq T primes balance
  refine ⟨hs, ?_, ?_, Q, le_rfl, 2^k, eval⟩
  · change _ ≤ Q * _
    rw [eval]
    exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_left _ hq)
  · exact eval.le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1
