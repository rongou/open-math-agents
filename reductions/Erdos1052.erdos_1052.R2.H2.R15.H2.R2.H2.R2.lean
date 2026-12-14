import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2

/-! A reduction via a bound on the number of simple prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2

/-- Bounded-length products of shifted reciprocals have a gap below each
fixed positive rational. In cross-multiplied form, the multiplier x in
x/(x+1) is therefore bounded. Along any sequence with x tending to infinity,
pass to a subsequence where each sorted entry is constant or tends to
infinity. The constant entries already attain the limiting product. -/
def H1 : Prop :=
  ∀ A D L : ℕ, 0 < A → 0 < D → ∃ B : ℕ, ∀ (x : ℕ) (S : Finset ℕ),
    S.card ≤ L → (∀ q ∈ S, 0 < q) →
    (x+1)*A*(∏ q ∈ S, (1+q)) = x*D*(∏ q ∈ S, q) → x ≤ B

/-- Uniform bound on the number of simple odd primes for a fixed powerful
core. Equivalently this controls the length of the product independently
of the binary exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2.H2 := by
  intro gap length c oc hc
  obtain ⟨L, hl⟩ := length c oc hc
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have apos : 0 < A := Finset.prod_pos fun q _ => by positivity
  obtain ⟨B, hb⟩ := gap A (2*c) L apos (Nat.mul_pos (by decide) oc.pos)
  refine ⟨B, ?_⟩
  intro k ok height b u S card interval primes balance p hp
  have hlen := hl k ok height S card interval primes balance
  have factor := FixedCoreOddLayers.sigma_power_two_times (a := 2*k) (by omega) oc oc.pos.ne'
  dsimp only at factor
  dsimp only [u, b] at balance
  rw [factor] at balance
  have bound := hb (2^(2*k)) S hlen (fun q hq => (primes q hq).1.pos) (by
    dsimp [A]
    convert balance using 1 <;> ring)
  have hk : 2*k < 2^(2*k) := Nat.lt_two_pow_self
  have hpk := Nat.le_of_dvd ok.pos (Nat.dvd_of_mem_primeFactors hp)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2
