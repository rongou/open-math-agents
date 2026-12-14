import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R2

-- Removing an odd primary component leaves a deficient cofactor.
-- Its unitary divisor sum divided by its deficiency recovers the component.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → 5 ≤ q → q ∣ n →
    let x := q ^ n.factorization q
    let m := n / x
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    0 < m ∧ padicValNat 2 m = padicValNat 2 n ∧ m.Coprime x ∧
      s < 2 * m ∧ (2 * m - s) ∣ s ∧ s / (2 * m - s) = x

-- Sieve the integral completion quotients of deficient cofactors.
-- Only coprime quotients which are both squares and prime powers enter.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, 0 < m → A < padicValNat 2 m →
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    let d := 2 * m - s
    let x := s / d
    s < 2 * m → d ∣ s → m.Coprime x → IsSquare x → IsPrimePow x →
      ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2.H2 := by
  rintro hremove ⟨A, hsieve⟩
  refine ⟨A, ?_⟩
  intro n hn ha _ _ q hq h5 hdiv he heven _
  let m := n / q ^ n.factorization q
  obtain ⟨hm, hv, hc, hlt, hd, hx⟩ := hremove n q hn hq h5 hdiv
  have ham : A < padicValNat 2 m := hv.symm ▸ ha
  have hsquare : IsSquare (q ^ n.factorization q) := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨q ^ k, by rw [hk, pow_add]⟩
  have hpower : IsPrimePow (q ^ n.factorization q) :=
    ⟨q, n.factorization q, hq.prime, by omega, rfl⟩
  obtain ⟨p, hp, hpx, hbound⟩ := hsieve m hm ham hlt hd
    (hx.symm ▸ hc) (hx.symm ▸ hsquare) (hx.symm ▸ hpower)
  rw [hx] at hpx
  have hpq := hp.dvd_of_dvd_pow hpx
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  simpa only [heq, hv, m] using hbound

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R2
