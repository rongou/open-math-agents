import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2

/-- Uniform bound on the number of remaining prime factors in balanced solutions. -/
def H1 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C →
    ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ), let b := 2^a * (7^3*C)
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a → 3 ≤ T.card → 43 ∉ T → T ⊆ Finset.Icc 3 u →
               (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) →
               u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) → T.card ≤ K

/-- Separate the contribution of a positive power of two from an odd part. -/
def H2 : Prop :=
  ∀ (d a : ℕ), Odd d → 0 < a →
    let b := 2^a * d
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (1 + 2^a) * ∏ q ∈ d.primeFactors, (1 + q ^ d.factorization q)

/-- For bounded tuple length the solutions of a fixed ratio equation have
only finitely many exponents, by coordinatewise monotonicity on sorted tuples. -/
def H3 : Prop :=
  ∀ (A B K : ℕ), 0 < A → 0 < B →
    {a : ℕ | ∃ T : Finset ℕ, T.card ≤ K ∧ (∀ p ∈ T, 0 < p) ∧
      (1 + 2^a) * A * (∏ p ∈ T, (1+p)) = 2^a * B * ∏ p ∈ T, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H2 := by
  intro bound split finite C oddC powerful cop
  obtain ⟨K,hK⟩ := bound C oddC powerful cop
  let d := 7^3*C
  let v := ∏ q ∈ d.primeFactors, (1 + q ^ d.factorization q)
  have hd : Odd d := Odd.mul (by decide : Odd (7^3 : ℕ)) oddC
  have hv : 0 < v := Finset.prod_pos fun _ _ => by positivity
  have hdpos : 0 < d := by obtain ⟨k,hk⟩ := hd; omega
  apply (finite (v*44) (2*d*43) K (by positivity) (by positivity)).subset
  intro a ha
  obtain ⟨lo,T,card,absent,sub,pr,bal⟩ := ha
  refine ⟨T,hK a T lo card absent sub pr bal,fun p hp => (pr p hp).1.pos,?_⟩
  have hs := split d a hd (by omega)
  change (∏ q ∈ (2^a*d).primeFactors, (1 + q ^ (2^a*d).factorization q)) *
    (44 * ∏ p ∈ T, (1+p)) = (2*(2^a*d)) * (43 * ∏ p ∈ T, p) at bal
  rw [hs] at bal
  change ((1+2^a)*v) * _ = _ at bal
  convert bal using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2
