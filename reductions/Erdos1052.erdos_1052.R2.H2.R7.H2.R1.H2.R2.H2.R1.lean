import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1

-- Strip the squarefree part of u supported outside the fixed right-hand coefficient.
def H1 : Prop :=
  ∀ (b u : ℕ) (T : Finset ℕ), 0 < u →
    (∀ p ∈ T, p.Prime ∧ ¬ p ∣ 5 * b) →
    4 * u * (∏ p ∈ T, (1 + p)) = 5 * b * ∏ p ∈ T, p →
    let F := u.primeFactors.filter (fun p => ¬ p ∣ 5 * b)
    F ⊆ T ∧ ∃ d : ℕ, d ∣ 5 * b ∧ u = d * ∏ p ∈ F, p ∧
      (∀ p ∈ T \ F, ¬ p ∣ u) ∧
      4 * d * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T \ F, (1 + p)) =
        5 * b * ∏ p ∈ T \ F, p

def H2 : Prop :=
  ∀ k h : ℕ, Even k → 4 ≤ k → Even h → 2 ≤ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := u.primeFactors.filter (fun p => ¬ p ∣ 5 * b)
      a % 4 = 2 ∧ 18 ≤ a ∧ (∀ p ∈ F, 7 ≤ p ∧ p % 3 = 1 ∧ p % 5 ≠ 4) ∧
      ∃ d : ℕ, d ∣ 5 * b ∧ u = d * ∏ p ∈ F, p ∧ ∃ R : Finset ℕ,
        (∀ p ∈ R, p.Prime ∧ ¬ p ∣ b ∧ ¬ p ∣ u ∧ 7 ≤ p ∧ p ≤ u ∧
          p % 3 = 1 ∧ p % 5 ≠ 4) ∧
        4 * d * (∏ p ∈ F, (1 + p)) * (∏ p ∈ R, (1 + p)) =
          5 * b * ∏ p ∈ R, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2.H2 := by
  intro strip finite k h ek hk eh hh
  apply (finite k h ek hk eh hh).subset
  rintro a ⟨ha, h18, T, hp, bal⟩
  let b := 2 ^ a * (19 ^ k * 181 ^ h)
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  let F := u.primeFactors.filter (fun p => ¬ p ∣ 5 * b)
  obtain ⟨sub, d, hd, fac, avoid, eqn⟩ := strip b u T
    (Finset.prod_pos fun _ _ => by positivity)
    (by
      intro p hm
      obtain ⟨prime, nb, lo, _⟩ := hp p hm
      refine ⟨prime, fun he => ?_⟩
      rcases prime.dvd_mul.mp he with hf | hb
      · have := Nat.le_of_dvd (by decide : 0 < 5) hf
        omega
      · exact nb hb) bal
  refine ⟨ha, h18, ?_, d, hd, fac, T \ F, ?_, eqn⟩
  · intro p hm
    obtain ⟨_, _, lo, _, r3, r5⟩ := hp p (sub hm)
    exact ⟨lo, r3, r5⟩
  · intro p hm
    obtain ⟨prime, nb, rest⟩ := hp p (Finset.mem_sdiff.mp hm).1
    exact ⟨prime, nb, avoid p hm, rest⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1
