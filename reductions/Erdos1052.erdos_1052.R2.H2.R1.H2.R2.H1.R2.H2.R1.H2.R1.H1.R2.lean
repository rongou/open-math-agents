import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-! Cover the relevant successors by odd primes and count incidences for each covering prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2

open scoped BigOperators

def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∃ D : Finset ℕ, D.card ≤ K ∧
        ∀ r ∈ S, 1 < (r + 1).primeFactors.card →
          ∃ d ∈ D, d.Prime ∧ d ≠ 2 ∧ d ∣ r + 1

def H2 : Prop :=
  ∀ q e a : ℕ, q.Prime → 2 ≤ e → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) →
    (∏ r ∈ S, (1 + r)) ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p →
    ∀ d : ℕ, d.Prime → d ≠ 2 →
      (S.filter (fun r => d ∣ r + 1)).card ≤ e + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro cover incidence q e hq h5 he hqe hmod hsq
  obtain ⟨K, hK⟩ := cover q e hq h5 he hqe hmod hsq
  refine ⟨K * (e + 1), ?_⟩
  intro a S
  dsimp only
  intro ha ho h3 h3a hres hc hsub hprime hbal
  obtain ⟨D, hD, hhit⟩ := hK a S ha ho h3 h3a hres hc hsub hprime hbal
  let P := D.filter (fun d => d.Prime ∧ d ≠ 2)
  have hcover : S.filter (fun r => 1 < (r + 1).primeFactors.card) ⊆
      P.biUnion (fun d => S.filter (fun r => d ∣ r + 1)) := by
    intro r hr
    obtain ⟨hrS, hrF⟩ := Finset.mem_filter.mp hr
    obtain ⟨d, hd, hdp, hd2, hdr⟩ := hhit r hrS hrF
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hdp, hd2⟩,
      Finset.mem_filter.mpr ⟨hrS, hdr⟩⟩
  have hdiv : (∏ r ∈ S, (1 + r)) ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hP : P.card ≤ K := (Finset.card_filter_le _ _).trans hD
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_biUnion_le_card_mul _ _ (e + 1) (fun d hd =>
      incidence q e a hq he S (fun p hp => (hprime p hp).1) hdiv d
        (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2)).trans
      (Nat.mul_le_mul_right _ hP))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2
