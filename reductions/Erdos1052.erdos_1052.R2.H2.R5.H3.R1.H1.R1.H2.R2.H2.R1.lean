import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2

/-! Bound eligible prime factors through small squarefree divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1

/-- The smaller half of a set of prime factors fits into a divisor below the square root. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Finset ℕ, P ⊆ n.primeFactors →
    ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ P.card ≤ 2 * (P ∩ d.primeFactors).card + 1

/-- Bound the length of squarefree Mersenne products occurring in a shifted prime
with cofactor at least as large as the product. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K) →
      ∀ m : ℕ, (∏ p ∈ T, p) ≤ m → m * (∏ p ∈ T, p) - 1 ∈ S → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2.H2 := by
  classical
  intro split sparse c hc hpow
  obtain ⟨B, bound⟩ := sparse c hc hpow
  refine ⟨2 * B + 1, ?_⟩
  intro a S
  dsimp only
  intro ha hs hi hp hb hfour q hq
  let K := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let P := (1 + q).primeFactors.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)
  change P.card ≤ 2 * B + 1
  obtain ⟨d, hd, hsmall, hcard⟩ := split (1 + q) (by omega) P (Finset.filter_subset _ _)
  let T := P ∩ d.primeFactors
  let D := ∏ p ∈ T, p
  have hD : D ∣ d := by
    apply dvd_trans (Finset.prod_dvd_prod_of_subset T d.primeFactors (fun p => p) ?_) (Nat.prod_primeFactors_dvd d)
    exact Finset.inter_subset_right
  obtain ⟨m, hm⟩ := hD.trans hd
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hle := Nat.le_of_dvd hdp hD
  have hpos : 0 < D := Nat.pos_of_dvd_of_pos hD hdp
  have hmul := Nat.mul_le_mul hle hle
  have hmle : D ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    exact hmul.trans (hsmall.trans (le_of_eq hm))
  have hT := bound a S ha hs hi hp hb hfour T (by
    intro p h
    have hmem := Finset.mem_filter.mp (Finset.mem_inter.mp h).1
    exact ⟨Nat.prime_of_mem_primeFactors hmem.1, hmem.2⟩) m hmle (by
      change m * D - 1 ∈ S
      rwa [Nat.mul_comm, ← hm, Nat.add_sub_cancel_left])
  change P.card ≤ 2 * T.card + 1 at hcard
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1
