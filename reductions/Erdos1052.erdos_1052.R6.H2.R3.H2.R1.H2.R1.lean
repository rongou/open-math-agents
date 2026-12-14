import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R1

-- Removing the full power of two leaves the odd part of the shifted power.
-- Its least prime factor indexes the group receiving the contribution.

def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    let T := ((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
    let recipient := fun p : ℕ =>
      let m := p ^ n.factorization p + 1
      (m / 2 ^ m.factorization 2).minFac
    (T.image recipient).card ≤ C

def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    let T := ((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
    let recipient := fun p : ℕ =>
      let m := p ^ n.factorization p + 1
      (m / 2 ^ m.factorization 2).minFac
    ∀ q : ℕ, (T.filter (fun p => recipient p = q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1.H2 := by
  intro hImage hFiber B
  obtain ⟨D, hD⟩ := hImage B
  obtain ⟨M, hM⟩ := hFiber B
  refine ⟨D * M, ?_⟩
  intro n hn h3 hk hB
  let T := ((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let recipient := fun p : ℕ =>
      let m := p ^ n.factorization p + 1
      (m / 2 ^ m.factorization 2).minFac
  have hd : (T.image recipient).card ≤ D := hD n hn h3 hk hB
  have hm : ∀ q : ℕ, (T.filter (fun p => recipient p = q)).card ≤ M :=
    hM n hn h3 hk hB
  change T.card ≤ D * M
  calc
    T.card ≤ ∑ q ∈ T.image recipient, (T.filter (fun p => recipient p = q)).card := by
      apply le_of_eq
      exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem recipient hp)
    _ ≤ ∑ _q ∈ T.image recipient, M := Finset.sum_le_sum fun q _ => hm q
    _ = (T.image recipient).card * M := by simp
    _ ≤ D * M := Nat.mul_le_mul_right M hd

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R1
