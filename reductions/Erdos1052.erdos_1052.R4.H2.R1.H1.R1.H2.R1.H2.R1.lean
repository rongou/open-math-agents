import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1

-- Follow the selected least factor one more step in the divisor-sum product.
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 4 ∣ n.factorization q →
      let p := ((1 + q ^ n.factorization q) / 2).minFac
      p ∈ n.primeFactors → p % 8 = 1 →
        ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + p ^ n.factorization p

-- Only pointwise bounds in the odd prime are needed.
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨S, hS⟩ hB
  let U := S.filter (fun r => r.Prime ∧ r ≠ 2)
  let b := fun r : ℕ => if h : r.Prime ∧ r ≠ 2 then (hB r h.1 h.2).choose else 0
  refine ⟨∑ r ∈ U, b r, fun n hn => ?_⟩
  let T := n.primeFactors.filter (fun p => p % 8 = 1 ∧
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q ∧
      ((1 + q ^ n.factorization q) / 2).minFac = p)
  let v := fun p r : ℕ => (1 + p ^ n.factorization p).factorization r
  change T.card ≤ _
  calc
    T.card = ∑ p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, ∑ r ∈ U, v p r := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpn, hp8, q, hqn, h2, h5, h4, he⟩ := Finset.mem_filter.mp hp
      have hh := hS n hn q hqn h2 h5 h4
      dsimp only at hh
      rw [he] at hh
      obtain ⟨r, hr, hprime, hodd, hd⟩ := hh hpn hp8
      have hpos : 0 < v p r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hprime, hd, by positivity⟩))
      exact hpos.trans_le (Finset.single_le_sum (f := v p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hr, hprime, hodd⟩ : r ∈ U))
    _ = ∑ r ∈ U, ∑ p ∈ T, v p r := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      have hh := (Finset.mem_filter.mp hr).2
      calc
        ∑ p ∈ T, v p r ≤ ∑ p ∈ n.primeFactors, v p r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (2 * n).factorization r := by
          dsimp only [v]
          rw [← Nat.factorization_prod_apply (fun _ _ => by positivity),
            OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
        _ = n.factorization r := by
          simp [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
            Nat.Prime.factorization Nat.prime_two, Ne.symm hh.2]
        _ ≤ b r := by simpa [b, hh] using (hB r hh.1 hh.2).choose_spec n hn

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1
