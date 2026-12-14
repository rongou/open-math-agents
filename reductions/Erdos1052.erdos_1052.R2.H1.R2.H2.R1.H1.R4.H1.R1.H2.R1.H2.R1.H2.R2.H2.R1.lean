import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Cover the layer by prime-power successors from a bounded set of sources.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∃ T : Finset ℕ, T ⊆ n.primeFactors ∧ T.card ≤ B ∧
        ∀ q ∈ (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)),
          ∃ r ∈ T, q ∣ r ^ n.factorization r + 1

-- Bound the number of eligible layer primes supplied by any one source.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      ∀ r ∈ n.primeFactors,
        ((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e)).filter
          (fun q => q ∣ r ^ n.factorization r + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + A * B, ?_⟩
  intro n hn hc p hp ho hm he a e hd hnd
  obtain ⟨T, hT, ht, cover⟩ := hA n hn hc p hp ho hm (by omega) a e hd hnd
  specialize hB n hn hc p hp ho hm (by omega) a e hd hnd
  let S := (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧ n.factorization q = e))
  let F := fun r : ℕ => S.filter (fun q => q ∣ r ^ n.factorization r + 1)
  have sub : S ⊆ T.biUnion F := by
    intro q hq
    obtain ⟨r, hr, hdiv⟩ := cover q hq
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hq, hdiv⟩⟩
  calc
    S.card ≤ (T.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑ r ∈ T, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, B := Finset.sum_le_sum fun r hr => hB r (hT hr)
    _ = T.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B ht
    _ ≤ A + B + A * B := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
