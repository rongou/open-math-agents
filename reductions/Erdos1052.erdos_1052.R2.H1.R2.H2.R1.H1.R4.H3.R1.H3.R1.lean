import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1

/-- A quadratic over the prime field has at most two roots. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ((Finset.range p).filter (fun r => p ∣ 1 + r ^ 2)).card ≤ 2

/-- Bound the multiplicity of a prescribed square root of minus one among
the half powers of the prime factors with exponent twice an odd number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 → ∀ r < p, p ∣ 1 + r ^ 2 →
      (n.primeFactors.filter (fun q => n.factorization q % 4 = 2 ∧
        q ^ (n.factorization q % (p - 1) / 2) % p = r)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H3 := by
  rintro hroots ⟨B, hB⟩
  refine ⟨2 * B, ?_⟩
  intro n hn hc p hp _ hm _
  let f := fun q : ℕ => q ^ (n.factorization q % (p - 1) / 2) % p
  let R := (Finset.range p).filter (fun r => p ∣ 1 + r ^ 2)
  let F := fun r : ℕ => n.primeFactors.filter (fun q => n.factorization q % 4 = 2 ∧ f q = r)
  apply le_trans (Finset.card_le_card (t := R.biUnion F) ?_)
  · calc
      (R.biUnion F).card ≤ ∑ r ∈ R, (F r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, B := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hr
        exact hB n hn hc p hp hm r (Finset.mem_range.mp hr) hd
      _ = R.card * B := by simp
      _ ≤ 2 * B := Nat.mul_le_mul_right B (hroots p hp)
  · intro q hq
    obtain ⟨hq, he, _, hd⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨f q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩,
      Finset.mem_filter.mpr ⟨hq, he, rfl⟩⟩
    have htwo : 2 ∣ p - 1 := by omega
    have hev : 2 ∣ n.factorization q % (p - 1) :=
      (Nat.dvd_mod_iff htwo).mpr (by omega)
    have hpow : (q ^ (n.factorization q % (p - 1) / 2)) ^ 2 =
        q ^ (n.factorization q % (p - 1)) := by
      rw [← pow_mul, Nat.div_mul_cancel hev]
    apply Nat.dvd_of_mod_eq_zero
    change (1 + (q ^ (n.factorization q % (p - 1) / 2) % p) ^ 2) % p = 0
    rw [Nat.add_mod, ← Nat.pow_mod, hpow, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1
