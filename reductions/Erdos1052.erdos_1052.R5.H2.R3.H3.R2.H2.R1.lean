import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2

/-! Fixed-cardinality finiteness turns a bound on exceptional prime counts into a valuation cutoff. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R1

-- Restore a missing coprime prime power using the unitary sum product formula.
def H1 : Prop :=
  ∀ m q e : ℕ, 0 < m → q.Prime → m.Coprime q → 0 < e →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * (m * q ^ e) → Erdos1052.IsUnitaryPerfect (m * q ^ e)

-- Bound the number of distinct primes in the exceptional completions.
def H2 : Prop :=
  ∃ K : ℕ, ∀ m q e : ℕ, Erdos1052.IsUnitaryPerfect (m * q ^ e) →
    q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
    2 * padicValNat 2 m < q → (m * q ^ e).primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2.H2 := by
  rintro hrestore ⟨K, hcard⟩
  have hfinite := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R5.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := hfinite.bddAbove
  refine ⟨A, ?_⟩
  intro m d hm hd ha hs q e hq h5 hc he ho hr
  by_contra! hlarge
  have hprod := congrArg (fun x : ℕ => x * (1 + q ^ e)) hs
  simp only [add_mul] at hprod
  have hn := hrestore m q e hm hq hc (by omega) (by nlinarith only [hprod, hr])
  have hk := hcard m q e hn hq h5 hc he ho hlarge
  have hle : m * q ^ e ≤ A := by
    apply hA
    exact Set.mem_biUnion (x := (m * q ^ e).primeFactors.card)
      (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩
  have hmle : m ≤ m * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)
  have hv := Nat.padicValNat_le_self (p := 2) m
  omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R1
