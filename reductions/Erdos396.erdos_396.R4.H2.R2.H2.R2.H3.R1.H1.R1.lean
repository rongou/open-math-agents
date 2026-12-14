import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1

/-! A counting reduction using a sieve for large prime squares. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1_H1_R1

open scoped BigOperators

-- Count candidates with one upper-half digit after a single division by p.
-- Only primes through T are screened for square divisibility at this stage.
def H1 : Prop :=
  ∀ k : ℕ,
    let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
    ∃ T : ℕ, 2 * k + 2 ≤ T ∧ ∀ L : ℕ, ∃ X ≥ L, ∃ S : Finset ℕ,
      2 * (k + 1) * X / T < S.card ∧
      ∀ m ∈ S, m ∈ Finset.Icc 1 X ∧
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p →
          let x := m * M - 1 - i
          p ∣ x → (p ≤ T → ¬ p ^ 2 ∣ x) ∧
            0 < ((Nat.digits p (x / p)).filter (fun d => decide (p ≤ 2 * d))).length

-- Large prime squares in a fixed progression occupy a small exceptional set.
def H2 : Prop :=
  ∀ A k T : ℕ, 0 < A → 2 * k + 2 ≤ T →
    ∃ L : ℕ, ∀ X ≥ L, ∃ B : Finset ℕ, B.card ≤ 2 * (k + 1) * X / T ∧
      ∀ m ∈ Finset.Icc 1 X, ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → T < p → p ^ 2 ∣ m * A - 1 - i → m ∈ B

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1.H1 := by
  intro candidates squares k
  let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
  have hM : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (Finset.mem_filter.mp hp).2.pos _
  obtain ⟨T, hT, hS⟩ := candidates k
  obtain ⟨L, hB⟩ := squares M k T hM hT
  obtain ⟨X, hX, S, sizeS, good⟩ := hS L
  obtain ⟨B, sizeB, bad⟩ := hB X hX
  obtain ⟨m, hm, hmB⟩ := Finset.exists_mem_notMem_of_card_lt_card (sizeB.trans_lt sizeS)
  obtain ⟨hrange, hgood⟩ := good m hm
  refine ⟨m, (Finset.mem_Icc.mp hrange).1, ?_⟩
  intro p hp hpk i hi hd
  let x := m * M - 1 - i
  obtain ⟨small, digit⟩ := hgood i hi p hp hpk hd
  have hsq : ¬ p ^ 2 ∣ x := by
    by_cases ht : p ≤ T
    · exact small ht
    · exact fun h => hmB (bad m hrange i hi p hp (by omega) h)
  change x.factorization p ≤ ((Nat.digits p (x / p ^ (x.factorization p))).filter _).length
  by_cases hx : x = 0
  · simp [hx]
  have hlt : x.factorization p < 2 := by
    exact lt_of_not_ge fun h => hsq ((hp.pow_dvd_iff_le_factorization hx).2 h)
  by_cases he : x.factorization p = 0
  · simp [he]
  have hone : x.factorization p = 1 := by omega
  simpa [hone, x, M] using (show 1 ≤ ((Nat.digits p (x / p)).filter
    (fun d => decide (p ≤ 2 * d))).length from digit)

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1_H1_R1
