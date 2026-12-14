import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3

/-! A density reduction for the large-prime condition on factorial progressions. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1

-- Positive upper density along the factorial progression of blocks passing
-- the first-power test. The multiplicity of a divisor plays no role here.
def H1 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, ∃ X ≥ Y,
    X < D * ((Finset.range X).filter fun a =>
      L < (2 * L).factorial * a ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p → p ∣ ((2 * L).factorial * a - i).centralBinom).card

-- Repeated-prime deficits alone have density zero. For a fixed prime,
-- arbitrarily many carries occur off a density-zero set while high
-- valuations have geometrically small density. Beyond a fixed cutoff
-- a deficit counted here requires a square divisor.
def H2 : Prop :=
  ∀ L D : ℕ, 6 ≤ L → 0 < D → ∃ Y : ℕ, ∀ X ≥ Y,
    D * ((Finset.range X).filter fun a =>
      ∃ i ∈ Finset.Icc 1 L, ∃ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p ∧ 2 ≤ ((2 * L).factorial * a - i).factorization p ∧
        ((2 * L).factorial * a - i).centralBinom.factorization p <
          ((2 * L).factorial * a - i).factorization p).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3.H2 := by
  classical
  intro hfirst hrepeat L hL
  obtain ⟨D, hD, hfreq⟩ := hfirst L hL
  obtain ⟨Y, hY⟩ := hrepeat L D hL hD
  obtain ⟨X, hX, hgood⟩ := hfreq Y
  have hbad := hY X hX
  by_contra! hn
  apply (Nat.not_lt_of_ge hbad) (lt_of_lt_of_le hgood (Nat.mul_le_mul_left D
    (Finset.card_le_card ?_)))
  intro a ha
  obtain ⟨haX, hLt, ha⟩ := Finset.mem_filter.mp ha
  obtain ⟨i, hi, hiL, p, hp, hpL, hlt⟩ :=
    hn ((2 * L).factorial * a) (dvd_mul_right _ _) hLt
  let n := (2 * L).factorial * a - i
  change n.centralBinom.factorization p < n.factorization p at hlt
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hiI := Finset.mem_Icc.mpr ⟨hi, hiL⟩
  have hd : p ∣ n.centralBinom := ha i hiI p hmem hpL
  have hone := (hp.pow_dvd_iff_le_factorization n.centralBinom_pos.ne').1
    (show p ^ 1 ∣ n.centralBinom by simpa using hd)
  exact Finset.mem_filter.mpr ⟨haX, i, hiI, p, hmem, hpL, (show 2 ≤ n.factorization p by omega), hlt⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1
