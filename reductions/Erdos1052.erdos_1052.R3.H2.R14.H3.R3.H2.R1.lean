import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1

-- An element of exact order twice d has its d-th power equal to minus one.
def H1 : Prop :=
  ∀ P r d : ℕ, P.Prime → 0 < d → orderOf (r : ZMod P) = 2 * d →
    P ∣ r ^ d + 1

-- Uniform control of the half-orders that occur at the largest prime.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n P r d k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 2 ≤ d →
    orderOf (r : ZMod P) = 2 * d → n.factorization r = d * (2 * k + 1) →
    d ≤ D

-- At each fixed half-order, bound the possible bases independently of k.
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ R : ℕ, ∀ n P r k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → orderOf (r : ZMod P) = 2 * d →
    n.factorization r = d * (2 * k + 1) → r ≤ R

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H2 := by
  classical
  intro hdiv horders hbases
  obtain ⟨D, hD⟩ := horders
  let R (d : ℕ) := if hd : 2 ≤ d then (hbases d hd).choose else 0
  let M := (Finset.range (D + 1)).sup (fun d => R d ^ d + 1)
  refine ⟨M + 1, ?_⟩
  intro n P r d k hn hP hmax hr hodd hd ho he
  have hdD := hD n P r d k hn hP hmax hr hodd hd ho he
  have hrR : r ≤ R d := by
    simpa only [R, dif_pos hd] using
      (hbases d hd).choose_spec n P r k hn hP hmax hr hodd ho he
  have hp : P ≤ r ^ d + 1 := Nat.le_of_dvd (by positivity)
    (hdiv P r d (Nat.prime_of_mem_primeFactors hP) (by omega) ho)
  have hM : R d ^ d + 1 ≤ M := Finset.le_sup (f := fun i => R i ^ i + 1)
    (Finset.mem_range.mpr (by omega : d < D + 1))
  have hPM := hp.trans ((Nat.add_le_add_right (Nat.pow_le_pow_left hrR d) 1).trans hM)
  have sub : n.primeFactors ⊆ Finset.range (M + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hmax q hq).trans hPM))
  simpa using Finset.card_le_card sub

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1
