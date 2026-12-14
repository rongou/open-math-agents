import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2

/-! Count smooth windows first, then retain the windows that pass the carry tests. -/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2_H1_R1

open Finset

/-- A positive proportion of factorial-progression windows have only
fourth-root-smooth shifts, along an unbounded sequence of lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, 0 < A ∧ ∀ B : ℕ, 2 * (k + 1) ≤ B → ∀ L : ℕ, ∃ T ≥ L,
    let M := B.factorial ^ 2
    let W := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 4 ≤ M * T
    T ≤ A * W.card

/-- Within fourth-root-smooth windows a positive fraction survive the
finite digit tests. The fraction is uniform in the modulus and digit cutoff,
while the onset of the estimate may depend on both. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, 2 * (k + 1) ≤ B → ∀ d : ℕ, ∃ N : ℕ, ∀ T ≥ N,
    let M := B.factorial ^ 2
    let W := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 4 ≤ M * T
    ∃ S : Finset ℕ, S ⊆ W ∧ W.card ≤ C * S.card ∧
      ∀ t ∈ S, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        2 * M * T < p ^ d → p ∣ n - i →
          ∃ j ∈ Ico 1 (2 * n + 1), p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2.H1 := by
  intro hsmooth hcarry k
  obtain ⟨A, hA, ha⟩ := hsmooth k
  obtain ⟨C, hC, hc⟩ := hcarry k
  let D := 2 * (k + 1) * (A * C)
  let B := 4 * D
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 2 * (k + 1) ≤ B := by
    have h := Nat.le_mul_of_pos_right (2 * (k + 1)) (Nat.mul_pos hA hC)
    dsimp [B, D]
    omega
  refine ⟨B, hB, ?_⟩
  intro d L
  obtain ⟨N, hN⟩ := hc B hB d
  let M := B.factorial ^ 2
  obtain ⟨T, hT, hW⟩ := ha B hB (max (max L N) (B ^ 2 * M + B + 1))
  have htL : L ≤ T := (le_max_left L N).trans ((le_max_left _ _).trans hT)
  have htN : N ≤ T := (le_max_right L N).trans ((le_max_left _ _).trans hT)
  have ht : B ^ 2 * M + B + 1 ≤ T := (le_max_right _ _).trans hT
  obtain ⟨S, hS, hcard, htest⟩ := hN T htN
  have hmass : T ≤ (A * C) * S.card := by
    rw [mul_assoc]
    exact hW.trans (Nat.mul_le_mul_left A hcard)
  refine ⟨T, htL, S, hS.trans (filter_subset _ _), ?_, htest⟩
  change 2 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < S.card
  have hs := Nat.sqrt_le (M * T)
  have hroot : B * Nat.sqrt (M * T) ≤ T := by
    have hsq : (B * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := calc
      _ = B ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ hs
      _ = (B ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right T (by omega)
      _ = _ := by ring
    nlinarith
  have hdiv := Nat.div_mul_le_self T B
  have hbound : D * (T / B + Nat.sqrt (M * T) + 1) < T := by
    dsimp only [B] at hdiv hroot ht ⊢
    nlinarith
  by_contra! hsmall
  have h := hmass.trans (Nat.mul_le_mul_left (A * C) hsmall)
  dsimp only [D] at hbound
  nlinarith only [h, hbound]

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2_H1_R1
