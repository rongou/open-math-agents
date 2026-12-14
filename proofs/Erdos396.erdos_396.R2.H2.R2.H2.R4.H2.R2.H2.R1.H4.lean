import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1.H4: hypothesis H4 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1
-- H4 := for B large the error (2D)(k+1)(T/B + sqrt(MT) + 1) is at most T for all large T.
-- Proof: with K = 2D(k+1) and B = 4K + k + 2 each of the three terms is at most T/4 once T >= 16 K^2 M + 4K.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H4 := by
  intro k D hD
  set K := 2 * D * (k + 1) with hK
  refine ⟨4 * K + k + 2, by omega, by omega, ?_⟩
  intro M
  refine ⟨16 * K ^ 2 * M + 4 * K, ?_⟩
  intro T hT
  have e : 2 * D * ((k + 1) * (T / (4 * K + k + 2) + Nat.sqrt (M * T) + 1))
      = K * (T / (4 * K + k + 2)) + K * Nat.sqrt (M * T) + K := by
    rw [hK]; ring
  rw [e]
  have h1 : K * (T / (4 * K + k + 2)) * 4 ≤ T := by
    have a := Nat.div_mul_le_self T (4 * K + k + 2)
    have b : K * (T / (4 * K + k + 2)) * 4 ≤ T / (4 * K + k + 2) * (4 * K + k + 2) := by
      nlinarith [Nat.zero_le (T / (4 * K + k + 2))]
    omega
  have hs := Nat.sqrt_le (M * T)
  have h2 : 4 * (K * Nat.sqrt (M * T)) ≤ T := by
    rw [← mul_assoc]
    have hT2 : 16 * K ^ 2 * M ≤ T := by omega
    have : (4 * K * Nat.sqrt (M * T)) * (4 * K * Nat.sqrt (M * T)) ≤ T * T := by
      have c1 : (4 * K * Nat.sqrt (M * T)) * (4 * K * Nat.sqrt (M * T))
          = 16 * K ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      rw [c1]
      calc 16 * K ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) ≤ 16 * K ^ 2 * (M * T) :=
            Nat.mul_le_mul_left _ hs
        _ = (16 * K ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hT2
    exact Nat.mul_self_le_mul_self_iff.mp this
  have h3 : 4 * K ≤ T := by omega
  omega
