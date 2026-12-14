import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.lean of this repository (Apache 2.0), adapted to this identical step.
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1`

Proves that every unitary perfect number satisfies `6 ≤ n` by ruling out `n ∈ {1, 2, 3, 4, 5}`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3.H1 := by
  intro n hup
  by_contra hlt
  have hle : n ≤ 5 := by omega
  have hpos : 0 < n := hup.2
  have hsum : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hup.1
  interval_cases n <;> exact absurd hsum (by decide)
