import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1

-- Factorial coprimality certificate method adapted from the merged Oppermann proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e970f0a7e4363738ebce731cc1428e1f83ad1a11/proofs/Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H1.lean

private def candidate (n x : ℕ) : ℕ := x ^ 2 + (2 * n + 1 - x) ^ 2

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1_H2_R1.H1 := by
  have checked : ∀ n ∈ List.range' 1001 1000, ∃ x ∈ List.range' 1 80,
      Nat.Coprime (candidate n x) (Nat.factorial 4100) := by
    decide +kernel
  intro n hn h
  obtain ⟨x, hx, hc⟩ := checked n (List.mem_range'_1.2 (by omega))
  have hx' := List.mem_range'_1.1 hx
  refine ⟨x, by omega, by omega, ?_⟩
  change (candidate n x).Prime
  have hb : 2 ≤ 2 * n + 1 - x := by omega
  have hp : 1 < candidate n x := by unfold candidate; nlinarith
  by_contra hnp
  have hmin := (Nat.coprime_factorial_iff hp.ne').1 hc
  have hsq := Nat.minFac_sq_le_self hp.le hnp
  have hb' : 2 * n + 1 - x ≤ 4000 := by omega
  have hu : candidate n x ≤ 80 ^ 2 + 4000 ^ 2 :=
    Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left hb' 2)
  have hl : 4101 ^ 2 ≤ (candidate n x).minFac ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega
