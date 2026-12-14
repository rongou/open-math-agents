import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e970f0a7e4363738ebce731cc1428e1f83ad1a11/proofs/Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H1.lean
-- Use Mathlib's factorial coprimality criterion directly.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1.H1 := by
  have checked : ∀ x ∈ List.range' 1001 1500, ∃ d ∈ List.range' 1 200,
      Nat.Coprime (x ^ 2 + d) (Nat.factorial 2500) := by decide +kernel
  intro x hx _ h
  obtain ⟨d, hd, hc⟩ := checked x (List.mem_range'_1.2 (by omega))
  obtain ⟨hd₁, hd₂⟩ := List.mem_range'_1.1 hd
  refine ⟨x^2 + d, Finset.mem_Ioo.2 ⟨by omega, by nlinarith⟩, ?_⟩
  have hp : 1 < x^2 + d := by nlinarith
  by_contra hnp
  have hm := (Nat.coprime_factorial_iff hp.ne').1 hc
  have hh := Nat.minFac_sq_le_self hp.le hnp
  have hu : x^2 ≤ 2500^2 := Nat.pow_le_pow_left h 2
  have hl : 2501^2 ≤ (x^2+d).minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega
