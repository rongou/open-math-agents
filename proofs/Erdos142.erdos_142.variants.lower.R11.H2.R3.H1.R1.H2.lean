import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R11.H2.R3.H1.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R11.H2.R3.H1.R2.H2.lean (via LTS Wiki)

/-! A dyadic upper bound for the reciprocal sum of a finite set. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1.H2 := by
  intro S
  let n := S.sup (Nat.log 2) + 1
  let w (x j : ℕ) : ℝ := if 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) then ((2 : ℝ) ^ j)⁻¹ else 0
  have hw (x j : ℕ) : 0 ≤ w x j := by
    unfold w
    split <;> positivity
  refine ⟨n, ?_⟩
  calc
    _ ≤ ∑ x ∈ S, ∑ j ∈ Finset.range n, w x j := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hz : x = 0
      · subst x
        simpa using Finset.sum_nonneg (s := Finset.range n) (fun j _ => hw 0 j)
      let j := Nat.log 2 x
      have hj : j ∈ Finset.range n :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Nat.log 2) hx))
      have hl : 2 ^ j ≤ x := Nat.pow_log_le_self 2 hz
      have hu : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) x
      apply le_trans _ (Finset.single_le_sum (fun i _ => hw x i) hj)
      simp [w, hl, hu]
      apply inv_anti₀ (by positivity)
      exact_mod_cast hl
    _ = ∑ j ∈ Finset.range n, ∑ x ∈ S, w x j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp [w, ← Finset.sum_filter, div_eq_mul_inv]
