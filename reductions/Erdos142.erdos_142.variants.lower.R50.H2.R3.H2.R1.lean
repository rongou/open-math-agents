import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1

open Filter Real

-- Quasipolynomial finite van der Waerden bound at fixed progression length.
-- The constant can absorb the finitely many small palettes.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ,
    ∃ M : ℕ, (M : ℝ) ≤ exp (C * (2 + log (q + 1 : ℝ)) ^ C) ∧
      ∀ f : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ M ∧
        ∀ i < k, f (a + i * d) = f a

-- Quasipolynomial growth on polylogarithmic inputs is sublinear.
def H2 : Prop :=
  ∀ C b : ℕ, ∀ᶠ N : ℕ in atTop,
    exp (C * (2 + log ((log N) ^ b + 1)) ^ C) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3.H2 := by
  intro hfinite hgrowth k hk _
  obtain ⟨C, _, hC⟩ := hfinite k hk
  filter_upwards [hgrowth C 4] with N hN
  intro q hq f
  obtain ⟨M, hM, hcolor⟩ := hC q
  obtain ⟨a, d, ha, hd, hend, hmono⟩ := hcolor f
  refine ⟨a, d, ha, hd, hend.trans ?_, hmono⟩
  have hlog := Real.log_le_log (by positivity : 0 < (q : ℝ) + 1) (add_le_add hq (le_refl 1))
  have hbase : 0 ≤ 2 + log (q + 1 : ℝ) := by
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q] : 1 ≤ (q : ℝ) + 1)
    linarith
  have hMN : (M : ℝ) ≤ N := hM.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase (add_le_add (le_refl 2) hlog) C)
      (Nat.cast_nonneg C))).trans hN)
  exact_mod_cast hMN

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1
