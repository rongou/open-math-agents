-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
/-! Convert valuation-power witnesses into arbitrarily small terms of the p-adic product. -/

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  rintro h α p hp ⟨ε, hε, hev⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  have hcore := h α p hp ⟨j + 1, B, Nat.succ_pos j, by
    intro n hn
    push_cast
    have := (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hj
    nlinarith [mul_le_mul_of_nonneg_left (hB n hn) (by positivity : 0 ≤ (j : ℝ) + 1)]⟩
  let f (n : ℕ) : ℝ := n * padicNorm p n * distToNearestInt (n * α)
  have nonneg (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Rat.cast_nonneg.mpr (padicNorm.nonneg _)))
      (abs_nonneg _)
  have : Fact p.Prime := ⟨hp⟩
  have small (δ : ℝ) (hδ : 0 < δ) : ∃ᶠ n in atTop, f n ≤ δ := by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, hlt⟩ := hcore (i + 1) (max N 1) (Nat.succ_pos i)
    refine ⟨n, by omega, ?_⟩
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnorm : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
      rw [padicNorm.eq_zpow_of_nonzero hnq, padicValRat.of_nat, zpow_neg, zpow_natCast]
      push_cast
      rfl
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    apply le_trans _ hi.le
    dsimp only [f]
    rw [hnorm]
    calc
      _ = ((n : ℝ) * distToNearestInt (n * α)) / (p : ℝ) ^ padicValNat p n := by ring
      _ ≤ 1 / ((i : ℝ) + 1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        push_cast at hlt
        linarith only [hlt]
  change atTop.liminf f = 0
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    rw [zero_add]
    exact liminf_le_of_frequently_le (small δ hδ) (isBoundedUnder_of ⟨0, nonneg⟩)
  · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le (small 1 zero_lt_one))
      (Eventually.of_forall nonneg)
