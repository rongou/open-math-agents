import OMAStatements.S_mo_187527
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open OMA.S_mo_187527

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h1 h0
  have hnorm_scale : ∀ (k : ℕ) (ξ : E),
      ‖((2 : ℝ) ^ (-(k : ℤ))) • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ k := by
    intro k ξ
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
      zpow_neg, zpow_natCast, inv_mul_eq_div]
  have hsupp : ∀ (j : ℕ) (ξ : E),
      (‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) → dyadicPiece φ (j + 1) ξ = 0 := by
    intro j ξ h
    simp only [dyadicPiece]
    rcases h with hle | hge
    · have ha : ‖((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ‖ ≤ 1 := by
        have : (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, hnorm_scale, div_le_one (by positivity : (0 : ℝ) < 2 ^ (j + 1)), pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have hb : ‖((2 : ℝ) ^ (-(j : ℤ))) • ξ‖ ≤ 1 := by
        rw [hnorm_scale, div_le_one (by positivity : (0 : ℝ) < 2 ^ j)]
        exact hle
      rw [h1 _ ha, h1 _ hb, sub_self]
    · have ha : 2 ≤ ‖((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ‖ := by
        have : (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, hnorm_scale, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
        calc (2 : ℝ) * 2 ^ (j + 1) = 2 ^ (j + 2) := by rw [pow_succ']; ring
          _ ≤ ‖ξ‖ := hge
      have hb : 2 ≤ ‖((2 : ℝ) ^ (-(j : ℤ))) • ξ‖ := by
        rw [hnorm_scale, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)]
        calc (2 : ℝ) * 2 ^ j ≤ 2 ^ (j + 2) := by
              rw [pow_add]; norm_num; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
          _ ≤ ‖ξ‖ := hge
      rw [h0 _ ha, h0 _ hb, sub_self]
  have hpart : ∀ (N : ℕ) (ξ : E),
      ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ =
        φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) := by
    intro N ξ
    induction N with
    | zero =>
      simp [dyadicPiece]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, dyadicPiece]
      have : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      ring
  refine ⟨hsupp, hpart, fun ξ => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖ξ‖ ≤ (2 : ℝ) ^ N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
    refine ⟨N, hN.le.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hvanish : ∀ k : ℕ, k ∉ Finset.range (N + 1) → dyadicPiece φ k ξ = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    apply hsupp j ξ
    left
    calc ‖ξ‖ ≤ (2 : ℝ) ^ N := hN
      _ ≤ (2 : ℝ) ^ j := by
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : HasSum (fun k => dyadicPiece φ k ξ) (∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ) :=
    hasSum_sum_of_ne_finset_zero hvanish
  have hval : ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ = 1 := by
    rw [hpart N ξ]
    apply h1
    rw [hnorm_scale, div_le_one (by positivity : (0 : ℝ) < 2 ^ N)]
    exact hN
  rw [hval] at hsum
  exact ⟨hsum, hsum.tsum_eq⟩
