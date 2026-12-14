import OMAStatements.S_mo_73437
import Mathlib

namespace Counter
private noncomputable def v (n : ℤ) : ℝ := if n ≤ 0 then (2:ℝ)^n else 2 - (2:ℝ)^(-n)
private noncomputable def a (n : ℤ) : ℝ := if n < 0 then 1/2 else if n = 0 then 1 else 2
private lemma vplus {n : ℤ} (hn : 0 ≤ n) : v n = 2 - (2:ℝ)^(-n) := by
  rcases hn.eq_or_lt with h | h
  · subst n; norm_num [v]
  · rw [v, if_neg (not_le.mpr h)]
private lemma balance (n : ℤ) : a n * (v (n+1)-v n) + (v (n-1)-v n) = 0 := by
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : n+1 ≤ 0 := by omega
    have h2 : n-1 ≤ 0 := by omega
    simp only [a, if_pos h, v, if_pos h1, if_pos h.le, if_pos h2]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  · subst n; norm_num [a,v]
  · rw [vplus (n := n+1) (by omega), vplus h.le, vplus (n := n-1) (by omega)]
    simp only [a, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]
    rw [show -(n+1) = -n-1 by omega, show -(n-1) = -n+1 by omega,
      zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    ring
end Counter

open Counter OMA.S_mo_73437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73437.main) := by
  intro h
  let α : ℤ → ℤ → ℝ := fun n _ => a n
  let b : ℤ → ℤ → ℝ := fun _ _ => 1
  let u : ℤ → ℤ → ℝ → ℝ := fun n _ _ => v n
  have hb : UniformBounds α b b b := by
    refine ⟨1/2, 2, by norm_num, ?_⟩
    intro n m
    dsimp [α,b,a]
    split_ifs <;> norm_num
  have hi : ∃ M : ℝ, ∀ n m, ‖u n m 0‖ ≤ M := by
    refine ⟨2, ?_⟩
    intro n m
    change ‖v n‖ ≤ 2
    rw [Real.norm_eq_abs, abs_le]
    by_cases hn : n ≤ 0
    · rw [v, if_pos hn]
      have hp := zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) n
      have hle := zpow_le_one_of_nonpos₀ (by norm_num : (1:ℝ) ≤ 2) hn
      constructor <;> linarith
    · rw [v, if_neg hn]
      have hp := zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-n)
      have hle := zpow_le_one_of_nonpos₀ (by norm_num : (1:ℝ) ≤ 2) (show -n ≤ 0 by omega)
      constructor <;> linarith
  have hs : IsSolution α b b b u := by
    intro n m t ht
    simpa [α,b,u,balance] using (hasDerivAt_const t (v n)).hasDerivWithinAt (s := Set.Ici 0)
  obtain ⟨k,hk⟩ := h α b b b hb u hi hs
  have hv (n : ℤ) : v n = k := tendsto_nhds_unique (f := u n 0) tendsto_const_nhds (hk n 0)
  have he := (hv 0).trans (hv 1).symm
  norm_num [v] at he
