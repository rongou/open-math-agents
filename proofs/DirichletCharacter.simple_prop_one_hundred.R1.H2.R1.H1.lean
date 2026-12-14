import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-!
# DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H1

Take `o T = max 0 ((N - Nd) / N)` (with `x / 0 = 0`). Then `(1 - o T) N ≤ Nd` for every `T`, and
`(k - 1) N ≤ k Nd` for large `T` gives `0 ≤ o T ≤ 1 / k`, so `o → 0`.
-/

open ZetaZeros Filter Asymptotics Topology

namespace OMAdirH1

lemma frac_le (k a b : ℕ) (hk : 1 ≤ k) (h : (k - 1) * a ≤ k * b) :
    ((a : ℝ) - b) / a ≤ 1 / k := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp only [Nat.cast_zero, zero_sub, div_zero]; positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : ((k - 1 : ℕ) : ℝ) * a ≤ k * b := by exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at hr
  rw [div_le_div_iff₀ ha' hk']
  nlinarith

lemma bound (a b : ℕ) : (1 - max 0 (((a : ℝ) - b) / a)) * a ≤ b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rcases le_total (((a : ℝ) - b) / a) 0 with h | h
  · rw [max_eq_left h]
    rw [div_nonpos_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · rw [max_eq_right h]
    have : (1 - ((a : ℝ) - b) / a) * a = b := by field_simp; ring
    rw [this]

end OMAdirH1

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _ χ hχ
  refine ⟨fun T => max 0 (((N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)
      - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ))
      / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)), ?_, fun T _ => OMAdirH1.bound _ _⟩
  show _ =o[atTop] (fun _ => (1 : ℝ))
  rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have h1k : 1 / (k : ℝ) < δ := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hδ] at hk
    linarith
  obtain ⟨T₀, hT₀⟩ := h M χ hχ k hk1
  refine ⟨T₀, fun T hT => ?_⟩
  have hf := OMAdirH1.frac_le k _ _ hk1 (hT₀ T hT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  exact max_lt hδ (by linarith)
