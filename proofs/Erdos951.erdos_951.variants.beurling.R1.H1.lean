import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R1
import Mathlib

/-! If `a` were not the primes, the hypothesis gives `m` and infinitely many `n` with
`log₂ n < m |N(n) - n|`; the little-o bound `|N(x) - x| ≤ log x / (2m)` and
`log n ≤ 2 ⌊log₂ n⌋` (for `n ≥ 2`) contradict it. -/

namespace Erdos951Bridge

lemma log_le_natlog (n : ℕ) (hn : 2 ≤ n) : Real.log n / 2 ≤ (Nat.log 2 n : ℝ) := by
  have hk1 : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hlt2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hnpos (by exact_mod_cast hlt2)
  have h2 := Real.log_two_lt_d9
  have h3 : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hk1
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  nlinarith

end Erdos951Bridge

theorem OMA.solution : OMA.R_Erdos951_erdos_951_variants_beurling_R1.H1 := by
  intro h a ha ho
  obtain ⟨h1, hmono, htend⟩ := ha
  by_contra hne
  have hex : ∃ i : ℕ, a i ≠ (Nat.nth Nat.Prime i : ℝ) := by
    by_contra hall
    push_neg at hall
    exact hne (funext fun i => by simp [hall i])
  have hunb : ∀ M : ℕ, ∃ i : ℕ, (M : ℝ) < a i := fun M =>
    (htend.eventually_gt_atTop (M : ℝ)).exists
  obtain ⟨m, hm, hfreq⟩ := h a h1 hmono hunb hex
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (ho (by positivity : (0 : ℝ) < 1 / (2 * m)))
  obtain ⟨n, hnN, hlt⟩ := hfreq (max ⌈X⌉₊ 2)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN
  have hnX : X ≤ n := Nat.ceil_le.mp (le_trans (le_max_left _ _) hnN)
  have hb := hX n hnX
  simp only [Real.norm_eq_abs] at hb
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [abs_of_nonneg hlogn] at hb
  have hk := Erdos951Bridge.log_le_natlog n hn2
  have hlt' := (Nat.cast_lt (α := ℝ)).mpr hlt
  push_cast [Nat.cast_natAbs, Int.cast_abs] at hlt'
  have h3 := mul_le_mul_of_nonneg_right hb hm'.le
  have h4 : 1 / (2 * (m : ℝ)) * Real.log n * m = Real.log n / 2 := by field_simp
  linarith
