import OMAStatements.S_mo_369329
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith

open OMA.S_mo_369329

private lemma periodize_bound (φ : SchwartzMap ℝ ℂ) (a : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ x ∈ Set.Icc (a - 1) (a + 1), ∀ n : ℤ, ‖φ (x - (n : ℝ))‖ ≤ u n := by
  obtain ⟨C₀, _, hC₀⟩ := φ.decay 0 0
  obtain ⟨C₂, _, hC₂⟩ := φ.decay 2 0
  let M₀ : ℝ := max C₀ 0
  let M₂ : ℝ := max C₂ 0
  let N : ℕ := 2 * (Nat.ceil (|a| + 2) + 2)
  let u : ℤ → ℝ := fun n =>
    (if n.natAbs < N then M₀ else 0) + 4 * M₂ * (1 / ((n : ℝ) ^ 2))
  have hsum1 : Summable (fun n : ℤ => if n.natAbs < N then M₀ else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) ?_
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hge : N ≤ n.natAbs := by omega
    simp [Nat.not_lt.mpr hge]
  have hsum2 : Summable (fun n : ℤ => 4 * M₂ * (1 / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left (4 * M₂)
  refine ⟨u, hsum1.add hsum2, ?_⟩
  intro x hx n
  have hM₀_ge : C₀ ≤ M₀ := le_max_left _ _
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₂_ge : C₂ ≤ M₂ := le_max_left _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hterm2_nn : 0 ≤ 4 * M₂ * (1 / ((n : ℝ) ^ 2)) := by positivity
  by_cases hn : n.natAbs < N
  · have h0 : ‖φ (x - (n : ℝ))‖ ≤ C₀ := by
      have := hC₀ (x - (n : ℝ))
      simpa using this
    simp only [u, if_pos hn]
    linarith
  · simp only [u, if_neg hn, zero_add]
    have hge : (N : ℝ) ≤ |(n : ℝ)| := by
      have h1 : N ≤ n.natAbs := Nat.le_of_not_lt hn
      have h2 : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← h2]
      exact_mod_cast h1
    have hNge : 2 * (|a| + 1) ≤ (N : ℝ) := by
      have h1 : |a| + 2 ≤ (Nat.ceil (|a| + 2) : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) = 2 * ((Nat.ceil (|a| + 2) : ℝ) + 2) := by
        simp [N]
      linarith
    have hxabs : |x| ≤ |a| + 1 := by
      rw [abs_le]
      rcases hx with ⟨hlo, hhi⟩
      constructor <;> linarith [le_abs_self a, neg_le_abs a]
    have hhalf : |(n : ℝ)| / 2 ≤ |x - (n : ℝ)| := by
      have htri : |(n : ℝ)| - |x| ≤ |x - (n : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) x
        rw [abs_sub_comm] at this
        exact this
      linarith
    have hnpos : 0 < |(n : ℝ)| := by linarith [abs_nonneg a]
    have hsq : ((n : ℝ) ^ 2) / 4 ≤ ‖x - (n : ℝ)‖ ^ 2 := by
      have h1 : (|(n : ℝ)| / 2) ^ 2 ≤ |x - (n : ℝ)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      rw [Real.norm_eq_abs]
      have h2 : (|(n : ℝ)| / 2) ^ 2 = (n : ℝ) ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        norm_num
      linarith
    have h2 := hC₂ (x - (n : ℝ))
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at h2
    have hmul : ((n : ℝ) ^ 2 / 4) * ‖φ (x - (n : ℝ))‖ ≤ M₂ := by
      calc ((n : ℝ) ^ 2 / 4) * ‖φ (x - (n : ℝ))‖
          ≤ ‖x - (n : ℝ)‖ ^ 2 * ‖φ (x - (n : ℝ))‖ :=
            mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ ≤ C₂ := h2
        _ ≤ M₂ := hM₂_ge
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hnpos)
    rw [mul_one_div, le_div_iff₀ hn2_pos]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu, hle⟩ := periodize_bound φ x
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => hle x ⟨by linarith, by linarith⟩ n) hu
  · intro x
    unfold periodize
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    congr 1
    ext n
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 1
    ring
  · rw [continuous_iff_continuousAt]
    intro a
    obtain ⟨u, hu, hle⟩ := periodize_bound φ a
    have hcont_sub : Continuous (fun y : Set.Icc (a - 1) (a + 1) => periodize φ y.1) := by
      unfold periodize
      refine continuous_tsum ?_ hu (fun n y => hle y.1 y.2 n)
      intro n
      exact φ.continuous.comp (continuous_subtype_val.sub continuous_const)
    have hcontOn : ContinuousOn (periodize φ) (Set.Icc (a - 1) (a + 1)) :=
      continuousOn_iff_continuous_restrict.mpr hcont_sub
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
