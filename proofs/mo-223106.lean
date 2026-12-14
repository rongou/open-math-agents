import OMAStatements.S_mo_223106
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_223106.main := by
  intro Ω _ μ _ X hX hmean h1 h0 hm1
  have hconst1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hconst0 : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_const 0
  have hint_sub1 : Integrable (fun ω => max (X ω - 1) 0) μ :=
    (hX.sub hconst1).sup hconst0
  have hint_pos : Integrable (fun ω => max (X ω) 0) μ :=
    hX.sup hconst0
  have hint_add1 : Integrable (fun ω => max (X ω + 1) 0) μ :=
    (hX.add hconst1).sup hconst0
  have hle1 : ∀ᵐ ω ∂μ, X ω ≤ 1 := by
    have hnn : 0 ≤ᵐ[μ] fun ω => max (X ω - 1) 0 :=
      Filter.Eventually.of_forall fun ω => le_max_right _ _
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint_sub1).mp h1
    filter_upwards [hzero] with ω hω
    simp only [Pi.zero_apply] at hω
    have : X ω - 1 ≤ 0 := by linarith [le_max_left (X ω - 1) 0, hω]
    linarith
  have hge_neg1 : ∀ᵐ ω ∂μ, -1 ≤ X ω := by
    have hXadd1 : Integrable (fun ω => X ω + 1) μ := hX.add hconst1
    have hint_diff : Integrable (fun ω => max (X ω + 1) 0 - (X ω + 1)) μ :=
      hint_add1.sub hXadd1
    have hnn : 0 ≤ᵐ[μ] fun ω => max (X ω + 1) 0 - (X ω + 1) :=
      Filter.Eventually.of_forall fun ω => sub_nonneg.mpr (le_max_left _ _)
    have hint_eq : (∫ ω, (max (X ω + 1) 0 - (X ω + 1)) ∂μ) = 0 := by
      rw [integral_sub hint_add1 hXadd1, integral_add hX hconst1,
          integral_const, probReal_univ, one_smul, hm1, hmean]
      ring
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint_diff).mp hint_eq
    filter_upwards [hzero] with ω hω
    simp only [Pi.zero_apply] at hω
    have hge0 : 0 ≤ max (X ω + 1) 0 := le_max_right _ _
    linarith
  have habs_eq : ∀ ω, |X ω| = 2 * max (X ω) 0 - X ω := by
    intro ω
    rcases le_total (X ω) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hint_abs : Integrable (fun ω => |X ω|) μ := hX.abs
  have hint_one_sub : Integrable (fun ω => 1 - |X ω|) μ := hconst1.sub hint_abs
  have hnn_one_sub : 0 ≤ᵐ[μ] fun ω => 1 - |X ω| := by
    filter_upwards [hle1, hge_neg1] with ω h1' h2'
    simp only [Pi.zero_apply]
    have : |X ω| ≤ 1 := abs_le.mpr ⟨h2', h1'⟩
    linarith
  have hint_one_sub_eq : (∫ ω, (1 - |X ω|) ∂μ) = 0 := by
    have hIabs : (∫ ω, |X ω| ∂μ) = 1 := by
      have hfun : (fun ω => |X ω|) = fun ω => 2 * max (X ω) 0 - X ω := funext habs_eq
      rw [hfun, integral_sub (hint_pos.const_mul 2) hX, integral_const_mul, h0, hmean]
      ring
    rw [integral_sub hconst1 hint_abs, integral_const, probReal_univ, one_smul, hIabs]
    ring
  have hzero_final := (integral_eq_zero_iff_of_nonneg_ae hnn_one_sub hint_one_sub).mp hint_one_sub_eq
  filter_upwards [hzero_final] with ω hω
  simp only [Pi.zero_apply] at hω
  linarith
