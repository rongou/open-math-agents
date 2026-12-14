import OMAStatements.S_mo_104538
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_104538.main := by
  intro V W _ _ _ _ NefV AmpleV EffV NefW AmpleW EffW
    hNefV_smul hAmpleV_smul hNef_AmpleV hAmpleW_smul hEffW_smul
    pull hpull_Nef hpull_Ample hpull_Eff
  have hstep : ∀ (D A E : V) (k h : ℚ),
      D ∈ NefV → A ∈ AmpleV → 0 < k → k < h → k • D = A + E →
      D - (1 / h) • E ∈ AmpleV := by
    intro D A E k h hD hA hk hkh hkD
    have hh_pos : 0 < h := lt_trans hk hkh
    have hh_ne : h ≠ 0 := ne_of_gt hh_pos
    have hhk_nonneg : 0 ≤ h - k := sub_nonneg.mpr (le_of_lt hkh)
    have hD' : (h - k) • D + A ∈ AmpleV :=
      hNef_AmpleV ((h - k) • D) A (hNefV_smul (h - k) D hhk_nonneg hD) hA
    have hinv_pos : 0 < (1 / h : ℚ) := div_pos one_pos hh_pos
    have heq : D - (1 / h) • E = (1 / h) • ((h - k) • D + A) := by
      have hE : E = k • D - A := eq_sub_of_add_eq' hkD.symm
      rw [hE, smul_sub, smul_add, smul_smul, smul_smul, sub_sub_eq_add_sub, add_sub_right_comm]
      have hcoef : (1 : ℚ) - (1 / h) * k = (1 / h) * (h - k) := by
        field_simp
      calc D - ((1 / h) * k) • D + (1 / h) • A
          = ((1 : ℚ) - (1 / h) * k) • D + (1 / h) • A := by rw [sub_smul, one_smul]
        _ = ((1 / h) * (h - k)) • D + (1 / h) • A := by rw [hcoef]
    rw [heq]
    exact hAmpleV_smul (1 / h) ((h - k) • D + A) hinv_pos hD'
  have hchar : ∀ D ∈ NefV,
      (∃ (k : ℚ) (A E : V), 0 < k ∧ A ∈ AmpleV ∧ E ∈ EffV ∧ k • D = A + E) ↔
      (∃ (ε : ℚ) (E : V), 0 < ε ∧ E ∈ EffV ∧ D - ε • E ∈ AmpleV) := by
    intro D hD
    constructor
    · rintro ⟨k, A, E, hk, hA, hE, hkD⟩
      refine ⟨1 / (k + 1), E, div_pos one_pos (by linarith), hE, ?_⟩
      exact hstep D A E k (k + 1) hD hA hk (by linarith) hkD
    · rintro ⟨ε, E, hε, hE, hA⟩
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      refine ⟨1 / ε, (1 / ε) • (D - ε • E), E, div_pos one_pos hε,
        hAmpleV_smul (1 / ε) _ (div_pos one_pos hε) hA, hE, ?_⟩
      rw [smul_sub, smul_smul, one_div_mul_cancel hε_ne, one_smul, sub_add_cancel]
  refine ⟨hchar, hstep, ?_⟩
  intro D hD hbig
  refine ⟨hpull_Nef D hD, ?_⟩
  rcases (hchar D hD).mp hbig with ⟨ε, E, hε, hE, hA⟩
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hpullA : pull D - ε • pull E ∈ AmpleW := by
    rw [← map_smul, ← map_sub]
    exact hpull_Ample (D - ε • E) hA
  refine ⟨1 / ε, (1 / ε) • (pull D - ε • pull E), pull E,
    div_pos one_pos hε, hAmpleW_smul (1 / ε) _ (div_pos one_pos hε) hpullA,
    hpull_Eff E hE, ?_⟩
  rw [smul_sub, smul_smul, one_div_mul_cancel hε_ne, one_smul, sub_add_cancel]
