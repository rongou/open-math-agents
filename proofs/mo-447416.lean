import OMAStatements.S_mo_447416
import Mathlib
open OMA.S_mo_447416 Set MeasureTheory Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_447416.main := by
  intro γ hγ hsmall
  have bound (n : ℕ) : volume (good n γ) ≤ (ENNReal.ofReal (1-γ))^n := by
    have sub : good n γ ⊆ univ.pi (fun _ : Fin n => Icc γ 1) := by
      intro ω h i _
      have hn : (Pi.single i (1 : ℤ)) ≠ (0 : Fin n → ℤ) := by
        intro he
        simpa using congrFun he i
      have hd := h.2 (Pi.single i 1) hn
      have hi := h.1 i
      simp [Pi.single_apply, ite_mul, apply_ite abs, abs_of_nonneg hi.1] at hd
      exact ⟨hd, hi.2⟩
    calc
      _ ≤ _ := measure_mono sub
      _ = _ := by rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
  refine ⟨bound, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) (fun _ => bot_le) bound⟩
  rw [ENNReal.ofReal_lt_one]
  linarith
