import OMAStatements.S_mo_482706
import Mathlib
open OMA.S_mo_482706
theorem OMA.solution : type_of% @OMA.S_mo_482706.main := by
  intro n hn ⟨rep, hrep⟩
  refine (Set.finite_range fun r => (rep r).trace).not_infinite ((Set.infinite_range_of_injective (f := fun k : ℕ => ((k : ℂ) + 1) * n) fun k l h => by simpa [hn.ne'] using h).mono ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨r, b, hb, -, he⟩ := hrep (((k : ℂ) + 1) • 1) (by simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Nat.cast_add_one_ne_zero])
  exact ⟨r, by simpa [Matrix.trace_conj hb, mul_comm] using congrArg Matrix.trace he⟩
