import OMAStatements.S_mo_237098
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hm : StrictMono OMA.S_mo_237098.ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold OMA.S_mo_237098.ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  refine ⟨fun t => by ring, fun n => ?_, hm, Set.infinite_range_of_injective hm.injective⟩
  unfold OMA.S_mo_237098.ratio
  have h : (0 : ℚ) < 2 * ((n : ℚ) + 3) := by positivity
  rw [lt_div_iff₀ h]
  nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
