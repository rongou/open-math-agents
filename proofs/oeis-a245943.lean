import OMAStatements.S_oeis_a245943
import Mathlib

open OMA.S_oeis_a245943

theorem OMA.solution : type_of% @OMA.S_oeis_a245943.main := by
  intro a b b' h r _ L
  obtain ⟨t, rfl⟩ : ∃ t, b' = b + 2*t := ⟨(b'-b)/2, by omega⟩
  have hc : ∀ x, step a (b+2*t) (x+2*t) = step a b x + 2*t := by
    intro x; unfold step
    rw [show ((b+2*t:ℤ):ℚ)/2 = (b:ℚ)/2 + t by push_cast; ring, Int.ceil_add_intCast]
    split_ifs <;> omega
  have hi : ∀ k x, (step a (b+2*t))^[k] (x+2*t) = (step a b)^[k] x + 2*t := by
    intro k; induction k <;> simp [Function.iterate_succ_apply', *]
  unfold RowLen
  rw [show start (b+2*t) r = start b r + 2*t by unfold start; omega,
    show halt a (b+2*t) = halt a b + 2*t by unfold halt; rw [show (b+2*t)%2 = b%2 by omega]; ring]
  simp [hi]
