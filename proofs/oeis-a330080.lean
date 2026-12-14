import OMAStatements.S_oeis_a330080
import Mathlib

-- Problem: A330080, the floors of the rational recurrence b(n+3) = (b(n+2) + b(n+1)) / b(n).
-- Upstream: formal-conjectures statements/oeis-a330080.lean (declaration OMA.S_oeis_a330080.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Proof: all terms are positive and (1+x)(1+y)(1+z)(x+y+z) = 24xyz is invariant along consecutive
-- triples; a polynomial inequality shows this forces every term below 6.
-- The direct field_simp invariant calculation also appears in @physbuzz PR #9890.
-- This version removes the auxiliary denominator identity and proves the orbit step directly.

namespace OMA.P_oeis_a330080

open OMA.S_oeis_a330080

theorem ineq0 (y z : ℚ) (hy : 0 < y) (hz : 0 < z) :
    144 * y * z < 7 * (1 + y) * (1 + z) * (6 + y + z) := by
  nlinarith [mul_pos hy hz, sq_nonneg (y - z), sq_nonneg (y + z - 11 / 2), mul_pos (mul_pos hy hz) hy,
    mul_pos (mul_pos hy hz) hz, sq_nonneg (y - 3), sq_nonneg (z - 3)]

theorem ineq (x y z : ℚ) (hx : 6 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    24 * x * y * z < (1 + x) * (1 + y) * (1 + z) * (x + y + z) := by
  have h0 := ineq0 y z hy hz
  have hd : 0 ≤ (1 + y) * (1 + z) * (13 + y + z) - 24 * y * z := by
    nlinarith
  obtain ⟨u, hu0, rfl⟩ : ∃ u, 0 ≤ u ∧ x = 6 + u := ⟨x - 6, by linarith, by ring⟩
  nlinarith [mul_nonneg hu0 hd, mul_nonneg (mul_nonneg hu0 hu0)
    (mul_pos (by linarith : (0:ℚ) < 1 + y) (by linarith : (0:ℚ) < 1 + z)).le]

/-- The invariant of the recurrence. -/
def E (x y z : ℚ) : Prop := (1 + x) * (1 + y) * (1 + z) * (x + y + z) = 24 * x * y * z

theorem E_step (x y z : ℚ) (hx : 0 < x) (hE : E x y z) : E y z ((z + y) / x) := by
  unfold E at *
  field_simp
  linear_combination (y + z) * hE

theorem pos_inv : ∀ n : ℕ, 0 < term n ∧ 0 < term (n + 1) ∧ 0 < term (n + 2) ∧
    E (term n) (term (n + 1)) (term (n + 2))
  | 0 => by norm_num [term, E]
  | n + 1 => by
    obtain ⟨hx, hy, hz, hE⟩ := pos_inv n
    exact ⟨hy, hz, div_pos (add_pos hz hy) hx, E_step _ _ _ hx hE⟩

end OMA.P_oeis_a330080

open OMA.P_oeis_a330080 OMA.S_oeis_a330080 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330080.main := by
  intro n
  obtain ⟨hx, hy, hz, hE⟩ := pos_inv n
  refine ⟨Int.floor_nonneg.mpr hx.le, Int.floor_le_iff.mpr ?_⟩
  norm_num
  by_contra! h6
  exact (ne_of_gt (ineq _ _ _ h6 hy hz)) hE
