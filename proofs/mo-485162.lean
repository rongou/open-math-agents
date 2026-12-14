import OMAStatements.S_mo_485162

-- Credit: @gearashi
open OMA.S_mo_485162

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have step (n : ℕ) : B (n + 1) = 2 * (2 * n + 1) * B n / (n + 1) := by
    rw [eq_div_iff (by positivity), mul_comm]
    unfold B
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  constructor <;> intros <;> simp only [step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    <;> field_simp <;> ring
