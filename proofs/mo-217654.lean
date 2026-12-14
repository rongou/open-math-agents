import OMAStatements.S_mo_217654

open OMA.S_mo_217654

theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n _
  let b := 2^n
  let k := Nat.log 3 (4*b-1)
  have hb : 0 < b := Nat.pow_pos (by decide)
  have h := Nat.pow_log_le_self 3 (show 4*b-1 ≠ 0 by omega)
  change 3^k ≤ 4*b-1 at h
  have h' := Nat.lt_pow_succ_log_self (b := 3) (by decide) (4*b-1)
  change 4*b-1 < 3^(k+1) at h'
  rw [pow_succ] at h'
  simp only [pow_add, Nat.mul_comm (2^n) 4, show (2:ℕ)^2 = 4 by decide]
  change 0 < k ∧ 3^k < 4*b ∧ _
  refine ⟨Nat.log_pos (by decide) (by omega), by omega, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨_, h₀, h₁, h₂⟩
  have hp' : p < 4*b := Finset.mem_range.mp hp
  have bound : p / b < 4 := (Nat.div_lt_iff_lt_mul hb).2 hp'
  change p / b % 2 = 0 at h₀
  unfold digit at h₁
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h₁
  change p / b / 2 % 2 = 0 at h₁
  have bits : ∀ q : Fin 4, q.val % 2 = 0 → q.val / 2 % 2 = 0 → q.val = 0 := by decide
  have small := (Nat.div_eq_zero_iff_lt hb).1 (bits ⟨_, bound⟩ h₀ h₁)
  change p / 3^k % 3 = 1 at h₂
  rw [Nat.div_eq_of_lt (show p < 3^k by omega)] at h₂
  contradiction
