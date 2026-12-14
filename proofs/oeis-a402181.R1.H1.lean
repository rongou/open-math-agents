import OMAReductions.R_oeis_a402181_R1

def OMA.A402181.S (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).sum
def OMA.A402181.P (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).prod
def OMA.A402181.A (k : ℕ) : ℕ :=
  OMA.A402181.S k * 10 ^ max 1 (Nat.digits 10 (OMA.A402181.P k)).length + OMA.A402181.P k
def OMA.A402181.B (k : ℕ) : ℕ :=
  OMA.A402181.P k * 10 ^ max 1 (Nat.digits 10 (OMA.A402181.S k)).length + OMA.A402181.S k

open OMA.A402181 in
theorem OMA.solution : OMA.R_oeis_a402181_R1.H1 := by
  have key : ∀ x : ℕ, x < 2 ^ 100 → ((∃ m, x = 2 ^ m) ↔ ∃ m < 100, x = 2 ^ m) := fun x hx =>
    ⟨fun ⟨m, h⟩ => ⟨m, (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h ▸ hx), h⟩, fun ⟨m, _, h⟩ => ⟨m, h⟩⟩
  have h : ∀ k < 87, (A k < 2 ^ 100 ∧ B k < 2 ^ 100 ∧ S k < 2 ^ 100) ∧
      (((∃ m < 100, A k = 2 ^ m) ∨ ∃ m < 100, B k = 2 ^ m) ↔ (k = 6 ∨ k = 85)) ∧
      ((∃ m < 100, S k = 2 ^ m) ↔ (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 36 ∨ k = 85)) := by
    decide +kernel
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;> obtain ⟨⟨a, b, c⟩, h2, h3⟩ := h k (by omega)
  · exact exists_or.trans ((or_congr (key _ a) (key _ b)).trans h2)
  · exact (key _ c).trans h3
