import OMAStatements.S_oeis_a323741
open OMA.S_oeis_a323741
theorem OMA.solution : type_of% @OMA.S_oeis_a323741.main := by
  have k (n p : ℕ) (hp : p.Prime) (h : p < (2 * n + 1) ^ 2) : a n ≤ (2 * n + 1) ^ 2 - p := by
    have := Nat.le_findGreatest (Nat.le_sub_one_of_lt h) hp; unfold a; omega
  refine ⟨fun h n _ => ?_, fun h n _ => ?_⟩
  · obtain ⟨p, hp, h1, h⟩ := h (2 * n) (by omega)
    have := k n p hp h
    ring_nf at *; omega
  · obtain ⟨⟨p, hp, h1, h⟩, -⟩ := h (2 * n + 1) (by omega)
    have := k n p hp h
    simp only [Nat.add_sub_cancel] at *; ring_nf at *; omega
