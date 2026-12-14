import OMAReductions.R_oeis_a356379_R1

/-! `2` never sits on the diagonal of the LORI expulsion array.

Row `n + 1` is row `n` composed with an injective re-indexing `σ n` (it skips the
expelled index `n`), so every row is injective. Since `σ n 0 = 0` for `n ≥ 1`, the entry
`2` stays at position `0` from row `1` on; hence `d n = row n n ≠ row n 0 = 2` for
`n ≥ 1`, and `d 0 = 1`. -/

namespace OMA.P_oeis_a356379_R1_H2

open OMA.S_oeis_a356379

/-- The re-indexing from row `n + 1` back to row `n`. -/
def σ (n i : ℕ) : ℕ :=
  if i < 2 * n then (if i % 2 = 0 then i / 2 else n + 1 + i / 2) else i + 1

theorem row_succ (n i : ℕ) : row (n + 1) i = row n (σ n i) := by
  unfold σ
  simp only [row]
  split_ifs <;> simp [pick]

theorem σ_inj (n : ℕ) : Function.Injective (σ n) := by
  intro i j h
  unfold σ at h
  split_ifs at h <;> omega

theorem row_inj : ∀ n, Function.Injective (row n)
  | 0 => by
    intro i j h
    simp only [row] at h
    omega
  | n + 1 => by
    intro i j h
    rw [row_succ, row_succ] at h
    exact σ_inj n (row_inj n h)

theorem row_zero : ∀ n, row (n + 1) 0 = 2
  | 0 => by simp [row]
  | n + 1 => by
    rw [row_succ]
    have : σ (n + 1) 0 = 0 := by simp [σ]
    rw [this, row_zero n]

end OMA.P_oeis_a356379_R1_H2

open OMA.P_oeis_a356379_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a356379_R1.H2 := by
  intro n
  cases n with
  | zero => simp [OMA.S_oeis_a356379.d, OMA.S_oeis_a356379.row]
  | succ k =>
    intro h
    unfold OMA.S_oeis_a356379.d at h
    have h2 : OMA.S_oeis_a356379.row (k + 1) (k + 1) = OMA.S_oeis_a356379.row (k + 1) 0 := by
      rw [h, row_zero]
    have := row_inj (k + 1) h2
    omega
