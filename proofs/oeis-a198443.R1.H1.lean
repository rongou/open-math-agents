import OMAReductions.R_oeis_a198443_R1

-- Step oeis-a198443.R1.H1: hypothesis H1 of reduction oeis-a198443.R1
-- Credit: @absane

/-!
Finite check for `x ≤ 1023`. For each base `x` an integer Newton iteration proposes
`s = ⌊√(x^5)⌋`; the checker verifies `s*s ≤ x^5 < (s+1)*(s+1)` (so `s = Nat.sqrt (x^5)` by
`Nat.eq_sqrt`) and `d + x^5 ≤ (s+1)^2`. Indices `i ≥ 15` are vacuous since `xs i ≥ 1130`.
-/

namespace OMA.A198443H1

open OMA.S_oeis_a198443

/-- Newton iteration with fuel for the integer square root (used only as a certificate). -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | k + 1, g => if (g + n / g) / 2 < g then newton n k ((g + n / g) / 2) else g

/-- Checks one base `x` against the record minimum `d`. -/
def ok (d x : ℕ) : Bool :=
  Nat.ble (newton (x ^ 5) 40 (x ^ 3) * newton (x ^ 5) 40 (x ^ 3)) (x ^ 5) &&
  Nat.blt (x ^ 5) ((newton (x ^ 5) 40 (x ^ 3) + 1) * (newton (x ^ 5) 40 (x ^ 3) + 1)) &&
  Nat.ble (d + x ^ 5) ((newton (x ^ 5) 40 (x ^ 3) + 1) * (newton (x ^ 5) 40 (x ^ 3) + 1))

theorem ok_spec {d x : ℕ} (h : ok d x = true) :
    d + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2 := by
  simp only [ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [← Nat.eq_sqrt.2 ⟨h1, h2⟩, sq]
  exact h3

/-- Checks the `k` bases `a, a+1, …, a+k-1`. -/
def all (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, a => ok d a && all d k (a + 1)

theorem all_spec (d : ℕ) : ∀ k a, all d k a = true → ∀ x, a ≤ x → x < a + k →
    d + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2
  | 0, a, _, x, h1, h2 => by omega
  | k + 1, a, h, x, h1, h2 => by
    simp only [all, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ok_spec h.1
    · exact all_spec d k (a + 1) h.2 x h1 (by omega)

theorem checks : ∀ i, i < 15 →
    all (ds.getD i 0) (1024 - xs.getD i 0) (xs.getD i 0) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

theorem big (i : ℕ) (h1 : 15 ≤ i) (h2 : i < 31) : 1130 ≤ xs.getD i 0 := by
  interval_cases i <;> decide

end OMA.A198443H1

open OMA.A198443H1 in
theorem OMA.solution : OMA.R_oeis_a198443_R1.H1 := by
  intro i hi x hx hx'
  by_cases h15 : i < 15
  · exact all_spec _ _ _ (checks i h15) x hx (by omega)
  · have := big i (by omega) hi
    omega
