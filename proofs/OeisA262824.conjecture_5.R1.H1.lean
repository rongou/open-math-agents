import OMAReductions.R_OeisA262824_conjecture_5_R1
import Mathlib

/-! Bitmask sumset: bit `i` of `F S g k` is set iff `i = g a + j` for some `a < k` with bit `j` of `S` set. Building
`{2w²} + {x³} + {4y³} + {z⁴}` this way and checking bits `0..4999` replaces the witness table. -/

def OMA.F (S : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => F S g k ||| S <<< g k

theorem OMA.hF {S g i} : ∀ {k}, (F S g k).testBit i → ∃ a, g a ≤ i ∧ S.testBit (i - g a)
  | 0, h => by simp [F] at h
  | k + 1, h => by
    simp only [F, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim hF (⟨k, ·⟩)

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA262824_conjecture_5_R1.H1 := by
  intro n hn
  have : ∀ n ≤ 4999, (F (F (F (F 1 (2 * · ^ 2) 50) (· ^ 3) 18) (4 * · ^ 3) 11) (· ^ 4) 9).testBit n := by
    decide +kernel
  obtain ⟨z, _, h⟩ := hF (this n hn)
  obtain ⟨y, _, h⟩ := hF h
  obtain ⟨x, _, h⟩ := hF h
  obtain ⟨w, _, h⟩ := hF h
  exact ⟨w, x, y, z, by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega⟩
