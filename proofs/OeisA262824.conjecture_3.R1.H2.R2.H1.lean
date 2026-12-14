import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R2

-- Reused by lts-wiki: OMA.R_OeisA262824_conjecture_3_R1_H2_R2.H1 states the same proposition as OMA.R_OeisA262824_conjecture_3_R1_H2_R1.H1,
-- solved in proofs/OeisA262824.conjecture_3.R1.H2.R1.H1.lean (LTS 28348e9). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/proofs/OeisA262824.conjecture_3.R1.H2.R1.H1.lean (via LTS Wiki)

/-! Bitmask sumset, the technique introduced for `OeisA262824.conjecture_2.R1.H1` in pull request #125265:
bit `i` of `F S g k` is set iff `i = g a + j` for some `a < k` with bit `j` of `S` set. The four-fold
sumset is built as one number and the kernel checks the bits of the range. -/

def OMA.F (S : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => F S g k ||| S <<< g k

theorem OMA.hF {S g i} : ∀ {k}, (F S g k).testBit i → ∃ a, g a ≤ i ∧ S.testBit (i - g a)
  | 0, h => by simp [F] at h
  | k + 1, h => by
    simp only [F, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.elim hF (⟨k, ·⟩)

theorem OMA.hT {M a k n} (e : M >>> a % 2 ^ k = 2 ^ k - 1) (h1 : a ≤ n) (h2 : n < a + k) :
    M.testBit n := by
  have := congrArg (Nat.testBit · (n - a)) e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  rw [show a + (n - a) = n by omega] at this
  simpa [show n - a < k by omega] using this

set_option maxRecDepth 100000 in
theorem OMA.e : (F (F (F (F 1 (· ^ 2) 90) (· ^ 3) 21) (2 * · ^ 3) 16) (3 * · ^ 4) 8) >>> 5000 % 2 ^ 3001 = 2 ^ 3001 - 1 := by
  decide +kernel

open OMA in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA262824_conjecture_3_R1_H2_R2.H1 := by
  intro n h1 hn
  obtain ⟨z, _, h⟩ := hF (hT e (by omega) (by omega) : Nat.testBit _ n)
  obtain ⟨y, _, h⟩ := hF h
  obtain ⟨x, _, h⟩ := hF h
  obtain ⟨w, _, h⟩ := hF h
  exact ⟨w, x, y, z, by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega⟩
