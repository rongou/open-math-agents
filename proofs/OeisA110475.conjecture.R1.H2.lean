import OMAReductions.R_OeisA110475_conjecture_R1
import Mathlib

-- Credit: @ivillar for the original proof of this step.
open OeisA110475

-- Every index with a(n) = 1 is composite and at least four. A sum in the
-- exceptional set bounds both indices by eleven, giving a finite check.
theorem OMA.solution : OMA.R_OeisA110475_conjecture_R1.H2 := by
  rintro m _ ⟨x, y, hx, hy, rfl⟩ hmem
  have good (n : ℕ) (hn : a n = 1) : 4 ≤ n ∧ ¬ n.Prime := by
    constructor
    · by_contra! h
      interval_cases n <;> simp [show a 0 = 0 by simp [a], a_1, a_2, a_3] at hn
    · intro hp
      simpa [a, hp.factorization, Finset.filter_singleton] using hn
  have hlt : x + y < 12 := by
    simp [exceptionalSet] at hmem
    omega
  have hc : ∀ i j : Fin 12, 4 ≤ i.val → ¬ i.val.Prime → 4 ≤ j.val → ¬ j.val.Prime →
      i.val + j.val ∉ exceptionalSet := by decide
  exact hc ⟨x, by omega⟩ ⟨y, by omega⟩ (good x hx).1 (good x hx).2 (good y hy).1 (good y hy).2 hmem
