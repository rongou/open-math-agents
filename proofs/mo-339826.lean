import OMAStatements.S_mo_339826
import Mathlib

open OMA.S_mo_339826 in
theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  have key : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
  have key2 : ∀ a b d : Fin 3, b = a + 1 → b = d + 1 → d = a := by decide
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ⟨fun u v h => h.1, ?_⟩, ?_⟩
  · intro u v h
    have hne : c u ≠ c v := c.valid h
    simp only [h, h.symm, true_and]
    exact key _ _ hne
  · rintro ⟨p, x, h1, h2, h3⟩
    have hc : ∀ i, i ≤ p → c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have := h3 k (by omega)
        have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, key2 _ _ _ this.1.2 this.2.2]
        exact ih (by omega)
    exact c.valid h2 (hc p le_rfl)
