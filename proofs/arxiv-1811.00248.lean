import OMAStatements.S_arxiv_1811_00248
import Mathlib

open OMA.S_arxiv_1811_00248

/-- In Conjecture 10 with r = 4, the reflected index for j = 1 coincides
with the direct index for j = 2. The stated degrees are one and zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_00248.main) := by
  intro h
  obtain ⟨P, hdP, hP⟩ := (h.2 2 1 (by decide) (by decide) (by decide)).2
  obtain ⟨Q, hdQ, hQ⟩ := (h.2 2 2 (by decide) (by decide) (by decide)).1
  have heval (n : ℕ) : P.eval (n : ℚ) = Q.eval (n : ℚ) := by
    rw [hP, hQ]
    congr 2 <;> omega
  obtain rfl : P = Q := P.eq_of_infinite_eval_eq Q <| Set.infinite_of_injective_forall_mem Nat.cast_injective heval
  norm_num at hdP hdQ
  exact one_ne_zero (hdP.symm.trans hdQ)
