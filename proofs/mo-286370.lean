import OMAStatements.S_mo_286370
import Mathlib

/-!
Every difference below has the form `(p - 1/2) * c` with `c > 0`, so one lemma `k` covers all five comparisons.
The polynomial identities are those of the earlier proof in this file.
-/

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p _ _
  have hq : 0 < p * (1 - p) := by nlinarith
  have h4 : 0 < 1 - 4 * (p * (1 - p)) := by nlinarith
  have k {a b : ℝ} (c : ℝ) (hc : 0 < c) (e : a - b = (p - 1 / 2) * c) : b < a := by
    nlinarith
  refine ⟨⟨k (16 * (p * (1 - p)) ^ 4) ?_ ?_,
    k ((p * (1 - p)) ^ 6 * (384 + 192 * (p * (1 - p)))) ?_ ?_,
    k ((p * (1 - p)) ^ 6 * (324 + 432 * (p * (1 - p)))) ?_ ?_⟩, ⟨?_, ?_⟩,
    k (60 * (p * (1 - p)) ^ 6 * (1 - 4 * (p * (1 - p)))) ?_ ?_,
    k (1680 * (p * (1 - p)) ^ 8 * (1 - 4 * (p * (1 - p))) * (1 + 2 * (p * (1 - p)))) ?_ ?_⟩ <;>
  first | positivity | (simp only [P, W]; ring)
