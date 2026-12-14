import Mathlib

/-! # Baril's Problem 2, OEIS A101900
Compare the number of permutations avoiding the dotted pattern 23(dot 1)
with the absolute first column of Paul D. Hanna's signed triangle A101897.
Baril, Electronic Journal of Combinatorics 18 (2011), Paper P178,
https://doi.org/10.37236/665. The empty row and empty permutation give 1.
-/

namespace OMA.S_oeis_a101900

/-- Baril's dotted-pattern convention: every inversion belongs to an
occurrence of 231. Here y is the inversion's final entry, a its first. -/
def avoids (w : List ℕ) : Prop :=
  ∀ pre y tail, w=pre++y::tail →
    ∀ left a middle, pre=left++a::middle → y<a →
      (∃ z∈left, y<z ∧ z<a) ∨ (∃ z∈middle, a<z)

/-- Permutations of [0,n), including the empty permutation when n=0. -/
noncomputable def avoiders (n : ℕ) : ℕ := by
  classical
  exact (((List.range n).permutations).filter (fun w => decide (avoids w))).length

end OMA.S_oeis_a101900

namespace OMA.S_oeis_a101900

/-- Hanna’s integer triangle A101897, using the row recurrence from the
entry. Its zeroth column is A101900. -/
def hanna (n k : ℕ) : ℤ :=
  if _hn : n = 0 then (if k = 0 then 1 else 0)
  else if _hk : k = 0 then
    -(∑ j : Fin n, hanna n (j.val+1))
  else if _hkn : k ≤ n then
    ∑ j : Fin (n-k+1), hanna (n-k) j.val * hanna (j.val + (k-1)) (k-1)
  else 0
termination_by (n, if k = 0 then 1 else 0)
decreasing_by
  all_goals
    simp_wf
    simp_all only [ite_true, ite_false]
    omega

end OMA.S_oeis_a101900

namespace OMA.S_oeis_a101900
theorem main : ∀ n : ℕ, avoiders n = (hanna n 0).natAbs := by
  sorry
end OMA.S_oeis_a101900
