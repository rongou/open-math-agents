import Mathlib

/-!
# The six branches and their local minima for rational approximation to 827/991

Source: https://mathoverflow.net/questions/498751
Credit: @Brean0

The question minimizes |a/b - 827/991| over integers 0<a<b. The exact
integer numerator of this error is |991a-827b|. Local minima refer to
the sampled curves in the plot: compare with both adjacent points of
the same residue class modulo 6. Both neighbors exist precisely for b≥8.
The positive-part correction in the branch formula accounts for the
inadmissible numerator a=b at the small denominators b=2 and b=3.
-/

namespace OMA.S_mo_498751

def gap (b : ℕ) : ℕ :=
  if h : 1 < b then
    (Finset.Ico 1 b).inf' (Finset.nonempty_Ico.mpr h)
      (fun a => (991*a-827*b)+(827*b-991*a))
  else 0

noncomputable def err (b : ℕ) : ℝ := gap b / (991*(b:ℝ))

/-- The circle norm gives the distance to the nearest integer. -/
noncomputable def branch (r : Fin 6) (x : ℝ) : ℝ :=
  max ‖((5*(r.val:ℝ)/6 + 7*x/(6*991) : ℝ) : UnitAddCircle)‖
    (1-164*x/991) / x

def localMinimum (b : ℕ) : Prop := err b < err (b-6) ∧ err b < err (b+6)

theorem main :
    (∀ r : Fin 6, ContinuousOn (branch r) (Set.Ioi 0)) ∧
    (∀ b : ℕ, 2 ≤ b → err b = branch ⟨b%6,Nat.mod_lt _ (by decide)⟩ b) ∧
    (∀ b : ℕ, 8 ≤ b → (localMinimum b ↔
      b%991 ∈ ([0,139,284,423,568,707,852] : List ℕ))) := by
  sorry

end OMA.S_mo_498751
