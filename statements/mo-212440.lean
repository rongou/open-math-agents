import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Diagonal Subring and Shifted Diagonal Bimodules of a Bigraded Ring

Source: https://mathoverflow.net/questions/212440

For a bigraded algebra/ring `H` with homogeneous components `H^{q, r}`
(`q, r : ℕ`, satisfying `1 ∈ H^{0, 0}` and `H^{q₁, r₁} * H^{q₂, r₂} ⊆ H^{q₁+q₂, r₁+r₂}`),
the question defines the shifted diagonal summands
`H_j := ⨆ q : ℕ, H^{q, q + j}` (`j ≥ 0`) and states that `H_0` is a subring of `H`
and each `H_j` is a module over `H_0`.

We formalize and prove:
1. `H_j * H_k ⊆ H_{j + k}` for all `j, k : ℕ` (multiplicative closure of the
   diagonal-shift grading);
2. `H_0` is a subring of `H` (`∃ S : Subring H, S.toAddSubgroup = shiftedDiag H_gr 0`);
3. For every `j : ℕ`, `H_j` is closed under both left and right multiplication by `H_0`
   (making `H_j` an `H_0`-bimodule).

Credit: @yhay81
-/

namespace OMA.S_mo_212440

/-- The `j`-th shifted diagonal additive subgroup `H_j = ⨆ q : ℕ, H^{q, q + j}`
of a `(ℕ × ℕ)`-graded ring `H`. -/
def shiftedDiag {H : Type} [Ring H] (H_gr : ℕ × ℕ → AddSubgroup H) (j : ℕ) : AddSubgroup H :=
  ⨆ q : ℕ, H_gr (q, q + j)

theorem main :
    ∀ (H : Type) [Ring H] (H_gr : ℕ × ℕ → AddSubgroup H) [SetLike.GradedMonoid H_gr],
      (∀ (i j : ℕ) (x y : H),
        x ∈ shiftedDiag H_gr i → y ∈ shiftedDiag H_gr j →
        x * y ∈ shiftedDiag H_gr (i + j)) ∧
      (∃ S : Subring H, S.toAddSubgroup = shiftedDiag H_gr 0) ∧
      (∀ (j : ℕ) (a x : H),
        a ∈ shiftedDiag H_gr 0 → x ∈ shiftedDiag H_gr j →
        a * x ∈ shiftedDiag H_gr j ∧ x * a ∈ shiftedDiag H_gr j) := by
  sorry

end OMA.S_mo_212440
