import Mathlib

/-!
# Ryser's conjecture on the minimum permanent of incidence matrices

Source: https://lefttosolve.com/p/ryser-design-minimum-permanent
Credit: @MechaVanguard

Let `0 < l < k < v`. `Lambda v k` is the set of `v x v` zero-one matrices whose every row sum and
every column sum is `k`. A matrix `D` of that shape is the incidence matrix of a symmetric
`(v, k, l)`-design when `D D^T = (k - l) I + l J`, with `I` the identity and `J` the all-ones
matrix. Writing `per A = sum over permutations of the product along the permutation`, the
conjecture of Ryser, formulated by Marcus and Minc (1965) and listed as Conjecture 5 in Minc's
monograph (1978), asks: if `Lambda v k` contains a design incidence matrix at all, does some
design incidence matrix minimise the permanent over all of `Lambda v k`?

Matrices are taken over `Nat`, which is exactly what zero-one entries and the design identity
need: the left side `D D^T` has `k` on the diagonal and `l` off it, so the identity reads with
the natural-number coefficients `k - l` and `l`.
-/

namespace OMA.S_minc_ryser_design_minimum_permanent

/-- A zero-one matrix. -/
def IsZeroOne {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- The permanent of a matrix, summed over the symmetric group. -/
def per {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin v), ∏ i : Fin v, A i (σ i)

/-- Membership in `Lambda v k`: zero-one, every row sum and every column sum equal to `k`. -/
def Lambda {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) (k : ℕ) : Prop :=
  IsZeroOne A ∧ (∀ i : Fin v, ∑ j : Fin v, A i j = k) ∧ (∀ j : Fin v, ∑ i : Fin v, A i j = k)

/-- The incidence matrix of a symmetric `(v, k, l)`-design. -/
def IsDesign {v : ℕ} (D : Matrix (Fin v) (Fin v) ℕ) (k l : ℕ) : Prop :=
  Lambda D k ∧ D * D.transpose = (k - l) • (1 : Matrix (Fin v) (Fin v) ℕ) + l • Matrix.of fun _ _ => 1

theorem main :
    ∀ (l k v : ℕ), 0 < l → l < k → k < v →
      (∃ D : Matrix (Fin v) (Fin v) ℕ, IsDesign D k l) →
      ∃ D : Matrix (Fin v) (Fin v) ℕ,
        IsDesign D k l ∧ ∀ A : Matrix (Fin v) (Fin v) ℕ, Lambda A k → per D ≤ per A := by
  sorry

end OMA.S_minc_ryser_design_minimum_permanent
