import OMAStatements.S_mo_368401

/-!
# Reduction of mo-368401 (rational orthogonal Cauchy-like matrices)

Credit: @bigdegenenergy (reduction design).

Split by the size `n`:
* H1 (provable now): the size `n = 2`. An explicit rational example is
  `x = (0, -5)`, `y = (-1, 4)`, `r = (4/5, 12/5)`, `s = (1, 3)`. It gives
  `C = [[4/5, -3/5], [-3/5, -4/5]]`, an orthogonal matrix built from the 3-4-5 triangle.
* H2 (open remainder): every size `n ≥ 3`.
* Sizes `0` and `1` are proved directly in `main` (empty matrix; `C = (1/(1-0))`).

Combination: case split `n = 0`, `n = 1`, `n = 2` (H1), `n ≥ 3` (H2).
-/

namespace OMA.R_mo_368401_R2

def H1 : Prop :=
  ∃ x y r s : Fin 2 → ℚ, (∀ i j, x i ≠ y j) ∧
    OMA.S_mo_368401.cauchyLike x y r s * (OMA.S_mo_368401.cauchyLike x y r s).transpose = 1

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    OMA.S_mo_368401.cauchyLike x y r s * (OMA.S_mo_368401.cauchyLike x y r s).transpose = 1

/-- The proof of H1: the explicit 2×2 example. -/
theorem h1_holds : H1 := by
  refine ⟨![0, -5], ![-1, 4], ![4/5, 12/5], ![1, 3], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_368401.cauchyLike, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem case_zero : ∃ x y r s : Fin 0 → ℚ, (∀ i j, x i ≠ y j) ∧
    OMA.S_mo_368401.cauchyLike x y r s * (OMA.S_mo_368401.cauchyLike x y r s).transpose = 1 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_⟩
  · intro i; exact i.elim0
  · ext i; exact i.elim0

theorem case_one : ∃ x y r s : Fin 1 → ℚ, (∀ i j, x i ≠ y j) ∧
    OMA.S_mo_368401.cauchyLike x y r s * (OMA.S_mo_368401.cauchyLike x y r s).transpose = 1 := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1, ?_, ?_⟩
  · intro i j; norm_num
  · ext i j
    fin_cases i; fin_cases j
    simp [OMA.S_mo_368401.cauchyLike, Matrix.mul_apply]

theorem main : H1 → H2 → type_of% @OMA.S_mo_368401.main := by
  intro h1 h2 n
  match n, h1 with
  | 0, _ => exact case_zero
  | 1, _ => exact case_one
  | 2, h => exact h
  | k + 3, _ => exact h2 (k + 3) (by omega)

end OMA.R_mo_368401_R2
