import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic

/-!
# Where can I learn about the discrete symmetries of the complex projective plane (or space)?

Source: https://mathoverflow.net/questions/337929
Credit: @yhay81

The question and comments discuss the symmetry group `PGL(n + 1, ℂ) = GL(n + 1, ℂ) / ℂˣ · I` of
complex projective space `ℂP^n` and its discrete subgroups. We formalize the projective action of
`GL(n, ℂ) = Matrix.GeneralLinearGroup (Fin n) ℂ` on `ℙ ℂ (Fin n → ℂ)` and prove that for `n ≥ 1`,
the kernel of this action is precisely the subgroup of nonzero scalar matrices `{c • 1 | c : ℂˣ}`.
-/

namespace OMA.S_mo_337929

/-- The projective action of `GL(n, ℂ)` on `ℙ ℂ (Fin n → ℂ)`. -/
noncomputable def glAct {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Projectivization ℂ (Fin n → ℂ) → Projectivization ℂ (Fin n → ℂ) :=
  Projectivization.map (Matrix.mulVecLin A.val) fun v w h => by
    have h1 : Matrix.mulVec A.inv (Matrix.mulVec A.val v) =
        Matrix.mulVec A.inv (Matrix.mulVec A.val w) := congrArg (Matrix.mulVec A.inv) h
    simpa [Matrix.mulVec_mulVec, A.inv_val] using h1

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      (∀ p : Projectivization ℂ (Fin n → ℂ), glAct (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) p = p) ∧
      (∀ (A B : Matrix.GeneralLinearGroup (Fin n) ℂ) (p : Projectivization ℂ (Fin n → ℂ)),
        glAct (A * B) p = glAct A (glAct B p)) ∧
      (∀ A : Matrix.GeneralLinearGroup (Fin n) ℂ,
        (∀ p : Projectivization ℂ (Fin n → ℂ), glAct A p = p) ↔
          ∃ c : ℂˣ, A.val = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  sorry

end OMA.S_mo_337929
