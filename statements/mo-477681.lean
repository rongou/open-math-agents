import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A question on vanishing of Godement-Jacquet-like zeta integral

Source: https://mathoverflow.net/questions/477681 (question body, second paragraph: the subgroup
`GL_n¹ = {g ∈ GL_n | |det(g)| = 1}`).
Credit: @yhay81

For any normed field `F` (`[NormedField F]`, e.g. `ℝ`, `ℂ`, or `ℚ_p`) and `n : ℕ`, we state that
the set `{g : Matrix.GeneralLinearGroup (Fin n) F | ‖g.val.det‖ = 1}` is the carrier of a normal
subgroup `H : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)`, realized as the kernel of the
group homomorphism `g ↦ ‖g.val.det‖` into `ℝˣ`.

Not stated here: the adelic group `GL_n(𝔸_ℚ)` and the vanishing question for the Godement-Jacquet
type zeta integral.
-/

namespace OMA.S_mo_477681

theorem main :
    ∀ (F : Type) [NormedField F] (n : ℕ),
      ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) F),
        H.Normal ∧
        ∀ g : Matrix.GeneralLinearGroup (Fin n) F, g ∈ H ↔ ‖g.val.det‖ = 1 := by
  sorry

end OMA.S_mo_477681
