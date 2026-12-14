import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Natural projective action of `GL(2, ℤ)` on `ℙ¹(ℚ)` and standard relations in `SL(2, ℤ)`

Source: https://mathoverflow.net/questions/301761 (question body).
Credit: @yhay81

In recalling Conway's classification of rational tangles via a `GL_2(ℤ)`-equivariant
bijection with `ℙ¹(ℚ)`, the question refers to the natural action of `GL_2(ℤ)` on `ℙ¹(ℚ)`
(and its standard generators).

Here we model `ℙ¹(ℚ)` as the quotient `P1Q` of `{v : Fin 2 → ℚ // v ≠ 0}` by nonzero
rational scaling, define the standard `SL(2, ℤ)` generators `matS = !![0, -1; 1, 0]` and
`matT = !![1, 1; 0, 1]`, and state that:
1. `matS ^ 2 = -1` and `(matS * matT) ^ 3 = -1` in `SL(2, ℤ)`.
2. There exists a group homomorphism `φ : GL(2, ℤ) →* Equiv.Perm P1Q` descending from
   matrix-vector multiplication `(A.val.map Int.cast) *ᵥ v` on `ℚ² \ {0}`, with
   `φ (-1) = 1`.

Not stated here: Conway's bijection between rational 2-tangles and `ℙ¹(ℚ)` and the main
question asking for a theory of irrational tangles.
-/

namespace OMA.S_mo_301761

/-- Nonzero rational scaling equivalence on `ℚ² \ {0}`. -/
def ratProjSetoid : Setoid {v : Fin 2 → ℚ // v ≠ 0} where
  r u v := ∃ c : ℚ, c ≠ 0 ∧ u.val = c • v.val
  iseqv :=
    ⟨fun _ => ⟨1, one_ne_zero, by simp⟩,
     fun ⟨c, hc, huv⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [huv, inv_smul_smul₀ hc]⟩,
     fun ⟨c₁, hc₁, huv⟩ ⟨c₂, hc₂, hvw⟩ =>
       ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [huv, hvw, mul_smul]⟩⟩

/-- The rational projective line `ℙ¹(ℚ)`. -/
abbrev P1Q : Type := Quotient ratProjSetoid

/-- The standard generator `S = !![0, -1; 1, 0]` of `SL(2, ℤ)`. -/
def matS : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by decide⟩

/-- The standard generator `T = !![1, 1; 0, 1]` of `SL(2, ℤ)`. -/
def matT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

theorem main :
    matS ^ 2 = -1 ∧
    (matS * matT) ^ 3 = -1 ∧
    ∃ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Equiv.Perm P1Q,
      φ (-1) = 1 ∧
      ∀ (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : {w : Fin 2 → ℚ // w ≠ 0})
        (hv : (A.val.map (Int.cast : ℤ → ℚ)).mulVec v.val ≠ 0),
        φ A (Quotient.mk ratProjSetoid v) =
          Quotient.mk ratProjSetoid ⟨(A.val.map (Int.cast : ℤ → ℚ)).mulVec v.val, hv⟩ := by
  sorry

end OMA.S_mo_301761
