import Mathlib

/-!
# Rational homology of `SO(2,1)` over number fields and over `ℂ`

Source: https://mathoverflow.net/questions/476554

Let `SO(2,1)` be the special orthogonal group of the quadratic form `x ^ 2 + y ^ 2 - z ^ 2`, and
for a field `F` let `G = SO(2,1)(F)` be the abstract group of its `F`-points, viewed as a discrete
group. The source recalls that K. P. Knudson (The homology of `SL₂(F[t, t⁻¹])`) proved, using the
rank conjecture for number fields of Borel and Yang, that `H_p(SL₂(F), ℚ) = 0` for all
`p ≥ 2 r + 3 s + 1` when `F` is a number field with `r` real and `s` pairs of complex embeddings,
and notes that the Borel-Yang result concerns simply connected groups, while `SO(2,1)` is not
simply connected.

**Question.** For a number field `F`, is it true that `H_p(SO(2,1)(F), ℚ) = 0` for all `p ≫ 0`?
For `F = ℂ`, is there an integer `N` such that `H_p(SO(2,1)(ℂ), ℚ) = 0` for all `p > N` (and is
`N = 3`)?

`main` states yes to both: for every number field `F` there is `N` with `H_p(SO(2,1)(F), ℚ) = 0`
for all `p > N`, and there is `N` with `H_p(SO(2,1)(ℂ), ℚ) = 0` for all `p > N`. The sharper
question whether `N = 3` works for `ℂ` is not part of `main`.

Formalization. `SO21 F` is the subgroup of `GL₃(F)` of matrices `A` with `Aᵀ J A = J` and
`det A = 1`, where `J = diag(1, 1, -1)` is the matrix of the quadratic form. `H_p(G, ℚ)` is the
group homology of `G` (as an abstract group) with coefficients in the trivial representation `ℚ`,
and its vanishing is stated as `Subsingleton`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_476554

open Matrix

def formMatrix (F : Type) [Field F] : Matrix (Fin 3) (Fin 3) F :=
  Matrix.diagonal ![1, 1, -1]

def SO21 (F : Type) [Field F] : Subgroup (GL (Fin 3) F) where
  carrier := {A | (A : Matrix (Fin 3) (Fin 3) F)ᵀ * formMatrix F * (A : Matrix (Fin 3) (Fin 3) F) =
    formMatrix F ∧ (A : Matrix (Fin 3) (Fin 3) F).det = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    refine ⟨?_, ?_⟩
    · calc ((a * b : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ * formMatrix F *
            ((a * b : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
          = (b : Matrix (Fin 3) (Fin 3) F)ᵀ * ((a : Matrix (Fin 3) (Fin 3) F)ᵀ * formMatrix F *
            (a : Matrix (Fin 3) (Fin 3) F)) * (b : Matrix (Fin 3) (Fin 3) F) := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = formMatrix F := by rw [ha, hb]
    · rw [Units.val_mul, Matrix.det_mul, ha', hb', one_mul]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.det_one, and_self]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ha, ha'⟩ := ha
    refine ⟨?_, ?_⟩
    · calc ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ * formMatrix F *
            ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
          = ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ *
            ((a : Matrix (Fin 3) (Fin 3) F)ᵀ * formMatrix F * (a : Matrix (Fin 3) (Fin 3) F)) *
            ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) := by rw [ha]
        _ = ((a : Matrix (Fin 3) (Fin 3) F) * ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))ᵀ *
            formMatrix F *
            ((a : Matrix (Fin 3) (Fin 3) F) * ((a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = formMatrix F := by
            rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    · have h := congrArg Matrix.det (Units.mul_inv a)
      rw [Matrix.det_mul, ha', one_mul, Matrix.det_one] at h
      exact h

theorem main :
    (∀ (F : Type) [Field F] [NumberField F], ∃ N : ℕ, ∀ p : ℕ, N < p →
      Subsingleton (groupHomology (Rep.trivial ℚ (SO21 F) ℚ) p)) ∧
    ∃ N : ℕ, ∀ p : ℕ, N < p → Subsingleton (groupHomology (Rep.trivial ℚ (SO21 ℂ) ℚ) p) := by
  sorry

end OMA.S_mo_476554
