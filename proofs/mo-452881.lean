import OMAStatements.S_mo_452881

/-!
For eepperly16's MathOverflow question 452881. The vectorized trace argument
is due to marcusbuffett with Codex gpt-6.2-astra (PR #60252). This version
defines the masked matrix by unvectorizing the projected vector and uses the
transpose rules to move that one projection to both sides of the form.
-/

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_452881.main := by
  intro m n s r c H S hH hS
  let D := diagonal (fun p : Fin n × Fin m => if r p.2 = c p.1 then (1 : ℝ) else 0)
  let A (x : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ := fun i j => (D *ᵥ x) (j,i)
  have hD : Dᵀ = D := diagonal_transpose _
  have hK : (S ⊗ₖ H)ᵀ = S ⊗ₖ H := by
    change (kroneckerMap (· * ·) S H)ᵀ = kroneckerMap (· * ·) S H
    rw [← kroneckerMap_transpose, hS.eq, hH.eq]
  have hs : (D * (S ⊗ₖ H) * D).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, hD, hK, Matrix.mul_assoc]
  have hquad (x : Fin n × Fin m → ℝ) :
      x ⬝ᵥ ((D * (S ⊗ₖ H) * D) *ᵥ x) = ((A x)ᵀ * H * A x * S).trace := by
    have hmove : x ᵥ* D = D *ᵥ x := by simpa only [hD] using vecMul_transpose D x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hmove]
    change (A x).vec ⬝ᵥ ((S ⊗ₖ H) *ᵥ (A x).vec) = _
    rw [kronecker_mulVec_vec, vec_dotProduct_vec, hS.eq]
    simp only [Matrix.mul_assoc]
  change _ ↔ (D * (S ⊗ₖ H) * D).PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hs, fun x => ?_⟩
    rw [star_trivial, hquad]
    exact h (A x) (fun i j hij => by simp [A, D, mulVec_diagonal, hij])
  · rintro ⟨_, hx⟩ B hB
    have hb : A B.vec = B := by
      ext i j
      by_cases hij : r i = c j <;> simp [A, D, mulVec_diagonal, Matrix.vec, hij, hB]
    have h := hx B.vec
    rwa [star_trivial, hquad, hb] at h
