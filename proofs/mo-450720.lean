import OMAStatements.S_mo_450720
import Mathlib

open OMA.S_mo_450720 Quaternion in
-- All identities are checked componentwise; the inverse of qi is its negative.
theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have h0 : qi.re = 0 := rfl
  have h1 : qi.imI = 1 := rfl
  have h2 : qi.imJ = 0 := rfl
  have h3 : qi.imK = 0 := rfl
  have f0 : ∀ q : ℍ[ℝ], (φ q).re = q.re := fun _ => rfl
  have f1 : ∀ q : ℍ[ℝ], (φ q).imI = -q.imI := fun _ => rfl
  have f2 : ∀ q : ℍ[ℝ], (φ q).imJ = q.imJ := fun _ => rfl
  have f3 : ∀ q : ℍ[ℝ], (φ q).imK = q.imK := fun _ => rfl
  have hinv : (qi)⁻¹ = -qi := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; ext <;> simp [f0, f1, f2, f3] <;> ring
  · intro r q; ext <;> simp [f0, f1, f2, f3]
  · ext <;> simp [f0, f1, f2, f3]
  · intro p q; ext <;> simp [f0, f1, f2, f3] <;> ring
  · intro q; ext <;> simp [f0, f1, f2, f3]
  · intro q; rw [hinv]; ext <;> simp [f0, f1, f2, f3, h0, h1, h2, h3]
