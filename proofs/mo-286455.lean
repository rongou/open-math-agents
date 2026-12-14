import OMAStatements.S_mo_286455
import Mathlib
-- Credit: @pankajarm

open Matrix in
theorem OMA.blockInvAux {R : Type} [Ring R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A A' : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D S' : Matrix n n R)
    (h1 : A * A' = 1) (h2 : A' * A = 1)
    (h3 : (D - C * A' * B) * S' = 1) (h4 : S' * (D - C * A' * B) = 1) :
    ∃ M' : Matrix (m ⊕ n) (m ⊕ n) R,
      Matrix.fromBlocks A B C D * M' = 1 ∧
      M' * Matrix.fromBlocks A B C D = 1 ∧
      Matrix.toBlocks₂₂ M' = S' := by
  have h3a : D * S' = 1 + C * (A' * (B * S')) := by
    rw [← h3]; simp [Matrix.sub_mul, Matrix.mul_assoc]
  have h4a : S' * D = 1 + S' * (C * (A' * B)) := by
    rw [← h4]; simp [Matrix.mul_sub, Matrix.mul_assoc]
  have k1 : ∀ (X : Matrix m n R), A * (A' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have k1' : ∀ (X : Matrix m m R), A * (A' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have k2 : ∀ (X : Matrix m m R), A' * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have k3 : ∀ (X : Matrix n m R), D * (S' * X) = X + C * (A' * (B * (S' * X))) := fun X => by
    rw [← Matrix.mul_assoc, h3a]; simp [Matrix.add_mul, Matrix.mul_assoc]
  have k4 : ∀ (X : Matrix n m R), S' * (D * X) = X + S' * (C * (A' * (B * X))) := fun X => by
    rw [← Matrix.mul_assoc, h4a]; simp [Matrix.add_mul, Matrix.mul_assoc]
  refine ⟨fromBlocks (A' + A' * B * S' * C * A') (-(A' * B * S')) (-(S' * C * A')) S',
    ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, h1, h2, h3a, h4a, k1, k1', k2, k3, k4] <;> abel
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, h1, h2, h3a, h4a, k1, k1', k2, k3, k4, Matrix.mul_one] <;> abel
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_286455.main :=
  ⟨fun _ _ _ _ _ _ _ _ A B C D _ => Matrix.det_fromBlocks₁₁ A B C D,
   fun _ _ _ _ _ _ _ _ A A' B C D S' h1 h2 h3 h4 => OMA.blockInvAux A A' B C D S' h1 h2 h3 h4⟩
