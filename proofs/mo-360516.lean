import OMAStatements.S_mo_360516
import Mathlib

/-!
Proof of the statement for MathOverflow 360516 (number of matrices `C` with `A B C = C` over a
finite field).

`A B C = C` says exactly that every column of `C` lies in the eigenspace `E` of `A B` for the
eigenvalue `1`. Sending `C` to its tuple of columns is therefore a bijection onto `Fin n → E`, so
the count is `|E| ^ n = (|F| ^ dim E) ^ n = |F| ^ (n dim E)`.
-/

namespace OMA.Helpers

/-- Solutions `C` of `M C = C` are tuples of columns in the `1`-eigenspace of `M`. -/
def colsEquiv360516 {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    {C : Matrix (Fin n) (Fin n) F // M * C = C} ≃
      (Fin n → Module.End.eigenspace (Matrix.toLin' M) 1) where
  toFun C j := ⟨fun i => C.1 i j, by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
    ext i
    have := congrFun (congrFun C.2 i) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct]
    exact this⟩
  invFun v := ⟨Matrix.of fun i j => (v j : Fin n → F) i, by
    ext i j
    have h := (v j).2
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul] at h
    have := congrFun h i
    rw [Matrix.mulVec, dotProduct] at this
    rw [Matrix.mul_apply]
    simpa using this⟩
  left_inv C := by
    ext i j
    rfl
  right_inv v := by
    funext j
    rfl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  classical
  have hF : Fintype F := Fintype.ofFinite F
  rw [Nat.card_congr (OMA.Helpers.colsEquiv360516 (A * B)), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := F)]
  rw [Module.card_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, ← pow_mul, mul_comm]
