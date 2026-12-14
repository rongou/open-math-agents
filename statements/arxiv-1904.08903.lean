import Mathlib

namespace OMA.S_arxiv_1904_08903

noncomputable section
open Polynomial

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Label (n width : ℕ) := Pair n × Fin (width + 1)

def incidence {n w : ℕ} (S : Finset (Label n w)) :
    Matrix S (Fin n) ℝ := fun e j =>
  (if j = e.val.1.val.1 then 1 else 0) + (if j = e.val.1.val.2 then 1 else 0)

def heights {n w : ℕ} (S : Finset (Label n w)) : S → ℝ :=
  fun e => (e.val.2.val : ℝ)

def augmented {n w : ℕ} (S : Finset (Label n w)) : Matrix S (Option (Fin n)) ℝ :=
  fun e j => j.elim (heights S e) (incidence S e)

def normals {n w : ℕ} (S : Finset (Label n w)) : (Fin n → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x e := x e.val.1.val.1 + x e.val.1.val.2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_add]

def charPoly (n l m : ℕ) : ℤ[X] := by
  classical
  exact ∑ S : Finset (Label n (l+m)),
    if ∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l then
      (-1) ^ S.card * X ^ Module.finrank ℝ (LinearMap.ker (normals S)) else 0

theorem main : ∀ n l m : ℕ, 0 < n → charPoly n l m =
    ∑ S : Finset (Label n (l+m)),
      if (incidence S).rank = (augmented S).rank then
        (-1) ^ S.card * X ^ (n - (incidence S).rank) else 0 := by sorry

end
end OMA.S_arxiv_1904_08903
