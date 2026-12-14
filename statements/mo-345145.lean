import Mathlib

/-! # Given a specific tensor on V tensor power d, which GL(V) orbit does it belong to?
https://mathoverflow.net/questions/345145

For complex tensors of any positive dimension and order, use an orbit representative and test polynomial ideal membership of the constant one. -/
namespace OMA.S_mo_345145
open MvPolynomial
abbrev Tensor (n d : ℕ) := (Fin d → Fin n) → ℂ
abbrev Vars (n : ℕ) := Option (Fin n × Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Vars n) ℂ
noncomputable def act {n d : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (A : Tensor n d) : Tensor n d :=
  fun i => ∑ j, A j * ∏ k, g (i k) (j k)
def sameOrbit {n d : ℕ} (A B : Tensor n d) : Prop := ∃ g, g.det ≠ 0 ∧ act g A = B
noncomputable def generic (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) := fun i j => X (some (i,j))
noncomputable def equations {n d : ℕ} (A B : Tensor n d) : Set (Poly n) :=
  insert (X none * (generic n).det - 1) (Set.range (fun i : Fin d → Fin n =>
    (∑ j, C (A j) * ∏ k, generic n (i k) (j k)) - C (B i)))
theorem main : ∀ (n d : ℕ), 0 < n → 0 < d → ∀ A B : Tensor n d,
    sameOrbit A B ↔ (1 : Poly n) ∉ Ideal.span (equations A B) := by sorry
end OMA.S_mo_345145
