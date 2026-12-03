import Mathlib

/-! A regular language of signed tridiagonal matrices whose nullity generating
function is algebraic and irrational. Original question by Łukasz Grabowski,
https://mathoverflow.net/questions/40465 (CC BY-SA 3.0).
The automaton reads consecutive principal 2 × 2 windows. Every accepted matrix
has integer entries of magnitude at most two. The finite set at each size
counts distinct matrices and uses the rational dimension of the actual kernel.
-/

namespace OMA.S_mo_40465
open PowerSeries
open scoped PowerSeries Polynomial

abbrev Block := Matrix (Fin 2) (Fin 2) ℚ

def banded {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0

def windows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : List Block :=
  List.ofFn fun k : Fin (n-1) =>
    let f (i : Fin 2) : Fin n := ⟨k.val+i.val,by omega⟩
    A.submatrix f f

theorem main : ∃ (σ : Type) (inst : Fintype σ) (M : DFA Block σ)
    (family : ∀ n, Finset (Matrix (Fin n) (Fin n) ℚ)) (F : PowerSeries ℚ),
    @Fintype.card σ inst = 6 ∧
    (∀ n A, A ∈ family n ↔ banded A ∧ windows A ∈ M.accepts) ∧
    (∀ n A, A ∈ family n → ∀ i j, ∃ z : ℤ, |z| ≤ 2 ∧ A i j=z) ∧
    (∀ n, coeff n F = ((∑ A ∈ family n, Module.finrank ℚ (LinearMap.ker A.mulVecLin) : ℕ) : ℚ)) ∧
    (1 - C 4*X^2) * (1 + C 2*X^2 + X*F)^2 = 1 ∧
    (∀ p q : ℚ[X], q ≠ 0 → (q : PowerSeries ℚ)*F ≠ p) ∧
    (∀ x : ℝ, 0 < x → x < 1/2 →
      (∑' j : ℕ, ((coeff (2*j+3) F : ℚ) : ℝ)*(x^2)^(j+2))/x =
      (1/Real.sqrt (1-4*x^2)-1-2*x^2)/x) := by
  sorry

end OMA.S_mo_40465

