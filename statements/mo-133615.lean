import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Defs

/-! # Incomparability of congruence subgroups Γ_{n,k} and P_{n,k} in GL_n(O)
Source: https://mathoverflow.net/questions/133615
Credit: @yhay81

The question considers the mirabolic congruence subgroup Γ_{n,k} ≤ GL_n(O_F) (matrices whose
last row is congruent to (0, ..., 0, 1) mod p_F^k) and proposes replacing it by the "smaller"
parahoric congruence subgroup P_{n,k} ≤ GL_n(O_F) (matrices that are upper-triangular mod p_F^k).
As Answer 2 points out, P_{n,k} is NOT smaller than Γ_{n,k} because the (n, n)-entry of
P_{n,k} can be an arbitrary unit in O_F^× rather than lying in 1 + p_F^k.
We formalize the complete inclusion/incomparability picture over any commutative ring R and
ideal I ⊊ R for n = m + 1 ≥ 1:
(1) Γ_{m+1, I} is closed under 1, multiplication, and inverses in GL_{m+1}(R);
(2) whenever there exists a unit u ∈ R^× with u - 1 ∉ I (e.g. u = -1 when 2 ∉ I),
    P_{m+1, I} is NOT contained in Γ_{m+1, I};
(3) for n = 2 (m = 1), Γ_{2, I} ⊆ P_{2, I};
(4) for n ≥ 3 (m ≥ 2) and I ≠ ⊤, Γ_{m+1, I} is NOT contained in P_{m+1, I} (so Γ and P
    are incomparable whenever both conditions hold).
-/
namespace OMA.S_mo_133615

theorem main :
    ∀ (R : Type) [CommRing R] (I : Ideal R) (m : ℕ),
    let Γ : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R) :=
      {A | (∀ j : Fin (m + 1), j ≠ Fin.last m → A.1 (Fin.last m) j ∈ I) ∧
           A.1 (Fin.last m) (Fin.last m) - 1 ∈ I}
    let P : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R) :=
      {A | ∀ i j : Fin (m + 1), j < i → A.1 i j ∈ I}
    ((1 : Matrix.GeneralLinearGroup (Fin (m + 1)) R) ∈ Γ ∧
      (∀ A ∈ Γ, ∀ B ∈ Γ, A * B ∈ Γ) ∧
      (∀ A ∈ Γ, A⁻¹ ∈ Γ)) ∧
    ((∃ u : Rˣ, (u : R) - 1 ∉ I) → ¬ (P ⊆ Γ)) ∧
    (m = 1 → Γ ⊆ P) ∧
    (2 ≤ m → I ≠ ⊤ → ¬ (Γ ⊆ P)) := by
  sorry

end OMA.S_mo_133615
