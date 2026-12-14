import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The upper-unitriangular subgroup `U_n(F) ≤ SL_n(F)` and characters induced by additive characters

Source: https://mathoverflow.net/questions/429643 (question body).
Credit: @yhay81

The question considers `U = U_n(F)`, the subgroup of upper-triangular `n × n` matrices with
`1`'s on the diagonal, and notes that an additive character `ψ : F → ℂˣ` induces a group
character of `U_n(F)` in the standard way (via the sum of the superdiagonal entries).

We formalize `IsUpperUnitriangular A` for `A : Matrix (Fin n) (Fin n) F` over any commutative
ring `F`, and prove:
1. Every upper-unitriangular matrix has determinant `1`, and `U_n(F)` is closed under
   `1`, matrix multiplication, and `SL_n(F)`-inverse (so it forms a subgroup of
   `Matrix.SpecialLinearGroup (Fin n) F`);
2. The superdiagonal sum `superdiagSum A = ∑ i : Fin (n - 1), A ⟨i, _⟩ ⟨i + 1, _⟩` is
   additive on `U_n(F)` (`superdiagSum 1 = 0` and `superdiagSum (A * B) = superdiagSum A +
   superdiagSum B`), so composing with any additive character `ψ` (`ψ 0 = 1`,
   `ψ (x + y) = ψ x * ψ y`) yields a multiplicative character of `U_n(F)`.

Not stated here: non-archimedean local fields, Whittaker functions, or local Rankin–Selberg
zeta integrals.
-/

namespace OMA.S_mo_429643

/-- An `n × n` matrix over `F` is upper-unitriangular if all subdiagonal entries are `0` and
all diagonal entries are `1`. -/
def IsUpperUnitriangular {F : Type} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, j < i → A i j = 0) ∧ (∀ i : Fin n, A i i = 1)

/-- The sum of the superdiagonal entries `A_{i, i+1}` of an `n × n` matrix. -/
def superdiagSum {F : Type} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : F :=
  ∑ i : Fin (n - 1), A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Over any commutative ring `F`, the upper-unitriangular matrices form a subgroup of
`SL_n(F)`, and `superdiagSum` converts matrix multiplication on `U_n(F)` into addition in `F`
(hence any additive character `ψ : F → G` induces a multiplicative character on `U_n(F)`). -/
theorem main :
    ∀ {F : Type} [CommRing F] (n : ℕ),
      (∀ A : Matrix (Fin n) (Fin n) F, IsUpperUnitriangular A → A.det = 1) ∧
      IsUpperUnitriangular (1 : Matrix (Fin n) (Fin n) F) ∧
      (∀ A B : Matrix (Fin n) (Fin n) F,
        IsUpperUnitriangular A → IsUpperUnitriangular B → IsUpperUnitriangular (A * B)) ∧
      (∀ A : Matrix.SpecialLinearGroup (Fin n) F,
        IsUpperUnitriangular A.1 → IsUpperUnitriangular (A⁻¹).1) ∧
      (superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0) ∧
      (∀ A B : Matrix (Fin n) (Fin n) F,
        IsUpperUnitriangular A → IsUpperUnitriangular B →
        superdiagSum (A * B) = superdiagSum A + superdiagSum B) ∧
      (∀ {G : Type} [Group G] (ψ : F → G),
        ψ 0 = 1 → (∀ x y : F, ψ (x + y) = ψ x * ψ y) →
        ψ (superdiagSum (1 : Matrix (Fin n) (Fin n) F)) = 1 ∧
        ∀ A B : Matrix (Fin n) (Fin n) F,
          IsUpperUnitriangular A → IsUpperUnitriangular B →
          ψ (superdiagSum (A * B)) = ψ (superdiagSum A) * ψ (superdiagSum B)) := by
  sorry

end OMA.S_mo_429643
