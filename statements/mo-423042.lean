import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin

/-! # Jucys-Murphy elements and the degenerate affine Hecke algebra H(2)
Source: https://mathoverflow.net/questions/423042
Credit: @yhay81

From the 2-step centralizer algebra `Z(R[S_{n-2}] ⊂ R[S_n])` and the
degenerate affine Hecke algebra `H(2)` homomorphism in MO 423042:
Let `R` be a commutative ring and `n = m + 2` (`m : ℕ`). In the symmetric group
algebra `R[S_{m+2}] = MonoidAlgebra R (Equiv.Perm (Fin (m + 2)))`, let
`a = Fin.castSucc (Fin.last m)`, `b = Fin.last (m + 1)`, and define the last two
Jucys-Murphy elements
- `X1 = ∑ j : Fin m, single (Equiv.swap j.castSucc.castSucc a) 1`,
- `X2 = ∑ k : Fin (m + 1), single (Equiv.swap k.castSucc b) 1`,
and the adjacent transposition `s = single (Equiv.swap a b) 1`.
Then:
1. `X1`, `X2`, and `s` all commute with every permutation `σ ∈ S_{m+2}` fixing
   `a` and `b` (so they lie in the 2-step centralizer `Z(R[S_m] ⊂ R[S_{m+2}])`);
2. `s * s = 1`;
3. `s * X2 - X1 * s = 1`;
4. `X1 * X2 = X2 * X1`.
-/
namespace OMA.S_mo_423042

noncomputable def jmX1 (R : Type) [CommRing R] (m : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin (m + 2))) :=
  ∑ j : Fin m, MonoidAlgebra.single
    (Equiv.swap j.castSucc.castSucc (Fin.castSucc (Fin.last m))) (1 : R)

noncomputable def jmX2 (R : Type) [CommRing R] (m : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin (m + 2))) :=
  ∑ k : Fin (m + 1), MonoidAlgebra.single
    (Equiv.swap k.castSucc (Fin.last (m + 1))) (1 : R)

noncomputable def jmS (R : Type) [CommRing R] (m : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin (m + 2))) :=
  MonoidAlgebra.single (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))) (1 : R)

theorem main :
    ∀ (R : Type) [CommRing R] (m : ℕ),
      let a : Fin (m + 2) := Fin.castSucc (Fin.last m)
      let b : Fin (m + 2) := Fin.last (m + 1)
      let X1 := jmX1 R m
      let X2 := jmX2 R m
      let s := jmS R m
      (∀ σ : Equiv.Perm (Fin (m + 2)), σ a = a → σ b = b →
        let eσ := MonoidAlgebra.single σ (1 : R)
        eσ * X1 = X1 * eσ ∧ eσ * X2 = X2 * eσ ∧ eσ * s = s * eσ) ∧
      s * s = 1 ∧
      s * X2 - X1 * s = 1 ∧
      X1 * X2 = X2 * X1 := by
  sorry

end OMA.S_mo_423042
