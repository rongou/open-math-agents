import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Residue fields of smooth ℚ-algebras
Source: https://mathoverflow.net/questions/286680
Credit: @yhay81

The question asks whether for every smooth `ℚ`-algebra `A` there exists a
`ℚ`-algebra map `f : A → B` such that `B` has a maximal ideal `m` whose
residue field `B ⧸ m` is a Kummer extension of an abelian extension of `ℚ`
(in particular, a solvable Galois extension of `ℚ`).
As pointed out in the comments, every finite Galois field extension `K / ℚ`
is a smooth `ℚ`-algebra, yet if `Gal(K/ℚ)` is not solvable (for instance
the splitting field of `X⁵ - 4X + 2`, whose Galois group is `S₅`), then for
any `ℚ`-algebra map `f : K →ₐ[ℚ] B` and any maximal ideal `m` of `B`, `K`
embeds into `B ⧸ m`, so `B ⧸ m` cannot be a solvable Galois extension of `ℚ`.
We state the positive claim for finite Galois extensions `K / ℚ` to be disproved.
-/
namespace OMA.S_mo_286680

theorem main :
    ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K],
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (_ : K →ₐ[ℚ] B)
        (m : Ideal B) (_ : m.IsMaximal),
        letI : Field (B ⧸ m) := Ideal.Quotient.field m
        IsGalois ℚ (B ⧸ m) ∧ Group.IsSolvable ((B ⧸ m) ≃ₐ[ℚ] (B ⧸ m)) := by
  sorry

end OMA.S_mo_286680
