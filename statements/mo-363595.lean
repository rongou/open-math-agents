import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Is it ever useful to consider a long exact sequence as a chain complex?
Source: https://mathoverflow.net/questions/363595
Credit: @yhay81

MO 363595 compares long exact sequences and chain complexes with vanishing
homology, noting that the two notions have the same mathematical definition.

We formalize this exact equivalence for any `ℤ`-indexed sequence of `R`-modules
`(M_n)_{n : ℤ}` with `R`-linear maps `d_n : M_n →ₗ[R] M_{n + 1}`:
the sequence is exact at every degree (`LinearMap.ker (d (n + 1)) = LinearMap.range (d n)`)
if and only if it is a chain complex (`(d (n + 1)).comp (d n) = 0` for all `n`)
whose cohomology modules
`LinearMap.ker (d (n + 1)) ⧸ (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype`
are all subsingleton (trivial).
-/
namespace OMA.S_mo_363595

theorem main :
    ∀ (R : Type) [Ring R] (M : ℤ → Type)
      [∀ n : ℤ, AddCommGroup (M n)] [∀ n : ℤ, Module R (M n)]
      (d : ∀ n : ℤ, M n →ₗ[R] M (n + 1)),
      (∀ n : ℤ, LinearMap.ker (d (n + 1)) = LinearMap.range (d n)) ↔
      (∀ n : ℤ,
        (d (n + 1)).comp (d n) = 0 ∧
        Subsingleton
          (LinearMap.ker (d (n + 1)) ⧸
            (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype)) := by
  sorry

end OMA.S_mo_363595
