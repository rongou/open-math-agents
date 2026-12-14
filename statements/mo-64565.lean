import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Failure of `H^0` to commute with filtered colimits on an infinite discrete space

Source: https://mathoverflow.net/questions/64565 (comment 3).
The question asks when `H^*(X, F) = colim H^*(X_i, F_i)` for a projective system of schemes
and compatible sheaves. Comment 3 points out that even for a constant space `X = X_i`,
quasi-compactness is needed: `H^0(X, colim F_i) = colim H^0(X, F_i)` can fail on an
infinite disjoint union of spectra of fields (an infinite discrete space).

Conventions: On a discrete space `X`, a sheaf of abelian groups is given by its stalks
`x ↦ A x`, and its global sections `H^0` are `∀ x : X, A x`. A directed system of
subsheaves `F_i ⊆ F` exhausting `F` stalkwise is a monotone family `S : ℕ → ∀ x : X,
AddSubgroup (A x)` with `⋃_i S i x = A x` for every `x`. The statement asserts that every
global section of `colim F_i = F` already comes from `H^0(X, F_i)` for some `i`; this is
false on `X = ℕ` (see `OMA.disproof`).

Credit: @yhay81

Not stated: the quasi-compact positive case, higher cohomology `H^k` (`k > 0`), and
non-constant projective systems of schemes.
-/

namespace OMA.S_mo_64565

theorem main :
    ∀ (X : Type) (A : X → Type) [∀ x, AddCommGroup (A x)]
      (S : ℕ → ∀ x : X, AddSubgroup (A x)),
      (∀ i j, i ≤ j → ∀ x, S i x ≤ S j x) →
      (∀ x (a : A x), ∃ i : ℕ, a ∈ S i x) →
      ∀ (f : ∀ x : X, A x), ∃ i : ℕ, ∀ x : X, f x ∈ S i x := by
  sorry

end OMA.S_mo_64565
