import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Criteria to decide whether a subset of the boundary complex of a polyhedron is a manifold?

Source: https://mathoverflow.net/questions/136819 (comment on the question: a finite simplicial
complex on `N` vertices can be realized as a subcomplex of the boundary of a simplex).
Credit: @yhay81

We model an abstract finite simplicial complex on `Fin N` as a downward-closed family
`K : Finset (Finset (Fin N))`, the boundary complex of the `(N - 1)`-simplex as
`boundaryComplex N := (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ`, the geometric
realization of `K` in the standard `(N - 1)`-simplex in `ℝ^N` as `geoReal K`, and the boundary of
the standard `(N - 1)`-simplex as `simplexBoundary N`. We state:
1. `(boundaryComplex N).card = 2 ^ N - 1` and `boundaryComplex N` is downward-closed.
2. If `Finset.univ ∉ K`, then `K ⊆ boundaryComplex N` and `geoReal K ⊆ simplexBoundary N`.
3. Every `K` on `Fin N` embeds via `Fin.castSucc` into `boundaryComplex (N + 1)`.

Not stated here: manifold recognition criteria (purity, shellability, link homology) for
subcomplexes of polyhedral boundary complexes.
-/

namespace OMA.S_mo_136819

/-- The combinatorial boundary complex of the `(N - 1)`-simplex: all proper subsets of `Fin N`. -/
def boundaryComplex (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ

/-- The geometric realization of a family `K` of simplices on `Fin N` inside the standard
`(N - 1)`-simplex in `ℝ^N`. -/
def geoReal {N : ℕ} (K : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i : Fin N, x i = 1) ∧ ∃ σ ∈ K, ∀ i, x i ≠ 0 → i ∈ σ}

/-- The boundary of the standard `(N - 1)`-simplex in `ℝ^N`. -/
def simplexBoundary (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i : Fin N, x i = 1) ∧ ∃ i : Fin N, x i = 0}

theorem main :
    (∀ N : ℕ,
      (boundaryComplex N).card = 2 ^ N - 1 ∧
      (∀ σ ∈ boundaryComplex N, ∀ τ ⊆ σ, τ ∈ boundaryComplex N)) ∧
    (∀ (N : ℕ) (K : Finset (Finset (Fin N))),
      Finset.univ ∉ K →
      K ⊆ boundaryComplex N ∧ geoReal K ⊆ simplexBoundary N) ∧
    (∀ (N : ℕ) (K : Finset (Finset (Fin N))),
      K.image (fun σ => σ.image Fin.castSucc) ⊆ boundaryComplex (N + 1)) := by
  sorry

end OMA.S_mo_136819
