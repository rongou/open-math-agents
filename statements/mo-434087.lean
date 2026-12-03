import Mathlib

/-!
# How large is the set of unimodular lattices whose successive minima cannot be attained by a basis of lattice?

Source: https://mathoverflow.net/questions/434087
Credit: @pankajarm

What is stated:
For every dimension `d ≥ 5`, the set `S_d ⊆ SL(d, ℝ)` of unimodular lattices
`L_g = g(ℤᵈ)` whose successive minima `λ₁(L_g), ..., λ_d(L_g)` (with respect
to the Euclidean 2-norm) cannot be attained by any `ℤ`-basis of `L_g` has
nonempty interior in `SL(d, ℝ)`, and consequently has strictly positive measure
under every Haar measure on `SL(d, ℝ)`. This refutes the question of whether
this set has Haar measure zero or is contained in a countable union of
lower-dimensional submanifolds.

Reading choices:
- We identify a unimodular lattice in `ℝᵈ` with a representative
  `g ∈ SL(d, ℝ)` via `L_g = g(ℤᵈ) ⊂ EuclideanSpace ℝ (Fin d)`, since the
  condition of having a lattice basis attaining the successive minima depends
  only on the lattice `L_g` (hence is right-`SL(d, ℤ)`-invariant), and a
  right-`SL(d, ℤ)`-invariant subset of `SL(d, ℝ)` has nonempty interior (and
  positive Haar measure) in `SL(d, ℝ) / SL(d, ℤ)` if and only if its preimage
  in `SL(d, ℝ)` does.
- The `k`-th successive minimum `λ_k(L_g)` (`1 ≤ k ≤ d`) is defined literally
  as the infimum of radii `r ≥ 0` of closed Euclidean balls centered at `0`
  containing `k` linearly independent vectors over `ℝ` in `L_g`.
- A `ℤ`-basis of `L_g` attaining the successive minima is a family
  `v : Fin d → EuclideanSpace ℝ (Fin d)` that is `ℝ`-linearly independent,
  spans `L_g` over `ℤ`, and satisfies `‖v i‖ = λ_{i+1}(L_g)` for all `i`.

Asks left out:
- Quantitative estimates of the exact Haar measure of `S_d`.
- Constructions of unbounded lattices in `S_d` with `λ₁` arbitrarily small
  and classification of alternative code constructions beyond perturbations
  of `2^(1/d) L₀`.

How it is settled:
Disproved directly for all `d ≥ 5` by taking `g₀ = 2^(1/d) M₀ ∈ SL(d, ℝ)`
generating the lattice `2^(1/d) L₀` (where `L₀` is spanned over `ℤ` by
`e₁, ..., e_{d-1}` and `(e₁ + ... + e_d)/2`). Every nonzero vector of `L₀`
outside `{±e₁, ..., ±e_d}` has squared Euclidean norm at least `5/4`, while
`‖±e_j‖ = 1`. Thus for all `g` in an explicit Frobenius-norm open neighborhood
of `g₀` in `SL(d, ℝ)`, every vector attaining any successive minimum of `L_g`
must belong to the proper index-2 sublattice `2^(1/d) (g g₀⁻¹)(ℤᵈ) ⊊ L_g`, so
no `ℤ`-basis of `L_g` can attain the successive minima. Positivity under every
Haar measure then follows immediately from `IsOpenPosMeasure`.
-/

namespace OMA.S_mo_434087

noncomputable def latticeMap {d : ℕ} (g : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    (Fin d → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (g.1.mulVec (fun i => (z i : ℝ)))
  map_add' x y := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

noncomputable def latticeOf {d : ℕ} (g : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.range (latticeMap g)

noncomputable def successiveMinimum {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (k : ℕ) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ ∃ v : Fin k → EuclideanSpace ℝ (Fin d),
    (∀ j, v j ∈ latticeOf g) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r }

def hasSuccessiveMinimaBasis {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ) : Prop :=
  ∃ v : Fin d → EuclideanSpace ℝ (Fin d),
    LinearIndependent ℝ v ∧
    Submodule.span ℤ (Set.range v) = latticeOf g ∧
    ∀ i : Fin d, ‖v i‖ = successiveMinimum g (i.val + 1)

def nonBasisMinimaSet (d : ℕ) : Set (Matrix.SpecialLinearGroup (Fin d) ℝ) :=
  { g | ¬ hasSuccessiveMinimaBasis g }

theorem main :
    ∀ (d : ℕ), 5 ≤ d →
      (interior (nonBasisMinimaSet d)).Nonempty ∧
        ∀ [MeasurableSpace (Matrix.SpecialLinearGroup (Fin d) ℝ)]
          (μ : MeasureTheory.Measure (Matrix.SpecialLinearGroup (Fin d) ℝ))
          [μ.IsHaarMeasure],
          0 < μ (nonBasisMinimaSet d) := by
  sorry

end OMA.S_mo_434087
