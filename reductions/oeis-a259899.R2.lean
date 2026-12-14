import OMAStatements.S_oeis_a259899

-- Credit: @MBimrose

/-!
# Reduction oeis-a259899.R2: splitting the maximizer from the floor law

The statement's `main` asks for a single real `K` that is (a) a maximizer of the
height density `heightDensity` on the positive reals and (b) the slope constant of a
floor law for the modal height of every row.

These two properties are of a completely different nature and are proved by different
mathematics, so this reduction isolates them:

* `H1` is analytic: it concerns only the smooth function `heightDensity` and asserts
  that its maximum on `(0, ∞)` is attained. Nothing about Dyck paths enters. (The proof reduces to the small-`x` bound
  `|heightDensity x| ≤ 1/12` on `(0, 1/2]`: the function is continuous on that
  interval, is bounded by `1/12` from `x ≥ 20` on, and `1/12 ≤ heightDensity (3/2)`,
  so a maximum is attained once the bound near `0` is known.)
* `H2` is arithmetic: given any such maximizer `K` (they need not be unique, so the
  hypothesis is quantified over all of them) it asserts the existence of constants
  `q : ℝ` and `r : ℝ`, fixed once and for all, such that for every `n ≥ 1` the
  integer `modalHeight n` is the floor of `√(K²n + q) + r`, with `K²n + q ≥ 0`.
  This is the whole arithmetic difficulty of A259899, and it is stated here for
  an arbitrary maximizer, so it is not the target in disguise.

`main` reassembles the two: pick the maximizer given by `H1`, and apply `H2` to it.
-/

namespace OMA.R_oeis_a259899_R2

open OMA.S_oeis_a259899

/-- Step H1 (analysis): the height density attains its maximum on the positive reals. -/
def H1 : Prop :=
  ∃ K : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K

/-- Step H2 (arithmetic): every maximizer `K` is the slope constant of the floor law,
with constants `q` and `r` independent of `n`. -/
def H2 : Prop :=
  ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
    ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259899.main := by
  rintro ⟨K, hK, hmax⟩ h2
  obtain ⟨q, r, hqr⟩ := h2 K hK hmax
  exact ⟨K, q, r, hK, hmax, hqr⟩

end OMA.R_oeis_a259899_R2
