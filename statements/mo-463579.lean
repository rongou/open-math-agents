import Mathlib

/-!
# Large JN-sets in Banach spaces
-/

namespace OMA.S_mo_463579

universe u v

/-- The closed dual unit ball with the subspace topology from the weak-star dual. -/
abbrev WeakStarDualUnitBall (𝕜 : Type v) (X : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  {f : WeakDual 𝕜 X // ‖f.toStrongDual‖ ≤ 1}

/-- The least cardinality of a dense subset. -/
noncomputable def densityCharacter (Y : Type*) [TopologicalSpace Y] : Cardinal :=
  sInf {c | ∃ s : Set Y, Dense s ∧ Cardinal.mk ↥s = c}

/--
If the dual unit ball of an infinite-dimensional Banach space has weak-star density
`κ`, does the dual unit sphere contain a family indexed by `α < κ` whose evaluations
at each vector belong to `c₀(κ)`?

Question by user340234 at https://mathoverflow.net/questions/463579.
Formalization credit to @evnsnclr.

The opening sentence specifies infinite dimension. The density formulation in the
second paragraph allows arbitrary density, including the countable case discussed
in the opening. We read the unqualified Banach space in the second paragraph as
allowing real and complex scalars, modeled by `RCLike`.

The second paragraph takes density within the dual unit ball, so we use the
subspace of `WeakDual` cut out by the operator norm bound. The range `α < κ`
uses the initial ordinal of `κ`. Membership in `c₀(κ)` means that for each positive
threshold only finitely many indices have evaluation norm at least that threshold.

Not stated here: The ordinary sequential Josefson–Nissenzweig theorem is background
for the extension question.

Controls: At countable density the finite-threshold condition is ordinary convergence
to zero after enumerating the indices. In a finite-dimensional nonzero space, the
unit ball has countable weak-star density and pointwise convergence would force the
norms to tend to zero, confirming the need for the opening dimension convention.
For prefixes of lengths 8, 32 and 128, exact arithmetic gave 2 indices at threshold
1/2 and 4 at threshold 1/4 for the sequence `1/(n+1)`. For the evaluations at 1
of alternating norm-one scalar functionals on ℝ, every index met both thresholds.
Kania identifies the counterexample in Dow, Junnila and Pelant, Example 2.16.
The compact space has uncountably many isolated points, which force uncountable
weak-star density of the dual ball, and every bounded operator from its `C(K)` into
`c₀(ω₁)` has separable range. See https://mathoverflow.net/a/464409 and
Galego and Hagler, Proposition 4.2, https://doi.org/10.1090/S0002-9939-2012-11208-0.
-/
theorem main :
    ∀ (𝕜 : Type v) [RCLike 𝕜] (X : Type u)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      ¬ FiniteDimensional 𝕜 X →
      ∀ (κ : Cardinal.{max u v}), densityCharacter (WeakStarDualUnitBall 𝕜 X) = κ →
        ∃ f : κ.ord.ToType → StrongDual 𝕜 X,
          (∀ i, ‖f i‖ = 1) ∧
          ∀ (x : X) (ε : ℝ), 0 < ε → {i | ε ≤ ‖f i x‖}.Finite := by
  sorry

end OMA.S_mo_463579
