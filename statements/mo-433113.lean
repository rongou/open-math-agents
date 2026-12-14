import Mathlib

/-!
# Intrinsic smoothing up to homotopy

Source: https://mathoverflow.net/questions/433113, asked by No-one.

Every continuous map between smooth manifolds is homotopic to a smooth map.
The first sentence calls the maps homotopically equivalent, here read as
joined by a continuous homotopy of maps with the given source and target.
The first sentence uses smooth manifolds in the usual finite-dimensional real,
Hausdorff, second-countable sense, with charts into open subsets of the model
space (the boundaryless convention used in Hirsch, Chapter 2, Theorem 2.6,
referenced at https://mathoverflow.net/questions/433113#comment-1115173).
The smooth structures of the source and target are fixed throughout.

The question asks for an intrinsic proof avoiding Whitney and other embedding
theorems. This is a requirement on the proof of `main`.

Not stated here: the separate question on sup-norm density for Riemannian
manifolds, which is posed as a separate question in the last paragraph.
Metric averaging is proposed in the preceding paragraph as a possible proof strategy.

Controls: with exact rational arithmetic, checked the linear homotopy from
`|x|` to `x²` at `x = -2, 0, 3`, comparing times `0` and `1` with the two
maps and time `1/2` with their average. For the discrete two-point manifold,
checked the time-independent switch against the switch table at the same times.
-/

namespace OMA.S_mo_433113

open scoped ContDiff Manifold

universe u v w z

theorem main :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      {N : Type z} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
      (f : C(M, N)),
      ∃ g : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ f.Homotopic g := by
  sorry

end OMA.S_mo_433113
