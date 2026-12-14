import Mathlib

/-!
# Number of critical points of a smooth function

Source: https://mathoverflow.net/questions/238034
Credit: @yuka30240

The question compares unrestricted smooth functions on a closed manifold with Morse functions
on its Euclidean stabilizations. The stable Morse number uses a nondegenerate quadratic form
at infinity, of unrestricted signature.

The MathOverflow comments describe the latter functions as almost quadratic at infinity.
For the bounded-differential convention of Dimitroglou Rizell and Golovko, Definition 2.4
(https://arxiv.org/abs/1510.08838), the same critical-point counts are obtained by requiring
exact equality to the quadratic form at infinity. Indeed, writing a function as `Q + h`,
the bounded fiber derivative of `h` and compactness of the base give a uniform linear growth
bound for `h` in the fiber radius. Cutting off `h` between radii `R` and `2R` leaves the
fiber derivative of the perturbation bounded independently of `R`. The derivative of the
nondegenerate `Q` grows at least linearly, so for large `R` this changes no critical points
and leaves the function unchanged near each of them. The reverse inclusion is immediate
on a compact base. For a zero-dimensional fiber there is no condition at infinity.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_238034

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

section CriticalPoints

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The zero set of the differential of a smooth real-valued function. -/
def criticalPoints (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Set M :=
  {x | mfderiv I (𝓘(ℝ, ℝ)) f x = 0}

/-- On a manifold without boundary, this tests for a trivial Hessian kernel in the extended
chart at the point. At a critical point the test is independent of the choice of chart. -/
def hasNondegenerateHessian (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : Prop :=
  let e := extChartAt I x
  Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x))

/-- A smooth function whose critical points are all nondegenerate. -/
def isMorse (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop :=
  ContMDiff I (𝓘(ℝ, ℝ)) ∞ f ∧
    ∀ x ∈ criticalPoints I f, hasNondegenerateHessian I f x

end CriticalPoints

/-- Outside a uniform fiber radius, the function is one fixed nondegenerate quadratic form
on the fiber. A nonnegative radius allows the zero-dimensional stabilization as well. -/
def quadraticAtInfinity {M : Type*} {k : ℕ} (F : M × Euclidean k → ℝ) : Prop :=
  ∃ (Q : QuadraticForm ℝ (Euclidean k)) (R : ℝ),
    Q.polarBilin.Nondegenerate ∧ 0 ≤ R ∧
      ∀ (x : M) (v : Euclidean k), R < ‖v‖ → F (x, v) = Q v

/-- Does a closed smooth manifold have a strictly larger minimum number of critical points
of a smooth function than its stable Morse number? A finite threshold bounds the number of
critical points of one stabilized Morse function from above and lies strictly below the count
for every smooth function on the base. `Set.encard` counts infinite critical sets as `⊤`.
Both classes admit a function with finitely many critical points by Morse existence on a
closed manifold and the zero-dimensional stabilization, so the threshold comparison is
equivalent to comparing their minima. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ChartedSpace (Euclidean n) M)
      (_ : IsManifold (𝓘(ℝ, Euclidean n)) ∞ M),
      ∃ (b k : ℕ) (F : M × Euclidean k → ℝ),
        let I := (𝓘(ℝ, Euclidean n)).prod (𝓘(ℝ, Euclidean k))
        isMorse I F ∧ quadraticAtInfinity F ∧ (criticalPoints I F).encard ≤ b ∧
          ∀ f : M → ℝ, ContMDiff (𝓘(ℝ, Euclidean n)) (𝓘(ℝ, ℝ)) ∞ f →
            b < (criticalPoints (𝓘(ℝ, Euclidean n)) f).encard := by
  sorry

end OMA.S_mo_238034
