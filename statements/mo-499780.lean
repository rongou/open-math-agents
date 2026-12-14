import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The metric cone over the round sphere `S^{n-1}` is isometric to `ℝ^n`

Source: https://mathoverflow.net/questions/499780, question body ("We are familiar with the
cone $CX$ over $X$, whose underlying set is $X \times [0, +\infty) / X \times \{0\}$ and
endowed with intrinsic metric $|(x, a)(y, b)| = \sqrt{a^2 + b^2 - 2ab\cos|xy|_X}$. ...
When $X$ is isometric to round sphere $S^{n-1}$, $CX$ is isometric to the Euclidean space
$\mathbb{R}^n$.").

In Mathlib, `ℝ^n` with the Euclidean norm and inner product is `EuclideanSpace ℝ (Fin n)`,
the unit sphere `S^{n-1}` is `{x : EuclideanSpace ℝ (Fin n) // ‖x‖ = 1}` with round
geodesic distance `|xy| = Real.arccos (inner ℝ x y)`, and the metric cone `MetricCone n` is
the quotient of `Sphere n × {a : ℝ // 0 ≤ a}` collapsing `a = 0` to a single vertex, with
cone distance `coneDist n`. We state that for every `n ≥ 1`, the canonical map
`coneToEuclid n : MetricCone n → EuclideanSpace ℝ (Fin n)` sending `[(x, a)] ↦ a • x` is
bijective and preserves distances (`dist (coneToEuclid n p) (coneToEuclid n q) = coneDist n p q`).

Credit: @yhay81

Not stated here: smooth extensions of warped Riemannian metrics to the vertex or tangent
cones in Alexandrov geometry.
-/

namespace OMA.S_mo_499780

abbrev Sphere (n : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin n) // ‖x‖ = 1}

def coneRel (n : ℕ) (p q : Sphere n × {a : ℝ // 0 ≤ a}) : Prop :=
  p = q ∨ (p.2.1 = 0 ∧ q.2.1 = 0)

def coneSetoid (n : ℕ) : Setoid (Sphere n × {a : ℝ // 0 ≤ a}) where
  r := coneRel n
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      trans := fun h1 h2 => by
        rcases h1 with rfl | ⟨ha, hb⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }

def MetricCone (n : ℕ) : Type :=
  Quotient (coneSetoid n)

noncomputable def coneDistRaw {n : ℕ} (p q : Sphere n × {a : ℝ // 0 ≤ a}) : ℝ :=
  Real.sqrt (p.2.1 ^ 2 + q.2.1 ^ 2 -
    2 * p.2.1 * q.2.1 * Real.cos (Real.arccos (@inner ℝ _ _ p.1.1 q.1.1)))

noncomputable def coneDist (n : ℕ) : MetricCone n → MetricCone n → ℝ :=
  Quotient.lift₂ coneDistRaw (fun p₁ q₁ p₂ q₂ hp hq => by
    unfold coneDistRaw
    rcases hp with rfl | ⟨hp1, hp2⟩
    · rcases hq with rfl | ⟨hq1, hq2⟩
      · rfl
      · simp [hq1, hq2]
    · rcases hq with rfl | ⟨hq1, hq2⟩
      · simp [hp1, hp2]
      · simp [hp1, hp2, hq1, hq2])

noncomputable def coneToEuclid (n : ℕ) : MetricCone n → EuclideanSpace ℝ (Fin n) :=
  Quotient.lift (fun p => p.2.1 • p.1.1) (fun p q h => by
    rcases h with rfl | ⟨h1, h2⟩
    · rfl
    · simp [h1, h2])

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      Function.Bijective (coneToEuclid n) ∧
      ∀ p q : MetricCone n,
        dist (coneToEuclid n p) (coneToEuclid n q) = coneDist n p q := by
  sorry

end OMA.S_mo_499780
