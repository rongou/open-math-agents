import Mathlib

namespace OMA.S_mo_439781

open scoped Manifold ContDiff Bundle
open TopologicalSpace

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]

abbrev Loop (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord d) X] :=
  C^∞⟮𝓡 1, Circle; 𝓡 d, X⟯

noncomputable instance (γ : Loop d X) (t : Circle) :
    AddCommGroup (Bundle.Pullback (⇑γ) (TangentSpace (𝓡 d)) t) :=
  inferInstanceAs (AddCommGroup (TangentSpace (𝓡 d) (γ t)))

abbrev LoopTangent [IsManifold (𝓡 d) ∞ X] (γ : Loop d X) :=
  Cₛ^∞⟮𝓡 1; Coord d, Bundle.Pullback (⇑γ) (TangentSpace (𝓡 d))⟯

structure Plot (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord d) X] (n : ℕ) where
  domain : Opens (Coord n)
  loop : domain → Loop d X
  smooth : ContMDiff ((𝓡 n).prod (𝓡 1)) (𝓡 d) ∞
    (fun z : domain × Circle => loop z.1 z.2)

abbrev PlotValue (n k : ℕ) := Coord n [⋀^Fin k]→L[ℝ] ℝ

structure PlotForm (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord d) X] (k : ℕ) where
  along : ∀ {n : ℕ} (p : Plot d X n), p.domain → PlotValue n k
  smooth : ∀ {n : ℕ} (p : Plot d X n),
    ContMDiff (𝓡 n) 𝓘(ℝ, PlotValue n k) ∞ (along p)
  natural : ∀ {m n : ℕ} (p : Plot d X m) (q : Plot d X n)
    (f : p.domain → q.domain), ContMDiff (𝓡 m) (𝓡 n) ∞ f →
    (∀ x, q.loop (f x) = p.loop x) → ∀ x v,
    along p x v = along q (f x) (fun i => mfderiv (𝓡 m) (𝓡 n) f x (v i))

structure FrechetForm (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (𝓡 d) ∞ X] (k : ℕ) where
  atLoop : ∀ γ : Loop d X, LoopTangent γ [⋀^Fin k]→ₗ[ℝ] ℝ
  smooth : ∀ (c : ℝ → Loop d X) (v : ∀ r : ℝ, Fin k → LoopTangent (c r)),
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 d) ∞ (fun z : ℝ × Circle => c z.1 z.2) →
    (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) ((𝓡 d).prod (𝓡 d)) ∞
      (fun z : ℝ × Circle =>
        (⟨c z.1 z.2, v z.1 i z.2⟩ : TangentBundle (𝓡 d) X))) →
    ContDiff ℝ ∞ (fun r => atLoop (c r) (v r))

noncomputable abbrev partialVelocity {n : ℕ}
    (p : Plot d X n) (x : p.domain) (t : Circle) (v : Coord n) :
    TangentSpace (𝓡 d) (p.loop x t) :=
  mfderiv (𝓡 n) (𝓡 d) (fun y : p.domain => p.loop y t) x v

/--
MathOverflow 439781, asked by ChenIteratedIntegral.
https://mathoverflow.net/questions/439781

For every smooth finite-dimensional manifold X without boundary and every degree k, a
plotwise differential k-form on the free smooth loop space of X is the pullback on every
plot of one Fréchet differential k-form on that loop space.

The opening sentence specifies the free loop space and the absence of boundary. The circle
is the unit circle in the complex plane, and the target has the usual Hausdorff,
second-countable manifold convention. The paragraph defining plotwise forms uses the
functional diffeology: a plot is a family with jointly smooth evaluation on its open
Euclidean domain times the circle. Its forms satisfy the usual pullback compatibility.

The reference to Kriegl and Michor, Chapter 33, specifies smooth kinematic forms with
base point a loop, which resolves the apparent S¹ typo in the displayed space of sections.
Section 33.22 describes these forms by smooth fiberwise alternating multilinear evaluation
on the fiber product of tangent bundles. Tangents are smooth vector fields along the
given loop. The mapping-space exponential law in Section 42.14 expresses a smooth curve
of loops or tangent vectors by jointly smooth evaluation on the parameter times the
circle. Convenient smoothness of the form is tested on these curves. The plot
differential is differentiation in the plot parameter at each point on the circle.
The pullback equation evaluates the form on the corresponding tangent sections.
https://www.mat.univie.ac.at/~michor/apbook.pdf

Numerical controls used a two-parameter trigonometric family of real-valued loops
with a nonlinear parameter change. Evaluation at one time, its differential, and
the wedge of differentials at two times gave examples in degrees 0, 1, and 2.
Direct values, using central differences for velocities, agreed with the
chain-rule pullbacks to absolute error below 10⁻⁸ in all three cases.
-/
theorem main :
    ∀ {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
      [IsManifold (𝓡 d) ∞ X] [T2Space X] [SecondCountableTopology X]
      (k : ℕ) (form : PlotForm d X k),
    ∃ α : FrechetForm d X k, ∀ {n : ℕ} (p : Plot d X n) (x : p.domain)
      (v : Fin k → Coord n),
      ∃ w : Fin k → LoopTangent (p.loop x),
        (∀ i t, w i t = partialVelocity p x t (v i)) ∧
        form.along p x v = α.atLoop (p.loop x) w := by
  sorry

end

end OMA.S_mo_439781
