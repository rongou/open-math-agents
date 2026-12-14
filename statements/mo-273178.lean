import Mathlib

/-!
# de Rham isomorphism with holomorphic forms

Source: https://mathoverflow.net/questions/273178
Asker: user336494
Credit: @evnsnclr

The first question asks whether the holomorphic de Rham isomorphism on a
noncompact Riemann surface sends the class of a holomorphic one-form to the
singular cohomology class that evaluates on a loop by integration of the form.

The opening sentence specifies a noncompact Riemann surface. We use the usual
connected, Hausdorff, second-countable complex manifold of dimension one,
without boundary. Complex differentiability of the chart transitions suffices.
The edit identifies the differential of the sheaf of holomorphic functions as
locally surjective onto the sheaf of holomorphic forms. Accordingly a
holomorphic one-form is represented by a complex cotangent section with local
holomorphic primitives, and its class is taken modulo global holomorphic
differentials.

The first question evaluates the singular cohomology class on loops. Here
degree-one singular cohomology is realized by complex-valued characters of the
fundamental group at an arbitrary basepoint, via evaluation on the homology
classes of based loops. These classes generate first homology. Equivalently
one may evaluate on singular one-cycles by linear extension. We use the
complex vector space structures on the quotient and on the characters.

The integral in the first question is expressed by the sum of local primitive
increments on a finite subdivision of the path. For piecewise smooth paths
this is the usual line integral, and the primitive formula also gives its
extension to continuous representatives of loop classes.

The edit uses vanishing (1) for noncompact Riemann surfaces, citing Forster,
Lectures on Riemann Surfaces, Theorem 26.1. The auxiliary definition expresses
this vanishing in degree-one Čech form, as splitting of holomorphic cocycles
on open covers. The same book proves period surjectivity in Theorems 28.4 and
28.6.
Theorem 10.15 gives the criterion for a form to be exact in terms of periods.
Exercises 28.1 and 28.2 use the same degree-one identifications.

Not stated here: the second question about holomorphic representatives of
smooth closed one-forms, which is a separate formulation involving smooth
de Rham cohomology. The opening mentions higher-dimensional Stein manifolds
as context and explicitly restricts the questions to Riemann surfaces.

Numerical controls compared the sum of 96 local primitive increments with
960-panel midpoint quadrature of the pulled-back form and with the exact
period. For dz on a triangular loop in the plane and d(z²) on the unit circle
in the punctured plane, both computations gave zero within 10⁻¹⁰. For dz/z
on the unit circle with windings 1, −1 and 2, both computations agreed with
2πi times the winding within 10⁻¹⁰.
-/

namespace OMA.S_mo_273178

open scoped Manifold BigOperators

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

abbrev CotangentSection (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ∀ x : X, TangentSpace 𝓘(ℂ, ℂ) x →L[ℂ] ℂ

/-- A primitive is holomorphic on the given open set, with derivative the
given one-form there. Its values outside the open set are immaterial. -/
def IsPrimitiveOn (f : X → ℂ) (ω : CotangentSection X) (U : Set X) : Prop :=
  ∀ x ∈ U, HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x (ω x)

def holomorphicOneForms (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Submodule ℂ (CotangentSection X) where
  carrier := {ω | ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ f : X → ℂ, IsPrimitiveOn f ω U}
  zero_mem' := by
    intro x
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ => 0,
      fun y _ => hasMFDerivAt_const (0 : ℂ) y⟩
  add_mem' := by
    intro ω η hω hη x
    obtain ⟨U, hU, hxU, f, hf⟩ := hω x
    obtain ⟨V, hV, hxV, g, hg⟩ := hη x
    exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, f + g,
      fun y hy => (hf y hy.1).add (hg y hy.2)⟩
  smul_mem' := by
    intro c ω hω x
    obtain ⟨U, hU, hxU, f, hf⟩ := hω x
    exact ⟨U, hU, hxU, c • f, fun y hy => (hf y hy).const_smul c⟩

noncomputable instance : AddCommGroup ↥(holomorphicOneForms X) :=
  Submodule.addCommGroup (holomorphicOneForms X)

def holomorphicFunctions (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Submodule ℂ (X → ℂ) where
  carrier := {f | MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f}
  zero_mem' := mdifferentiable_const
  add_mem' := fun hf hg => MDifferentiable.add hf hg
  smul_mem' := fun c _ hf => MDifferentiable.const_smul c hf

noncomputable def holomorphicDifferential :
    holomorphicFunctions X →ₗ[ℂ] holomorphicOneForms X where
  toFun f :=
    ⟨fun x => mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f : X → ℂ) x,
      fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, f,
        fun y _ => (f.property y).hasMFDerivAt⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext x
    exact mfderiv_add (f.property x) (g.property x)
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext x
    exact const_smul_mfderiv (f.property x) c

noncomputable abbrev HolomorphicDeRhamH1 (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ↥(holomorphicOneForms X) ⧸ (holomorphicDifferential (X := X)).range

def singularH1Characters (x₀ : X) : Submodule ℂ (FundamentalGroup X x₀ → ℂ) where
  carrier := {χ | ∀ p q, χ (p * q) = χ p + χ q}
  zero_mem' := by simp
  add_mem' := by
    intro χ ψ hχ hψ p q
    change χ (p * q) + ψ (p * q) = (χ p + ψ p) + (χ q + ψ q)
    rw [hχ p q, hψ p q]
    abel
  smul_mem' := by
    intro c χ hχ p q
    change c • χ (p * q) = c • χ p + c • χ q
    rw [hχ p q, smul_add]

/-- Vanishing of first cohomology with coefficients in the sheaf of
holomorphic functions. Sections on open sets are represented by total
functions that are holomorphic on those sets. -/
def HolomorphicCechH1Vanishes (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ (c : ι → ι → X → ℂ),
      (∀ i j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (c i j) (U i ∩ U j)) →
      (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
        c i j x + c j k x = c i k x) →
      ∃ b : ι → X → ℂ,
        (∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b i) (U i)) ∧
        ∀ i j x, x ∈ U i → x ∈ U j → c i j x = b j x - b i x

/-- The path integral expressed by adding the increments of local primitives,
in the orientation from the start of the path to the end. -/
def HasPathIntegral {a b : X} (ω : CotangentSection X) (γ : Path a b) (z : ℂ) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ) (U : ℕ → Set X) (f : ℕ → X → ℂ),
    t 0 = 0 ∧ t n = 1 ∧ (∀ i < n, t i ≤ t (i + 1)) ∧
    (∀ i < n, IsOpen (U i) ∧ Set.MapsTo γ.extend (Set.Icc (t i) (t (i + 1))) (U i) ∧
      IsPrimitiveOn (f i) ω (U i)) ∧
    z = ∑ i ∈ Finset.range n, (f i (γ.extend (t (i + 1))) - f i (γ.extend (t i)))

theorem main :
    ∀ [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      [IsManifold 𝓘(ℂ, ℂ) 1 X],
    ¬ IsCompact (Set.univ : Set X) →
    ∀ x₀ : X,
    ∃ I : HolomorphicDeRhamH1 X ≃ₗ[ℂ] singularH1Characters x₀,
      ∀ (ω : holomorphicOneForms X) (γ : Path x₀ x₀) (z : ℂ),
        HasPathIntegral ω γ z ↔
          (I (Submodule.Quotient.mk ω)).val
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = z := by
  sorry

end OMA.S_mo_273178
