import Mathlib

/-!
# Restriction of iterated integrals

Source: https://mathoverflow.net/questions/31813, asked by user1688.

Every homotopy-invariant iterated-integral function of length at most s on loops
based at x₀ extends to a fixed-endpoint homotopy-invariant iterated-integral
function of length at most s on all paths starting at x₀.

The opening sentence takes X to be a smooth manifold. We use the usual
finite-dimensional, Hausdorff, second-countable real smooth manifold without
boundary. Connectedness is unrestricted. The references to PX and iterated
integrals as functions on it use smooth paths on the closed unit interval and
smooth real one-forms, as in the real formulation of Chen iterated integrals.
The smooth path convention agrees with Section 1 of Deitmar and Horozov,
https://doi.org/10.4153/CJM-2012-020-8. Piecewise smooth paths also admit
smooth reparametrizations that preserve the integrals and homotopy classes.
The real convention determines the complex version by real and imaginary parts.

The phrase length at most s is implemented by taking the real span of the
integrals of lists of at most s forms. The question includes s = 0, so the
empty list gives the constant function 1. The final form in a list is evaluated
at the outermost integration variable. Each form is pulled back by evaluating
it on the path velocity within the unit interval. The sentences defining
based paths and loops specify the endpoint types. Invariance under homotopies
with fixed endpoints uses continuous path homotopies within each endpoint fiber.

Controls: the length-zero span consists of constants on both spaces, and the
restriction sends a constant to the same constant. With 1000 midpoint samples
the integral of dx gives 1 on x(t) = t and 0 on the based loop
x(t) = 4t(1-t), matching their endpoint differences. On x(t) = t, using the
exact inner primitives and the same outer quadrature, dx followed by x dx
gives 0.33333325 versus 1/3, and the reverse order gives 0.166666625 versus 1/6.
-/

namespace OMA.S_mo_31813

open Set
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable (I : ModelWithCorners ℝ E E)
variable [IsManifold I ∞ M]

structure SmoothOneForm where
  apply : (x : M) → TangentSpace I x →L[ℝ] ℝ
  smooth : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (fun v : TangentBundle I M => apply v.proj v.2)

def SmoothPath (x y : M) :=
  {p : Path x y // ContMDiffOn 𝓘(ℝ, ℝ) I ∞ p.extend (Icc 0 1)}

abbrev BasedPath (x₀ : M) := (x : M) × SmoothPath I x₀ x

noncomputable def iteratedIntegral {x y : M} (p : SmoothPath I x y)
    (forms : List (SmoothOneForm (M := M) I)) : ℝ :=
  (forms.foldl (fun (previous : ℝ → ℝ) form upper =>
    ∫ t in 0..upper, previous t *
      form.apply (p.val.extend t)
        (mfderivWithin 𝓘(ℝ, ℝ) I p.val.extend (Icc 0 1) t 1))
    (fun _ => 1)) 1

def iteratedIntegralSpace {P : Type*} {x₀ : M} {endpoint : P → M}
    (path : (p : P) → SmoothPath I x₀ (endpoint p)) (s : ℕ) :
    Submodule ℝ (P → ℝ) :=
  Submodule.span ℝ {f | ∃ forms : List (SmoothOneForm (M := M) I),
    forms.length ≤ s ∧ f = fun p => iteratedIntegral I (path p) forms}

def HomotopyInvariant {P : Type*} {x₀ : M} {endpoint : P → M}
    (path : (p : P) → SmoothPath I x₀ (endpoint p)) (f : P → ℝ) : Prop :=
  ∀ (p q : P) (h : endpoint q = endpoint p),
    (path p).val.Homotopic ((path q).val.cast rfl h.symm) → f p = f q

theorem main : ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (x₀ : M) (s : ℕ)
    (f : SmoothPath 𝓘(ℝ, E) x₀ x₀ → ℝ),
    f ∈ iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun _ => x₀) id s →
    HomotopyInvariant 𝓘(ℝ, E) (endpoint := fun _ => x₀) id f →
    ∃ F : BasedPath 𝓘(ℝ, E) x₀ → ℝ,
      F ∈ iteratedIntegralSpace 𝓘(ℝ, E) (endpoint := fun p => p.1) (fun p => p.2) s ∧
      HomotopyInvariant 𝓘(ℝ, E) (endpoint := fun p => p.1) (fun p => p.2) F ∧
      ∀ p : SmoothPath 𝓘(ℝ, E) x₀ x₀, F ⟨x₀, p⟩ = f p := by
  sorry

end OMA.S_mo_31813
