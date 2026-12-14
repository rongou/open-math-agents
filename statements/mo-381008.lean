import Mathlib

/-!
# Compact Sobolev embeddings between nested domains on the line

Source: https://mathoverflow.net/questions/381008

The question gives the Rellich–Kondrachov compact inclusion of Hᵐ(s)
in L²(s) for bounded C¹ domains and integer m ≥ 1. We use that stated
premise as J. We prove that extension by zero makes this inclusion
compact and injective in L²(t) for every measurable larger domain t and
in L²(ℝ). Zero extension takes place at the L² level, so boundary traces
are unrestricted.

We realize the real Hᵐ(ℝ) as the closure of the derivative tuples of
Schwartz functions through order m in the finite product of copies of
L²(ℝ). Its product norm is equivalent to the usual Hilbert Sobolev norm.
H⁻ᵐ(ℝ) is its continuous dual. Pairing zero extensions with the
order-zero component gives the continuous injective second map of the
Aubin–Lions triple. Density of Schwartz functions in L² proves injectivity.
The stated time-compactness theorem applies with these maps once its
time-regularity hypotheses hold.

This also gives compact embeddings of functions supported in a bounded
region into whole-line L² by giving the extended functions their
original source norm. A separate whole-line example is the inclusion
of any finite-dimensional subspace of L²(ℝ). Neither conclusion asserts
compactness for the usual unweighted Hᵐ(ℝ) inclusion on the whole line.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal SchwartzMap RealInnerProductSpace
namespace OMA.S_mo_381008

abbrev Space (μ : Measure ℝ) := Lp ℝ 2 μ

abbrev LineL2 := Lp ℝ 2 (volume : Measure ℝ)

def jet (m : ℕ) : 𝓢(ℝ, ℝ) →L[ℝ] (Fin (m+1) → LineL2) :=
  ContinuousLinearMap.pi (fun i => (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp
    ((SchwartzMap.derivCLM ℝ ℝ)^i.val))

def sobolev (m : ℕ) : Submodule ℝ (Fin (m+1) → LineL2) :=
  (jet m).toLinearMap.range.topologicalClosure

def orderZero (m : ℕ) : sobolev m →L[ℝ] LineL2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => LineL2) 0).comp
    (sobolev m).subtypeL

theorem main : ∀ (m : ℕ) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Space (volume.restrict s)) (hJ : Function.Injective J) (hc : IsCompactOperator J),
    (∃ (e : Space (volume.restrict s) →ₗᵢ[ℝ] Space (volume.restrict t))
       (g : Space (volume.restrict t) →ₗᵢ[ℝ] LineL2)
       (N : Space (volume.restrict t) →L[ℝ] StrongDual ℝ (sobolev m)),
       (∀ f, ⇑(e f) =ᵐ[volume.restrict t] s.indicator (⇑f)) ∧
       (∀ f, ⇑(g f) =ᵐ[volume] t.indicator (⇑f)) ∧
       Function.Injective (e ∘ J) ∧ IsCompactOperator (e ∘ J) ∧
       Function.Injective (g ∘ e ∘ J) ∧ IsCompactOperator (g ∘ e ∘ J) ∧
       Function.Injective N ∧ (∀ f z, N f z = inner ℝ (g f) (orderZero m z))) ∧
    (∀ (F : Submodule ℝ LineL2) [FiniteDimensional ℝ F],
       Function.Injective F.subtypeL ∧ IsCompactOperator F.subtypeL) := by
  sorry

end OMA.S_mo_381008
