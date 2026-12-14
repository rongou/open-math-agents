import Mathlib

/-!
# A coefficient criterion for trace-class integral kernels

Let K be a complex square-integrable kernel, and fix any orthonormal
Hilbert basis (bᵢ) of L². Divide K by 1 + ‖K‖₂. Its entries Mᵢⱼ are the
integrals of conj(bᵢ(x)) K(x,y) bⱼ(y) after this normalization.
Compute Gᵢⱼ = ∑ₖ conj(Mₖᵢ) Mₖⱼ and form the successive arrays

    P₀ = 0,     Pₙ₊₁ = Pₙ + (G − Pₙ²)/2.

The integral operator is trace class exactly when the real diagonal sums
of Pₙ over finite index sets have a common upper bound for all n and all
such sets. Every entry sum in the recursion converges absolutely. This
test uses the kernel and a fixed basis. It requires neither an auxiliary
kernel factorization nor the singular vectors of the operator.

Trace class here has its usual Hilbert-space definition: the positive
operator |A| = (A* A)^{1/2} has finite trace. The proof constructs the
integral operator, including its L² operator norm estimate, and verifies
that the answer is independent of the basis used to define this trace.
The scalar polynomials approximate sqrt(t) from below on [0,1] with
uniform error at most 2/(n+2). This justifies taking diagonal sums over
each finite set before passing to the limit.

The theorem applies to any s-finite measure, in particular to Lebesgue
measure on ℝⁿ. Changing the kernel on a null set preserves its L² class
and hence all of the tests.

Source: https://mathoverflow.net/questions/392149/necessary-and-sufficient-conditions-on-kernels-of-trace-class-operators
-/

noncomputable section
open Set Filter Topology InnerProductSpace MeasureTheory MeasureTheory.Measure ComplexOrder
open scoped Topology InnerProductSpace ComplexConjugate
namespace OMA.S_mo_392149


section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def diag (A : Op H) (x : H) : ℝ := (inner ℂ x (A x)).re

def traceClassOn {ι : Type*} (b : HilbertBasis ι ℂ H) (A : Op H) : Prop :=
  Summable fun i => diag (CFC.abs A) (b i)
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

def gram (M : ι → ι → ℂ) (i j : ι) : ℂ := ∑' k, conj (M k i) * M k j

def steps (G : ι → ι → ℂ) : ℕ → ι → ι → ℂ
  | 0, _, _ => 0
  | n+1, i, j => steps G n i j + (G i j - ∑' k, steps G n i k * steps G n k j)/2

def coefficientTest (M : ι → ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ (s : Finset ι) (n : ℕ), ∑ i ∈ s, (steps (gram M) n i i).re ≤ C
end

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

abbrev Space {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ
end



section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def represents (K : Space (μ.prod μ)) (A : Op (Space μ)) : Prop :=
  ∀ g f : Space μ, inner ℂ g (A f) =
    ∫ z : X × X, conj (g z.1) * K z * f z.2 ∂(μ.prod μ)

def input {ι : Type*} (K : Space (μ.prod μ)) (b : HilbertBasis ι ℂ (Space μ)) (i j : ι) : ℂ :=
  (((1 + ‖K‖)⁻¹ : ℝ) : ℂ) *
    ∫ z : X × X, conj (b i z.1) * K z * b j z.2 ∂(μ.prod μ)
end

section
theorem main : ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K : Space (μ.prod μ)), ∃ A : Op (Space μ),
    represents K A ∧ (∀ B : Op (Space μ), represents K B → B = A) ∧ ‖A‖ ≤ ‖K‖ ∧
    ∀ (ι : Type*) (b : HilbertBasis ι ℂ (Space μ)),
      (∀ (κ : Type*) (c : HilbertBasis κ ℂ (Space μ)),
        traceClassOn c A ↔ coefficientTest (input K b)) ∧
      (∀ n i j, Summable (fun k => ‖conj (input K b k i) * input K b k j‖) ∧
        Summable (fun k => ‖steps (gram (input K b)) n i k * steps (gram (input K b)) n k j‖)) := by
  sorry
end

end OMA.S_mo_392149
