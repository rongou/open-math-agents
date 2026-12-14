import Mathlib

/-!
# Grid approximation of the inverse square root of an integral operator
Source: https://mathoverflow.net/questions/469547/convergence-of-integral-operators-inverses

Let A be a positive, injective integral operator with continuous Hermitian
kernel on the unit interval. Every input in the domain of its inverse square
root has the form f = sqrt(A)y. It has a unique continuous representative.
Evaluate that representative at i/N, 1 ≤ i ≤ N, and solve the square-root
equation for the equally weighted sampled matrix. The piecewise linear
interpolants of these solutions converge to y in the Lebesgue L² norm.
On the first interval we extend the first sample constantly. The inverse
of a singular sampled matrix is interpreted on its range by taking the
solution perpendicular to its null space. For nonsingular matrices this is
the ordinary inverse square root.

The proof derives positivity of the pointwise kernel from positivity of
the integral operator by testing on shrinking cells. In a reproducing
kernel Hilbert space the continuum and finite observations are evaluation
operators. Their polar factors give the canonical inverse solutions. Two
isometric step-function embeddings, one for each adjacent endpoint, give
the same limit and hence control affine interpolation.
-/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace unitInterval
namespace OMA.S_mo_469547

def index (n : ℕ) (x : I) : Fin (n+1) :=
  ⟨min ⌊((n:ℝ)+1)*(x:ℝ)⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def node (n : ℕ) (i : Fin (n+1)) : I :=
  ⟨((i.val:ℝ)+1)/((n:ℝ)+1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)⟩

def gridMeasure (n : ℕ) : Measure (Fin (n+1)) := volume.map (index n)

def previous (n : ℕ) : Equiv.Perm (Fin (n+1)) := Equiv.subRight 1

abbrev Output : Type := Lp ℂ 2 (volume : Measure I)

abbrev GridOutput (n : ℕ) : Type := Lp ℂ 2 (gridMeasure n)

def leftWeight (n : ℕ) (x : I) : ℝ :=
  if index n x = 0 then 0 else ((index n x).val:ℝ) + 1 - ((n:ℝ)+1)*(x:ℝ)

def opRoot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt A

theorem main : ∀ (K : I → I → ℂ) (hc : Continuous (Function.uncurry K))
    (A : Output →L[ℂ] Output) (ha : A.IsPositive) (hi : Function.Injective A)
    (hA : ∀ v : Output, ⇑(A v) =ᵐ[volume] fun x => ∫ t : I, K x t * v t),
    ∃ B : ∀ n, GridOutput n →L[ℂ] GridOutput n,
      (∀ n (v : GridOutput n) i, B n v i =
        (1/((n:ℝ)+1)) • ∑ j, K (node n i) (node n j) * v j) ∧
      ∀ y : Output, ∃ (f : C(I,ℂ)) (u : ∀ n, GridOutput n) (g : ℕ → Output),
        (⇑(opRoot A y) =ᵐ[volume] ⇑f) ∧
        (∀ f' : C(I,ℂ), ⇑(opRoot A y) =ᵐ[volume] ⇑f' → f' = f) ∧
        (∀ n i, opRoot (B n) (u n) i = f (node n i)) ∧
        (∀ n, u n ∈ (opRoot (B n)).range.topologicalClosure) ∧
        (∀ n, ⇑(g n) =ᵐ[volume] fun x =>
          leftWeight n x • u n (previous n (index n x)) +
          (1-leftWeight n x) • u n (index n x)) ∧
        Tendsto g atTop (𝓝 y) := by
  sorry

end OMA.S_mo_469547
