import Mathlib
/-! # Complex manifolds with spanning sets of holomorphic tensor fields
https://mathoverflow.net/questions/236421

Sufficient class: the holomorphic tangent bundle admits a fiberwise injection into a
trivial holomorphic bundle (in particular, the differential of a holomorphic immersion).
We write both bundle maps and forms in holomorphic tangent coordinates.
-/
namespace OMA.S_mo_236421
abbrev V (n : ℕ) := Fin n → ℂ
abbrev Form (n p : ℕ) := (V n) [⋀^Fin p]→L[ℂ] ℂ
variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (V n) M]
noncomputable def D (a b x : M) := fderiv ℂ (fun z => chartAt (V n) b ((chartAt (V n) a).symm z)) (chartAt (V n) a x)
def HolForm (s : M → V n → Form n p) :=
  (∀ a (v : Fin p → V n), DifferentiableOn ℂ (fun z => s a z v) (chartAt (V n) a).target) ∧
  ∀ a b (x : M), x ∈ (chartAt (V n) a).source → x ∈ (chartAt (V n) b).source →
    ∀ v, s a (chartAt (V n) a x) v = s b (chartAt (V n) b x) (fun i => D a b x (v i))
open scoped Manifold
theorem main : ∀ (n p : ℕ), 1 ≤ p → p < n → ∀ (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (V n) M] [IsManifold 𝓘(ℂ, V n) ⊤ M],
    ∀ (N : ℕ) (A : M → V n → V n →L[ℂ] V N),
    (∀ a v, DifferentiableOn ℂ (fun z => A a z v) (chartAt (V n) a).target) →
    (∀ a b (x : M), x ∈ (chartAt (V n) a).source → x ∈ (chartAt (V n) b).source →
      ∀ v, A a (chartAt (V n) a x) v = A b (chartAt (V n) b x) (D a b x v)) →
    (∀ x, Function.Injective (A x (chartAt (V n) x x))) →
    ∀ (x : M) (w : Form n p), ∃ s : M → V n → Form n p, HolForm s ∧
      s x (chartAt (V n) x x) = w := by sorry
end OMA.S_mo_236421
