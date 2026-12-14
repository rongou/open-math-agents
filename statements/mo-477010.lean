import Mathlib

/-!
# Compact RKHS embeddings through coordinate derivatives

Source: https://mathoverflow.net/questions/477010

Let Ω be a bounded open subset of Euclidean d-space. A sufficient condition
on a real scalar RKHS is that its evaluation representers extend to a
Cᵐ map from Euclidean space into its Hilbert space. Then the inclusion into
Wᵐᵖ(Ω) is compact for every 1 ≤ p ≤ ∞. In particular a single smoothness
order on the feature map gives every integer order up to that order.

The target is written as the usual derivative-graph realization of the
integer-order Sobolev norm. Its finite tuple consists of the function and
every ordered coordinate derivative through m in Lᵖ of domain Lebesgue
measure. Repeated mixed derivatives give an equivalent norm. The map is
linear, continuous, injective, and compact. Its functions have Cᵐ
extensions, so the displayed classical derivatives also give their weak
derivatives on Ω.

The proof applies Banach–Alaoglu to the dual unit ball. Restricting its
elements to the continuous derivative feature maps gives a compact family
in the uniform topology on the compact closure of Ω. Restriction to Ω and
passage to Lᵖ preserve compactness, including at p = ∞. Order zero recovers
the original function. For related derivative reproducing formulas see
Aubin-Frankowski and Szabó, JMLR 23 (2022), Lemma 1:
https://www.jmlr.org/papers/volume23/21-0007/21-0007.pdf
-/

noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction Topology ContDiff RealInnerProductSpace ENNReal
namespace OMA.S_mo_477010

section
variable {d m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev Space (d : ℕ) := Fin d → ℝ

/-- An ordered coordinate derivative of any order from zero through m. -/
abbrev Index (d m : ℕ) := (k : Fin (m+1)) × (Fin k.val → Fin d)

def coordDerivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Space d → Y)
    (j : Index d m) (x : Space d) : Y :=
  iteratedFDeriv ℝ j.1.val F x (fun i => Pi.single (j.2 i) (1:ℝ))

def extension (K : Space d → H) (u : H) (x : Space d) : ℝ := ⟪u,K x⟫
end

section
def domainVolume {d : ℕ} (Ω : Set (Space d)) : Measure Ω :=
  Measure.comap Subtype.val volume
end

theorem main : ∀ (d m : ℕ) (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [RKHS ℝ H Ω ℝ] (K : Space d → H), ContDiff ℝ m K →
      (∀ (u : H) (x : Ω), u x = extension K u x.val) →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∃ T : H →L[ℝ] (Index d m → Lp ℝ p (domainVolume Ω)),
        Function.Injective T ∧ IsCompactOperator T ∧
        (∀ u : H, ContDiff ℝ m (extension K u)) ∧
        ∀ (u : H) (j : Index d m), ∀ᵐ x ∂(domainVolume Ω),
          (T u j) x = coordDerivative (extension K u) j x.val := by
  sorry

end OMA.S_mo_477010
