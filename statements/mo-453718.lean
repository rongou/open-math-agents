import Mathlib
/-! # Equality of topologies in the spaces of sections of a vector bundle
https://mathoverflow.net/questions/453718

First-order inequality (0), written entirely in the given bundle chart and frame.
Metric component maps identify fibers isometrically with Euclidean coordinate spaces;
the tensor metric likewise uses orthonormal components indexed by direction and fiber.
-/
namespace OMA.S_mo_453718
open Set
open scoped ContDiff
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
abbrev W (d n : ℕ) := V d →L[ℝ] V n
structure FramedChart (d n : ℕ) where
  U : Set (V d)
  isOpen : IsOpen U
  fiber : V d → V n ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  tensor : V d → W d n ≃L[ℝ] EuclideanSpace ℝ (Fin d × Fin n)
  gamma : V d → V n →L[ℝ] W d n
  hf : ContinuousOn (fun x => (fiber x).toContinuousLinearMap) U
  ht : ContinuousOn (fun x => (tensor x).toContinuousLinearMap) U
  hi : ContinuousOn (fun x => (fiber x).symm.toContinuousLinearMap) U
  hj : ContinuousOn (fun x => (tensor x).symm.toContinuousLinearMap) U
  hg : ContinuousOn gamma U
def cov {d n} (F : FramedChart d n) (s : V d → V n) (x : V d) := fderiv ℝ s x + F.gamma x (s x)
def supK {X : Type*} (K : Set X) (f : X → ℝ) := sSup (insert 0 (f '' K))
theorem main : ∀ (d n : ℕ) [NeZero d] [NeZero n] (F : FramedChart d n) (K : Set (V d)), K ⊆ F.U → IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ s : V d → V n, ContDiffOn ℝ ∞ s F.U →
  supK K (fun x => max ‖s x‖ (⨆ i : Fin d, ‖fderiv ℝ s x (Pi.single i 1)‖)) ≤ C * max (supK K (fun x => ‖F.fiber x (s x)‖)) (supK K (fun x => ‖F.tensor x (cov F s x)‖)) := by sorry
end
end OMA.S_mo_453718
