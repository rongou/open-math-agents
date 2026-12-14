import Mathlib
/-! # Geometric characterizations of conformal maps
https://mathoverflow.net/questions/424556

Local coordinate formulation on open sets, with arbitrary smooth Riemannian metrics.
-/
namespace OMA.S_mo_424556
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Form (n : ℕ) := E n →L[ℝ] E n →L[ℝ] ℝ
structure MetricField (n : ℕ) (U : Set (E n)) where
  g : E n → Form n
  smooth : ContDiffOn ℝ ∞ g U
  symm : ∀ p ∈ U, ∀ v w, g p v w = g p w v
  pos : ∀ p ∈ U, ∀ v ≠ 0, 0 < g p v v
noncomputable def cosine {n : ℕ} (b : Form n) (v w : E n) := b v w / (Real.sqrt (b v v) * Real.sqrt (b w w))
theorem main : ∀ (n : ℕ) [NeZero n] (U V : Set (E n)) (_ : IsOpen U) (_ : IsOpen V)
    (A : MetricField n U) (B : MetricField n V) (F G : E n → E n),
    Set.MapsTo F U V → Set.MapsTo G V U → Set.LeftInvOn G F U → Set.LeftInvOn F G V →
    ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ G V →
    ((∀ p ∈ U, ∀ v ≠ 0, ∀ w ≠ 0, cosine (A.g p) v w = cosine (B.g (F p)) (fderiv ℝ F p v) (fderiv ℝ F p w)) ↔
    ∃ f : E n → ℝ, ContDiffOn ℝ ∞ f U ∧ ∀ p ∈ U, 0 < f p ∧ ∀ v w, A.g p v w = f p * B.g (F p) (fderiv ℝ F p v) (fderiv ℝ F p w)) := by sorry
end OMA.S_mo_424556
