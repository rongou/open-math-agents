import Mathlib
/-! # Orthogonality with Bessel functions of rational order
https://mathoverflow.net/questions/266213

Use polar area and the angular interval [0,2π], without a periodicity requirement. The given Neumann Bessel modes are specified by their radial differential equation and endpoint conditions, not by a series formula. -/
namespace OMA.S_mo_266213
open MeasureTheory
/-- A family of regular order-v Bessel modes Rₘ(r)=Jᵥ(kₘr), specified up to normalization. Distinct positive derivative roots give distinct kₘ. The `flux` condition is the vanishing origin boundary term, since regular modes of positive order are O(r^v) and their derivatives O(r^(v-1)); order zero is smooth there. -/
structure Radial (a v : ℝ) where
  R : ℕ → ℝ → ℝ
  k : ℕ → ℝ
  pos : ∀ m, 0 < k m
  inj : Function.Injective k
  nonzero : ∀ m, ∃ r ∈ Set.Ioo 0 a, R m r ≠ 0
  cont : ∀ m, ContinuousOn (R m) (Set.Icc 0 a)
  flux : ∀ m n, ContinuousWithinAt (fun r => r * (deriv (R m) r * R n r - R m r * deriv (R n) r)) (Set.Icc 0 a) 0
  smooth : ∀ m r, r ∈ Set.Ioo 0 a → DifferentiableAt ℝ (R m) r
  ode : ∀ m r, r ∈ Set.Ioo 0 a → HasDerivAt (fun t => t * deriv (R m) t) ((v^2/r - k m ^2*r)*R m r) r
  neumann : ∀ m, deriv (R m) a = 0
  edge : ∀ m, ContinuousWithinAt (deriv (R m)) (Set.Icc 0 a) a

noncomputable def prodDisk (a : ℝ) (f g : ℝ → ℝ → ℝ) := ∫ r in 0..a, ∫ t in 0..2*Real.pi, r*f r t*g r t

/-- For orders n/N, retain the radial modes and rescale angular frequency to n/2. At N=2 this gives unmodified modes, so the whole half-integer lattice is a counterexample to the proposed necessity. Its even-indexed subfamily gives the integer-order result. -/
theorem main : ∀ (a : ℝ) (_ : 0 < a) (N : ℕ) (_ : 0 < N) (B : ∀ n : ℕ, Radial a ((n:ℝ)/N)), let f := fun (i : ℕ × ℕ) (r t : ℝ) => (B i.1).R i.2 r * Real.cos ((i.1:ℝ)/2*t); ∀ i j, i ≠ j → prodDisk a (f i) (f j) = 0 := by sorry
end OMA.S_mo_266213
