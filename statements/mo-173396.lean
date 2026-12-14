import Mathlib

/-! # Equidistribution of double coset
https://mathoverflow.net/questions/173396

Rank two, basepoint i: for a positive-determinant matrix M the hyperbolic
cosh of the displacement is the sum of the four squared entries divided by
2 det M. We use the fixed open ball with cosh radius 3/2. At determinant
p² each projective element has two lifts ±M, a common factor in both counts.
The (1,1) double coset consists exactly of p times SL₂(ℤ).
-/
namespace OMA.S_mo_173396
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def normSq (A : Mat) := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2
abbrev RMat := Matrix (Fin 2) (Fin 2) ℝ
/-- Positive-definite determinant-one form model of PGL₂/PO₂; basepoint I. -/
noncomputable def act (A : Mat) (X : RMat) : RMat := |(A.det : ℝ)|⁻¹ • ((A.map Int.cast) * X * (A.map Int.cast).transpose)
/-- Hyperbolic ball about I on the determinant-one sheet: cosh d(I,Y) = tr(Y)/2. -/
noncomputable def ball (r : ℝ) : Set RMat := {Y | Y.trace / 2 < Real.cosh r}
noncomputable def total (p : ℕ) : Set Mat := {A | A.det = (p : ℤ)^2 ∧ act A 1 ∈ ball (Real.arcosh (3/2))}
def Gamma : Set Mat := {B | B.det = 1}
noncomputable def scalarClass (p : ℕ) : Set Mat := total p ∩ DoubleCoset.doubleCoset ((p : ℤ) • (1 : Mat)) Gamma Gamma
theorem main : ¬ Filter.Tendsto (fun p : ℕ => ((scalarClass p).ncard : ℝ) / ((total p).ncard / 2 : ℝ)) (Filter.atTop ⊓ Filter.principal {p | Nat.Prime p}) (nhds 1) := by sorry
end OMA.S_mo_173396
