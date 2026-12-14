import Mathlib
/-! # The group of the modular automorphisms of the Shimura curves
https://mathoverflow.net/questions/453785 -/
namespace OMA.S_mo_453785
open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
/-- Archimedean splitting, restricted to the rational quaternion algebra. -/
abbrev Rep (B : Type*) [DivisionRing B] [Algebra ℚ B] := B →ₐ[ℚ] Mat
/-- Same complex double coset: the archimedean equation is written with
 denominator cleared (orientation reversing matrices use conjugation). -/
def Same {B A : Type*} [DivisionRing B] [Algebra ℚ B] [Ring A] [Algebra ℚ A]
    (m : Rep B) (f : B →ₐ[ℚ] A) (K : Subgroup Aˣ)
    (z w : UpperHalfPlane) (g h : Aˣ) : Prop :=
  ∃ q : Bˣ, ∃ k ∈ K, h = Units.map f.toMonoidHom q * g * k ∧
    let M := m (q : B)
    let u : ℂ := if 0 < M.det then (z : ℂ) else star (z : ℂ)
    (w : ℂ) * ((M 1 0 : ℂ) * u + M 1 1) = (M 0 0 : ℂ) * u + M 0 1
/-- The finite component is allowed to be any rational algebra receiving B,
 in particular the finite adelic scalar extension. -/
theorem main : ∀ (B A : Type) [DivisionRing B] [Algebra ℚ B] [Algebra.IsCentral ℚ B]
    [FiniteDimensional ℚ B] (_ : Module.finrank ℚ B = 4) [Ring A] [Algebra ℚ A]
    (m : Rep B) (f : B →ₐ[ℚ] A) (K : Subgroup Aˣ) (β : Aˣ), β ∈ Subgroup.normalizer (K : Set Aˣ) →
    ((∀ (z : UpperHalfPlane) (g : Aˣ), Same m f K z z g (g * β)) ↔
    ∃ r : ℚˣ, ∃ k ∈ K, β = Units.map (algebraMap ℚ A).toMonoidHom r * k) := by sorry
end OMA.S_mo_453785
