import Mathlib
/-! # Generalized tensor-train decomposition
https://mathoverflow.net/questions/361175

Algebraic tensor products. Orient each internal bond so that its two legs are a vector
and a covector. The two open ends are closed by a vector and a covector. The list
stores the physical space and outgoing bond space at each site. A terminal scalar
factor implements the empty tensor product.
-/
namespace OMA.S_mo_361175
open scoped TensorProduct
abbrev V := ModuleCat.{0} ℝ
abbrev Site := V × V
abbrev ten (X Y : V) : V := ModuleCat.of ℝ (X ⊗[ℝ] Y)
abbrev core (A : V) (s : Site) : V := ModuleCat.of ℝ ((A →ₗ[ℝ] ℝ) ⊗[ℝ] (s.1 ⊗[ℝ] s.2))
def chain (A : V) : List Site → V
  | [] => ModuleCat.of ℝ (A →ₗ[ℝ] ℝ)
  | s :: t => ten (core A s) (chain s.2 t)
def physical : List Site → V
  | [] => ModuleCat.of ℝ ℝ
  | s :: t => ten s.1 (physical t)
/-- Successive tensor contraction, characterized on elementary tensors. -/
def contracts (A : V) : (t : List Site) → (chain A t →ₗ[ℝ] A →ₗ[ℝ] physical t) → Prop
  | [], C => ∀ (f : A →ₗ[ℝ] ℝ) (a : A), C f a = f a
  | s :: t, C => ∃ D : chain s.2 t →ₗ[ℝ] s.2 →ₗ[ℝ] physical t,
      contracts s.2 t D ∧ ∀ (f : A →ₗ[ℝ] ℝ) (x : s.1) (b : s.2) (z : chain s.2 t) (a : A),
        C ((f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) ⊗ₜ[ℝ] z) a = f a • (x ⊗ₜ[ℝ] D z b)
theorem main : ∀ (A : V) (t : List Site), ∃ C, contracts A t C := by sorry
end OMA.S_mo_361175
