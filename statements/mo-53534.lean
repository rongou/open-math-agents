import Mathlib

/-! # Comparing the Kazhdan-Lusztig and Steinberg pre-orders
https://mathoverflow.net/questions/53534

We test the proposed equality in type A₁ (S₂). We use the normalized Hecke
relation T² = 1 + (v⁻¹-v)T and KL basis 1, T+v. Coordinates are in the
standard basis (1,T). A submodule is a left ideal iff stable under T,
since 1,T span the algebra. -/
namespace OMA.S_mo_53534
abbrev R := LaurentPolynomial ℤ
abbrev H := R × R
abbrev W := Equiv.Perm (Fin 2)
noncomputable def Tmul (p : H) : H := (p.2, p.1 + (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) - AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) * p.2)
noncomputable def C (w : W) : H := if w = 1 then (1,0) else (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ),1)
def KL (x y : W) : Prop := ∀ S : Set W,
  let I := Submodule.span R (C '' S)
  (∀ p ∈ I, Tmul p ∈ I) → C y ∈ I → C x ∈ I
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def strict (N : M) := ∀ i j, j ≤ i → N i j = 0
def sat (w : W) (A : M) := ∃ g h N : M, (∀ i j, j < i → g i j = 0) ∧ g*h=1 ∧ h*g=1 ∧ strict N ∧ strict (fun i j => N (w i) (w j)) ∧ A = g*N*h
def Stein (x y : W) := ∀ A, sat y A → sat x A

theorem main : ¬ (∀ x y : W, KL x y ↔ Stein x y) := by sorry
end OMA.S_mo_53534
