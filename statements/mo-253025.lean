import Mathlib
/-! # Categorical quotient of open subsets of affine varieties
https://mathoverflow.net/questions/253025

The scalar torus acts on the complex plane. Its invariant ring maps into the
coordinate ring of D(x) by restriction. We represent regular functions on
D(x) by polynomial fractions with denominator a power of x. Contravariantly,
a categorical quotient would factor every invariant algebra map from the
coordinate ring of an affine target, in particular from C[T].
-/
namespace OMA.S_mo_253025
abbrev Plane := Fin 2 → ℂ
def U := {p : Plane // p 0 ≠ 0}
def act (t : ℂˣ) (p : Plane) : Plane := fun i => (t : ℂ) * p i
def actU (t : ℂˣ) (p : U) : U := ⟨act t p.val, mul_ne_zero t.ne_zero p.property⟩
abbrev Pol := MvPolynomial (Fin 2) ℂ
def Inv : Subalgebra ℂ Pol where
  carrier := {f | ∀ t p, MvPolynomial.eval (act t p) f = MvPolynomial.eval p f}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro a b ha hb t p; simp [map_add, ha t p, hb t p]
  mul_mem' := by intro a b ha hb t p; simp [map_mul, ha t p, hb t p]
  algebraMap_mem' := by intro r t p; simp [MvPolynomial.algebraMap_eq]
noncomputable def res : Pol →ₐ[ℂ] (U → ℂ) := MvPolynomial.aeval (fun i p => p.val i)
noncomputable def Reg : Subalgebra ℂ (U → ℂ) := res.range ⊔ Algebra.adjoin ℂ {fun p : U => (p.val 0)⁻¹}
noncomputable def restriction : Inv →ₐ[ℂ] Reg := (res.comp Inv.val).codRestrict Reg (by intro f; exact le_sup_left (b := Algebra.adjoin ℂ {fun p : U => (p.val 0)⁻¹}) (show res f.val ∈ res.range from ⟨_, rfl⟩))
theorem main : ∃ φ : Polynomial ℂ →ₐ[ℂ] Reg, (∀ r t p, (φ r).val (actU t p) = (φ r).val p) ∧ ¬ ∃ ψ : Polynomial ℂ →ₐ[ℂ] Inv, restriction.comp ψ = φ := by sorry
end OMA.S_mo_253025
