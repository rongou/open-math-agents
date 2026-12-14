import Mathlib

/-!
# Superfluous axioms for a ribbon Hopf algebra

Source: https://mathoverflow.net/questions/391455

In Majid's *Foundations of Quantum Group Theory* (Definition 2.1.10), a ribbon Hopf algebra
is a quasitriangular Hopf algebra `(H, R)` equipped with a central element `v ∈ H` satisfying:
- `(1)` `v² = u * S(u)`, where `u = ∑ S(R⁽²⁾) R⁽¹⁾` is the Drinfeld element,
- `(2)` `Δ(v) = (R₂₁ * R₁₂)⁻¹ * (v ⊗ v)`,
- `(3)` `ε(v) = 1`,
- `(4)` `S(v) = v`.

This file formalizes quasitriangular Hopf algebras, the Drinfeld element `u`, axioms `(1)`–`(4)`,
and Majid's two dependency claims:
- Claim 1: `(1)` and `(2)` imply `(4)`,
- Claim 2: `(2)`, `(3)`, and `(4)` imply `(1)`.
-/

open scoped TensorProduct

namespace OMA.S_mo_391455

/-- Embedding `R₁₂` of `R : H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H`, sending `a ⊗ₜ b ↦ (a ⊗ₜ b) ⊗ₜ 1`. -/
noncomputable def R₁₂ (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (R : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H ⊗[k] H) (B := H) R

/-- Embedding `R₂₃` of `R : H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H`, sending `a ⊗ₜ b ↦ (1 ⊗ₜ a) ⊗ₜ b`. -/
noncomputable def R₂₃ (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (R : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k H H H).symm
    (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H ⊗[k] H) R)

/-- Embedding `R₁₃` of `R : H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H`, sending `a ⊗ₜ b ↦ (a ⊗ₜ 1) ⊗ₜ b`. -/
noncomputable def R₁₃ (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (R : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H))
    (AlgHom.id k H) R

/-- Opposite R-matrix `R₂₁ = τ(R)` in `H ⊗[k] H`, sending `a ⊗ₜ b ↦ b ⊗ₜ a`. -/
noncomputable def R₂₁ (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (R : H ⊗[k] H) : H ⊗[k] H :=
  Algebra.TensorProduct.comm k H H R

/-- Quasitriangular structure on a Hopf algebra `(H, R)` over a commutative ring `k`. -/
structure IsQuasitriangular (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (R : H ⊗[k] H) : Prop where
  isUnit_R : IsUnit R
  mul_comul_eq :
    ∀ h : H,
      R * Coalgebra.comul (R := k) h =
        Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) * R
  comul_tensor_id :
    LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H)) R = R₁₃ k H R * R₂₃ k H R
  id_tensor_comul :
    (Algebra.TensorProduct.assoc k k k H H H).symm
        (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) R) =
      R₁₃ k H R * R₁₂ k H R

/-- Drinfeld element `u = ∑ S(R⁽²⁾) R⁽¹⁾` associated to `R : H ⊗[k] H`. -/
noncomputable def drinfeldU {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (R : H ⊗[k] H) : H :=
  LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (R₂₁ k H R))

/-- Ribbon axiom `(1)`: `v² = u * S(u)`. -/
def Ax1 {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (R : H ⊗[k] H) (v : H) : Prop :=
  v ^ 2 = drinfeldU R * HopfAlgebra.antipode k (drinfeldU R)

/-- Ribbon axiom `(2)`: `Δ(v) = (R₂₁ * R₁₂)⁻¹ * (v ⊗ v)`. -/
noncomputable def Ax2 {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) (v : H) : Prop :=
  Coalgebra.comul (R := k) v =
    (((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).unit⁻¹ :
      (H ⊗[k] H)ˣ).val * (v ⊗ₜ[k] v)

/-- Ribbon axiom `(3)`: `ε(v) = 1`. -/
def Ax3 {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (v : H) : Prop :=
  Coalgebra.counit (R := k) v = 1

/-- Ribbon axiom `(4)`: `S(v) = v`. -/
def Ax4 {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (v : H) : Prop :=
  HopfAlgebra.antipode k v = v

universe u v

/-- Majid's independence claims for the ribbon Hopf algebra axioms:
for any quasitriangular Hopf algebra `(H, R)` over a commutative ring `k` and any
central element `v ∈ H`:
- Claim 1: `(1)` and `(2)` imply `(4)`;
- Claim 2: `(2)`, `(3)`, and `(4)` imply `(1)`. -/
theorem main :
    ∀ (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H]
      (R : H ⊗[k] H) (hQT : IsQuasitriangular k H R)
      (v : H) (hv_central : ∀ h : H, v * h = h * v),
      ((Ax1 R v ∧ Ax2 hQT v) → Ax4 (k := k) v) ∧
      ((Ax2 hQT v ∧ Ax3 (k := k) v ∧ Ax4 (k := k) v) → Ax1 R v) := by
  sorry

end OMA.S_mo_391455
