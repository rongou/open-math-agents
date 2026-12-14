import Mathlib

/-! # Generalisations of module maps
https://mathoverflow.net/questions/304746
-/
namespace OMA.S_mo_304746

def Equivariant {K A E F : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module K E] [Module A E]
    [AddCommGroup F] [Module K F] [Module A F]
    (B : Subalgebra K A) (f : E →ₗ[K] F) : Prop :=
  ∀ b : B, ∀ x : E, f ((b : A) • x) = (b : A) • f x

theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] (B : Subalgebra K A)
      (E F G : Type)
      [AddCommGroup E] [Module K E] [Module A E] [IsScalarTower K A E]
      [AddCommGroup F] [Module K F] [Module A F] [IsScalarTower K A F]
      [AddCommGroup G] [Module K G] [Module A G] [IsScalarTower K A G],
      (∀ f : E →ₗ[A] F, Equivariant B (f.restrictScalars K)) ∧
      Equivariant B (LinearMap.id : E →ₗ[K] E) ∧
      (∀ (f : E →ₗ[K] F) (g : F →ₗ[K] G),
        Equivariant B f → Equivariant B g → Equivariant B (g.comp f))) ∧
    (∀ (K : Type) [Field K], ∃ B : Subalgebra K (K × K × K),
      (∃ f : (K × K × K) →ₗ[K] (K × K × K), Equivariant B f ∧
        ¬ (∀ a x : K × K × K, f (a • x) = a • f x)) ∧
      (∃ g : (K × K × K) →ₗ[K] (K × K × K), ¬ Equivariant B g)) := by sorry

end OMA.S_mo_304746
