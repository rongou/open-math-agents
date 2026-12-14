import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic

namespace OMA.S_mo_185597

open Module

def Unitriangular {k : Type} [Zero k] [One k] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, j < i → A i j = 0)

def UnitriangularForm (k G : Type) [Field k] [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V),
    ∃ basis : Basis (Fin (finrank k V)) k V,
      ∀ g, Unitriangular (LinearMap.toMatrix basis basis (ρ g))

def shear {k : Type} [Zero k] [One k] (a : k) : Matrix (Fin 2) (Fin 2) k :=
  !![1, a; 0, 1]

def HasDimTwoForm {k G : Type} [Field k] [Group G]
    (ρ : Representation k G (Fin 2 → k)) (r s : G) (a b : k) : Prop :=
  LinearMap.toMatrix' (ρ r) = shear a ∧ LinearMap.toMatrix' (ρ s) = shear b

def Isomorphic {k G : Type} [Field k] [Group G]
    (ρ σ : Representation k G (Fin 2 → k)) : Prop :=
  ∃ f : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k), ∀ g v, f (ρ g v) = σ g (f v)

/-- An invariant direct summand corresponds to an idempotent commuting with the action. -/
def Indecomposable {k G : Type} [Field k] [Group G]
    (ρ : Representation k G (Fin 2 → k)) : Prop :=
  ∀ E : Module.End k (Fin 2 → k), E * E = E → (∀ g, Commute E (ρ g)) →
    E = 0 ∨ E = 1

def DimTwoNormalForms (k G : Type) [Field k] [Group G] (r s : G) : Prop :=
  (∀ ρ : Representation k G (Fin 2 → k), ∃ (a b : k) (σ : Representation k G (Fin 2 → k)),
    HasDimTwoForm σ r s a b ∧ Isomorphic ρ σ) ∧
  (∀ a b : k, ∃ ρ : Representation k G (Fin 2 → k), HasDimTwoForm ρ r s a b) ∧
  (∀ (ρ : Representation k G (Fin 2 → k)) (a b : k),
    HasDimTwoForm ρ r s a b → (Indecomposable ρ ↔ a ≠ 0 ∨ b ≠ 0)) ∧
  (∀ (ρ σ : Representation k G (Fin 2 → k)) (a b a' b' : k),
    HasDimTwoForm ρ r s a b → HasDimTwoForm σ r s a' b' →
    (Isomorphic ρ σ ↔ ∃ c : k, c ≠ 0 ∧ a' = c * a ∧ b' = c * b))

/-- A partial classification for MathOverflow 185597. All finite-dimensional representations
are simultaneously unitriangularizable, and the normal forms in dimension two are complete.
For the full dihedral indecomposable classification, see Ringel, Math. Ann. 214 (1975),
pp. 19–34, and Bondarenko, Mat. Sb. 96 (1975), §3. -/
theorem main :
    ∀ (k : Type) [Field k] [CharP k 2],
      (UnitriangularForm k (DihedralGroup 4) ∧
        DimTwoNormalForms k (DihedralGroup 4) (DihedralGroup.r 1) (DihedralGroup.sr 0)) ∧
      (UnitriangularForm k (QuaternionGroup 2) ∧
        DimTwoNormalForms k (QuaternionGroup 2) (QuaternionGroup.a 1) (QuaternionGroup.xa 0)) := by sorry

end OMA.S_mo_185597
