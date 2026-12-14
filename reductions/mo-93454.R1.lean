import OMAStatements.S_mo_93454
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_93454_R1

open OMA.S_mo_93454

/-- The quadratic symmetric power of the defining representation of SU(2). -/
def H1 : Prop :=
  IsIrreducibleRep (symRep (fun _ : Fin 1 => 2) 2)

/-- The remaining single-factor symmetric powers. -/
def H2 : Prop :=
  ∀ (N : Fin 1 → ℕ) (_ : 1 ≤ N 0) (m : ℕ),
    (N 0 ≠ 2 ∨ m ≠ 2) → IsIrreducibleRep (symRep N m)

/-- The four-factor cubic counterexample and the two-factor multiplicity bound. -/
def H3 : Prop :=
  (∃ (d : ℕ) (ρ : ProductSU (fun _ : Fin 4 => 2) →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))),
    IsIrreducibleRep ρ ∧
      2 ≤ Module.finrank ℂ (EquivHom ρ (symRep (fun _ : Fin 4 => 2) 3))) ∧
  (∀ (N d : Fin 2 → ℕ) (_ : ∀ i, 1 ≤ N i) (m : ℕ)
    (ρ : ∀ i : Fin 2, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))),
    (∀ i, IsIrreducibleRep (ρ i)) →
      Module.finrank ℂ (EquivHom (prodRep ρ) (symRep N m)) ≤ 1)

/-- The Kronecker description and the irreducibility of nonzero local multiplicity spaces. -/
def H4 : Prop :=
  ∀ (S : ℕ) (N d : Fin S → ℕ) (_ : ∀ i, 1 ≤ N i) (m : ℕ)
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))),
    Nonempty (EquivHom (prodRep ρ) (symRep N m) ≃ₗ[ℂ] KroneckerSpace ρ m) ∧
    ∀ i : Fin S, IsIrreducibleRep (ρ i) →
      Nontrivial (EquivHom (ρ i) (singleTensorRep (N i) m)) →
      IsIrreducibleRep (permRepOnHom m (ρ i))

-- The single-factor branch is split by its dimension and degree. Since Fin 1
-- is a singleton, the dimension at 0 determines the entire dimension function.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_93454.main := by
  intro hquad hrest hmult hkr
  refine ⟨hmult.1, ?_, hmult.2, hkr⟩
  intro N hN m
  by_cases hn : N 0 = 2
  · by_cases hm : m = 2
    · have hfun : N = (fun _ : Fin 1 => 2) := by
        funext i
        rw [Subsingleton.elim i 0]
        exact hn
      subst N
      subst m
      exact hquad
    · exact hrest N hN m (Or.inr hm)
  · exact hrest N hN m (Or.inl hn)

end OMA.R_mo_93454_R1
