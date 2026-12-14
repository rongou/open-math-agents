import Mathlib

/-!
# Weight spaces and the supercharacter
Source: https://mathoverflow.net/questions/333880

Weights are taken on the even Cartan subalgebra H. In a supermodule the
action of a homogeneous element of degree i sends degree j to degree i+j
modulo two. Thus the operators coming from H preserve both summands.
We use only this part of the module structure, so the result applies even
without a highest weight or a finite-dimensional ambient module.

A formal character is determined coefficient by coefficient. The ordinary
coefficient is the trace of the identity. Inserting parity gives the
supercharacter coefficient. This sign has a structural purpose: the
resulting trace kills the supercommutator, which for two odd maps is
their anticommutator. Indeed moving an odd map past parity costs one sign.
-/

noncomputable section
namespace OMA.S_mo_333880

variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]

/-- Simultaneous eigenspace for the action of the even Cartan subalgebra. -/
def weight (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ) : Submodule ℂ V :=
  ⨅ h : H, Module.End.eigenspace (ρ h) (μ h)

/-- Supertrace inserts the parity operator before taking the ordinary trace. -/
def strace (P A : Module.End ℂ V) : ℂ := LinearMap.trace ℂ V (P * A)

theorem main :
    ∀ (H V : Type*) [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
      (E O : Submodule ℂ V) (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ),
    IsCompl E O →
    (∀ h, ∀ x ∈ E, ρ h x ∈ E) → (∀ h, ∀ x ∈ O, ρ h x ∈ O) →
    let W := weight ρ μ
    let U := E.comap W.subtype
    let D := O.comap W.subtype
    (∀ x, x ∈ W ↔ ∀ h, ρ h x = μ h • x) ∧
    IsCompl U D ∧
    (FiniteDimensional ℂ W →
      ∃ P : Module.End ℂ W,
        (∀ x ∈ U, P x = x) ∧ (∀ x ∈ D, P x = -x) ∧
        LinearMap.trace ℂ W LinearMap.id = (Module.finrank ℂ W : ℂ) ∧
        strace P 1 = (Module.finrank ℂ U : ℂ) - (Module.finrank ℂ D : ℂ) ∧
        (∀ A B : Module.End ℂ W, P * A = A * P → strace P (A * B - B * A) = 0) ∧
        (∀ A B : Module.End ℂ W, P * A = -(A * P) → strace P (A * B + B * A) = 0)) := by sorry

end OMA.S_mo_333880
