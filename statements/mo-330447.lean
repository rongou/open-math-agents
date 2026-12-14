import Mathlib

/-!
# Preradicals generating a radical

Source: https://mathoverflow.net/questions/330447
Credit: @marcusbuffett

For the associative-ring module formulation in the question, the desired
preradicals correspond to classes of modules closed under quotients and
direct sums, such that every nonzero module contains a nonzero submodule
in the class. The preradical associated with such a class takes the sum
of all submodules belonging to it. The inverse takes the fixed modules.
-/

namespace OMA.S_mo_330447

open scoped DirectSum

variable {R : Type} [Ring R]

abbrev Assignment (R : Type) [Ring R] := (M : ModuleCat R) → Submodule R M

def Good (τ : Assignment R) : Prop :=
  (∀ {M N : ModuleCat R} (f : M →ₗ[R] N), Submodule.map f (τ M) ≤ τ N) ∧
  (∀ M, τ (ModuleCat.of R (τ M)) = ⊤) ∧
  (∀ M : ModuleCat R, Nontrivial M → τ M ≠ ⊥)

def Fixed (τ : Assignment R) (M : ModuleCat R) : Prop := τ M = ⊤

def ClosedClass (P : ModuleCat R → Prop) : Prop :=
  (∀ {M N : ModuleCat R} (f : M →ₗ[R] N), Function.Surjective f → P M → P N) ∧
  (∀ {ι : Type} (V : ι → ModuleCat R), (∀ i, P (V i)) →
    P (ModuleCat.of R (⨁ i, (V i : Type)))) ∧
  (∀ M : ModuleCat R, Nontrivial M →
    ∃ S : Submodule R M, S ≠ ⊥ ∧ P (ModuleCat.of R S))

def Trace (P : ModuleCat R → Prop) (M : ModuleCat R) : Submodule R M :=
  ⨆ S : {S : Submodule R M // P (ModuleCat.of R S)}, S.val

theorem main :
  ∀ (R : Type) [Ring R],
    (∀ τ : Assignment R, Good τ → ClosedClass (Fixed τ) ∧ Trace (Fixed τ) = τ) ∧
    (∀ P : ModuleCat R → Prop, ClosedClass P → Good (Trace P) ∧ Fixed (Trace P) = P) := by
  sorry

end OMA.S_mo_330447
