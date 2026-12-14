import Mathlib
/-! # Auslander-Reiten sequences where irreducible morphisms are all epi/mono
https://mathoverflow.net/questions/466063

A sufficient condition: the uniform dimension of the end term is strictly less
than the number of middle summands minus one.
-/
namespace OMA.S_mo_466063
universe u
variable {A : Type u} [Ring A]
abbrev SplitM {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y] (f : X →ₗ[A] Y) := ∃ g : Y →ₗ[A] X, g.comp f = LinearMap.id
abbrev SplitE {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y] (f : X →ₗ[A] Y) := ∃ g : Y →ₗ[A] X, f.comp g = LinearMap.id

def AlmostSplit {M D N : Type u} [AddCommGroup M] [AddCommGroup D] [AddCommGroup N] [Module A M] [Module A D] [Module A N] (f : M →ₗ[A] D) (g : D →ₗ[A] N) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ ¬ SplitM f ∧ ¬ SplitE g ∧
  (∀ (T : Type u) [AddCommGroup T] [Module A T] [Module.Finite A T] (h : M →ₗ[A] T), ¬ SplitM h → ∃ b : D →ₗ[A] T, b.comp f = h) ∧
  (∀ (T : Type u) [AddCommGroup T] [Module A T] [Module.Finite A T] (h : T →ₗ[A] N), ¬ SplitE h → ∃ b : T →ₗ[A] D, g.comp b = h)

def Indecomp (A X : Type u) [Ring A] [AddCommGroup X] [Module A X] : Prop := Nontrivial X ∧ ∀ U V : Submodule A X, IsCompl U V → U = ⊥ ∨ V = ⊥

def UniformDimLT (A N : Type u) [Ring A] [AddCommGroup N] [Module A N] (d : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J], Fintype.card J = d → ∀ (V : J → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module A (V j)] [∀ j, Nontrivial (V j)] (h : (∀ j, V j) →ₗ[A] N), ¬ Function.Injective h

theorem main : ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] (n : ℕ) (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] [Module.Finite A M] [Module.Finite A N] (E : Fin (n+1) → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)] [∀ i, Module.Finite A (E i)],
  Indecomp A M → Indecomp A N → (∀ i, Indecomp A (E i)) →
  ∀ (f : M →ₗ[A] (∀ i, E i)) (g : (∀ i, E i) →ₗ[A] N), AlmostSplit f g →
  (∀ i, Function.Injective ((LinearMap.proj i).comp f) ∨ Function.Surjective ((LinearMap.proj i).comp f)) → UniformDimLT A N n → ∀ i, Function.Surjective ((LinearMap.proj i).comp f) := by sorry
end OMA.S_mo_466063
