import Mathlib

/-!
# Is there a homological interpretation for the cokernel of the kernel of a map between complexes induced by tensor product?

Source: https://mathoverflow.net/questions/313707
Credit: @marcusbuffett

The cokernel in the question is the degree-one homology after tensoring the
beginning of the free resolution of the trivial module. To extend the given
boundary by one degree, take the free module on its kernel and send each
basis vector to the corresponding element of that kernel. The comparison
uses the given cyclic quotient map to send a cycle z to z tensor p(1).
-/

namespace OMA.S_mo_313707

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidAlgebra

def S := AddMonoidAlgebra ℤ (ℤ × ℤ)
noncomputable instance : CommRing S := inferInstanceAs (CommRing (AddMonoidAlgebra ℤ (ℤ × ℤ)))
abbrev P := S × S

noncomputable def t : P →ₗ[S] S :=
  ((show S from AddMonoidAlgebra.of' ℤ (ℤ × ℤ) (1, 0)) - 1) • LinearMap.fst S S S +
    ((show S from AddMonoidAlgebra.of' ℤ (ℤ × ℤ) (0, 1)) - 1) • LinearMap.snd S S S

noncomputable def freeBoundary : (LinearMap.ker t →₀ S) →ₗ[S] P :=
  t.ker.subtype.comp (Finsupp.linearCombination S id)

section
variable {N : Type} [AddCommGroup N] [Module S N]

noncomputable def tensorBoundary : P ⊗[S] N →ₗ[S] S ⊗[S] N :=
  t.rTensor N

noncomputable def cycleComparison (p : S →ₗ[S] N) :
    t.ker →ₗ[S] (tensorBoundary (N := N)).ker :=
  ((TensorProduct.mk S P N).flip (p 1) ∘ₗ t.ker.subtype).codRestrict _
    (fun z => by simp [tensorBoundary, LinearMap.mem_ker.mp z.property])

noncomputable def tensorComplex (N : Type) [AddCommGroup N] [Module S N] :
    ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk
    (X₁ := (LinearMap.ker t →₀ S) ⊗[S] N) (X₂ := P ⊗[S] N) (X₃ := S ⊗[S] N)
    (freeBoundary.rTensor N) (tensorBoundary (N := N)) (by
    change tensorBoundary.comp (freeBoundary.rTensor N) = 0
    have h : t.comp freeBoundary = 0 := by
      apply LinearMap.ext
      intro z
      exact (Finsupp.linearCombination S id z : t.ker).property
    rw [tensorBoundary, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_zero])

end

theorem main :
  ∀ (N : Type) [AddCommGroup N] [Module S N] (p : S →ₗ[S] N),
    Function.Surjective p →
    Nonempty (cokernel (ModuleCat.ofHom (X := t.ker) (Y := (tensorBoundary (N := N)).ker)
      (cycleComparison p)) ≅ (tensorComplex N).homology) := by
  sorry

end OMA.S_mo_313707
