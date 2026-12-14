import Mathlib

/-!
# A trace criterion for standard stratification
https://mathoverflow.net/questions/256726

We use right modules over B = End_A(X), X = A × M. For a summand Y the
projective P(Y) is Hom_A(X,Y), with B acting by precomposition. Indeed
splitting X splits the regular module into these two projectives.
For a local finite dimensional algebra and an indecomposable M they are
indecomposable. We prove the trace test without needing finiteness or
locality in the equivalence itself.
-/

namespace OMA.S_mo_256726

variable {A X Y Z : Type} [Ring A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

/-- B-linearity in terms of the right action of the endomorphism ring. -/
def Equivariant (F : (X →ₗ[A] Y) →+ (X →ₗ[A] Z)) : Prop :=
  ∀ (p : X →ₗ[A] Y) (b : Module.End A X), F (p.comp b) = (F p).comp b

/-- The trace of P(Y) in P(Z): the sum of the images of all B-maps.
The additive closure is already stable under the right action. -/
def InTrace (A X Y : Type) [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] {Z : Type} [AddCommGroup Z] [Module A Z]
    (q : X →ₗ[A] Z) : Prop :=
  q ∈ AddSubgroup.closure {r | ∃ F : (X →ₗ[A] Y) →+ (X →ₗ[A] Z),
    Equivariant F ∧ ∃ p, F p = r}

/-- Standard projective criterion for the order Z < Y. The upper standard
is P(Y), the lower standard is P(Z) modulo the trace. The kernel must be
filtered by P(Y), equivalently a finite direct sum of it since it is
projective. For isomorphic summands the trace is the entire projective,
so the test also gives the one-label answer. -/
def Ordered (A X Y Z : Type) [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (F : (X →ₗ[A] (ι → Y)) →+ (X →ₗ[A] Z)),
    Equivariant F ∧ Function.Injective F ∧
    ∀ q, InTrace A X Y q ↔ ∃ p, F p = q

/-- Either order of the two projectives of End_A(A ⊕ M). -/
def Stratified (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Ordered A (A × M) M A ∨ Ordered A (A × M) A M

/-- A test purely over A: a finite direct power of Y embeds in Z and
its image contains the image of every single map Y → Z. -/
def Covers (A Y Z : Type) [Ring A] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : (ι → Y) →ₗ[A] Z),
    Function.Injective f ∧ ∀ g : Y →ₗ[A] Z, LinearMap.range g ≤ LinearMap.range f

/-- Classification for both orders, and the simple-module case. The
second order amounts to M being finite free, since maps from A hit
every element. Left Noetherian suffices for the simple-module assertion. -/
theorem main :
    ∀ (A M : Type) [Ring A] [AddCommGroup M] [Module A M],
    (Stratified A M ↔ Covers A M A ∨
      ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] M)) ∧
    (IsNoetherian A A → IsSimpleModule A M → Stratified A M) := by sorry

end OMA.S_mo_256726
