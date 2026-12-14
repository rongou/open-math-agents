import Mathlib

/-!
# C*-bimodules: the mess with definitions

Source: https://mathoverflow.net/questions/178695
Credit: @bufoproover

Let A and B be complex C*-algebras, not necessarily unital. On one complex
vector space E take a left B-action and a right A-action. Write L(x,y) for
the B-valued pairing, linear in its first variable, and R(x,y) for the
A-valued pairing, linear in its second variable. Each pairing is Hermitian
and positive definite, and is linear for its module action in the same
variable in which it is complex-linear. Positivity means that each diagonal
value is a star square; definiteness means that a zero diagonal value
forces the vector to be zero.

The two precise questions about the definition in Elements of Noncommutative
Geometry are whether the exchange identity L(x,y)z = xR(y,z) forces
b(xa) = (bx)a for all b, x, a, and whether it forces the two induced
norms √‖L(x,x)‖ and √‖R(x,x)‖ to agree for all x. The first clause
states both answers affirmatively, without assuming fullness, a prior
topology on E, or completeness. ([mathoverflow.net](https://mathoverflow.net/questions/178695/c-bimodules-the-mess-with-definitions))

The post also asks which of the two definitions to use for Morita
equivalence. The remaining clauses state their relationship for that
purpose. On a complete right module, forgetting a compatible left pairing
gives a correspondence in the one-sided sense attributed to Connes:
each b acts by a continuous right A-linear map whose adjoint for R is the
action of star b. Such a correspondence implements strong Morita
equivalence in the two-pairing sense if it admits a compatible left
pairing and both pairings are full. Equivalently, R is full and the left
action is faithful with image exactly the norm-closed complex span of
the operators z ↦ xR(y,z). Fullness of a pairing means that the closed
complex span of all its values is the whole coefficient algebra. The
two definitions are not interchangeable in general: the scalar actions
on the two-dimensional complex Hilbert space give a correspondence for
which no left pairing, even as a function, satisfies exchange with the
given right pairing. ([mathoverflow.net](https://mathoverflow.net/questions/178695/c-bimodules-the-mess-with-definitions))

The actions are represented by non-unital complex algebra homomorphisms
into complex-linear endomorphisms, using the opposite algebra for the
right action. Its pairing axioms are expressed as left pairing axioms
by reversing the arguments and taking the value in the opposite algebra.
In the complete-module clause the norm on E is required to be the one
induced by R, and operator closure is taken in the operator norm.
-/

namespace OMA.S_mo_178695

def IsLeftCStarPairing {D E : Type*}
    [NonUnitalRing D] [StarRing D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E]
    (act : D → E → E) (p : E → E → D) : Prop :=
  (∀ x y, star (p x y) = p y x) ∧
  (∀ x y z, p (x + y) z = p x z + p y z) ∧
  (∀ (c : ℂ) x y, p (c • x) y = c • p x y) ∧
  (∀ d x y, p (act d x) y = d * p x y) ∧
  (∀ x, ∃ d : D, p x x = star d * d) ∧
  (∀ x, p x x = 0 → x = 0)

def ActionsCommute {A B E : Type*}
    (l : B → E → E) (r : MulOpposite A → E → E) : Prop :=
  ∀ (b : B) (x : E) (a : A),
    l b (r (MulOpposite.op a) x) = r (MulOpposite.op a) (l b x)

def Exchange {A B E : Type*}
    (l : B → E → E) (r : MulOpposite A → E → E)
    (L : E → E → B) (R : E → E → A) : Prop :=
  ∀ x y z : E, l (L x y) z = r (MulOpposite.op (R y z)) x

def IsCorrespondenceAction {A B E : Type*} [Star B] [TopologicalSpace E]
    (l : B → E → E) (r : MulOpposite A → E → E) (R : E → E → A) : Prop :=
  ActionsCommute l r ∧
  (∀ b, Continuous (l b)) ∧
  (∀ b x y, R (l b x) y = R x (l (star b) y))

def IsFull {D E : Type*} [TopologicalSpace D] [AddCommMonoid D] [Module ℂ D]
    (p : E → E → D) : Prop :=
  Dense (↑(Submodule.span ℂ {d : D | ∃ x y : E, p x y = d}) : Set D)

def HilbertModuleCompacts {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : MulOpposite A → E → E) (R : E → E → A) : Set (E →L[ℂ] E) :=
  closure (↑(Submodule.span ℂ {T : E →L[ℂ] E |
    ∃ x y : E, ∀ z : E, T z = r (MulOpposite.op (R y z)) x}) : Set (E →L[ℂ] E))

theorem main :
    (∀ (A : Type*) (B : Type*) (E : Type*)
      [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      [AddCommGroup E] [Module ℂ E]
      (l : B →ₙₐ[ℂ] Module.End ℂ E)
      (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
      (L : E → E → B) (R : E → E → A),
      let lb : B → E → E := fun b x => l b x
      let ra : MulOpposite A → E → E := fun a x => r a x
      IsLeftCStarPairing lb L →
      IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)) →
      Exchange lb ra L R →
      ActionsCommute lb ra ∧
        (∀ x : E, Real.sqrt ‖L x x‖ = Real.sqrt ‖R x x‖)) ∧
    (∀ (A : Type*) (B : Type*) (E : Type*)
      [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (l : B →ₙₐ[ℂ] Module.End ℂ E)
      (r : MulOpposite A →ₙₐ[ℂ] Module.End ℂ E)
      (R : E → E → A),
      let lb : B → E → E := fun b x => l b x
      let ra : MulOpposite A → E → E := fun a x => r a x
      let compatible : (E → E → B) → Prop :=
        fun L => IsLeftCStarPairing lb L ∧ Exchange lb ra L R
      IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)) →
      (∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) →
      (∀ L, compatible L → IsCorrespondenceAction lb ra R) ∧
      (IsCorrespondenceAction lb ra R →
        ((IsFull R ∧ ∃ L, compatible L ∧ IsFull L) ↔
          (IsFull R ∧ Function.Injective (fun b : B => l b) ∧
            {T : E →L[ℂ] E | ∃ b : B, ∀ x : E, T x = l b x} =
              HilbertModuleCompacts ra R)))) ∧
    (let E := EuclideanSpace ℂ (Fin 2)
     let R : E → E → ℂ := inner ℂ
     ∃ (l : ℂ →ₙₐ[ℂ] Module.End ℂ E)
       (r : MulOpposite ℂ →ₙₐ[ℂ] Module.End ℂ E),
       let lb : ℂ → E → E := fun b x => l b x
       let ra : MulOpposite ℂ → E → E := fun a x => r a x
       (∀ (c : ℂ) (x : E), lb c x = c • x ∧ ra (MulOpposite.op c) x = c • x) ∧
       IsLeftCStarPairing ra (fun x y => MulOpposite.op (R y x)) ∧
       (∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) ∧
       IsCorrespondenceAction lb ra R ∧
       ¬ (∃ L : E → E → ℂ, Exchange lb ra L R)) := by
  sorry

end OMA.S_mo_178695
