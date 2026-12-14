import Mathlib

/-! # Limit of a series of singularities
Source: https://mathoverflow.net/questions/14489

An embedded series is a sequence of defining ideals; its limit is defined by
eventual agreement in each ambient jet ring. We extend this definition to
presented modules: for a fixed ambient module M, modules M/P_n converge to M/P
when their relation submodules agree modulo (x,y)^m M, for every m eventually.
This is a notion of limit of presented modules, not a claim of convergence of
arbitrary unrelated choices of modules. The theorem proves both curve limits
and proves that every fixed presented ambient module M/L, restricted to these
curves, converges to its restriction to the limiting curve. Thus this notion
extends the curve limits to modules. No assertion about Cohen-Macaulay type is
made. -/

noncomputable section
namespace OMA.S_mo_14489

abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

def jetIdeal (k : Type*) [Field k] (m : ℕ) : Ideal (Plane k) :=
  (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (Plane k))) ^ m

def jet (k : Type*) [Field k] (m : ℕ) (I : Ideal (Plane k)) :=
  I.map (Ideal.Quotient.mk (jetIdeal k m))

def JetConverges (k : Type*) [Field k] (I : ℕ → Ideal (Plane k)) (L : Ideal (Plane k)) : Prop :=
  ∀ m, ∃ N, ∀ n ≥ N, jet k m (I n) = jet k m L

/-- The quotient by this submodule is the restriction of M/L to the curve I. -/
def restrictRelations {k : Type} [Field k] {M : Type} [AddCommGroup M]
    [Module (Plane k) M] (L : Submodule (Plane k) M) (I : Ideal (Plane k)) : Submodule (Plane k) M :=
  L ⊔ I • (⊤ : Submodule (Plane k) M)

/-- Convergence of the presented modules M/P_n to M/P in the adic jet sense.
The equality gives canonical isomorphisms of their quotient module jets. -/
def ModuleJetConverges {k : Type} [Field k] {M : Type} [AddCommGroup M]
    [Module (Plane k) M] (P : ℕ → Submodule (Plane k) M) (Q : Submodule (Plane k) M) : Prop :=
  ∀ m, ∃ N, ∀ n ≥ N,
    P n ⊔ (jetIdeal k m) • (⊤ : Submodule (Plane k) M) =
    Q ⊔ (jetIdeal k m) • (⊤ : Submodule (Plane k) M)

theorem main :
    (∀ (k : Type) [Field k],
      let x : Plane k := MvPolynomial.X 0
      let y : Plane k := MvPolynomial.X 1
      JetConverges k (fun n => Ideal.span {x^2 + y^(n+1)}) (Ideal.span {x^2}) ∧
      JetConverges k (fun n => Ideal.span {x^2*y + y^(n-1)}) (Ideal.span {x^2*y})) ∧
    (∀ (k : Type) [Field k] (I : ℕ → Ideal (Plane k)) (J : Ideal (Plane k)),
      JetConverges k I J → ∀ (M : Type) [AddCommGroup M] [Module (Plane k) M]
      (L : Submodule (Plane k) M),
      ModuleJetConverges (fun n => restrictRelations L (I n)) (restrictRelations L J)) := by sorry

end OMA.S_mo_14489
