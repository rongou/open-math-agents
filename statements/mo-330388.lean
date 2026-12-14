import Mathlib

/-!
# Power maps of contractible topological groups

Source: https://mathoverflow.net/questions/330388 (Ilias A.)
Credit: @Eloitor

The free product decomposition is algebraic. We give the additive rationals
their usual topology and use the indicated free factor as the embedding.
We take the pushout and the abelianization in the category of topological
groups, with the quotient topology in both cases. Hausdorffness is assumed
for G as in the question.
-/

namespace OMA.S_mo_330388

open Topology

universe u v

/-- Inclusion of the rational factor through the chosen group isomorphism. -/
def rationalFactor {X G : Type u} [Group G]
    (e : Monoid.Coprod (Multiplicative ℚ) (FreeGroup X) ≃* G) (q : ℚ) : G :=
  e (Monoid.Coprod.inl (Multiplicative.ofAdd q))

/-- The pushout of G and the trivial group over ℚ kills the normal closure
of the image of ℚ. -/
abbrev PushoutGroup {X G : Type u} [Group G]
    (e : Monoid.Coprod (Multiplicative ℚ) (FreeGroup X) ≃* G) :=
  G ⧸ Subgroup.normalClosure (Set.range (rationalFactor e))

/-- The free topological group on Y. The underlying free group already
gives existence and uniqueness of the algebraic extension. -/
def IsFreeGroupTopology (Y : Type v) [TopologicalSpace Y]
    [TopologicalSpace (FreeGroup Y)] [IsTopologicalGroup (FreeGroup Y)] : Prop :=
  Continuous (FreeGroup.of : Y → FreeGroup Y) ∧
    ∀ (K : Type v) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      (f : C(Y, K)), Continuous (FreeGroup.lift (fun y => f y))

/-- Retraction in topological groups, with a CW complex of generators. -/
def IsFreeGroupRetract (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : CWComplex (Set.univ : Set Y)) (_ : TopologicalSpace (FreeGroup Y))
    (_ : IsTopologicalGroup (FreeGroup Y)),
    IsFreeGroupTopology Y ∧
      ∃ (i : ContinuousMonoidHom H (FreeGroup Y)) (r : ContinuousMonoidHom (FreeGroup Y) H),
        Function.LeftInverse r i

/-- Postcompose a based cube with the nth power map on the underlying space. -/
def powerLoop {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (n : ℕ) {x : A} {k : ℕ} (p : GenLoop (Fin k) A x) : GenLoop (Fin k) A (x ^ n) :=
  ⟨⟨fun t => p.val t ^ n, p.val.continuous.pow n⟩,
    fun t ht => congrArg (fun a : A => a ^ n) (p.property t ht)⟩

/-- Bijectivity on homotopy classes relative to the cube boundary at each
basepoint. The zero-dimensional cube is a point with empty boundary, so
degree zero tests path components. -/
def PowerIsWeakEquivalence (A : Type u) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (n : ℕ) : Prop :=
  ∀ (x : A) (k : ℕ),
    (∀ p q : GenLoop (Fin k) A x,
      GenLoop.Homotopic (powerLoop n p) (powerLoop n q) → GenLoop.Homotopic p q) ∧
    (∀ q : GenLoop (Fin k) A (x ^ n),
      ∃ p : GenLoop (Fin k) A x, GenLoop.Homotopic (powerLoop n p) q)

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [ContractibleSpace G] (X : Type u)
      (e : Monoid.Coprod (Multiplicative ℚ) (FreeGroup X) ≃* G),
      IsEmbedding (rationalFactor e) →
      IsFreeGroupRetract.{u, v} (PushoutGroup e) →
      ∀ n : ℕ, 0 < n →
        PowerIsWeakEquivalence (G ⧸ commutator G) n ∧
        PowerIsWeakEquivalence (PushoutGroup e) n := by
  sorry

end OMA.S_mo_330388

