import Mathlib

namespace OMA.S_mo_509046

open CategoryTheory Topology Topology.Homotopy
open scoped unitInterval

universe u v

abbrev OrbitSpace (G X : Type u) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

def orbitProjection (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X] :
    C(X, OrbitSpace G X) :=
  ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quot_mk⟩

def IsEquivariantTrivialization {G E B : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] {p : E → B}
    (e : Bundle.Trivialization G p) : Prop :=
  ∀ (g : G) (x : E), x ∈ e.source → (e (g • x)).2 = g * (e x).2

def IsPrincipalBundle (G : Type u) {E B : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (p : C(E, B)) : Prop :=
  (∀ (g : G) (x : E), p (g • x) = p x) ∧
    ∀ b : B, ∃ e : Bundle.Trivialization G (p : E → B),
      b ∈ e.baseSet ∧ IsEquivariantTrivialization e

def IsUniversalPrincipalBundle (G : Type u) {E B : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (p : C(E, B)) : Prop :=
  ContractibleSpace E ∧ IsPrincipalBundle G p ∧
    ∃ (J : Type u) (e : J → Bundle.Trivialization G (p : E → B))
      (ρ : PartitionOfUnity J B),
      (∀ j, IsEquivariantTrivialization (e j)) ∧ ρ.IsSubordinate (fun j => (e j).baseSet)

def IsClassifyingMap (G : Type u) {X EG BG : Type u} [Group G] [MulAction G X]
    [MulAction G EG] [TopologicalSpace X] [TopologicalSpace EG] [TopologicalSpace BG]
    (pG : C(EG, BG)) (c : C(OrbitSpace G X, BG)) : Prop :=
  ∃ e : X ≃ₜ {z : OrbitSpace G X × EG // c z.1 = pG z.2},
    (∀ x, (e x).1.1 = orbitProjection G X x) ∧
      ∀ (g : G) (x : X), (e (g • x)).1.2 = g • (e x).1.2

def IsHurewiczFibration {Y B : Type u} [TopologicalSpace Y] [TopologicalSpace B]
    (p : C(Y, B)) : Prop :=
  ∀ (T : Type u) [TopologicalSpace T] (f : C(T, Y)) (H : C(I × T, B)),
    (∀ x, H (0, x) = p (f x)) →
      ∃ L : C(I × T, Y), (∀ x, L (0, x) = f x) ∧ ∀ z, p (L z) = H z

def mapPathComponents {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : ZerothHomotopy A → ZerothHomotopy B :=
  ZerothHomotopy.lift (fun a => ZerothHomotopy.mk (f a))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def mapHomotopyGroup {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (n : ℕ) (a : A) : HomotopyGroup.Pi n A a → HomotopyGroup.Pi n B (f a) :=
  let postcomp : GenLoop (Fin n) A a → GenLoop (Fin n) B (f a) :=
    fun l => ⟨f.comp l.1, fun t ht => congrArg f (l.2 t ht)⟩
  Quotient.map postcomp
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

def IsWeakHomotopyEquivalence {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Prop :=
  Function.Bijective (mapPathComponents f) ∧
    ∀ (a : A) (n : ℕ), Function.Bijective (mapHomotopyGroup f (n + 1) a)

noncomputable def singularCohomology (R : Type v) [CommRing R] (q : ℕ) :
    TopCat.{u} ⥤ (ModuleCat.{max u v} R)ᵒᵖ :=
  (AlgebraicTopology.singularHomologyFunctor
    ((ModuleCat.{max u v} R)ᵒᵖ) q).obj (Opposite.op (ModuleCat.of R (ULift.{u} R)))

def actionMap {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (g : G) : C(X, X) :=
  ⟨fun x => g • x, continuous_const.smul continuous_id⟩

def fiberInclusion {Y B : Type u} [TopologicalSpace Y] [TopologicalSpace B]
    {p : C(Y, B)} {b : B} {X : Type u} [TopologicalSpace X]
    (e : X ≃ₜ {y : Y // p y = b}) : C(X, Y) :=
  ⟨fun x => (e x).1, continuous_subtype_val.comp e.continuous⟩

/--
MathOverflow question https://mathoverflow.net/questions/509046 by user267839.

Does the action on singular cohomology from the original G-action agree, in
every degree over every commutative coefficient ring, with monodromy under
the specified identification of X with the fiber of every replacement?
Comment 1326726 asks about strict uniqueness under these identifications.

The opening assumption identifying π₀(G) with G uses the canonical projection
to path components, required here to be bijective. The opening principal bundle
assumption uses local equivariant trivializations of the orbit projection.
The continuation to BG is represented by the pullback of the universal
principal bundle EG → BG, as described explicitly in comment 1326884.
We use the standard model of EG → BG as a numerable principal bundle
with contractible total space.
Remark (2) identifies X homeomorphically with the chosen fiber of a Hurewicz
fibration. Conditions (1) and (3) are a weak homotopy equivalence to X/G
and the two stated homotopies. Each square has its own homotopy.

The paragraph identifying π₁(BG) with π₀(G) uses a point e₀ of EG above
the chosen basepoint. With the diagonal left action in Remark (1), the loop
corresponding to g lifts from e₀ to g⁻¹ • e₀, so its transport in the Borel
model takes [x,e₀] to [g • x,e₀]. The action on cohomology is compared
by pullbacks of these point maps. Taking inverses on both sides gives the
same equality of left actions. For the loop lifting in comment 1326608,
we use a continuous lift on I × X, whose endpoint induces monodromy.
The singular cohomology functor is built using the opposite of the module
category, so that the singular chain coproducts become cochain products
and the resulting morphisms encode pullback.

Not stated here: independence as a separate assertion, since strict equality
to the given action would imply it, and the ancillary question about weakest
criteria for the existence of a replacement.

Control: for G = ℤ and X = ℤ × S¹ with the translation action, take
Y = ℝ × S¹ over ℝ/ℤ, with fiber identification (n,s) ↦ (n,s).
Projection to S¹ gives the weak equivalence to the quotient, and scaling
the real coordinate gives a homotopy of the right square with the constant
classifying map. For g = 1, the loop with real lift 0 to −1 transports
n to n − 1, while the original action sends n to n + 1.
A numerical check of the shifts on component labels −2 through 2 gives the
pullback values (0,1,0,0,0) for the original action and (0,0,0,1,0) for
monodromy, on the degree-one class supported on component 0. The same
comparison modulo 3 and 5 puts the nonzero entries at −1 and 1, respectively.
-/
theorem main :
    ∀ (G X EG BG Y : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace EG] [MulAction G EG] [ContinuousSMul G EG]
    [TopologicalSpace BG] [TopologicalSpace Y]
    (hG : Function.Bijective (ZerothHomotopy.mk (X := G)))
    (hX : IsPrincipalBundle G (orbitProjection G X))
    (pG : C(EG, BG)) (hEG : IsUniversalPrincipalBundle G pG)
    (c : C(OrbitSpace G X, BG)) (hc : IsClassifyingMap G pG c)
    (e₀ : EG) (p : C(Y, BG)) (hp : IsHurewiczFibration p)
    (i : X ≃ₜ {y : Y // p y = pG e₀})
    (w : C(Y, OrbitSpace G X)) (hw : IsWeakHomotopyEquivalence w)
    (hleft : (w.comp (fiberInclusion i)).Homotopic (orbitProjection G X))
    (hright : (c.comp w).Homotopic p)
    (R : Type v) [CommRing R] (q : ℕ) (g : G)
    (γ : Path (pG e₀) (pG e₀)) (γG : Path e₀ (g⁻¹ • e₀))
    (hγG : ∀ t, pG (γG t) = γ t)
    (L : C(I × X, Y)) (hL₀ : ∀ x, L (0, x) = fiberInclusion i x)
    (hL : ∀ t x, p (L (t, x)) = γ t)
    (m : C(X, X)) (hm : ∀ x, L (1, x) = fiberInclusion i (m x)),
    (singularCohomology R q).map (TopCat.ofHom (actionMap g : C(X, X))) =
      (singularCohomology R q).map (TopCat.ofHom m) := by
  sorry

end OMA.S_mo_509046
