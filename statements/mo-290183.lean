import Mathlib

namespace OMA.S_mo_290183

open scoped ContDiff Manifold MatrixGroups

universe u v

abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ
abbrev PGL2 := Matrix.ProjGenLinGroup (Fin 2) ℂ
abbrev CP1 := Projectivization ℂ (Fin 2 → ℂ)

/-- The projective image of the unitary group. -/
def PU2 : Subgroup PGL2 :=
  (Matrix.ProjGenLinGroup.mk.comp
    (Matrix.unitaryGroup (Fin 2) ℂ).subtype.toHomUnits).range

/-- Irreducibility means the action on the projective line has no common fixed point. -/
def Irreducible {G : Type*} [Group G] (ρ : G →* PU2) : Prop :=
  ¬ ∃ q : CP1, ∀ γ : G, ((ρ γ : PGL2) • q) = q

def Equivalent {G : Type*} [Group G] (ρ h : G →* PU2) : Prop :=
  ∃ a : PU2, ∀ γ : G, h γ = a * ρ γ * a⁻¹

/-- The covering projection is locally biholomorphic. The marked deck action
preserves the projection and acts freely and transitively on each fiber. -/
def IsUniversalCover {X : Type u} {Y : Type v}
    [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [SimplyConnectedSpace Y]
    (x₀ : X) [MulAction (FundamentalGroup X x₀) Y] (p : Y → X) : Prop :=
  Function.Surjective p ∧ IsCoveringMap p ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p ∧
    (∀ γ : FundamentalGroup X x₀, Continuous fun y : Y => γ • y) ∧
    (∀ (γ : FundamentalGroup X x₀) (y : Y), p (γ • y) = p y) ∧
    ∀ y z : Y, p y = p z → ∃! γ : FundamentalGroup X x₀, γ • y = z

/-- Holomorphic projective matrices admit local holomorphic invertible matrix representatives. -/
def Holomorphic {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (A : Y → PGL2) : Prop :=
  ∀ y : Y, ∃ (U : Set Y) (B : Y → GL2), IsOpen U ∧ y ∈ U ∧
    (∀ i j : Fin 2, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => (B z).val i j) U) ∧
    ∀ z ∈ U, Matrix.ProjGenLinGroup.mk (B z) = A z

/-- An isomorphism over the base lifts to a holomorphic family of projective
transformations intertwining the two diagonal actions on the product with
the universal cover. -/
def AnalyticallyIsomorphic {G : Type*} [Group G]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [MulAction G Y]
    (ρ h : G →* PU2) : Prop :=
  ∃ A : Y → PGL2, Holomorphic A ∧
    ∀ (γ : G) (y : Y), A (γ • y) * (ρ γ : PGL2) = (h γ : PGL2) * A y

/--
Source https://mathoverflow.net/questions/290183, asked by swalker.

Given an irreducible projective unitary representation of the fundamental group
of a compact connected Riemann surface, does there always exist an inequivalent
projective unitary representation whose associated projective line bundle is
analytically isomorphic over that surface?

The opening sentences specify a compact connected complex manifold and then a
compact Riemann surface. Here the surface is Hausdorff and second countable,
modeled on ℂ with holomorphic transition maps. The reference to the fundamental
group uses a basepoint and a universal cover with its deck action. The sentence
beginning with Now let P be specifies an irreducible representation, meaning
its action on CP¹ has no common fixed point. Its target PU(2) is the image of
U(2) in PGL(2, ℂ). Equivalence in the same sentence means conjugacy in PU(2).
The analytic isomorphism asked for there is over the identity on the base.
In the suspension presentation, its lift sends (y, q) to (y, A(y) • q).
A is holomorphic exactly when it has local holomorphic matrix representatives.
The equivariance equation expresses descent to the two suspension bundles.

Not stated here: the follow-up asking what could be said about the set of
representations h is open-ended. The theorem states the existence question.

For the genus-one control, direct matrix calculations compared the two
products of diag(1, −1) and the coordinate-swap matrix. They differ by −1,
so their projective images commute. The first fixes exactly the two coordinate
lines, which the second swaps. Conjugation by diag(1, i) gives projectively
different generator images for the swap, while the two intertwining products
agree for each generator and the representations are equivalent. Conjugating
the swap by diag(2, 1) instead gives a Gram matrix with diagonal entries
1/4 and 4, so that projective class lies outside PU(2).

Li, Song and Xu describe the suspension and the fixed-point criterion in
Lemma 3.1 of https://arxiv.org/abs/2001.08872. The MathOverflow comment
https://mathoverflow.net/questions/290183#comment719397_290183 points to the
uniqueness result of Ramanathan, https://doi.org/10.1007/BF01343949.
-/
theorem main :
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (x₀ : X)
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SimplyConnectedSpace Y] [MulAction (FundamentalGroup X x₀) Y]
    (p : Y → X) (hp : IsUniversalCover x₀ p)
    (ρ : FundamentalGroup X x₀ →* PU2), Irreducible ρ →
    ∃ h : FundamentalGroup X x₀ →* PU2, AnalyticallyIsomorphic (Y := Y) ρ h ∧ ¬ Equivalent ρ h := by
  sorry

end OMA.S_mo_290183
