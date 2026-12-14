import Mathlib

/-!
# Relationship of height zero hypercovers to co-cartesian condition on cosimplicial modules

Source: https://mathoverflow.net/questions/151590
Credit: @bufoproover

Let R be a cosimplicial ring and M a cosimplicial abelian group with compatible
degreewise R-module structures (left, right, or bimodule in the source).
Co-cartesianness means that for every order-preserving map α : [n] → [m],
the induced extension-of-scalars map Mⁿ ⊗_{Rⁿ} Rᵐ → Mᵐ is an isomorphism,
with the tensor factors ordered as appropriate for the module convention.
Here [n] = {0, …, n}, and the condition includes all maps in the simplex category.

The question is whether this co-cartesianness condition gives a height-zero
hypercover after applying Spec. Let f : R → S be any map of cosimplicial
commutative rings. Give S its R-module structure via f. Then the
extension-of-scalars condition is that each naturality square of f is a pushout
of commutative rings. Applying Spec degreewise gives a map Y → X, where
Y = Spec S and X = Spec R.

Since no topology is stipulated, let J be any Grothendieck topology on schemes.
Assume that Y₀ → X₀ is a cover, meaning that its generated sieve belongs to J.
The proposed conclusion is that Y → X is a height-zero hypercover: in every
degree d > 0 the canonical map
Y_d → (cosk_{d-1} Y)_d ×_{(cosk_{d-1} X)_d} X_d
is an isomorphism. There is no isomorphism requirement in degree zero.
The statement writes d = n + 1 and expresses the matching isomorphism by
requiring the matching square to be a pullback on T-valued points for every
test scheme T.
-/

namespace OMA.S_mo_151590

open CategoryTheory AlgebraicGeometry

def IsCocartesian {R S : CosimplicialObject CommRingCat} (f : R ⟶ S) : Prop :=
  ∀ ⦃n m : SimplexCategory⦄ (α : n ⟶ m),
    IsPushout (f.app n) (R.map α) (S.map α) (f.app m)

noncomputable def specMap {R S : CosimplicialObject CommRingCat} (f : R ⟶ S) :
    (S.op ⋙ Scheme.Spec) ⟶ (R.op ⋙ Scheme.Spec) :=
  Functor.whiskerRight (NatTrans.op f) Scheme.Spec

def CoversInDegreeZero (J : GrothendieckTopology Scheme)
    {X Y : SimplicialObject Scheme} (g : Y ⟶ X) : Prop :=
  let i := Opposite.op (SimplexCategory.mk 0)
  Sieve.generate (Presieve.singleton (g.app i)) ∈ J (X.obj i)

def IsHeightZeroHypercover (J : GrothendieckTopology Scheme)
    {X Y : SimplicialObject Scheme} (g : Y ⟶ X) : Prop :=
  CoversInDegreeZero J g ∧
    ∀ (n : ℕ) (T : Scheme),
      let H := coyoneda.obj (Opposite.op T)
      let YT : SSet := Y ⋙ H
      let XT : SSet := X ⋙ H
      let gT : YT ⟶ XT := Functor.whiskerRight g H
      let i := Opposite.op (SimplexCategory.mk (n + 1))
      let η := (SSet.coskAdj n).unit
      IsPullback ((η.app YT).app i) (gT.app i)
        (((SSet.cosk n).map gT).app i) ((η.app XT).app i)

theorem main :
    ∀ (J : GrothendieckTopology Scheme) {R S : CosimplicialObject CommRingCat}
      (f : R ⟶ S), IsCocartesian f → CoversInDegreeZero J (specMap f) →
        IsHeightZeroHypercover J (specMap f) := by
  sorry

end OMA.S_mo_151590
