import Mathlib

/-!
# Unique Maximal Ideal in Full Group C*-Algebras

Problem: `mo-163364`
Reference: https://mathoverflow.net/questions/163364

Let `G` be a discrete group, `C*(G)` its full group C*-algebra, and `π : C*(G) → ℂ` the
*-homomorphism associated with the trivial representation of `G`.

Question: Does there exist a discrete group `G` such that `ker π` is the unique non-trivial
maximal two-sided ideal of `C*(G)`?
-/

namespace OMA.S_mo_163364

/-- A unital complex C*-algebra `A` together with a unitary homomorphism `ι : G →* unitary A`
satisfies the universal property of the full group C*-algebra `C*(G)` if every unitary
homomorphism `u : G →* unitary B` into a unital complex C*-algebra `B` extends uniquely to a
unital `ℂ`-*-algebra homomorphism `φ : A →⋆ₐ[ℂ] B`. -/
def IsFullGroupCStarAlgebra (G : Type) [Group G] (A : Type)
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A]
    [CStarRing A] (ι : G →* unitary A) : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [StarRing B] [StarModule ℂ B] [CStarRing B] (u : G →* unitary B),
    ∃! φ : A →⋆ₐ[ℂ] B, ∀ g : G, φ (ι g : A) = (u g : B)

/-- A subset `I` of a ring `A` is a two-sided ideal if it is an additive subgroup closed under
left and right multiplication by elements of `A`. -/
def IsTwoSidedIdeal {A : Type*} [Ring A] (I : Set A) : Prop :=
  (0 : A) ∈ I ∧
  (∀ x y, x ∈ I → y ∈ I → x + y ∈ I) ∧
  (∀ x, x ∈ I → -x ∈ I) ∧
  (∀ a x, x ∈ I → a * x ∈ I ∧ x * a ∈ I)

/-- A two-sided ideal `I` of a unital ring `A` is maximal if it is proper (`1 ∉ I`) and no
proper two-sided ideal strictly contains `I`. -/
def IsMaximalTwoSidedIdeal {A : Type*} [Ring A] (I : Set A) : Prop :=
  IsTwoSidedIdeal I ∧ (1 : A) ∉ I ∧
  ∀ J : Set A, IsTwoSidedIdeal J → (1 : A) ∉ J → I ⊆ J → J = I

theorem main :
    ∃ (G : Type) (_ : Group G)
      (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (_ : CompleteSpace A)
      (_ : StarRing A) (_ : StarModule ℂ A) (_ : CStarRing A)
      (ι : G →* unitary A) (π : A →⋆ₐ[ℂ] ℂ),
      IsFullGroupCStarAlgebra G A ι ∧
      (∀ g : G, π (ι g : A) = 1) ∧
      (∃ x : A, x ≠ 0 ∧ π x = 0) ∧
      (∀ I : Set A, IsMaximalTwoSidedIdeal I → I = {x : A | π x = 0}) := by
  sorry

end OMA.S_mo_163364
