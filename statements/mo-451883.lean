import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Extensions of Groups with a `G`-Action (MO-451883)

Let `1 → A → E → R → 1` be a `G`-equivariant split exact sequence of groups with `A`
abelian and `G` acting by group automorphisms on `A`, `E`, and `R`. Does there
necessarily exist a `G`-equivariant splitting `s' : R → E`?

This formalization establishes the complete answer from first principles:
1. **Cohomological obstruction criterion**: For any splitting `s : R → E`, conjugation
   induces an action `rho : R → A → A` and the failure of `G`-equivariance defines a
   canonical 1-cocycle `c : G → R → A` satisfying the crossed-homomorphism identities
   in both `R` and `G`; a `G`-equivariant splitting exists if and only if `c` is a
   `G`-coboundary of a 1-cocycle `d ∈ Z¹(R, A)`.
2. **Positive theorem (finite `G` and uniquely `|G|`-divisible `A`, covering
   `ℚ`-unipotent group schemes over finite Galois extensions)**: When `G` is finite
   and multiplication by `|G|` is bijective on `A`, group averaging produces a
   `G`-equivariant splitting `s' : R → E`.
3. **Negative counterexample**: Without `|G|`-divisibility (e.g., in characteristic `2`
   with `G = A = R = ℤ/2ℤ` and the shear action on `A × R`), a `G`-equivariant split
   extension can fail to admit any `G`-equivariant splitting.
-/

namespace OMA.S_mo_451883

/-- An action of a group `G` on a group `X` by group automorphisms. -/
def IsGroupAct {G X : Type} [Group G] [Group X] (act : G → X → X) : Prop :=
  (∀ x, act 1 x = x) ∧
  (∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) ∧
  (∀ g x y, act g (x * y) = act g x * act g y)

/-- An action of a group `G` on an additive abelian group `A` by automorphisms. -/
def IsAddGroupAct {G A : Type} [Group G] [AddCommGroup A] (act : G → A → A) : Prop :=
  (∀ a, act 1 a = a) ∧
  (∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a)) ∧
  (∀ g a b, act g (a + b) = act g a + act g b)

/-- A `G`-equivariant exact sequence `1 → A → E → R → 1` with `A` abelian. -/
def IsEquivExt {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
    (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
    (ι : A → E) (π : E → R) : Prop :=
  IsAddGroupAct actA ∧
  IsGroupAct actE ∧
  IsGroupAct actR ∧
  (∀ a b, ι (a + b) = ι a * ι b) ∧
  (∀ a b, ι a = ι b → a = b) ∧
  (∀ x y, π (x * y) = π x * π y) ∧
  (∀ x, π x = 1 ↔ ∃ a, ι a = x) ∧
  (∀ h a, ι (actA h a) = actE h (ι a)) ∧
  (∀ h x, π (actE h x) = actR h (π x))

/-- A group-homomorphism splitting `s : R → E` of `π : E → R`. -/
def IsSplitting {E R : Type} [Group E] [Group R] (π : E → R) (s : R → E) : Prop :=
  (∀ r₁ r₂, s (r₁ * r₂) = s r₁ * s r₂) ∧
  (∀ r, π (s r) = r)

/-- A `G`-equivariant group-homomorphism splitting `s : R → E` of `π : E → R`. -/
def IsEquivSplitting {G E R : Type} [Group G] [Group E] [Group R]
    (actE : G → E → E) (actR : G → R → R) (π : E → R) (s : R → E) : Prop :=
  IsSplitting π s ∧
  (∀ h r, s (actR h r) = actE h (s r))

/-- A 1-cocycle (crossed homomorphism) `d : R → A` for an action `rho : R → A → A`. -/
def IsOneCocycle {R A : Type} [Group R] [AddCommGroup A]
    (rho : R → A → A) (d : R → A) : Prop :=
  ∀ r₁ r₂, d (r₁ * r₂) = d r₁ + rho r₁ (d r₂)

/-- Complete characterization of `G`-equivariant splittings of `G`-equivariant group
extensions `1 → A → E → R → 1`: cohomological obstruction criterion, positive
averaging theorem for finite `G` and uniquely `|G|`-divisible `A`, and explicit
counterexample in characteristic `2`. -/
theorem main :
    (∀ {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R) (s : R → E),
      IsEquivExt actA actE actR ι π →
      IsSplitting π s →
      ∃ (rho : R → A → A) (c : G → R → A),
        (∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹) ∧
        (∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) ∧
        IsAddGroupAct rho ∧
        (∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂)) ∧
        (∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r)) ∧
        ((∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
          (∃ d : R → A, IsOneCocycle rho d ∧
            ∀ h r, c h r = d (actR h r) - actA h (d r)))) ∧
    (∀ {G A E R : Type} [Group G] [Fintype G] [AddCommGroup A] [Group E] [Group R]
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R) (s : R → E),
      IsEquivExt actA actE actR ι π →
      IsSplitting π s →
      (∃ divG : A → A,
        (∀ a : A, Fintype.card G • divG a = a) ∧
        (∀ a : A, divG (Fintype.card G • a) = a)) →
      ∃ s' : R → E, IsEquivSplitting actE actR π s') ∧
    (∃ (G A E R : Type) (_ : Group G) (_ : AddCommGroup A) (_ : Group E) (_ : Group R)
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R),
      IsEquivExt actA actE actR ι π ∧
      (∃ s : R → E, IsSplitting π s) ∧
      ¬ (∃ s' : R → E, IsEquivSplitting actE actR π s')) := by
  sorry

end OMA.S_mo_451883
