import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Self-duality of induced representations from a quadratic character

Source: https://mathoverflow.net/questions/415269

Credit: @yhay81

In the discussion of automorphic induction `AI_ℚ^K(χ)` from a cyclic cubic extension,
the asker explicitly asks in the comments for a proof that the induced representation
`Ind_H^G(χ)` is self-dual when `χ` is a quadratic character (`χ(h)² = 1`).

We formalize this for an arbitrary group `G`, a finite-index subgroup `H ≤ G` (meaning
the set of right cosets `H \ G` is finite), a field `k`, and a quadratic character
`χ : H →* k` satisfying `∀ h : H, χ h * χ h = 1`. Defining the induced representation
`IndRep G H k χ := {f : G → k | ∀ (h : H) (x : G), f (h * x) = χ h * f x}` with the
right-translation `G`-action `(g · f)(x) = f(x * g)`, we prove that `IndRep G H k χ` is
isomorphic as a `G`-representation to its dual `(IndRep G H k χ →ₗ[k] k)` (equipped with
the contragredient action `(g · ℓ)(f) = ℓ(g⁻¹ · f)`).
-/

namespace OMA.S_mo_415269

/-- Right coset equivalence relation `x ~ y ↔ ∃ h : H, h * x = y`. -/
def rightCosetSetoid (G : Type) [Group G] (H : Subgroup G) : Setoid G where
  r x y := ∃ h : H, (h : G) * x = y
  iseqv :=
    { refl := fun x => ⟨1, one_mul x⟩
      symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh]; simp⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, by rw [← hh₂, ← hh₁, Subgroup.coe_mul, mul_assoc]⟩ }

/-- The induced representation `Ind_H^G(χ)` as a `k`-submodule of `G → k`. -/
def IndRep (G : Type) [Group G] (H : Subgroup G) (k : Type) [Field k] (χ : H →* k) :
    Submodule k (G → k) where
  carrier := {f : G → k | ∀ (h : H) (x : G), f ((h : G) * x) = χ h * f x}
  add_mem' {f₁ f₂} hf₁ hf₂ h x := by
    change f₁ ((h : G) * x) + f₂ ((h : G) * x) = χ h * (f₁ x + f₂ x)
    rw [hf₁ h x, hf₂ h x, mul_add]
  zero_mem' h x := by
    change (0 : k) = χ h * 0
    simp
  smul_mem' c {f} hf h x := by
    change c * f ((h : G) * x) = χ h * (c * f x)
    rw [hf h x, mul_left_comm]

/-- The right-translation `G`-action on `IndRep G H k χ`. -/
def rightAct {G : Type} [Group G] {H : Subgroup G} {k : Type} [Field k] {χ : H →* k}
    (g : G) (f : IndRep G H k χ) : IndRep G H k χ :=
  ⟨fun x => f.1 (x * g), fun h x => by
    dsimp only
    rw [mul_assoc]
    exact f.2 h (x * g)⟩

theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G)
      [Fintype (Quotient (rightCosetSetoid G H))]
      (k : Type) [Field k] (χ : H →* k)
      (hquad : ∀ h : H, χ h * χ h = 1),
      ∃ e : IndRep G H k χ ≃ₗ[k] (IndRep G H k χ →ₗ[k] k),
        ∀ (g : G) (f₁ f₂ : IndRep G H k χ),
          e (rightAct g f₁) f₂ = e f₁ (rightAct g⁻¹ f₂) := by
  sorry

end OMA.S_mo_415269
