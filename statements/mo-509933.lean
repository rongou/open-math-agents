import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! # Corner algebra e (A ⋊ G) e ≃ A^G for the Reynolds idempotent
Source: https://mathoverflow.net/questions/509933
Credit: @yhay81

From the relation between the invariant ring `A^G` and the skew group ring
`A ⋊ G` in MO 509933:
Let `k` be a commutative ring, `G` a finite group with `(Fintype.card G : k)`
invertible (with inverse `c : k`, `c * (Fintype.card G : k) = 1`), and `A` a
`k`-algebra equipped with a `G`-action by `k`-algebra automorphisms
(`MulSemiringAction G A` and `SMulCommClass G k A`). Modeling `A ⋊ G` as
`G → A` with skew multiplication `(x * y) k = ∑ g : G, x g * (g • y (g⁻¹ * k))`
and Reynolds element `e = fun _ => c • (1 : A)`:
1. `e` is idempotent: `skewMul e e = e`.
2. For every invariant `a ∈ A^G` (`∀ g, g • a = a`), embedding `a` as
   `embed a = fun g => if g = 1 then a else 0` satisfies
   `skewMul (embed a) e = skewMul e (embed a) = fun _ => c • a`.
3. The map `Φ : A^G → Corner e` (`a ↦ fun _ => c • a`) is a bijection onto the
   corner `Corner e = {x : G → A | skewMul e x = x ∧ skewMul x e = x}` with
   explicit inverse `Ψ(x) = ∑ g : G, x g`, preserving `0`, `1` (`Φ 1 = e`),
   `+`, `k`-scalar multiplication, and multiplication (`skewMul (Φ a) (Φ b) = Φ (a * b)`).
-/
namespace OMA.S_mo_509933

/-- Skew group ring multiplication on `A ⋊ G = (G → A)`. -/
def skewMul {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    (x y : G → A) : G → A :=
  fun k => ∑ g : G, x g * (g • y (g⁻¹ * k))

/-- Canonical embedding `A ↪ A ⋊ G` at the identity element `1 : G`. -/
def skewEmbed {G A : Type} [Group G] [DecidableEq G] [Ring A] (a : A) : G → A :=
  fun g => if g = 1 then a else 0

/-- The Reynolds averaging element `e = |G|⁻¹ ∑_{g : G} u_g` in `A ⋊ G`. -/
def reynoldsElem {k G A : Type} [CommRing k] [Ring A] [Algebra k A] (c : k) : G → A :=
  fun _ => c • (1 : A)

theorem main :
    ∀ (k G A : Type) [CommRing k] [Group G] [Fintype G] [DecidableEq G]
      [Ring A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A] (c : k),
      c * (Fintype.card G : k) = 1 →
      let e : G → A := reynoldsElem c
      let Corner : Set (G → A) := {x | skewMul e x = x ∧ skewMul x e = x}
      let Inv : Set A := {a | ∀ g : G, g • a = a}
      let Φ : A → (G → A) := fun a _ => c • a
      let Ψ : (G → A) → A := fun x => ∑ g : G, x g
      skewMul e e = e ∧
      (∀ a ∈ Inv, skewMul (skewEmbed a) e = Φ a ∧ skewMul e (skewEmbed a) = Φ a) ∧
      (∀ a ∈ Inv, Φ a ∈ Corner) ∧
      (∀ x ∈ Corner, Ψ x ∈ Inv) ∧
      (∀ a ∈ Inv, Ψ (Φ a) = a) ∧
      (∀ x ∈ Corner, Φ (Ψ x) = x) ∧
      Φ 0 = 0 ∧
      Φ 1 = e ∧
      (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧
      (∀ (r : k) (a : A), Φ (r • a) = r • Φ a) ∧
      (∀ a ∈ Inv, ∀ b ∈ Inv, skewMul (Φ a) (Φ b) = Φ (a * b)) := by
  sorry

end OMA.S_mo_509933
