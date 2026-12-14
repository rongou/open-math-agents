import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Ring

/-!
# Units congruent to `1` modulo a square-zero ideal are isomorphic to the additive ideal

Source: https://mathoverflow.net/questions/181718, first comment on the question ("when
the nilradical of $R$ is a square zero ideal" and additive-group torsor structure in
infinitesimal deformation theory).

For any commutative ring `R` and ideal `I : Ideal R` with `∀ x ∈ I, ∀ y ∈ I, x * y = 0`
(square-zero ideal), we define the multiplicative subgroup `onePlusSubgroup R I : Subgroup Rˣ`
of units `u` with `(u : R) - 1 ∈ I` and formalize:
1. For every `x ∈ I`, `1 + x` is a unit with inverse `1 - x` (`(1 + x) * (1 - x) = 1`);
2. There is a group isomorphism `Multiplicative I ≃* onePlusSubgroup R I` sending
   `Multiplicative.ofAdd ⟨x, hx⟩` to the unit `1 + x`.

Credit: @yhay81

Not stated here: Hilbert schemes of flat subschemes of an abelian scheme over an Artinian
thickening `Spec(R)`.
-/

namespace OMA.S_mo_181718

def onePlusSubgroup (R : Type) [CommRing R] (I : Ideal R) : Subgroup Rˣ where
  carrier := {u : Rˣ | (u : R) - 1 ∈ I}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a : R) * (b : R) - 1 ∈ I
    have h : (a : R) * (b : R) - 1 = (a : R) * ((b : R) - 1) + ((a : R) - 1) := by ring
    rw [h]
    exact I.add_mem (I.mul_mem_left (a : R) hb) ha
  inv_mem' := by
    intro a ha
    change ((a⁻¹ : Rˣ) : R) - 1 ∈ I
    have h : ((a⁻¹ : Rˣ) : R) - 1 = -(((a⁻¹ : Rˣ) : R) * ((a : R) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]
      ring
    rw [h]
    exact I.neg_mem (I.mul_mem_left _ ha)

theorem main :
    ∀ (R : Type) [CommRing R] (I : Ideal R),
      (∀ x ∈ I, ∀ y ∈ I, x * y = 0) →
        (∀ x ∈ I, (1 + x) * (1 - x) = 1) ∧
        ∃ e : Multiplicative I ≃* onePlusSubgroup R I,
          ∀ x : I, ((e (Multiplicative.ofAdd x) : Rˣ) : R) = 1 + x.1 := by
  sorry

end OMA.S_mo_181718
