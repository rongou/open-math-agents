import Mathlib.Topology.UnitInterval

/-!
# Enriched homotopy colimit and space of paths

Source: https://mathoverflow.net/questions/308744 (question body).
Credit: @yhay81

In the setup of the question, the author defines the group `G` of reparametrizations of the
unit interval `[0, 1]` as the strictly increasing continuous bijections `[0, 1] → [0, 1]`,
remarking that they necessarily fix `0` and `1` and form a group under composition.

We state this directly on `unitInterval` (`Set.Icc (0 : ℝ) 1`):
1. Every strictly increasing bijection `f : unitInterval → unitInterval` fixes both endpoints:
   `f 0 = 0` and `f 1 = 1`.
2. Every strictly increasing continuous bijection `f : unitInterval → unitInterval` admits a
   strictly increasing continuous two-sided inverse `g : unitInterval → unitInterval`.
3. Strictly increasing continuous bijections on `unitInterval` are closed under identity,
   composition, and inverse (forming a group of homeomorphisms).

Not stated here: the enriched homotopy colimit of the reparametrization diagram on path
spaces in Δ-generated spaces.
-/

namespace OMA.S_mo_308744

/-- A reparametrization of `[0, 1]` is a strictly increasing continuous bijection
`unitInterval → unitInterval`. -/
def IsReparam (f : unitInterval → unitInterval) : Prop :=
  StrictMono f ∧ Continuous f ∧ Function.Bijective f

/-- Every strictly increasing bijection of `[0, 1]` fixes `0` and `1`, and the
reparametrizations of `[0, 1]` are closed under identity, composition, and inverse. -/
theorem main :
    (∀ f : unitInterval → unitInterval, StrictMono f → Function.Bijective f →
      f 0 = 0 ∧ f 1 = 1) ∧
    IsReparam id ∧
    (∀ f g : unitInterval → unitInterval, IsReparam f → IsReparam g → IsReparam (f ∘ g)) ∧
    (∀ f : unitInterval → unitInterval, IsReparam f →
      ∃ g : unitInterval → unitInterval, IsReparam g ∧
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) := by
  sorry

end OMA.S_mo_308744
