import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Enough injectives for semimodules (MathOverflow 277284, Question 1)

Source: https://mathoverflow.net/questions/277284/which-semirings-have-enough-injectives-in-their-category-of-modules
Existing resolution: https://github.com/vexpaer/justsomepaper/releases/tag/mo277284-semiring-injectives-v1.0.2
The sufficiency of additive regularity is due to Katsov. This statement concerns
ordinary injectivity and does not address regular-injective objects or subvarieties.
Credit: @vexpaer (statement).
-/

namespace OMA.S_mo_277284

universe u

/-- Every linear map into this semimodule extends along any injective linear map. -/
def SemimoduleInjective (R I : Type u) [Semiring R] [AddCommMonoid I] [Module R I] : Prop :=
  ∀ (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
    (f : A →ₗ[R] B), Function.Injective f →
      ∀ g : A →ₗ[R] I, ∃ h : B →ₗ[R] I, ∀ a, h (f a) = g a

/-- Every small left semimodule embeds into a small injective semimodule. -/
def SemimodHasEnoughInjectives (R : Type u) [Semiring R] : Prop :=
  ∀ (M : Type u) [AddCommMonoid M] [Module R M],
    ∃ (I : Type u) (_ : AddCommMonoid I) (_ : Module R I),
      SemimoduleInjective R I ∧ ∃ i : M →ₗ[R] I, Function.Injective i

theorem main : ∀ (R : Type u) [Semiring R],
    SemimodHasEnoughInjectives R ↔ ∃ s : R, (1 : R) + 1 + s = 1 := by
  sorry

end OMA.S_mo_277284
