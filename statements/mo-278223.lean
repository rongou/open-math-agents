import Mathlib

namespace OMA.S_mo_278223

/-- Nonabelian versions of "Eudoxus reals" construction.
https://mathoverflow.net/questions/278223

An almost homomorphism has only finitely many multiplicative errors. -/
def Almost {G : Type*} [Group G] (f : G → G) : Prop :=
  (Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹).Finite

theorem main : ∀ (G : Type*) [Group G],
    (∀ f g : G → G, Almost f → Almost g → Almost (f ∘ g)) ∧
    ((∀ f g : G → G, Almost f → Almost g → Almost (fun x => f x * g x)) ↔
      (Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).Finite) := by
  sorry
end OMA.S_mo_278223
