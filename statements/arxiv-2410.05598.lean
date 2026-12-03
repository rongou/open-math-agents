import Mathlib

/-!
# Injectivity on Grothendieck groups from stabilization by the unit

John C. Baez, Joe Moeller, and Todd Trimble, *2-Rig Extensions and the Splitting Principle*,
Lemma 15.5. https://arxiv.org/abs/2410.05598

Use the additive commutative monoids of isomorphism classes under direct sum.
The class of the tensor unit is `unit`, so a sum of `n` copies has class `n • unit`.
Essential injectivity and the unit stabilization hypothesis imply injectivity on
the additive group completions, which are the underlying groups of the Grothendieck rings.
-/

namespace OMA.S_arxiv_2410_05598

noncomputable def completionMap {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (M : A →+ B) : AddLocalization (⊤ : AddSubmonoid A) →+
      AddLocalization (⊤ : AddSubmonoid B) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)).map (g := M)
    (fun _ => AddSubmonoid.mem_top _) (AddLocalization.addMonoidOf (⊤ : AddSubmonoid B))

theorem main : ∀ {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (M : A →+ B) (unit : A) (hinj : Function.Injective M)
    (hstable : ∀ a b : A, (∃ s : B, M a + s = M b + s) →
      ∃ n : ℕ, M a + n • M unit = M b + n • M unit),
    Function.Injective (completionMap M) := by
  sorry

end OMA.S_arxiv_2410_05598
