import Mathlib.GroupTheory.Commutator.Basic

/-!
# Non-trivial perfect direct-limit group from an injective commutator-valued endomorphism

Source: https://mathoverflow.net/questions/490784 (question body).
To construct a non-trivial group with trivial abelianization (and `K_1(C^*(G)) = 0`), the
question takes an injective group homomorphism `φ : F →* F` whose image lies in the commutator
subgroup `[F, F]`, and forms the inductive limit `G = lim (F →_φ F →_φ ...)`, noting that `G`
is non-trivial because `φ` is injective and that every element of `G` lies in `[G, G]`.

Conventions:
* `F : Type` is a group and `φ : F →* F` is an injective group homomorphism with
  `∀ x : F, φ x ∈ commutator F`.
* We assert the existence of the direct-limit group `G` together with canonical homomorphisms
  `ι : ℕ → F →* G` satisfying compatibility `ι (n + 1) (φ x) = ι n x`, joint surjectivity
  `∀ g : G, ∃ n x, ι n x = g`, injectivity of every `ι n`, perfection `commutator G = ⊤`,
  and `Nontrivial F → Nontrivial G`.

Credit: @yhay81

Not stated here: free groups `F_n`, group C*-algebras `C^*(G)`, K-theory `K_0, K_1`,
amenability, or the question's main query on amenable examples.
-/

namespace OMA.S_mo_490784

theorem main :
    ∀ (F : Type) [Group F] (φ : F →* F),
      Function.Injective φ →
      (∀ x : F, φ x ∈ commutator F) →
      ∃ (G : Type) (_ : Group G) (ι : ℕ → F →* G),
        (∀ (n : ℕ) (x : F), ι (n + 1) (φ x) = ι n x) ∧
        (∀ g : G, ∃ (n : ℕ) (x : F), ι n x = g) ∧
        (∀ n : ℕ, Function.Injective (ι n)) ∧
        commutator G = ⊤ ∧
        (Nontrivial F → Nontrivial G) := by
  sorry

end OMA.S_mo_490784
