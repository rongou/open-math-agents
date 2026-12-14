import Mathlib

/-! # Split exact categories arising naturally

Source: https://mathoverflow.net/questions/162210

The category of Hilbert spaces and bounded linear maps, with its usual
short exact sequences (injective, exact in the middle, and surjective),
is split exact. The two identities below exhibit an isomorphism from
the canonical direct sum sequence to the given sequence.
-/
namespace OMA.S_mo_162210

theorem main :
    ∀ {𝕜 A B C : Type*} [RCLike 𝕜]
      [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [CompleteSpace A]
      [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [CompleteSpace B]
      [NormedAddCommGroup C] [InnerProductSpace 𝕜 C] [CompleteSpace C]
      (i : A →L[𝕜] B) (q : B →L[𝕜] C),
      Function.Injective i → Function.Surjective q → Function.Exact i q →
      ∃ e : (A × C) ≃L[𝕜] B, (∀ a, e (a, 0) = i a) ∧
        (∀ z, q (e z) = z.2) := by sorry

end OMA.S_mo_162210
