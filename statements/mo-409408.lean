import Mathlib.FieldTheory.Galois.Basic

/-!
# Order of the Galois group of a finite Galois extension

Source: https://mathoverflow.net/questions/409408 (question body).

The question sets up a finite Galois extension `L / K` with Galois group `G = Gal(L/K)` of order
`n = [L : K]`, and asks about the commutativity of the Tate-Nakayama cup-product isomorphism with
inflation for a tower `L' ⊃ L ⊃ K` of finite Galois extensions of a nonarchimedean local field.
We formalize the stated background fact that for any finite Galois field extension `L / K`, the
cardinality of the Galois group `L ≃ₐ[K] L` equals the extension degree `Module.finrank K L`.

Conventions: `Gal(L/K)` is `L ≃ₐ[K] L`, its order is `Nat.card (L ≃ₐ[K] L)`, and `[L : K]` is
`Module.finrank K L`.

Credit: @yhay81

Not stated here: local class field theory, the fundamental class in `H^2(G, Lˣ)`, the
Tate-Nakayama cup-product isomorphism, and the inflation commutativity question itself.
-/

namespace OMA.S_mo_409408

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      Nat.card (L ≃ₐ[K] L) = Module.finrank K L := by
  sorry

end OMA.S_mo_409408
