import Mathlib

/-!
# The finite Iwahori–Hecke algebra of GL₂ and the group algebra of S₂

Source: https://mathoverflow.net/questions/300233 (question "Iwahori-Hecke algebra of GL_2",
no answers). In the comments the asker, having corrected I to the Iwahori subgroup of
K = GL₂(ℤ_p), guesses "So I guess H₀ is ℂ[S₂]?", and a comment replies "No, H₀ isn't ℂ[S₂]
either. It is a 2-dimensional algebra over ℂ with one generator T_w = IwI and one relation given
by writing T_w·T_w in the basis {I, IwI}." This file states that reply as an assertion about
ℂ-algebras: H₀ is not isomorphic to ℂ[S₂].

Conventions: H₀ = C_c(I\K/I) is taken in the presentation the comment describes, the quadratic
relation being the standard Iwahori–Hecke relation T_w² = (p - 1)·T_w + p (q = p), the form the
asker also writes in a later comment. It is `AdjoinRoot (X² - (p - 1)X - p)` over ℂ, with T_w the
root. ℂ[S₂] is Mathlib's `MonoidAlgebra ℂ (Equiv.Perm (Fin 2))`. "Isn't" is read as: there is no
isomorphism of ℂ-algebras, for any prime p.

Credit: @yhay81

Not stated here: the p-adic groups and the convolution product themselves (only the presentation
from the thread is used), the comment's probable intended meaning that the obvious
identification of bases is not multiplicative, and the description of the full algebra
C_c(I\G/I) that the question asks for.
-/

namespace OMA.S_mo_300233

open Polynomial

/-- H₀ in the presentation from the comment: one generator T_w with T_w² = (p - 1)·T_w + p. -/
abbrev H0 (p : ℕ) : Type := AdjoinRoot (X ^ 2 - C ((p : ℂ) - 1) * X - C (p : ℂ))

/-- The comment's claim: for every prime p, H₀ is not isomorphic to ℂ[S₂] as a ℂ-algebra. -/
theorem main :
    ∀ p : ℕ, p.Prime → IsEmpty (H0 p ≃ₐ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) := by
  sorry

end OMA.S_mo_300233
