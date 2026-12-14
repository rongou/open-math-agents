import Mathlib

/-!
# Preservation of pushouts of open embeddings
Source: https://mathoverflow.net/questions/490123
Credit: Arshak Aivazian (problem)

Write the square as U → X, U → Y, X → P, Y → P. For a pushout in the
site, the criterion below tests preservation using only the site topology
and the square in the original category. The covering sieve condition allows
an open covering refinement. Neither arrow into P needs to be open.

The result holds for every span of monomorphisms, hence for the open
embeddings in the question regardless of the chosen factorization system.
Even the original pushout assumption can be omitted.
-/

namespace OMA.S_mo_490123

open CategoryTheory Limits

universe v u

/-- The sheaf Yoneda image is a pushout exactly for a covering pair of
subobjects whose intersection is the given common domain. -/
theorem main :
    ∀ {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
    [J.Subcanonical]
    (s : Square C) [Mono s.f₁₂] [Mono s.f₁₃],
    (s.map J.yoneda).IsPushout ↔
      Mono s.f₂₄ ∧ Mono s.f₃₄ ∧ s.IsPullback ∧
        Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  sorry

end OMA.S_mo_490123
