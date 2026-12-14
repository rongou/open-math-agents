import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite-dimensional commutative k-algebras are Artinian, Noetherian, and zero-dimensional

Source: https://mathoverflow.net/questions/475192 (question body).

The question considers finite-dimensional graded Artinian local `k`-algebras `A = ⨁_{i=0}^d A_i`
with fixed component dimensions `n_i = dim A_i` in a GIT problem. Here we formalize the
foundational commutative-algebraic fact that every finite-dimensional commutative algebra `A`
over a field `k` (`Module.Finite k A`) is Artinian (`IsArtinianRing A`), Noetherian
(`IsNoetherianRing A`), and zero-dimensional (every prime ideal of `A` is maximal).

Credit: @yhay81

Not stated here: graded structure `A = ⨁ A_i`, local ring hypothesis, the `∏ GL(V_i)` basis
change action, and GIT semi-stability with respect to a character `χ`.
-/

namespace OMA.S_mo_475192

/-- Every finite-dimensional commutative algebra `A` over a field `k` is Artinian, Noetherian,
and has every prime ideal maximal. -/
theorem main :
    ∀ (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A],
      IsArtinianRing A ∧ IsNoetherianRing A ∧ (∀ P : Ideal A, P.IsPrime → P.IsMaximal) := by
  sorry

end OMA.S_mo_475192
