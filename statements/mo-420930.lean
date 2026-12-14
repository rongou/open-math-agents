import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Transport of associative unital algebra structure along a linear equivalence (star product)

Source: https://mathoverflow.net/questions/420930 (question body).
The question defines the star product `⋆` transported by a bijective linear transform `W` via
`W(fg) = W(f) ⋆ W(g)`. We formalize the algebraic core of this construction: given any
commutative ring `k`, associative unital `k`-algebra `A`, `k`-module `B`, and `k`-linear
equivalence `W : A ≃ₗ[k] B`, defining `star x y := W (W.symm x * W.symm y)` and
`oneB := W 1` makes `star` an associative, unital, distributive, `k`-bilinear multiplication
on `B` satisfying `W (a * b) = star (W a) (W b)`.
Credit: @yhay81

Not stated here: the open question of characterizing the most general phase space (such as
arbitrary finite-dimensional Poisson manifolds) admitting a Wigner-Weyl transform.
-/

namespace OMA.S_mo_420930

theorem main :
    ∀ (k A B : Type) [CommRing k] [Ring A] [Algebra k A]
      [AddCommGroup B] [Module k B] (W : A ≃ₗ[k] B),
      let star : B → B → B := fun x y => W (W.symm x * W.symm y)
      let oneB : B := W 1
      (∀ x y z : B, star (star x y) z = star x (star y z)) ∧
      (∀ x : B, star oneB x = x ∧ star x oneB = x) ∧
      (∀ x y z : B, star x (y + z) = star x y + star x z ∧
        star (x + y) z = star x z + star y z) ∧
      (∀ (c : k) (x y : B), star (c • x) y = c • star x y ∧
        star x (c • y) = c • star x y) ∧
      (∀ a b : A, W (a * b) = star (W a) (W b)) := by
  sorry

end OMA.S_mo_420930
