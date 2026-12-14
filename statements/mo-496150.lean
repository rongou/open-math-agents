import Mathlib

/-!
# Deligne local constant
Source: https://mathoverflow.net/questions/496150

An element having a prescribed valuation is not generally uniquely specified.
Abstractly, this is the elementary valuation statement that, in a group with
an integer-valued valuation, every element of valuation `-(a+n)` is a power
of an element of valuation one, multiplied by an element of valuation zero.
The latter factor is the arbitrary unit; it is not forced to be `1`.
-/

namespace OMA.S_mo_496150

theorem main :
    ∀ (G : Type) [Group G] (v : G → ℤ)
      (hv_mul : ∀ x y : G, v (x * y) = v x + v y)
      (hv_inv : ∀ x : G, v x⁻¹ = -v x)
      (hv_pow : ∀ (x : G) (k : ℤ), v (x ^ k) = k * v x)
      (p : G) (hp : v p = 1) (a n : ℤ) (c : G),
      v c = -(a + n) ↔
        ∃ u : G, v u = 0 ∧ c = p ^ (-(a + n)) * u := by
  sorry

end OMA.S_mo_496150
