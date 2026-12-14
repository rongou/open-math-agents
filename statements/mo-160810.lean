import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-! # The Markov trace on the Iwahori-Hecke algebra H_n
Source: https://mathoverflow.net/questions/160810
Credit: @yhay81

From the Iwahori-Hecke algebra `H_n` and Markov trace `M_n` in MO 160810:
1. Over any commutative ring `R` with a unit `q : Rˣ`, in any `R`-algebra `A`,
   an element `T : A` satisfying the Hecke quadratic relation
   `T * T = ((q : R) - 1) • T + (q : R) • 1` is two-sided invertible with inverse
   `T⁻¹ = (↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • 1`.
2. On the rank-2 Hecke algebra `H_2 = R × R` with basis `1 = (1, 0)`, `T = (0, 1)`
   and multiplication `(x, y) * (x', y') = (x * x' + q * y * y', x * y' + y * x' + (q - 1) * y * y')`,
   multiplication is associative and commutative with identity `(1, 0)`, `T` satisfies
   the Hecke quadratic relation, and the Markov trace `M_2(x, y) = z^2 * x + z * y`
   (where `(1 - q) * z = 1 - a^2`) satisfies `M_2(T^2) = z * (q * z + q - 1)` and
   `M_2(T⁻¹) = (↑q⁻¹ : R) * z * (2 - a^2)`.
-/
namespace OMA.S_mo_160810

/-- Multiplication on the rank-2 Hecke algebra `H_2(q) = R × R` with `T^2 = (q - 1) T + q`. -/
def heckeMul {R : Type} [CommRing R] (q : R) (u v : R × R) : R × R :=
  (u.1 * v.1 + q * u.2 * v.2, u.1 * v.2 + u.2 * v.1 + (q - 1) * u.2 * v.2)

/-- The Markov trace `M_2` on `H_2` with parameter `z = (1 - a^2) / (1 - q)`. -/
def markov2 {R : Type} [CommRing R] (z : R) (u : R × R) : R :=
  z ^ 2 * u.1 + z * u.2

theorem main :
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A] (q : Rˣ) (T : A),
      T * T = ((q : R) - 1) • T + (q : R) • (1 : A) →
      let Tinv : A := (↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A)
      T * Tinv = 1 ∧ Tinv * T = 1) ∧
    (∀ (R : Type) [CommRing R] (q : Rˣ) (a z : R),
      (1 - (q : R)) * z = 1 - a ^ 2 →
      let e : R × R := (1, 0)
      let T : R × R := (0, 1)
      let Tinv : R × R := (-(↑q⁻¹ : R) * ((q : R) - 1), (↑q⁻¹ : R))
      (∀ u v w : R × R, heckeMul (q : R) (heckeMul (q : R) u v) w =
        heckeMul (q : R) u (heckeMul (q : R) v w)) ∧
      (∀ u v : R × R, heckeMul (q : R) u v = heckeMul (q : R) v u) ∧
      (∀ u : R × R, heckeMul (q : R) e u = u ∧ heckeMul (q : R) u e = u) ∧
      heckeMul (q : R) T T = ((q : R), (q : R) - 1) ∧
      heckeMul (q : R) T Tinv = e ∧
      markov2 z (heckeMul (q : R) T T) = z * ((q : R) * z + (q : R) - 1) ∧
      markov2 z Tinv = (↑q⁻¹ : R) * z * (2 - a ^ 2)) := by
  sorry

end OMA.S_mo_160810
