import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.Module
import Mathlib.Data.Real.Star

/-!
# Self-adjoint elements of an associative *-algebra form a Jordan algebra

Source: https://mathoverflow.net/questions/313906 (comments on the question:
"the self-adjoint part of a $C^*$-algebra is a Jordan algebra ... with the product
$x \circ y := \frac{1}{2}(xy + yx)$" and "a Jordan-algebra is a [non-necessarily-associative]
commutative algebra satisfying the axiom $(xy)(xx) = x(y(xx))$").

For a real associative `*`-algebra `A` (`[Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]`),
`jmul x y := (1 / 2 : ℝ) • (x * y + y * x)` is the Jordan product. The theorem states that:
1. the self-adjoint elements `{x : A | IsSelfAdjoint x}` are closed under `jmul`,
2. `jmul` is commutative (`jmul x y = jmul y x`), and
3. `jmul` satisfies the Jordan identity `jmul (jmul x y) (jmul x x) = jmul x (jmul y (jmul x x))`.

Credit: @yhay81

Not stated here: the $C^*$-algebra norm / JB-algebra structure, biduals, central atoms, or the
main question characterizing $C^*$-algebras whose bidual has no central atoms.
-/

namespace OMA.S_mo_313906

/-- The Jordan product `x ∘ y = (1 / 2) • (x * y + y * x)` on a real algebra `A`. -/
noncomputable def jmul {A : Type} [Ring A] [Algebra ℝ A] (x y : A) : A :=
  (1 / 2 : ℝ) • (x * y + y * x)

/-- In any real associative `*`-algebra `A`, the self-adjoint elements are closed under `jmul`,
and `jmul` is commutative and satisfies the Jordan identity. -/
theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] (x y : A),
      (IsSelfAdjoint x → IsSelfAdjoint y → IsSelfAdjoint (jmul x y)) ∧
      jmul x y = jmul y x ∧
      jmul (jmul x y) (jmul x x) = jmul x (jmul y (jmul x x)) := by
  sorry

end OMA.S_mo_313906
