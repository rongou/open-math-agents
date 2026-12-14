import Mathlib.Algebra.Ring.Defs

/-!
# Jordan derivations from commutators of left multiplications

Source: https://mathoverflow.net/questions/391903 (question body).
The question recalls Jacobson's construction associating to a Jordan algebra `J` the operators
`L(x)` of left multiplication and the Lie algebra `t = [p, p]` of derivations of `J`, where
`p = {L(x) : x ∈ J}`. We formalize this for any special Jordan algebra `(A, ∘)` arising from
an associative ring `A` (`Ring A`) with Jordan product `x ∘ y := x * y + y * x` and left
multiplication `L x z := x ∘ z`: for all `x, y : A`, the commutator operator
`D z := L x (L y z) - L y (L x z)` equals the inner associative derivation
`z ↦ (x * y - y * x) * z - z * (x * y - y * x)`, and `D` is a derivation of the Jordan product,
i.e., `D (u ∘ v) = D u ∘ v + u ∘ D v` for all `u, v : A`.
Credit: @yhay81

Not stated here: the Lie algebras and Cartan decompositions associated to general (including
exceptional) Jordan algebras, and the comparison between the three constructions in the question.
-/

namespace OMA.S_mo_391903

def jMul {A : Type} [Ring A] (x y : A) : A := x * y + y * x

def leftJMul {A : Type} [Ring A] (x z : A) : A := jMul x z

def commLeftJMul {A : Type} [Ring A] (x y z : A) : A :=
  leftJMul x (leftJMul y z) - leftJMul y (leftJMul x z)

theorem main :
    ∀ (A : Type) [Ring A] (x y : A),
      (∀ z : A, commLeftJMul x y z = (x * y - y * x) * z - z * (x * y - y * x)) ∧
      (∀ u v : A,
        commLeftJMul x y (jMul u v) =
          jMul (commLeftJMul x y u) v + jMul u (commLeftJMul x y v)) := by
  sorry

end OMA.S_mo_391903
