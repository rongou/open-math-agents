import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Augmented k-algebras with nil augmentation ideal are local rings

Source: https://mathoverflow.net/questions/498670 (question body on the unanswered question).
Credit: @yhay81

The question describes noncommutative local Artin $k$-algebras as augmented $k$-algebras
$\varepsilon : A \to k$ whose augmentation ideal $\ker(\varepsilon)$ is nilpotent. This
statement formalizes the underlying ring-theoretic fact: for any field $k$, any (not
necessarily commutative) $k$-algebra $A$, and any $k$-algebra homomorphism $\varepsilon : A \to k$
such that every element of $\ker(\varepsilon)$ is nilpotent, $A$ is a local ring
(`IsLocalRing A`) and an element $a \in A$ is a unit if and only if $\varepsilon(a) \neq 0$.

Not stated here: pro-objects in the $(2,1)$-category of Morita bimodules over noncommutative
local Artin algebras.
-/

namespace OMA.S_mo_498670

/-- An augmented `k`-algebra whose augmentation kernel is nil is a local ring, and its units are
precisely the elements with nonzero augmentation. -/
theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (eps : A →ₐ[k] k),
      (∀ x : A, eps x = 0 → IsNilpotent x) →
        IsLocalRing A ∧ ∀ a : A, IsUnit a ↔ eps a ≠ 0 := by
  sorry

end OMA.S_mo_498670
