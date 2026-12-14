import Mathlib

/-!
# OEIS A345267: torsion of `K_{4i}(ℤ)` and the Kummer-Vandiver conjecture

Source: https://oeis.org/A345267

A345267(n) is the conjectural order of the torsion subgroup of the algebraic K-group `K_n(ℤ)`.
The entry says that `a(n)` is known for `n ≢ 0 (mod 4)`, that `a(0) = 1`, that `a(4) = 1`
(Rognes proved `K_4(ℤ) = 0`), and: "Otherwise the value of a(4i) = 1 is conjectural. Kurihara
observed that this follows from the Kummer-Vandiver conjecture (and in fact is equivalent with
it)." (M. Kurihara, Some remarks on conjectures about cyclotomic fields and K-groups of `ℤ`,
Compositio Math. 81 (1992), 223-236; C. Weibel, *The K-book*, Chapter VI.)

For `i ≥ 1` the group `K_{4i}(ℤ)` is finite (Borel), so the open part of the entry is the
conjecture that `K_{4i}(ℤ) = 0` for every `i ≥ 1`. Algebraic K-groups of rings are not available
in Mathlib, so `main` states the Kummer-Vandiver conjecture, which the entry names as equivalent:
for every prime `p`, the prime `p` does not divide the class number of the maximal real subfield
`ℚ(ζ_p + ζ_p⁻¹)` of the cyclotomic field `ℚ(ζ_p)`.

Formalization. `CyclotomicField p ℚ` is `ℚ(ζ_p)`. `NumberField.maximalRealSubfield K` is the
subfield of the elements `x` of `K` with `φ x` real for every complex embedding `φ`; for
`K = ℚ(ζ_p)` this is `ℚ(ζ_p + ζ_p⁻¹)`. `NumberField.classNumber` is the class number. For
`p = 2` the field is `ℚ`, whose class number is `1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_oeis_a345267

open NumberField

theorem main : ∀ p : ℕ, p.Prime →
    ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) := by
  sorry

end OMA.S_oeis_a345267
