import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Order of the Galois group of a separable polynomial divides (deg f)!
Source: https://mathoverflow.net/questions/280826 (third comment on the question)

For any field `F` and separable polynomial `f : Polynomial F`, the order of the Galois
group `f.Gal` divides `f.natDegree.factorial`: `Nat.card f.Gal ∣ f.natDegree.factorial`.

Credit: @yhay81

This formalizes the remark in the third comment that the order of the Galois group
divides `n!`; it does not address the question's main problem on potential good
reduction of curves admitting a Belyi map.
-/

namespace OMA.S_mo_280826

theorem main :
    ∀ (F : Type) [Field F] (f : Polynomial F),
      f.Separable → Nat.card f.Gal ∣ f.natDegree.factorial := by
  sorry

end OMA.S_mo_280826
