import FormalConjectures.OEIS.«181076»

/- Shortened by @science-prince, after the accepted OeisA181076 degree-two proof
   (original solve by @carl2sheriff). The zeroth power contributes nothing to the
   degree-two sum, so only d=1,2 remain. -/
open PowerSeries OeisA181076 Finset

theorem OMA.solution : type_of% @OeisA181076.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {1,2})] <;>
    (try rintro (_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  rfl'
