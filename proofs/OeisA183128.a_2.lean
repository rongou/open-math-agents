import FormalConjectures.OEIS.«183128»

open PowerSeries OeisA183128 Finset

theorem OMA.solution : type_of% @OeisA183128.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2})] <;>
    (try rintro (_|_|_|_)) <;> simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  decide +kernel
