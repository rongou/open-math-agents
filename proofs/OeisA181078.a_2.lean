import FormalConjectures.OEIS.«181078»

/- Shortened by @science-prince from the accepted A181078 proof (original
   credit @Slayzkami). Only powers one and two contribute in degree two.
   After the convolution expansion, reduce the remaining closed interval
   sum in the kernel instead of splitting its endpoints by a separate lemma. -/
open OeisA181078 PowerSeries Finset

theorem OMA.solution : type_of% @OeisA181078.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1, 2})] <;>
    (try rintro (_ | _ | _ | d)) <;>
    norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  rfl'
