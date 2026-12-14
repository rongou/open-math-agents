import OMAStatements.S_oeis_a063956

-- Builds on the original proof by @ivillar and revisions by @lettucrisp,
-- @francescog91, and @idontlikefruit.
open OMA.S_oeis_a063956 Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a063956.main := by
  intro m n hm hn
  -- Extend each sum to the primes dividing the product. New summands vanish.
  have onProduct {d} (hd : d ∣ m * n) :
      a d = ∑ p ∈ (m * n).primeFactors, if d.factorization p = 1 then p else 0 := by
    refine sum_subset (primeFactors_mono hd (mul_ne_zero hm.ne' hn.ne')) fun p _ hp => ?_
    have hzero := Finsupp.notMem_support_iff.mp (by simpa using hp : p ∉ d.factorization.support)
    simp [hzero]
  have hmD := dvd_mul_right m n
  have hnD := dvd_mul_left n m
  rw [onProduct dvd_rfl, onProduct ((gcd_dvd_right _ _).trans hmD),
    onProduct ((gcd_dvd_left _ _).trans hnD), onProduct hnD, onProduct hmD]
  simp only [← sum_add_distrib]
  -- Products add prime exponents and gcds take their minimum.
  refine sum_congr rfl fun p _ => ?_
  simp [factorization_mul, factorization_gcd, hm.ne', hn.ne']
  split_ifs <;> omega
