import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R2

/-! The totient of an integer reconstructed from its prime support and cofactor. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_carmichael_R2.H1 := by
  intro s q hs hq hsupport
  let r := ∏ p ∈ s, p
  have hr : 0 < r := Finset.prod_pos fun p hp => (hs p hp).pos
  have hprimes : (q * r).primeFactors = s := by
    rw [Nat.primeFactors_mul hq.ne' hr.ne', Nat.primeFactors_prod hs,
      Finset.union_eq_right.mpr hsupport]
  change Nat.totient (q * r) = _
  rw [Nat.totient_eq_div_primeFactors_mul, hprimes]
  exact congrArg (fun v : ℕ => v * ∏ p ∈ s, (p - 1)) (Nat.mul_div_cancel q hr)
