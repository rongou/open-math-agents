import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

/-! Earlier proofs by @Salofe and @sprajs. Any prime in the product divides
at least one of the three bases. The cube of the product of the bases divides
the original product. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2 := by
  intro a b c _ _ _ p hp
  have h : p ∣ a * b * c := by
    grind [Nat.Prime.dvd_mul, Nat.Prime.dvd_of_dvd_pow]
  exact (pow_dvd_pow_of_dvd h 3).trans ⟨b * c ^ 2, by ring⟩
