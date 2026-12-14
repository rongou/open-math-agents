import OMAReductions.R_oeis_a062730_R1

/- A062730. Use the adjacent-coefficient identities from first proof #70016
and signed shortening #19617. If B is the middle entry and D its excess
over the first, then D (r-2i-2) = 2B. In a strictly increasing progression
D is nonzero. Cancelling D gives the square criterion and also identifies
the common difference as twice the middle term divided by the square root. -/
theorem OMA.solution : OMA.R_oeis_a062730_R1.H1 := by
  intro r i _ h c _ ap
  have a := Nat.choose_succ_right_eq r i
  have b := Nat.choose_succ_right_eq r (i+1)
  rw [← Int.isSquare_natCast_iff]
  refine ⟨(r : ℤ) - 2*i - 2, ?_⟩
  zify [(by omega : i ≤ r), (by omega : i+1 ≤ r)] at *
  have g : ((r.choose (i+1) : ℤ) - r.choose i) * (r-2*i-2) = 2 * r.choose (i+1) := by
    linear_combination a - b - (i+2 : ℤ)*ap
  apply mul_left_cancel₀ (sub_ne_zero.mpr c.ne')
  grobner
