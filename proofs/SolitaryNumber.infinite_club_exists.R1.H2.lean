import OMAReductions.R_SolitaryNumber_infinite_club_exists_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_SolitaryNumber_infinite_club_exists_R1.H2 := by
  intro a b hb hinf
  have hinj : Function.Injective (fun k : ℕ => b * k) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hb h
  refine (hinf.image hinj.injOn).mono ?_
  rintro m ⟨k, hk, rfl⟩
  change 0 < k ∧ ArithmeticFunction.sigma 1 (b * k) = a * k at hk
  change 0 < b * k ∧ ArithmeticFunction.sigma 1 (b * k) * b = a * (b * k)
  exact ⟨Nat.mul_pos hb hk.1, by rw [hk.2]; ac_rfl⟩
