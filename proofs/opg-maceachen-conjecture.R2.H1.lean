import OMAReductions.R_opg_maceachen_conjecture_R2

theorem OMA.solution : OMA.R_opg_maceachen_conjecture_R2.H1 := by
  intro p m q hp hqp hm hpos hfree
  by_cases hone : Nat.dist p m = 1
  · exact Or.inl hone
  right
  by_contra hcomposite
  let r := (Nat.dist p m).minFac
  have hr : r.Prime := Nat.minFac_prime hone
  have hd : r ∣ Nat.dist p m := Nat.minFac_dvd _
  have hlarge : q < r := by
    by_contra! hsmall
    have hrm : r ∣ m := dvd_trans (hr.dvd_primorial_iff.mpr hsmall) hm
    have hrp : r ∣ p := by
      rcases le_total p m with h | h
      · rw [Nat.dist_eq_sub_of_le h] at hd
        exact (Nat.dvd_sub_iff_right h hrm).mp hd
      · rw [Nat.dist_eq_sub_of_le_right h] at hd
        exact (Nat.dvd_sub_iff_left h hrm).mp hd
    exact (Nat.prime_def_lt'.mp hp).2 r hr.two_le (lt_of_le_of_lt hsmall hqp) hrp
  exact hfree r hr hlarge (Nat.minFac_sq_le_self hpos hcomposite) hd
