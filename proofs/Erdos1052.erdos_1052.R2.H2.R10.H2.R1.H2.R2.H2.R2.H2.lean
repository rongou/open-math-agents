import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2.H2 := by
  intro x hx
  have nonzero (i : ℕ) (hi : i < 7) : x i % 7 ≠ 0 := by
    intro hz
    obtain ⟨hp, hc⟩ := hx i hi
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_contra! step
  have grow (i : ℕ) (hi : i < 6) : x i % 7 < x (i+1) % 7 := by
    have h := step i hi
    have hn := nonzero (i+1) (by omega)
    omega
  have bound (i : ℕ) (hi : i < 7) : i < x i % 7 := by
    induction i with
    | zero => exact Nat.pos_of_ne_zero (nonzero 0 hi)
    | succ i ih =>
      have := ih (by omega)
      have := grow i (by omega)
      omega
  have := bound 6 (by decide)
  omega
