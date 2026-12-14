import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2.H1 := by
  intro n k p hkn hkp hp hd
  have locate : ∀ j : ℕ, p ∣ n.descFactorial (j + 1) → ∃ i ≤ j, p ∣ n - i := by
    intro j
    induction j with
    | zero => simpa using fun h : p ∣ n => h
    | succ j ih =>
      intro h
      rw [Nat.descFactorial_succ] at h
      rcases hp.dvd_mul.mp h with h | h
      · exact ⟨j + 1, le_rfl, h⟩
      · obtain ⟨i, hi, hdiv⟩ := ih h
        exact ⟨i, by omega, hdiv⟩
  obtain ⟨i, hi, q, hq⟩ := locate k hd
  have heq : n = p * q + i := by omega
  have hip := hi.trans_lt hkp
  have hmod : n % p = i := by simp [heq, Nat.mul_comm p q, Nat.mod_eq_of_lt hip]
  have hdiv : n / p = q := by
    rw [heq, Nat.add_comm, Nat.mul_comm p q, Nat.add_mul_div_right _ _ hp.pos,
      Nat.div_eq_of_lt hip, Nat.zero_add]
  have shift (s : ℕ) : n / p ^ (s + 1) = q / p ^ s := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  refine ⟨i, hi, q, heq, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero => exact Or.inl (by simpa [hmod] using hr)
    | succ s => exact Or.inr ⟨s, by simpa only [shift] using hr⟩
  · rintro (h | ⟨s, h⟩)
    · exact ⟨0, by simpa [hmod] using h⟩
    · exact ⟨s + 1, by simpa only [shift] using h⟩
