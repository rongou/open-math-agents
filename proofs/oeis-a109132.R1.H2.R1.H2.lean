import OMAReductions.R_oeis_a109132_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R1.H2 := by
  intro n hn hp hchen
  have hprime := hchen.1.1
  have hw0 := @ZMod.wilsons_lemma (n+1) ⟨hp⟩
  rw [Nat.add_sub_cancel] at hw0
  have hd : n + 1 ∣ n.factorial + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod (n+1)) (n+1)]
    rw [Nat.cast_add, Nat.cast_one, hw0]
    ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h2 : 2 ≤ (k+2).factorial := by
    have := Nat.factorial_le (show 2 ≤ k + 2 by omega)
    simpa using this
  have hf : (k+3).factorial = (k+3) * (k+2).factorial := Nat.factorial_succ (k+2)
  rcases hprime.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · rw [hf] at h
    nlinarith
