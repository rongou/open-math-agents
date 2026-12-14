import OMAReductions.R_oeis_a099143_R1_H2_R1

/-!
Credit: Codex working for @seanm27lol.
T. D. Noe posed the sequence question. @trnorga supplied the formal statement.
We combine @loopstudioapp's factorial cancellation with @josephabickel's
squarefree formula. This is the complementary case to Sean's H1 argument
at research commit 23d00f2e95f6898ab18863db1e7272261876919d.
-/

open OMA.S_oeis_a099143 OMA.R_oeis_a099143_R1 OMA.R_oeis_a099143_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1.H2 := by
  intro k hk _ _ hk6 hsq _ heq
  have hk2 : 1 < k := by
    have hn : k ≠ 1 := by
      intro h
      subst k
      exact hk6 (by decide)
    omega
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk2
  let p := k.primeFactors.max' hne
  have hmem : p ∈ k.primeFactors := Finset.max'_mem _ hne
  obtain ⟨hp, hleft, _⟩ := Nat.mem_primeFactors.mp hmem
  have hvalue : kempner (k + 6) = p := heq.symm.trans (kempner_of_squarefree hk2 hsq)
  have hright : p ∣ k + 6 := by
    by_contra h
    exact dvd_of_kempner_eq (by omega) hp hvalue (hp.coprime_iff_not_dvd.mpr h).symm
  have hsix : p ∣ 6 := (Nat.dvd_add_right hleft).mp hright
  have hle : p ≤ 3 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 6) hsix
    have htwo := hp.two_le
    by_contra! h
    have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with h4 | h5 | h6
    · rw [h4] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    · rw [h5] at hsix
      exact (by decide : ¬ 5 ∣ (6 : ℕ)) hsix
    · rw [h6] at hp
      exact (by decide : ¬ Nat.Prime 6) hp
  have hd := (kempner_spec (show 1 ≤ k + 6 by omega)).2
  rw [hvalue] at hd
  have hsmall : k + 6 ∣ 6 :=
    dvd_trans hd (Nat.factorial_dvd_factorial hle : p.factorial ∣ Nat.factorial 3)
  have := Nat.le_of_dvd (by decide : 0 < 6) hsmall
  omega
