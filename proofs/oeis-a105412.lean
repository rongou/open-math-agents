import OMAStatements.S_oeis_a105412

/-! At offset two the twin pairs must overlap. One member of the resulting
triple of odd primes is divisible by three. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105412.main) := by
  intro h
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨k, hk, hlarge⟩ := (h 2 (by decide)).exists_gt 3
  change (p k + 2).Prime ∧ (p (k+2) - 2).Prime at hk
  have residues (j : ℕ) (hj : 3 < j) : p j % 2 = 1 ∧ ¬ 3 ∣ p j := by
    have hp : (p j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    have hbig := hj.trans_le (mono.le_apply (x := j))
    exact ⟨hp.eq_two_or_odd.resolve_left (by omega),
      fun hd => Nat.not_prime_of_dvd_of_lt hd (by decide) hbig hp⟩
  have ha := residues k hlarge
  have hb := residues (k+1) (by omega)
  have hc := residues (k+2) (by omega)
  have hab : p k < p (k+1) := mono (by omega)
  have hbc : p (k+1) < p (k+2) := mono (by omega)
  have upper : p (k+1) ≤ p k + 2 := by
    by_contra! hgap
    have := Nat.le_nth_of_lt_nth_succ (k := k) hgap hk.1
    change p k + 2 ≤ p k at this
    omega
  have lower := Nat.le_nth_of_lt_nth_succ (k := k+1)
    (show p (k+2)-2 < p (k+2) by omega) hk.2
  change p (k+2)-2 ≤ p (k+1) at lower
  have h1 : p (k+1) = p k + 2 := by omega
  have h2 : p (k+2) = p k + 4 := by omega
  obtain ⟨_, hb3⟩ := hb
  obtain ⟨_, hc3⟩ := hc
  rw [h1] at hb3
  rw [h2] at hc3
  have hmod := Nat.mod_lt (p k) (by decide : 0 < 3)
  rcases ha with ⟨_, ha3⟩
  rcases (show p k % 3 = 0 ∨ p k % 3 = 1 ∨ p k % 3 = 2 by omega) with hz | hz | hz
  · exact ha3 (Nat.dvd_of_mod_eq_zero hz)
  · exact hb3 (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, hz]))
  · exact hc3 (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, hz]))
