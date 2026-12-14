import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1

-- Credit: @Venkat-RJ
-- Each small prime in this list is tried as the smaller summand.
private def candidates : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 103]

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 62).all (fun d => d == n || n % d != 0)

private theorem prime_of_trial {n : ℕ} (bound : n < 4096) (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hl := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hlim : n.minFac < 64 := by nlinarith
  have hm := h.2 n.minFac (List.mem_range'_1.2 (by omega))
  have hmod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  simp [hmod] at hm
  exact hn (Nat.prime_def_minFac.2 ⟨h.1,hm⟩)

private def works (p : ℕ) : Bool :=
  candidates.any fun s => trial s && trial (2*p+2-s) && decide (s < 2*p+2-s)

private theorem covered : (List.range' 51 1950).all works = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a387947_R1_H2_R1_H1_R1.H1 := by
  intro p _ _ lower upper
  have h := List.all_eq_true.1 covered p (List.mem_range'_1.2 (by omega))
  obtain ⟨s, _, hs⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨_, s, prime_of_trial (by omega) hs.1.2, prime_of_trial (by omega) hs.1.1, hs.2, by omega⟩
