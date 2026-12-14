import OMAReductions.R_oeis_a117825_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_oeis_a117825_R1.H1 := by
  intro h q hh hd hq hqh hqd
  let d := OMA.S_oeis_a117825.dist h
  change 1 < d at hd
  change q ∣ d at hqd
  let S : Set ℕ := {k | (h + k).Prime ∨ (k ≤ h ∧ (h - k).Prime)}
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes h
    exact ⟨p - h, Or.inl (by rwa [Nat.add_sub_of_le hp])⟩
  have hdmem : d ∈ S := Nat.sInf_mem hnonempty
  have least {k : ℕ} (hk : k ∈ S) : d ≤ k := Nat.sInf_le hk
  have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
  change (h + d).Prime ∨ (d ≤ h ∧ (h - d).Prime) at hdmem
  rcases hdmem with hp | ⟨hle, hp⟩
  · have heq := (hp.dvd_iff_eq hq.ne_one).mp (dvd_add hqh hqd)
    omega
  · have heq := (hp.dvd_iff_eq hq.ne_one).mp (Nat.dvd_sub hqh hqd)
    obtain ⟨p, hpprime, hdp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul d (by omega)
    by_cases hph : p ≤ h
    · have hpdist : h - p ∈ S := Or.inr ⟨by omega, by
        rwa [show h - (h - p) = p by omega]⟩
      have := least hpdist
      omega
    · have hpdist : p - h ∈ S := Or.inl (by rwa [Nat.add_sub_of_le (by omega : h ≤ p)])
      have := least hpdist
      have := hq.two_le
      omega
