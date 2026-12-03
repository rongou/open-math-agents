import OMAReductions.R_oeis_a250404_R1

namespace OMA.A250404

/- The only odd primes one more than a divisor of `2^32`. -/
lemma small_fermat_primes (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (h : p - 1 ∣ 2 ^ 32) : p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
  obtain ⟨j, hj, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hp' : p = 2 ^ j + 1 := by
    rw [← hpow, Nat.sub_add_cancel (Nat.one_le_of_lt hp.pos)]
  let factors : Fin 5 → ℕ := ![3, 5, 17, 257, 641]
  have hcheck : ∀ j : Fin 33, 2 ^ j.val + 1 = 2 ∨
      2 ^ j.val + 1 ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) ∨
      ∃ i : Fin 5, 1 < factors i ∧ factors i < 2 ^ j.val + 1 ∧ factors i ∣ 2 ^ j.val + 1 := by
    decide +kernel
  rw [hp'] at hp h₂ ⊢
  rcases hcheck ⟨j, by omega⟩ with h | h | ⟨i, hi, hilt, hid⟩
  · exact (h₂ h).elim
  · exact h
  · rcases (Nat.dvd_prime hp).mp hid with hone | hall
    · exact (ne_of_gt hi hone).elim
    · exact (ne_of_lt hilt hall).elim

lemma totient_squarefree {d : ℕ} (hd : d ≠ 0) (hsq : Squarefree d) :
    d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_prod_factorization hd]
  change (∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) * (p - 1)) = _
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp

end OMA.A250404

theorem OMA.solution : OMA.R_oeis_a250404_R1.H2 := by
  intro n hterm
  change OMA.S_oeis_a250404.IsTerm n at hterm
  obtain ⟨hn, hsets⟩ := hterm
  by_contra! hlarge
  have hφ : n.totient ∣ n + 1 := by
    have hm : n.totient ∈ n.divisors.image Nat.totient :=
      Finset.mem_image.mpr ⟨n, Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩, rfl⟩
    rw [hsets] at hm
    exact (Nat.mem_properDivisors.mp hm).1
  have hod : ¬ 2 ∣ n := by
    intro hn₂
    have hcon := (even_iff_two_dvd.mp (Nat.totient_even (n := n) (by omega))).trans hφ
    have hone : 2 ∣ 1 := (Nat.dvd_add_iff_right (n := 1) hn₂).mpr hcon
    norm_num at hone
  have hsuc : 2 ∣ n + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hod ⊢
    omega
  have hsq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
    have hpφ : p ∣ (p * p).totient := by
      rw [← pow_two, Nat.totient_prime_pow_succ hp 1, pow_one]
      exact dvd_mul_right _ _
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (n := 1) hpn).mpr
      (hpφ.trans ((Nat.totient_dvd_of_dvd hpp).trans hφ))
    exact hp.not_dvd_one hone
  have hfind (a : ℕ) (ha : a ∣ n + 1) (hlt : a < n + 1) :
      ∃ d, d ∣ n ∧ d.totient = a := by
    have hm : a ∈ (n + 1).properDivisors := Nat.mem_properDivisors.mpr ⟨ha, hlt⟩
    rw [← hsets] at hm
    obtain ⟨d, hd, hda⟩ := Finset.mem_image.mp hm
    exact ⟨d, (Nat.mem_divisors.mp hd).1, hda⟩
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (n := n + 1) (by omega)
  have hprime (p : ℕ) (hp : p.Prime) (hpd : p ∣ n + 1) : p = 2 := by
    by_contra hne
    have hlt : p < n + 1 := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpd) ?_
      intro heq
      exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (heq ▸ hsuc)).symm
    obtain ⟨d, hd, hda⟩ := hfind p hpd hlt
    have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
    have hdgt : 2 < d := lt_of_lt_of_le hpgt (hda ▸ Nat.totient_le d)
    have hp₂ : 2 ∣ p := hda ▸ even_iff_two_dvd.mp (Nat.totient_even hdgt)
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp₂).symm
  obtain ⟨e, he⟩ : ∃ e : ℕ, n + 1 = 2 ^ e := ⟨_, hpow (fun {_} hp hd => hprime _ hp hd)⟩
  have hegt : 32 < e := by
    by_contra! hle
    have hbound := Nat.pow_le_pow_right (n := 2) (by decide) hle
    rw [← he] at hbound
    norm_num at hbound
    omega
  have h32d : 2 ^ 32 ∣ n + 1 := he ▸ Nat.pow_dvd_pow 2 (by omega : 32 ≤ e)
  have h32l : 2 ^ 32 < n + 1 := by norm_num; omega
  obtain ⟨d, hd, hda⟩ := hfind (2 ^ 32) h32d h32l
  have hdz : d ≠ 0 := by intro hz; subst d; simp at hd; omega
  have hsub : d.primeFactors ⊆ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp₂ : p ≠ 2 := by intro h; subst p; exact hod (hpd.trans hd)
    apply OMA.A250404.small_fermat_primes p hpp hp₂
    rw [← Nat.totient_prime hpp, ← hda]
    exact Nat.totient_dvd_of_dvd hpd
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p - 1) hsub
  rw [← OMA.A250404.totient_squarefree hdz (Squarefree.squarefree_of_dvd hd hsq), hda] at hprod
  have hcalc : (∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), (p - 1)) = 2 ^ 31 := by
    decide +kernel
  rw [hcalc] at hprod
  exact (by decide : ¬ (2 ^ 32 : ℕ) ∣ 2 ^ 31) hprod
