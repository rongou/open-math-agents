import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1
-- Every odd part of a factor of `2 ^ n * ∏ p ∈ W, p` is a product of a subset of the odd primes
-- dividing that number, the two subsets are disjoint, together they are all of `W`, and the
-- powers of two add up to `n`.
-- Credit: @MBimrose

namespace E1052Split

/-- A divisor of a product of primes over a finset is itself the product of the primes over a
sub-finset. -/
theorem dvd_prod_prime_subset (U : Finset ℕ) :
    ∀ z : ℕ, (∀ p ∈ U, p.Prime) → z ∣ ∏ p ∈ U, p →
      ∃ V : Finset ℕ, V ⊆ U ∧ z = ∏ p ∈ V, p := by
  induction U using Finset.induction with
  | empty =>
      intro z _ hz
      exact ⟨∅, by simp, by simpa using Nat.dvd_one.mp hz⟩
  | insert a s ha ih =>
      intro z hprime hz
      rw [Finset.prod_insert ha] at hz
      have hap : a.Prime := hprime a (Finset.mem_insert_self a s)
      by_cases hd : a ∣ z
      · obtain ⟨z', rfl⟩ : ∃ z', z = a * z' := ⟨z / a, (Nat.mul_div_cancel' hd).symm⟩
        have hz' : z' ∣ ∏ p ∈ s, p := (Nat.mul_dvd_mul_iff_left hap.pos).mp hz
        obtain ⟨V, hV, hzV⟩ := ih z' (fun p hp => hprime p (Finset.mem_insert_of_mem hp)) hz'
        refine ⟨insert a V, ?_, ?_⟩
        · exact Finset.insert_subset (Finset.mem_insert_self a s) (hV.trans (Finset.subset_insert a s))
        · rw [Finset.prod_insert (fun h => ha (hV h)), hzV]
      · have hcop : Nat.Coprime a z := (hap.coprime_iff_not_dvd).mpr hd
        have hdiv : z ∣ ∏ p ∈ s, p :=
          hcop.symm.dvd_of_dvd_mul_left (mul_comm a (∏ p ∈ s, p) ▸ hz)
        obtain ⟨V, hV, hzV⟩ := ih z (fun p hp => hprime p (Finset.mem_insert_of_mem hp)) hdiv
        exact ⟨V, hV.trans (Finset.subset_insert a s), hzV⟩

/-- A prime dividing a product of primes over a finset is one of the members. -/
theorem prime_mem_of_dvd_prod (U : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    (∀ q ∈ U, q.Prime) → p ∣ ∏ q ∈ U, q → p ∈ U := by
  induction U using Finset.induction with
  | empty =>
      intro _ h
      exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
      intro hU h
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hp (hU a (Finset.mem_insert_self a s))).mp h']
        exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih (fun q hq => hU q (Finset.mem_insert_of_mem hq)) h')

/-- A product of odd primes is odd. -/
theorem odd_prod_of_ne_two (U : Finset ℕ) :
    (∀ p ∈ U, p ≠ 2) → (∀ p ∈ U, p.Prime) → Odd (∏ p ∈ U, p) := by
  induction U using Finset.induction with
  | empty => intro _ _; simp
  | insert a s ha ih =>
      intro h2 hpr
      rw [Finset.prod_insert ha]
      exact ((hpr a (Finset.mem_insert_self a s)).odd_of_ne_two
        (h2 a (Finset.mem_insert_self a s))).mul
        (ih (fun p hp => h2 p (Finset.mem_insert_of_mem hp))
          (fun p hp => hpr p (Finset.mem_insert_of_mem hp)))

end E1052Split

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro A B n W hW hAB
  have hWne : ∏ p ∈ W, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hW p hp).1.ne_zero
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hAB
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hWne hAB.symm
  have hB : B ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hAB
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hWne hAB.symm
  obtain ⟨bA, mA, hmodd, hAm⟩ := Nat.exists_eq_two_pow_mul_odd hA
  obtain ⟨bB, mB, hmodd', hBm⟩ := Nat.exists_eq_two_pow_mul_odd hB
  rw [hAm, hBm] at hAB
  -- the odd parts multiply to a divisor of the odd product `∏ p ∈ W, p`
  have heq : 2 ^ (bA + bB) * (mA * mB) = 2 ^ n * ∏ p ∈ W, p := by
    rw [pow_add]
    calc 2 ^ bA * 2 ^ bB * (mA * mB) = 2 ^ bA * mA * (2 ^ bB * mB) := by ring
      _ = 2 ^ n * ∏ p ∈ W, p := hAB
  have hcop : Nat.Coprime (mA * mB) (2 ^ n) :=
    (hmodd.mul hmodd').coprime_two_right.pow_right n
  have hdvd : mA * mB ∣ 2 ^ n * ∏ p ∈ W, p := heq ▸ ⟨2 ^ (bA + bB), by ring⟩
  have hmAB : mA * mB ∣ ∏ p ∈ W, p :=
    hcop.dvd_of_dvd_mul_left (mul_comm (2 ^ n) (∏ p ∈ W, p) ▸ hdvd)
  obtain ⟨V, hVW, hmV⟩ :=
    E1052Split.dvd_prod_prime_subset W (mA * mB) (fun p hp => (hW p hp).1) hmAB
  have h2V : 2 ^ (bA + bB) * ∏ p ∈ V, p = 2 ^ n * ∏ p ∈ W, p := by
    rw [← hmV]
    exact heq
  have hVne : ∏ p ∈ V, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hW p (hVW hp)).1.ne_zero
  have hcopV : Nat.Coprime (∏ p ∈ V, p) (2 ^ n) :=
    (E1052Split.odd_prod_of_ne_two V (fun p hp => (hW p (hVW hp)).2)
      (fun p hp => (hW p (hVW hp)).1)).coprime_two_right.pow_right n
  have hcopW : Nat.Coprime (∏ p ∈ W, p) (2 ^ (bA + bB)) :=
    (E1052Split.odd_prod_of_ne_two W (fun p hp => (hW p hp).2)
      (fun p hp => (hW p hp).1)).coprime_two_right.pow_right (bA + bB)
  -- the odd parts use exactly the odd primes of `W`
  have hVdvdW : ∏ p ∈ V, p ∣ ∏ p ∈ W, p :=
    hcopV.dvd_of_dvd_mul_left ⟨2 ^ (bA + bB), by
      rw [mul_comm (∏ p ∈ V, p) (2 ^ (bA + bB))]
      exact h2V.symm⟩
  have hWdvV : ∏ p ∈ W, p ∣ ∏ p ∈ V, p :=
    hcopW.dvd_of_dvd_mul_left ⟨2 ^ n, by
      rw [mul_comm (∏ p ∈ W, p) (2 ^ n)]
      exact h2V⟩
  have hWV : ∏ p ∈ V, p = ∏ p ∈ W, p := Nat.dvd_antisymm hVdvdW hWdvV
  have hVeq : V = W := by
    refine Finset.ext fun p => ⟨fun hp => hVW hp, fun hp => ?_⟩
    have hmem : p ∣ ∏ q ∈ W, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    rw [← hWV] at hmem
    exact E1052Split.prime_mem_of_dvd_prod V p (hW p hp).1
      (fun q hq => (hW q (hVW hq)).1) hmem
  have hbn : bA + bB = n := by
    have h : 2 ^ (bA + bB) * ∏ p ∈ W, p = 2 ^ n * ∏ p ∈ W, p := by
      simpa [hWV] using h2V
    exact Nat.pow_right_injective (a := 2) le_rfl (mul_right_cancel₀ hWne h)
  -- split the odd part of `A`
  have hmAdvd : mA ∣ ∏ p ∈ V, p := ⟨mB, hmV.symm⟩
  obtain ⟨X, hXV, hmX⟩ :=
    E1052Split.dvd_prod_prime_subset V mA (fun p hp => (hW p (hVW hp)).1) hmAdvd
  have hmAne : mA ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hmV
    exact hVne hmV.symm
  have hmB' : mB = ∏ p ∈ V \ X, p := by
    have hsd := Finset.prod_sdiff (f := fun p : ℕ => p) hXV
    rw [← hmX, ← hmV] at hsd
    rw [mul_comm mA mB] at hsd
    exact (mul_right_cancel₀ hmAne hsd).symm
  refine ⟨bA, bB, X, V \ X, hbn, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx
  · rw [← hVeq, Finset.union_sdiff_of_subset hXV]
  · rw [hAm, hmX]
  · rw [hBm, hmB']
