import OMAReductions.R_arxiv_2107_03197_R2_H1_R1

-- Credit: @longvvy

/-! Fermat's infinite descent proving no nontrivial positive integer solutions to
`u^2 + h^2 = s^2` and `8*h^2 + s^2 = v^2` with `Odd s` and `Nat.Coprime h s`. -/

namespace OMA.Proofs.Arxiv2107_03197_R2_H1_R1_H1

private lemma coprime_mul_eq_sq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ 2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ a = x ^ 2 ∧ b = y ^ 2 := by
  induction c using Nat.strong_induction_on generalizing a b with
  | _ c ih =>
    by_cases ha1 : a = 1
    · refine ⟨1, c, by omega, ?_, by simp, by simp [ha1], ?_⟩
      · by_contra hc0
        have : c = 0 := by omega
        subst this
        nlinarith
      · simp [ha1] at heq
        exact heq
    · obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
      have hpc : p ∣ c := hp.dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_left hpa b)
      have hnpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      obtain ⟨c', rfl⟩ := hpc
      have hp2 : p ^ 2 ∣ a * b := by
        rw [heq]
        exact ⟨c' ^ 2, by ring⟩
      have hcop_pb : Nat.Coprime (p ^ 2) b :=
        (hp.coprime_iff_not_dvd.mpr hnpb).pow_left 2
      have hp2a : p ^ 2 ∣ a := hcop_pb.dvd_of_dvd_mul_right hp2
      obtain ⟨a', rfl⟩ := hp2a
      have ha'pos : 0 < a' := by
        by_contra h0
        have : a' = 0 := by omega
        subst this
        simp at ha
      have hcop' : Nat.Coprime a' b :=
        hcop.coprime_dvd_left (dvd_mul_left a' (p ^ 2))
      have heq' : a' * b = c' ^ 2 := by
        have hmul : p ^ 2 * (a' * b) = p ^ 2 * c' ^ 2 := by
          calc p ^ 2 * (a' * b) = p ^ 2 * a' * b := by ring
            _ = (p * c') ^ 2 := heq
            _ = p ^ 2 * c' ^ 2 := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hmul
      have hc'lt : c' < p * c' := by
        have hc'pos : 0 < c' := by
          by_contra h0
          have : c' = 0 := by omega
          subst this
          simp at heq'
          nlinarith
        exact lt_mul_of_one_lt_left hc'pos hp.one_lt
      obtain ⟨x, y, hx, hy, hxy, rfl, rfl⟩ := ih c' hc'lt ha'pos hb hcop' heq'
      have hpx_cop : Nat.Coprime (p * x) y := by
        refine Nat.Coprime.mul_left ?_ hxy
        exact hp.coprime_iff_not_dvd.mpr fun hpy =>
          hnpb (dvd_trans hpy (dvd_pow_self y (by decide)))
      exact ⟨p * x, y, mul_pos hp.pos hx, hy, hpx_cop, by ring, rfl⟩

private lemma coprime_mul_eq_prime_mul_sq {k a b c : ℕ} (hk : k.Prime)
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (heq : a * b = k * c ^ 2) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ a = k * x ^ 2 ∧ b = y ^ 2) ∨
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ a = x ^ 2 ∧ b = k * y ^ 2) := by
  have hdvd : k ∣ a * b := heq ▸ dvd_mul_right k (c ^ 2)
  rcases hk.dvd_mul.mp hdvd with hka | hkb
  · obtain ⟨a', rfl⟩ := hka
    have ha'pos : 0 < a' := Nat.pos_of_ne_zero fun h => by subst h; simp at ha
    have hcop' : Nat.Coprime a' b := hcop.coprime_dvd_left (dvd_mul_left a' k)
    have heq' : a' * b = c ^ 2 := mul_left_cancel₀ hk.ne_zero (by simpa [mul_assoc] using heq)
    obtain ⟨x, y, hx, hy, hxy, rfl, rfl⟩ := coprime_mul_eq_sq ha'pos hb hcop' heq'
    exact Or.inl ⟨x, y, hx, hy, hxy, rfl, rfl⟩
  · obtain ⟨b', rfl⟩ := hkb
    have hb'pos : 0 < b' := Nat.pos_of_ne_zero fun h => by subst h; simp at hb
    have hcop' : Nat.Coprime a b' := hcop.coprime_dvd_right (dvd_mul_left b' k)
    have heq' : a * b' = c ^ 2 := mul_left_cancel₀ hk.ne_zero (by
      calc k * (a * b') = a * (k * b') := by ring
        _ = k * c ^ 2 := heq)
    obtain ⟨x, y, hx, hy, hxy, rfl, rfl⟩ := coprime_mul_eq_sq ha hb'pos hcop' heq'
    exact Or.inr ⟨x, y, hx, hy, hxy, rfl, rfl⟩

private lemma sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt n (by decide : 0 < 8)
  rw [pow_two, Nat.mul_mod]
  interval_cases (n % 8) <;> decide

private lemma odd_sq_mod_eight {n : ℕ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
  have h := Nat.mod_lt n (by decide : 0 < 8)
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [pow_two, Nat.mul_mod]
  interval_cases h8 : n % 8 <;> omega

private lemma sub_mod8 (u v : ℕ) (hvu : v ≤ u) : (u - v) % 8 = (8 + u % 8 - v % 8) % 8 := by omega

private lemma coprime_sq_add_sq_of_coprime {x y : ℕ} (hcop : Nat.Coprime x y) :
    Nat.Coprime x (x ^ 2 + y ^ 2) := by
  refine Nat.coprime_of_dvd fun p hp hpx hps => ?_
  have hpy2 : p ∣ y ^ 2 := (Nat.dvd_add_right (dvd_trans hpx (dvd_pow_self x (by decide)))).mp hps
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpy2))

private lemma step36 (p q A B : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hA_pos : 0 < A) (hB_pos : 0 < B) (hq_odd : Odd q) (hpq_cop : Nat.Coprime p q)
    (hA_eq : q ^ 2 - p ^ 2 = A ^ 2) (hB_eq : q ^ 2 - 4 * p ^ 2 = B ^ 2) :
    ∃ x y s1 v1 : ℕ, 0 < x ∧ 0 < y ∧ x < p ∧ Odd s1 ∧ Nat.Coprime x s1 ∧
      y ^ 2 + x ^ 2 = s1 ^ 2 ∧ 8 * x ^ 2 + s1 ^ 2 = v1 ^ 2 := by
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
  have h4p2q2 : 4 * p ^ 2 < q ^ 2 := by omega
  have hp2q2 : p ^ 2 < q ^ 2 := by omega
  have hp_even : Even p := by
    rcases Nat.even_or_odd p with he | ho
    · exact he
    · exfalso
      have hq8 := odd_sq_mod_eight hq_odd
      have hp8 := odd_sq_mod_eight ho
      have hB8 := sq_mod_eight B
      have hBm : (q ^ 2 - 4 * p ^ 2) % 8 = B ^ 2 % 8 := congrArg (· % 8) hB_eq
      rw [sub_mod8 _ _ h4p2q2.le] at hBm
      rcases hB8 with hB0 | hB1 | hB4 <;> omega
  obtain ⟨p', hp'⟩ := hp_even
  have hp_eq : p = 2 * p' := by omega
  have hp'_pos : 0 < p' := by omega
  have hB_lt_q : B < q := by
    by_contra hle
    have hq2B2 : q ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    have hp2pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
    omega
  have hB_odd : Odd B := by
    rw [Nat.odd_iff]
    have hq2 := Nat.odd_iff.mp hq_odd
    have hBm : B ^ 2 % 2 = (q ^ 2 - 4 * p ^ 2) % 2 := congrArg (· % 2) hB_eq.symm
    have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    have h1B := hsq2 B
    have h1q := hsq2 q
    omega
  have hqB_even : 2 ∣ q - B ∧ 2 ∣ q + B := by
    have h1' := Nat.odd_iff.mp hq_odd
    have h2' := Nat.odd_iff.mp hB_odd
    omega
  let γ := (q - B) / 2
  let δ := (q + B) / 2
  have hγδ_eq : 2 * γ = q - B ∧ 2 * δ = q + B := ⟨Nat.mul_div_cancel' hqB_even.1, Nat.mul_div_cancel' hqB_even.2⟩
  have hγ_pos : 0 < γ := by omega
  have hδ_pos : 0 < δ := by omega
  have hγδ_mul : γ * δ = (2 * p') ^ 2 := by
    have hB2q2 : B ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hB_lt_q.le 2
    have : 4 * (γ * δ) = 4 * (2 * p') ^ 2 := by
      calc 4 * (γ * δ) = (2 * γ) * (2 * δ) := by ring
        _ = (q - B) * (q + B) := by rw [hγδ_eq.1, hγδ_eq.2]
        _ = q ^ 2 - B ^ 2 := by zify [hB_lt_q.le, hB2q2]; ring
        _ = 4 * p ^ 2 := by omega
        _ = 4 * (2 * p') ^ 2 := by rw [hp_eq]
    omega
  have hγδ_cop : Nat.Coprime γ δ := by
    refine Nat.coprime_of_dvd fun t ht htγ htδ => ?_
    have htq : t ∣ q := by
      have : q = γ + δ := by omega
      rw [this]; exact Nat.dvd_add htγ htδ
    have ht2p' : t ∣ 2 * p' := ht.dvd_of_dvd_pow (hγδ_mul ▸ dvd_mul_of_dvd_left htγ δ)
    rw [← hp_eq] at ht2p'
    exact ht.not_dvd_one (hpq_cop ▸ Nat.dvd_gcd ht2p' htq)
  obtain ⟨m, n, hm_pos, hn_pos, hmn_cop, hγ_eq, hδ_eq⟩ := coprime_mul_eq_sq hγ_pos hδ_pos hγδ_cop hγδ_mul
  have hmn_prod : m * n = 2 * p' := by
    have hsq : (m * n) ^ 2 = (2 * p') ^ 2 := by
      calc (m * n) ^ 2 = m ^ 2 * n ^ 2 := by ring
        _ = γ * δ := by rw [hγ_eq, hδ_eq]
        _ = (2 * p') ^ 2 := hγδ_mul
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have hrs : ∃ r s' : ℕ, 0 < r ∧ 0 < s' ∧ Odd s' ∧ Nat.Coprime r s' ∧
      p' = r * s' ∧ q = s' ^ 2 + 4 * r ^ 2 := by
    have hm_or_n : 2 ∣ m ∨ 2 ∣ n := Nat.prime_two.dvd_mul.mp (hmn_prod ▸ dvd_mul_right 2 p')
    rcases hm_or_n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr_pos : 0 < r := by omega
      have hn_odd : Odd n := by
        by_contra hev
        have h2n : 2 ∣ n := (Nat.not_odd_iff_even.mp hev).two_dvd
        exact Nat.prime_two.not_dvd_one (hmn_cop ▸ Nat.dvd_gcd (hr ▸ dvd_mul_right 2 r) h2n)
      have hrs_cop : Nat.Coprime r n := hmn_cop.coprime_dvd_left (hr ▸ dvd_mul_left r 2)
      have hp'_eq : p' = r * n := by
        have : 2 * p' = 2 * (r * n) := by rw [← hmn_prod, hr]; ring
        omega
      have hq_eq : q = n ^ 2 + 4 * r ^ 2 := by
        have : q = γ + δ := by omega
        rw [this, hγ_eq, hδ_eq, hr]
        ring
      exact ⟨r, n, hr_pos, hn_pos, hn_odd, hrs_cop, hp'_eq, hq_eq⟩
    · have hr_pos : 0 < r := by omega
      have hm_odd : Odd m := by
        by_contra hev
        have h2m : 2 ∣ m := (Nat.not_odd_iff_even.mp hev).two_dvd
        exact Nat.prime_two.not_dvd_one (hmn_cop ▸ Nat.dvd_gcd h2m (hr ▸ dvd_mul_right 2 r))
      have hrs_cop : Nat.Coprime r m := (hmn_cop.coprime_dvd_right (hr ▸ dvd_mul_left r 2)).symm
      have hp'_eq : p' = r * m := by
        have : 2 * p' = 2 * (r * m) := by rw [← hmn_prod, hr]; ring
        omega
      have hq_eq : q = m ^ 2 + 4 * r ^ 2 := by
        have : q = γ + δ := by omega
        rw [this, hγ_eq, hδ_eq, hr]
        ring
      exact ⟨r, m, hr_pos, hm_pos, hm_odd, hrs_cop, hp'_eq, hq_eq⟩
  obtain ⟨r, s', hr_pos, hs'_pos, hs'_odd, hrs_cop, hp'_eq, hq_eq⟩ := hrs
  have hA_sq : A ^ 2 = (s' ^ 2 + 2 * r ^ 2) ^ 2 + 12 * r ^ 4 := by
    have h1e : A ^ 2 + p ^ 2 = q ^ 2 := by omega
    rw [hp_eq, hp'_eq, hq_eq] at h1e
    linarith only [h1e]
  have hA_gt : s' ^ 2 + 2 * r ^ 2 < A := by
    by_contra hle
    have : A ^ 2 ≤ (s' ^ 2 + 2 * r ^ 2) ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    rw [hA_sq] at this
    have hr4pos : 0 < r ^ 4 := pow_pos hr_pos 4
    omega
  have hA_odd : Odd A := by
    rw [Nat.odd_iff]
    have hs'2 := Nat.odd_iff.mp hs'_odd
    have hmod := congrArg (· % 2) hA_sq
    have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    have h1A := hsq2 A
    have h1S := hsq2 (s' ^ 2 + 2 * r ^ 2)
    have h1s' := hsq2 s'
    have : ((s' ^ 2 + 2 * r ^ 2) ^ 2 + 12 * r ^ 4) % 2 = (s' ^ 2 + 2 * r ^ 2) % 2 := by
      rw [Nat.add_mod, h1S, Nat.mul_mod]; omega
    omega
  have hS_odd : Odd (s' ^ 2 + 2 * r ^ 2) := by
    rw [Nat.odd_iff]
    have hs'2 := Nat.odd_iff.mp hs'_odd
    have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    have h1s' := hsq2 s'
    omega
  have hAS_even : 2 ∣ A - (s' ^ 2 + 2 * r ^ 2) ∧ 2 ∣ A + (s' ^ 2 + 2 * r ^ 2) := by
    have h1' := Nat.odd_iff.mp hA_odd
    have h2' := Nat.odd_iff.mp hS_odd
    omega
  let μ := (A - (s' ^ 2 + 2 * r ^ 2)) / 2
  let ν := (A + (s' ^ 2 + 2 * r ^ 2)) / 2
  have hμν_eq : 2 * μ = A - (s' ^ 2 + 2 * r ^ 2) ∧ 2 * ν = A + (s' ^ 2 + 2 * r ^ 2) :=
    ⟨Nat.mul_div_cancel' hAS_even.1, Nat.mul_div_cancel' hAS_even.2⟩
  have hμ_pos : 0 < μ := by omega
  have hν_pos : 0 < ν := by omega
  have hμν_mul : μ * ν = 3 * (r ^ 2) ^ 2 := by
    have hS2A2 : (s' ^ 2 + 2 * r ^ 2) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hA_gt.le 2
    have : 4 * (μ * ν) = 4 * (3 * (r ^ 2) ^ 2) := by
      calc 4 * (μ * ν) = (2 * μ) * (2 * ν) := by ring
        _ = (A - (s' ^ 2 + 2 * r ^ 2)) * (A + (s' ^ 2 + 2 * r ^ 2)) := by rw [hμν_eq.1, hμν_eq.2]
        _ = A ^ 2 - (s' ^ 2 + 2 * r ^ 2) ^ 2 := by zify [hA_gt.le, hS2A2]; ring
        _ = 12 * r ^ 4 := by omega
        _ = 4 * (3 * (r ^ 2) ^ 2) := by ring
    omega
  have hμν_cop : Nat.Coprime μ ν := by
    refine Nat.coprime_of_dvd fun t ht htμ htν => ?_
    have htS : t ∣ s' ^ 2 + 2 * r ^ 2 := by
      have : s' ^ 2 + 2 * r ^ 2 = ν - μ := by omega
      rw [this]; exact Nat.dvd_sub htν htμ
    have ht3r : t ∣ 3 * (r ^ 2) ^ 2 := hμν_mul ▸ dvd_mul_of_dvd_left htμ ν
    rcases ht.dvd_mul.mp ht3r with ht3 | htr4
    · have : t = 3 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp ht3
      subst this
      have h9 : 9 ∣ 3 * (r ^ 2) ^ 2 := by
        have : 3 * 3 ∣ μ * ν := mul_dvd_mul htμ htν
        simpa [hμν_mul] using this
      have h3r4 : 3 ∣ (r ^ 2) ^ 2 := by obtain ⟨k, hk⟩ := h9; exact ⟨k, by omega⟩
      have h3r : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (Nat.prime_three.dvd_of_dvd_pow h3r4)
      have h3s'2 : 3 ∣ s' ^ 2 := by
        have : s' ^ 2 = (s' ^ 2 + 2 * r ^ 2) - 2 * r ^ 2 := by omega
        rw [this]; exact Nat.dvd_sub htS (dvd_mul_of_dvd_right (dvd_trans h3r (dvd_pow_self r (by decide))) 2)
      exact Nat.prime_three.not_dvd_one (hrs_cop ▸ Nat.dvd_gcd h3r (Nat.prime_three.dvd_of_dvd_pow h3s'2))
    · have htr : t ∣ r := ht.dvd_of_dvd_pow (ht.dvd_of_dvd_pow htr4)
      have hts'2 : t ∣ s' ^ 2 := by
        have : s' ^ 2 = (s' ^ 2 + 2 * r ^ 2) - 2 * r ^ 2 := by omega
        rw [this]; exact Nat.dvd_sub htS (dvd_mul_of_dvd_right (dvd_trans htr (dvd_pow_self r (by decide))) 2)
      exact ht.not_dvd_one (hrs_cop ▸ Nat.dvd_gcd htr (ht.dvd_of_dvd_pow hts'2))
  have hS_sub : s' ^ 2 + 2 * r ^ 2 = ν - μ := by
    have hAle : s' ^ 2 + 2 * r ^ 2 ≤ A := hA_gt.le
    have hμle : μ ≤ ν := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      rw [hμν_eq.1, hμν_eq.2]; omega
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_sub_left_distrib, hμν_eq.2, hμν_eq.1]
    omega
  have hab : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ r = a * b ∧
      s' ^ 2 + 2 * a ^ 2 * b ^ 2 = b ^ 4 - 3 * a ^ 4 := by
    rcases coprime_mul_eq_prime_mul_sq Nat.prime_three hμ_pos hν_pos hμν_cop hμν_mul with
      ⟨a, b, ha, hb, hab_cop, hμ_eq, hν_eq⟩ | ⟨b, a, hb, ha, hba_cop, hμ_eq, hν_eq⟩
    · have hr2 : r ^ 2 = a * b := by
        have hsq : (r ^ 2) ^ 2 = (a * b) ^ 2 := by
          have : 3 * (r ^ 2) ^ 2 = 3 * (a * b) ^ 2 := by rw [← hμν_mul, hμ_eq, hν_eq]; ring
          omega
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have hS_eq' : s' ^ 2 + 2 * (a * b) = b ^ 2 - 3 * a ^ 2 := by
        have h1' := hS_sub
        rw [hr2, hν_eq, hμ_eq] at h1'
        exact h1'
      obtain ⟨a', b', ha', hb', hab'_cop, rfl, rfl⟩ := coprime_mul_eq_sq ha hb hab_cop hr2.symm
      have hr_eq : r = a' * b' := by
        have hsq : r ^ 2 = (a' * b') ^ 2 := by
          calc r ^ 2 = a' ^ 2 * b' ^ 2 := hr2
            _ = (a' * b') ^ 2 := by ring
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have heq_sub : s' ^ 2 + 2 * a' ^ 2 * b' ^ 2 = b' ^ 4 - 3 * a' ^ 4 := by
        have h4a : (a' ^ 2) ^ 2 = a' ^ 4 := by ring
        have h4b : (b' ^ 2) ^ 2 = b' ^ 4 := by ring
        have h2ab : 2 * (a' ^ 2 * b' ^ 2) = 2 * a' ^ 2 * b' ^ 2 := by ring
        rw [h4a, h4b, h2ab] at hS_eq'
        exact hS_eq'
      exact ⟨a', b', ha', hb', hab'_cop, hr_eq, heq_sub⟩
    · exfalso
      have hr2 : r ^ 2 = a * b := by
        have hsq : (r ^ 2) ^ 2 = (a * b) ^ 2 := by
          have : 3 * (r ^ 2) ^ 2 = 3 * (a * b) ^ 2 := by rw [← hμν_mul, hμ_eq, hν_eq]; ring
          omega
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have hS_eq' : s' ^ 2 + 2 * (a * b) = 3 * a ^ 2 - b ^ 2 := by
        have h1' := hS_sub
        rw [hr2, hν_eq, hμ_eq] at h1'
        exact h1'
      obtain ⟨a', b', ha', hb', hab'_cop, rfl, rfl⟩ := coprime_mul_eq_sq ha hb hba_cop.symm hr2.symm
      have heq_sub : s' ^ 2 + 2 * a' ^ 2 * b' ^ 2 = 3 * a' ^ 4 - b' ^ 4 := by
        have h4a : (a' ^ 2) ^ 2 = a' ^ 4 := by ring
        have h4b : (b' ^ 2) ^ 2 = b' ^ 4 := by ring
        have h2ab : 2 * (a' ^ 2 * b' ^ 2) = 2 * a' ^ 2 * b' ^ 2 := by ring
        rw [h4a, h4b, h2ab] at hS_eq'
        exact hS_eq'
      have hs'8 := odd_sq_mod_eight hs'_odd
      have hlt3 : b' ^ 4 ≤ 3 * a' ^ 4 := by
        by_contra hgt
        have h0 : 3 * a' ^ 4 - b' ^ 4 = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0] at heq_sub
        have hs'2pos : 0 < s' ^ 2 := sq_pos_of_ne_zero hs'_odd.pos.ne'
        omega
      have hmod : (s' ^ 2 + 2 * a' ^ 2 * b' ^ 2) % 8 = (3 * a' ^ 4 - b' ^ 4) % 8 :=
        congrArg (· % 8) heq_sub
      have heven_pow4 : ∀ k : ℕ, (2 * k) ^ 4 % 8 = 0 := fun k => by
        have : (2 * k) ^ 4 = 8 * (2 * k ^ 4) := by ring
        rw [this]; omega
      have hodd_pow4 : ∀ n : ℕ, Odd n → n ^ 4 % 8 = 1 := fun n hn => by
        have hn2 := odd_sq_mod_eight hn
        have : n ^ 4 = (n ^ 2) ^ 2 := by ring
        rw [this, pow_two, Nat.mul_mod, hn2]
      have hadd_mod8 : ∀ u v : ℕ, (u + v) % 8 = (u % 8 + v % 8) % 8 := fun u v => Nat.add_mod u v 8
      rcases Nat.even_or_odd a' with ⟨k, hk⟩ | hao <;> rcases Nat.even_or_odd b' with ⟨m, hm⟩ | hbo
      · exfalso
        have hk' : a' = 2 * k := by omega
        have hm' : b' = 2 * m := by omega
        exact Nat.prime_two.not_dvd_one (hab'_cop ▸ Nat.dvd_gcd (hk' ▸ dvd_mul_right 2 k) (hm' ▸ dvd_mul_right 2 m))
      · have hk' : a' = 2 * k := by omega
        have ha4 := hk' ▸ heven_pow4 k
        have hb4 := hodd_pow4 b' hbo
        have hprod : (2 * a' ^ 2 * b' ^ 2) % 8 = 0 := by
          rw [hk']; have : 2 * (2 * k) ^ 2 * b' ^ 2 = 8 * (k ^ 2 * b' ^ 2) := by ring
          rw [this]; omega
        have hL : (s' ^ 2 + 2 * a' ^ 2 * b' ^ 2) % 8 = 1 := by
          rw [hadd_mod8, hs'8, hprod]
        have hR : (3 * a' ^ 4 - b' ^ 4) % 8 = 7 := by
          rw [sub_mod8 _ _ hlt3, Nat.mul_mod, ha4, hb4]
        rw [hL, hR] at hmod; cases hmod
      · have hm' : b' = 2 * m := by omega
        have ha4 := hodd_pow4 a' hao
        have hb4 := hm' ▸ heven_pow4 m
        have hprod : (2 * a' ^ 2 * b' ^ 2) % 8 = 0 := by
          rw [hm']; have : 2 * a' ^ 2 * (2 * m) ^ 2 = 8 * (a' ^ 2 * m ^ 2) := by ring
          rw [this]; omega
        have hL : (s' ^ 2 + 2 * a' ^ 2 * b' ^ 2) % 8 = 1 := by
          rw [hadd_mod8, hs'8, hprod]
        have hR : (3 * a' ^ 4 - b' ^ 4) % 8 = 3 := by
          rw [sub_mod8 _ _ hlt3, Nat.mul_mod, ha4, hb4]
        rw [hL, hR] at hmod; cases hmod
      · have ha4 := hodd_pow4 a' hao
        have hb4 := hodd_pow4 b' hbo
        have ha2 := odd_sq_mod_eight hao
        have hb2 := odd_sq_mod_eight hbo
        have hprod : (2 * a' ^ 2 * b' ^ 2) % 8 = 2 := by
          rw [mul_assoc, Nat.mul_mod, Nat.mul_mod (a' ^ 2), ha2, hb2]
        have hL : (s' ^ 2 + 2 * a' ^ 2 * b' ^ 2) % 8 = 3 := by
          rw [hadd_mod8, hs'8, hprod]
        have hR : (3 * a' ^ 4 - b' ^ 4) % 8 = 2 := by
          rw [sub_mod8 _ _ hlt3, Nat.mul_mod, ha4, hb4]
        rw [hL, hR] at hmod; cases hmod
  obtain ⟨a, b, ha_pos, hb_pos, hab_cop, hr_eq, hs'_eq⟩ := hab
  have hba4 : 3 * a ^ 4 < b ^ 4 := by
    by_contra hle
    have h0 : b ^ 4 - 3 * a ^ 4 = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0] at hs'_eq
    have hs'2pos : 0 < s' ^ 2 := sq_pos_of_ne_zero hs'_odd.pos.ne'
    omega
  have hs'z : (s' : ℤ) ^ 2 = ((b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2) * ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) := by
    have hnat : s' ^ 2 + 2 * a ^ 2 * b ^ 2 + 3 * a ^ 4 = b ^ 4 := by omega
    have hz : (s' : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 4 = (b : ℤ) ^ 4 := by
      exact_mod_cast hnat
    linear_combination hz
  have hba2 : 3 * a ^ 2 < b ^ 2 := by
    have h1_nonneg : 0 < (b : ℤ) ^ 2 + (a : ℤ) ^ 2 := by positivity
    have hs'posz : 0 < (s' : ℤ) ^ 2 := by positivity
    nlinarith only [hs'posz, hs'z, h1_nonneg]
  have hb_odd : Odd b := by
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | hbo
    · exfalso
      have hk' : b = 2 * k := by omega
      have ha_odd : Odd a := by
        rcases Nat.even_or_odd a with ⟨m, hm⟩ | hao
        · have hm' : a = 2 * m := by omega
          exact absurd (Nat.dvd_gcd (hm' ▸ dvd_mul_right 2 m) (hk' ▸ dvd_mul_right 2 k)) (by rw [hab_cop]; decide)
        · exact hao
      have hs'8 := odd_sq_mod_eight hs'_odd
      have ha2 := odd_sq_mod_eight ha_odd
      have ha4 : a ^ 4 % 8 = 1 := by
        have : a ^ 4 = (a ^ 2) ^ 2 := by ring
        rw [this, pow_two, Nat.mul_mod, ha2]
      have hb4 : b ^ 4 % 8 = 0 := by
        have : b ^ 4 = (2 * k) ^ 4 := by rw [hk']
        have : (2 * k) ^ 4 = 8 * (2 * k ^ 4) := by ring
        omega
      have hb2 : b ^ 2 % 8 = 0 ∨ b ^ 2 % 8 = 4 := by
        have : b ^ 2 = 4 * k ^ 2 := by rw [hk']; ring
        omega
      have hprod : (2 * a ^ 2 * b ^ 2) % 8 = 0 := by
        rw [hk']; have : 2 * a ^ 2 * (2 * k) ^ 2 = 8 * (a ^ 2 * k ^ 2) := by ring
        rw [this]; omega
      have hmod := congrArg (· % 8) hs'_eq
      rw [Nat.add_mod, hs'8, hprod, sub_mod8 _ _ hba4.le, Nat.mul_mod, ha4, hb4] at hmod
      omega
    · exact hbo
  have ha_even : Even a := by
    rcases Nat.even_or_odd a with hae | hao
    · exact hae
    · exfalso
      have hs'8 := odd_sq_mod_eight hs'_odd
      have ha2 := odd_sq_mod_eight hao
      have hb2 := odd_sq_mod_eight hb_odd
      have ha4 : a ^ 4 % 8 = 1 := by
        have : a ^ 4 = (a ^ 2) ^ 2 := by ring
        rw [this, pow_two, Nat.mul_mod, ha2]
      have hb4 : b ^ 4 % 8 = 1 := by
        have : b ^ 4 = (b ^ 2) ^ 2 := by ring
        rw [this, pow_two, Nat.mul_mod, hb2]
      have hprod : (2 * a ^ 2 * b ^ 2) % 8 = 2 := by
        rw [mul_assoc, Nat.mul_mod, Nat.mul_mod (a ^ 2), ha2, hb2]
      have hmod := congrArg (· % 8) hs'_eq
      rw [Nat.add_mod, hs'8, hprod, sub_mod8 _ _ hba4.le, Nat.mul_mod, ha4, hb4] at hmod
      omega
  let Z1 := b ^ 2 - 3 * a ^ 2
  let Z2 := b ^ 2 + a ^ 2
  have hZ1_pos : 0 < Z1 := by dsimp [Z1]; omega
  have hZ2_pos : 0 < Z2 := by dsimp [Z2]; positivity
  have hZ_mul : Z1 * Z2 = s' ^ 2 := by
    have hz : (Z1 : ℤ) * (Z2 : ℤ) = (s' : ℤ) ^ 2 := by
      have e1 : (Z1 : ℤ) = (b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2 := by
        dsimp [Z1]; rw [Nat.cast_sub hba2.le]; push_cast; rfl
      have e2 : (Z2 : ℤ) = (b : ℤ) ^ 2 + (a : ℤ) ^ 2 := by
        exact_mod_cast (rfl : Z2 = b ^ 2 + a ^ 2)
      rw [e1, e2]; exact hs'z.symm
    exact_mod_cast hz
  have hZ_cop : Nat.Coprime Z1 Z2 := by
    refine Nat.coprime_of_dvd fun t ht ht1 ht2 => ?_
    have htb2 : t ∣ 4 * a ^ 2 := by
      have : 4 * a ^ 2 = Z2 - Z1 := by dsimp [Z1, Z2]; omega
      rw [this]; exact Nat.dvd_sub ht2 ht1
    have ht_odd : t ≠ 2 := by
      intro h2t; subst h2t
      have hZ2_odd : Odd Z2 := by
        dsimp [Z2]
        have h1b := Nat.odd_iff.mp hb_odd
        obtain ⟨k, hk⟩ := ha_even
        rw [Nat.odd_iff, hk]
        have hb2m : b ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, h1b]
        have ha2m : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
        rw [Nat.add_mod, ha2m]; omega
      have := Nat.odd_iff.mp hZ2_odd
      have := Nat.dvd_iff_mod_eq_zero.mp ht2
      omega
    have hta2 : t ∣ a ^ 2 := (ht.dvd_mul.mp htb2).resolve_left fun h => ht_odd (by
      have : t ∣ 2 ^ 2 := h
      exact (Nat.dvd_prime Nat.prime_two).mp (ht.dvd_of_dvd_pow this) |>.resolve_left ht.ne_one)
    have hta : t ∣ a := ht.dvd_of_dvd_pow hta2
    have htb2' : t ∣ b ^ 2 := by
      have : b ^ 2 = Z2 - a ^ 2 := by dsimp [Z2]; omega
      rw [this]; exact Nat.dvd_sub ht2 (dvd_trans hta (dvd_pow_self a (by decide)))
    exact ht.not_dvd_one (hab_cop ▸ Nat.dvd_gcd hta (ht.dvd_of_dvd_pow htb2'))
  obtain ⟨d, c, hd_pos, hc_pos, -, hd_eq, hc_eq⟩ := coprime_mul_eq_sq hZ1_pos hZ2_pos hZ_cop hZ_mul
  obtain ⟨a', ha'⟩ := ha_even
  have ha_eq : a = 2 * a' := by omega
  have ha'_pos : 0 < a' := by omega
  have hd_lt_b : d < b := by
    by_contra hle
    have hb2d2 : b ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    have h3a2pos : 0 < 3 * a ^ 2 := by positivity
    have : d ^ 2 < b ^ 2 := by rw [← hd_eq]; dsimp [Z1]; omega
    omega
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    have hb2 := Nat.odd_iff.mp hb_odd
    have h3a2 : 3 * a ^ 2 ≤ b ^ 2 := hba2.le
    have hdm : d ^ 2 % 2 = (b ^ 2 - 3 * a ^ 2) % 2 := by rw [← hd_eq]
    have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    have h1d := hsq2 d
    have h1b := hsq2 b
    have ha2m : (3 * a ^ 2) % 2 = 0 := by
      rw [ha_eq]; have : 3 * (2 * a') ^ 2 = 2 * (6 * a' ^ 2) := by ring
      rw [this]; omega
    omega
  have hbd_even : 2 ∣ b - d ∧ 2 ∣ b + d := by
    have h1' := Nat.odd_iff.mp hb_odd
    have h2' := Nat.odd_iff.mp hd_odd
    omega
  let τ1 := (b - d) / 2
  let τ2 := (b + d) / 2
  have hτ_eq : 2 * τ1 = b - d ∧ 2 * τ2 = b + d := ⟨Nat.mul_div_cancel' hbd_even.1, Nat.mul_div_cancel' hbd_even.2⟩
  have hτ1_pos : 0 < τ1 := by omega
  have hτ2_pos : 0 < τ2 := by omega
  have hτ_mul : τ1 * τ2 = 3 * a' ^ 2 := by
    have hd2b2 : d ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hd_lt_b.le 2
    have h3a2b2 : 3 * a ^ 2 ≤ b ^ 2 := hba2.le
    have : 4 * (τ1 * τ2) = 4 * (3 * a' ^ 2) := by
      calc 4 * (τ1 * τ2) = (2 * τ1) * (2 * τ2) := by ring
        _ = (b - d) * (b + d) := by rw [hτ_eq.1, hτ_eq.2]
        _ = b ^ 2 - d ^ 2 := by zify [hd_lt_b.le, hd2b2]; ring
        _ = 3 * a ^ 2 := by
          have : d ^ 2 = b ^ 2 - 3 * a ^ 2 := hd_eq.symm
          omega
        _ = 4 * (3 * a' ^ 2) := by rw [ha_eq]; ring
    omega
  have hτ_cop : Nat.Coprime τ1 τ2 := by
    refine Nat.coprime_of_dvd fun t ht ht1 ht2 => ?_
    have htb : t ∣ b := by
      have : b = τ1 + τ2 := by omega
      rw [this]; exact Nat.dvd_add ht1 ht2
    have ht3a : t ∣ 3 * a' ^ 2 := hτ_mul ▸ dvd_mul_of_dvd_left ht1 τ2
    rcases ht.dvd_mul.mp ht3a with ht3 | hta'2
    · have : t = 3 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp ht3
      subst this
      have h9 : 9 ∣ 3 * a' ^ 2 := by
        have : 3 * 3 ∣ τ1 * τ2 := mul_dvd_mul ht1 ht2
        simpa [hτ_mul] using this
      have h3a'2 : 3 ∣ a' ^ 2 := by obtain ⟨k, hk⟩ := h9; exact ⟨k, by omega⟩
      have h3a' : 3 ∣ a' := Nat.prime_three.dvd_of_dvd_pow h3a'2
      have h3a : 3 ∣ a := by rw [ha_eq]; exact dvd_mul_of_dvd_right h3a' 2
      exact Nat.prime_three.not_dvd_one (hab_cop ▸ Nat.dvd_gcd h3a htb)
    · have hta' : t ∣ a' := ht.dvd_of_dvd_pow hta'2
      have hta : t ∣ a := by rw [ha_eq]; exact dvd_mul_of_dvd_right hta' 2
      exact ht.not_dvd_one (hab_cop ▸ Nat.dvd_gcd hta htb)
  have hxy : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧
      a' = x * y ∧ b = 3 * x ^ 2 + y ^ 2 := by
    rcases coprime_mul_eq_prime_mul_sq Nat.prime_three hτ1_pos hτ2_pos hτ_cop hτ_mul with
      ⟨x, y, hx, hy, hxy_cop, hτ1_eq, hτ2_eq⟩ | ⟨y, x, hy, hx, hyx_cop, hτ1_eq, hτ2_eq⟩
    · have ha'eq : a' = x * y := by
        have h3 : 3 * a' ^ 2 = 3 * (x * y) ^ 2 := by rw [← hτ_mul, hτ1_eq, hτ2_eq]; ring
        have hsq : a' ^ 2 = (x * y) ^ 2 := Nat.mul_left_cancel (by decide : 0 < 3) h3
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have hbeq : b = 3 * x ^ 2 + y ^ 2 := by
        have : b = τ1 + τ2 := by omega
        rw [this, hτ1_eq, hτ2_eq]
      exact ⟨x, y, hx, hy, hxy_cop, ha'eq, hbeq⟩
    · have ha'eq : a' = x * y := by
        have h3 : 3 * a' ^ 2 = 3 * (x * y) ^ 2 := by rw [← hτ_mul, hτ1_eq, hτ2_eq]; ring
        have hsq : a' ^ 2 = (x * y) ^ 2 := Nat.mul_left_cancel (by decide : 0 < 3) h3
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
      have hbeq : b = 3 * x ^ 2 + y ^ 2 := by
        have : b = τ1 + τ2 := by omega
        rw [this, hτ1_eq, hτ2_eq]; ring
      exact ⟨x, y, hx, hy, hyx_cop.symm, ha'eq, hbeq⟩
  obtain ⟨x, y, hx_pos, hy_pos, hxy_cop, ha'_eq, hb_eq⟩ := hxy
  have hc_fac : (9 * x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) = c ^ 2 := by
    have hc_eq' : b ^ 2 + a ^ 2 = c ^ 2 := by dsimp [Z2] at hc_eq; rw [← hc_eq]
    rw [hb_eq, ha_eq, ha'_eq] at hc_eq'
    linarith only [hc_eq']
  have hxy_odd : Odd (x ^ 2 + y ^ 2) := by
    have : Odd (3 * x ^ 2 + y ^ 2) := hb_eq ▸ hb_odd
    rw [Nat.odd_iff] at this ⊢
    omega
  have h9_cop : Nat.Coprime (9 * x ^ 2 + y ^ 2) (x ^ 2 + y ^ 2) := by
    refine Nat.coprime_of_dvd fun t ht ht1 ht2 => ?_
    have ht8x : t ∣ 8 * x ^ 2 := by
      have : 8 * x ^ 2 = (9 * x ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub ht1 ht2
    have ht_ne2 : t ≠ 2 := fun h2t => by
      subst h2t
      have := Nat.odd_iff.mp hxy_odd
      have := Nat.dvd_iff_mod_eq_zero.mp ht2
      omega
    have htx2 : t ∣ x ^ 2 := (ht.dvd_mul.mp ht8x).resolve_left fun h => ht_ne2 (by
      have : t ∣ 2 ^ 3 := h
      exact (Nat.dvd_prime Nat.prime_two).mp (ht.dvd_of_dvd_pow this) |>.resolve_left ht.ne_one)
    have htx : t ∣ x := ht.dvd_of_dvd_pow htx2
    have hty2 : t ∣ y ^ 2 := by
      have : y ^ 2 = (x ^ 2 + y ^ 2) - x ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub ht2 (dvd_trans htx (dvd_pow_self x (by decide)))
    exact ht.not_dvd_one (hxy_cop ▸ Nat.dvd_gcd htx (ht.dvd_of_dvd_pow hty2))
  obtain ⟨v1, s1, hv1_pos, hs1_pos, -, hv1_eq, hs1_eq⟩ :=
    coprime_mul_eq_sq (by positivity) (by positivity) h9_cop hc_fac
  have hs1_odd : Odd s1 := by
    rw [Nat.odd_iff]
    have h1' := Nat.odd_iff.mp hxy_odd
    have h2' : s1 ^ 2 = x ^ 2 + y ^ 2 := hs1_eq.symm
    have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    have h3' := hsq2 s1
    omega
  have hxs1_cop : Nat.Coprime x s1 := by
    have h1' : Nat.Coprime x (x ^ 2 + y ^ 2) := coprime_sq_add_sq_of_coprime hxy_cop
    rw [hs1_eq] at h1'
    refine Nat.coprime_of_dvd fun t ht htx hts1 => ?_
    exact ht.not_dvd_one (h1' ▸ Nat.dvd_gcd htx (dvd_trans hts1 (dvd_pow_self s1 (by decide))))
  have hx_lt_p : x < p := by
    have hxa' : x ≤ a' := by rw [ha'_eq]; exact Nat.le_mul_of_pos_right x hy_pos
    have ha'a : a' < a := by omega
    have har : a ≤ r := by rw [hr_eq]; exact Nat.le_mul_of_pos_right a hb_pos
    have hrp' : r ≤ p' := by rw [hp'_eq]; exact Nat.le_mul_of_pos_right r hs'_pos
    have hp'p : p' < p := by omega
    omega
  exact ⟨x, y, s1, v1, hx_pos, hy_pos, hx_lt_p, hs1_odd, hxs1_cop,
    by rw [← hs1_eq]; ring, by rw [← hs1_eq, ← hv1_eq]; ring⟩

private lemma descent :
    ∀ h s u v : ℕ, 0 < h → 0 < u → Odd s → Nat.Coprime h s →
      u ^ 2 + h ^ 2 = s ^ 2 → 8 * h ^ 2 + s ^ 2 = v ^ 2 → False := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro s u v hh hu hs hcop h1 h2
    have hs_pos : 0 < s := hs.pos
    have hv_odd : Odd v := by
      rw [Nat.odd_iff] at hs ⊢
      have hmod := congrArg (· % 2) h2
      have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
        rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
      have h1' := hsq2 s
      have h2' := hsq2 v
      rw [Nat.add_mod, Nat.mul_mod] at hmod
      omega
    have hsv : s < v := by
      by_contra hle
      have hvs2 : v ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
      omega
    have hvs_even : 2 ∣ v - s ∧ 2 ∣ v + s := by
      have hs2 := Nat.odd_iff.mp hs
      have hv2 := Nat.odd_iff.mp hv_odd
      omega
    let α := (v - s) / 2
    let β := (v + s) / 2
    have hαβ_eq : 2 * α = v - s ∧ 2 * β = v + s := ⟨Nat.mul_div_cancel' hvs_even.1, Nat.mul_div_cancel' hvs_even.2⟩
    have hα_pos : 0 < α := by omega
    have hβ_pos : 0 < β := by omega
    have hαβ_mul : α * β = 2 * h ^ 2 := by
      have hs2v2 : s ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hsv.le 2
      have : 4 * (α * β) = 4 * (2 * h ^ 2) := by
        calc 4 * (α * β) = (2 * α) * (2 * β) := by ring
          _ = (v - s) * (v + s) := by rw [hαβ_eq.1, hαβ_eq.2]
          _ = v ^ 2 - s ^ 2 := by zify [hsv.le, hs2v2]; ring
          _ = 8 * h ^ 2 := by omega
          _ = 4 * (2 * h ^ 2) := by ring
      omega
    have hαβ_cop : Nat.Coprime α β := by
      refine Nat.coprime_of_dvd fun t ht htα htβ => ?_
      have hts : t ∣ s := by
        have : s = β - α := by omega
        rw [this]
        exact Nat.dvd_sub htβ htα
      have ht2 : ¬ t ∣ 2 := fun h2t => by
        have ht_eq : t = 2 := (Nat.dvd_prime Nat.prime_two).mp h2t |>.resolve_left ht.ne_one
        subst ht_eq
        have := Nat.odd_iff.mp hs
        have := Nat.dvd_iff_mod_eq_zero.mp hts
        omega
      have hth2 : t ∣ h ^ 2 := by
        have : t ∣ 2 * h ^ 2 := hαβ_mul ▸ dvd_mul_of_dvd_left htα β
        exact (ht.dvd_mul.mp this).resolve_left ht2
      exact ht.not_dvd_one (hcop ▸ Nat.dvd_gcd (ht.dvd_of_dvd_pow hth2) hts)
    have hpq : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Odd q ∧ Nat.Coprime p q ∧
        h = p * q ∧ (s : ℤ) ^ 2 = ((q : ℤ) ^ 2 - 2 * (p : ℤ) ^ 2) ^ 2 := by
      rcases coprime_mul_eq_prime_mul_sq Nat.prime_two hα_pos hβ_pos hαβ_cop hαβ_mul with
        ⟨p, q, hp, hq, hpq_cop, hα_eq, hβ_eq⟩ | ⟨q, p, hq, hp, hqp_cop, hα_eq, hβ_eq⟩
      · have hodd_q : Odd q := by
          by_contra hev
          have hq2 : 2 ∣ q := (Nat.not_odd_iff_even.mp hev).two_dvd
          have h2s : 2 ∣ s := by
            have : s = β - α := by omega
            rw [this, hβ_eq, hα_eq]
            exact Nat.dvd_sub (dvd_pow hq2 (by decide)) (dvd_mul_right 2 _)
          have := Nat.odd_iff.mp hs
          omega
        have hh_eq : h = p * q := by
          have hsq : h ^ 2 = (p * q) ^ 2 := by
            have : 2 * h ^ 2 = 2 * (p * q) ^ 2 := by rw [← hαβ_mul, hα_eq, hβ_eq]; ring
            omega
          exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
        have hs_eq : (s : ℤ) = (q : ℤ) ^ 2 - 2 * (p : ℤ) ^ 2 := by
          have : (s : ℤ) = (β : ℤ) - (α : ℤ) := by omega
          rw [this, hβ_eq, hα_eq]
          push_cast; ring
        exact ⟨p, q, hp, hq, hodd_q, hpq_cop, hh_eq, by rw [hs_eq]⟩
      · have hodd_q : Odd q := by
          by_contra hev
          have hq2 : 2 ∣ q := (Nat.not_odd_iff_even.mp hev).two_dvd
          have h2s : 2 ∣ s := by
            have : s = β - α := by omega
            rw [this, hβ_eq, hα_eq]
            exact Nat.dvd_sub (dvd_mul_right 2 _) (dvd_pow hq2 (by decide))
          have := Nat.odd_iff.mp hs
          omega
        have hh_eq : h = p * q := by
          have hsq : h ^ 2 = (p * q) ^ 2 := by
            have : 2 * h ^ 2 = 2 * (p * q) ^ 2 := by rw [← hαβ_mul, hα_eq, hβ_eq]; ring
            omega
          exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
        have hs_eq : (s : ℤ) = 2 * (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
          have : (s : ℤ) = (β : ℤ) - (α : ℤ) := by omega
          rw [this, hβ_eq, hα_eq]
          push_cast; ring
        exact ⟨p, q, hp, hq, hodd_q, hqp_cop.symm, hh_eq, by rw [hs_eq]; ring⟩
    obtain ⟨p, q, hp_pos, hq_pos, hq_odd, hpq_cop, hh_pq, hs_sq⟩ := hpq
    have hu_fac : (u : ℤ) ^ 2 = ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) * ((q : ℤ) ^ 2 - 4 * (p : ℤ) ^ 2) := by
      have h1z : (u : ℤ) ^ 2 + (h : ℤ) ^ 2 = (s : ℤ) ^ 2 := by exact_mod_cast h1
      have hhz : (h : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hh_pq
      rw [hhz] at h1z
      linear_combination h1z + hs_sq
    have hq_not_lt_p : ¬ q < p := by
      intro hqp
      have hq2p2 : q ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hqp (by decide)
      let X1 := p ^ 2 - q ^ 2
      let X2 := 4 * p ^ 2 - q ^ 2
      have hX1_pos : 0 < X1 := by dsimp [X1]; omega
      have hX2_pos : 0 < X2 := by dsimp [X2]; omega
      have hX_mul : X1 * X2 = u ^ 2 := by
        have hz : ((X1 : ℤ) * (X2 : ℤ)) = (u : ℤ) ^ 2 := by
          have h1e : (X1 : ℤ) = (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
            dsimp [X1]; rw [Nat.cast_sub hq2p2.le]; push_cast; rfl
          have h2e : (X2 : ℤ) = 4 * (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
            dsimp [X2]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [h1e, h2e]
          linear_combination -hu_fac
        exact_mod_cast hz
      have hq8 : q ^ 2 % 8 = 1 := odd_sq_mod_eight hq_odd
      have hX_cop3 : ∀ t : ℕ, t.Prime → t ∣ X1 → t ∣ X2 → t = 3 := by
        intro t ht ht1 ht2
        have htd : t ∣ 3 * p ^ 2 := by
          have : 3 * p ^ 2 = X2 - X1 := by dsimp [X1, X2]; omega
          rw [this]
          exact Nat.dvd_sub ht2 ht1
        rcases ht.dvd_mul.mp htd with ht3 | htp
        · exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp ht3
        · exfalso
          have htp' : t ∣ p := ht.dvd_of_dvd_pow htp
          have htq2 : t ∣ q ^ 2 := by
            have : q ^ 2 = p ^ 2 - X1 := by dsimp [X1]; omega
            rw [this]
            exact Nat.dvd_sub (dvd_trans htp' (dvd_pow_self p (by decide))) ht1
          exact ht.not_dvd_one (hpq_cop ▸ Nat.dvd_gcd htp' (ht.dvd_of_dvd_pow htq2))
      have hgcd : Nat.gcd X1 X2 = 1 ∨ Nat.gcd X1 X2 = 3 := by
        let g := Nat.gcd X1 X2
        by_cases hg1 : g = 1
        · exact Or.inl hg1
        · obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg1
          have ht3 := hX_cop3 t ht (htg.trans (Nat.gcd_dvd_left X1 X2)) (htg.trans (Nat.gcd_dvd_right X1 X2))
          subst ht3
          have h9 : ¬ 9 ∣ g := by
            intro h9g
            have h9X1 : 9 ∣ X1 := h9g.trans (Nat.gcd_dvd_left X1 X2)
            have h9X2 : 9 ∣ X2 := h9g.trans (Nat.gcd_dvd_right X1 X2)
            have h9p : 9 ∣ 3 * p ^ 2 := by
              have : 3 * p ^ 2 = X2 - X1 := by dsimp [X1, X2]; omega
              rw [this]; exact Nat.dvd_sub h9X2 h9X1
            have h3p2 : 3 ∣ p ^ 2 := by obtain ⟨k, hk⟩ := h9p; exact ⟨k, by omega⟩
            have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3p2
            have h3q2 : 3 ∣ q ^ 2 := by
              have : q ^ 2 = p ^ 2 - X1 := by dsimp [X1]; omega
              rw [this]; exact Nat.dvd_sub (dvd_trans h3p (dvd_pow_self p (by decide))) (dvd_trans (by decide : 3 ∣ 9) h9X1)
            exact Nat.prime_three.not_dvd_one (hpq_cop ▸ Nat.dvd_gcd h3p (Nat.prime_three.dvd_of_dvd_pow h3q2))
          have hdiv3 : g ∣ 3 := by
            by_contra hnd
            let g' := g / 3
            have hg' : g = 3 * g' := (Nat.mul_div_cancel' htg).symm
            have hg'1 : g' ≠ 1 := fun h => hnd (by rw [hg', h])
            obtain ⟨t', ht', htg'⟩ := Nat.exists_prime_and_dvd hg'1
            have ht'3 := hX_cop3 t' ht' (htg'.trans (dvd_mul_left g' 3) |>.trans (hg' ▸ Nat.gcd_dvd_left X1 X2))
              (htg'.trans (dvd_mul_left g' 3) |>.trans (hg' ▸ Nat.gcd_dvd_right X1 X2))
            subst ht'3
            apply h9
            rw [hg']
            exact mul_dvd_mul_left 3 htg'
          rcases (Nat.dvd_prime Nat.prime_three).mp hdiv3 with h1g | h3g
          · exact Or.inl h1g
          · exact Or.inr h3g
      rcases hgcd with hg1 | hg3
      · obtain ⟨A, B, -, -, -, -, hX2_eq⟩ := coprime_mul_eq_sq hX1_pos hX2_pos hg1 hX_mul
        have hB8 := sq_mod_eight B
        have hp8 := sq_mod_eight p
        have hX2_mod : X2 % 8 = (4 * p ^ 2 - q ^ 2) % 8 := rfl
        have : B ^ 2 % 8 = X2 % 8 := congrArg (· % 8) hX2_eq.symm
        omega
      · have h3X1 : 3 ∣ X1 := hg3 ▸ Nat.gcd_dvd_left X1 X2
        have h3X2 : 3 ∣ X2 := hg3 ▸ Nat.gcd_dvd_right X1 X2
        have h3u : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow (hX_mul ▸ dvd_mul_of_dvd_left h3X1 X2)
        obtain ⟨x1, hx1⟩ := h3X1
        obtain ⟨x2, hx2⟩ := h3X2
        obtain ⟨u', hu'⟩ := h3u
        have hx1_pos : 0 < x1 := Nat.pos_of_ne_zero fun h => by subst h; simp at hx1; omega
        have hx2_pos : 0 < x2 := Nat.pos_of_ne_zero fun h => by subst h; simp at hx2; omega
        have hx_cop : Nat.Coprime x1 x2 := by
          have : 3 * Nat.gcd x1 x2 = 3 := by
            rw [← Nat.gcd_mul_left, ← hx1, ← hx2]
            exact hg3
          omega
        have hx_mul : x1 * x2 = u' ^ 2 := by
          have : 9 * (x1 * x2) = 9 * u' ^ 2 := by
            calc 9 * (x1 * x2) = (3 * x1) * (3 * x2) := by ring
              _ = X1 * X2 := by rw [← hx1, ← hx2]
              _ = u ^ 2 := hX_mul
              _ = (3 * u') ^ 2 := by rw [hu']
              _ = 9 * u' ^ 2 := by ring
          omega
        obtain ⟨A, B, hA_pos, hB_pos, hAB_cop, hA, hB⟩ := coprime_mul_eq_sq hx1_pos hx2_pos hx_cop hx_mul
        have hX1_eq : X1 = 3 * A ^ 2 := by rw [hx1, hA]
        have hX2_eq : X2 = 3 * B ^ 2 := by rw [hx2, hB]
        have hp8 := sq_mod_eight p
        have hB8 := sq_mod_eight B
        have hp_odd : Odd p := by
          rcases Nat.even_or_odd p with ⟨k, hk⟩ | hpo
          · have hq_le : q ^ 2 ≤ 4 * p ^ 2 := by
              have : q ≤ 2 * p := by omega
              nlinarith only [this]
            have hp16 : 4 * p ^ 2 = 16 * k ^ 2 := by rw [hk]; ring
            have hX2m : X2 % 8 = 7 := by dsimp [X2]; rw [hp16]; omega
            rw [hX2_eq] at hX2m
            rcases hB8 with hB0 | hB1 | hB4 <;> omega
          · exact hpo
        have hB_odd : Odd B := by
          have hp8' := odd_sq_mod_eight hp_odd
          have hX2m : X2 % 8 = 3 := by dsimp [X2]; omega
          rw [hX2_eq] at hX2m
          rcases hB8 with hB0 | hB1 | hB4
          · omega
          · exact Nat.odd_iff.mpr (by
              have hB8' := Nat.mod_lt B (by decide : 0 < 8)
              rw [pow_two, Nat.mul_mod] at hB1
              interval_cases h8 : B % 8 <;> omega)
          · omega
        have hB2_sub_A2 : B ^ 2 - A ^ 2 = p ^ 2 := by
          have hsub : X2 - X1 = 3 * p ^ 2 := by dsimp [X1, X2]; omega
          rw [hX1_eq, hX2_eq] at hsub
          omega
        have hB2_sub_4A2 : B ^ 2 - 4 * A ^ 2 = q ^ 2 := by
          have h4q : X2 - 4 * X1 = 3 * q ^ 2 := by
            have h1' : X1 = p ^ 2 - q ^ 2 := rfl
            have h2' : X2 = 4 * p ^ 2 - q ^ 2 := rfl
            omega
          rw [hX1_eq, hX2_eq] at h4q
          omega
        obtain ⟨x, y, s1, v1, hx_pos, hy_pos, hx_lt_A, hs1_odd, hxs1_cop, h1_new, h2_new⟩ :=
          step36 A B p q hA_pos hB_pos hp_pos hq_pos hB_odd hAB_cop hB2_sub_A2 hB2_sub_4A2
        have hA_lt_p : A < p := by
          by_contra hle
          have hp2A2 : p ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
          have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
          have : 3 * A ^ 2 = p ^ 2 - q ^ 2 := hX1_eq.symm
          omega
        have hppq : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
        exact ih x (by omega) s1 y v1 hx_pos hy_pos hs1_odd hxs1_cop h1_new h2_new
    have hq_gt_2p : 2 * p < q := by
      have hne1 : q ≠ p := fun h => by subst h; simp at hu_fac; nlinarith only [hu, hu_fac]
      have hne2 : q ≠ 2 * p := fun h => by subst h; norm_num at hu_fac; nlinarith only [hu, hu_fac]
      have hpos_prod : 0 < ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) * ((q : ℤ) ^ 2 - 4 * (p : ℤ) ^ 2) := by
        rw [← hu_fac]; positivity
      have h1_pos : 0 < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
        have hpq_lt : p < q := lt_of_le_of_ne (not_lt.mp hq_not_lt_p) hne1.symm
        nlinarith only [hpq_lt, hp_pos]
      have h2_pos : 0 < (q : ℤ) ^ 2 - 4 * (p : ℤ) ^ 2 :=
        pos_of_mul_pos_right hpos_prod h1_pos.le
      nlinarith only [h2_pos, hp_pos, hq_pos, hne2]
    have h4p2q2 : 4 * p ^ 2 < q ^ 2 := by nlinarith only [hq_gt_2p]
    let Y1 := q ^ 2 - p ^ 2
    let Y2 := q ^ 2 - 4 * p ^ 2
    have hY1_pos : 0 < Y1 := by dsimp [Y1]; omega
    have hY2_pos : 0 < Y2 := by dsimp [Y2]; omega
    have hY_mul : Y1 * Y2 = u ^ 2 := by
      have hz : (Y1 : ℤ) * (Y2 : ℤ) = (u : ℤ) ^ 2 := by
        have e1 : (Y1 : ℤ) = (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
          dsimp [Y1]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have e2 : (Y2 : ℤ) = (q : ℤ) ^ 2 - 4 * (p : ℤ) ^ 2 := by
          dsimp [Y2]; rw [Nat.cast_sub h4p2q2.le]; push_cast; rfl
        rw [e1, e2]; exact hu_fac.symm
      exact_mod_cast hz
    have hY_cop3 : ∀ t : ℕ, t.Prime → t ∣ Y1 → t ∣ Y2 → t = 3 := by
      intro t ht ht1 ht2
      have htd : t ∣ 3 * p ^ 2 := by
        have : 3 * p ^ 2 = Y1 - Y2 := by dsimp [Y1, Y2]; omega
        rw [this]; exact Nat.dvd_sub ht1 ht2
      rcases ht.dvd_mul.mp htd with ht3 | htp
      · exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp ht3
      · exfalso
        have htp' : t ∣ p := ht.dvd_of_dvd_pow htp
        have htq2 : t ∣ q ^ 2 := by
          have : q ^ 2 = Y1 + p ^ 2 := by dsimp [Y1]; omega
          rw [this]; exact Nat.dvd_add ht1 (dvd_trans htp' (dvd_pow_self p (by decide)))
        exact ht.not_dvd_one (hpq_cop ▸ Nat.dvd_gcd htp' (ht.dvd_of_dvd_pow htq2))
    have hY_gcd : Nat.gcd Y1 Y2 = 1 ∨ Nat.gcd Y1 Y2 = 3 := by
      let g := Nat.gcd Y1 Y2
      by_cases hg1 : g = 1
      · exact Or.inl hg1
      · obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg1
        have ht3 := hY_cop3 t ht (htg.trans (Nat.gcd_dvd_left Y1 Y2)) (htg.trans (Nat.gcd_dvd_right Y1 Y2))
        subst ht3
        have h9 : ¬ 9 ∣ g := by
          intro h9g
          have h9Y1 : 9 ∣ Y1 := h9g.trans (Nat.gcd_dvd_left Y1 Y2)
          have h9Y2 : 9 ∣ Y2 := h9g.trans (Nat.gcd_dvd_right Y1 Y2)
          have h9p : 9 ∣ 3 * p ^ 2 := by
            have : 3 * p ^ 2 = Y1 - Y2 := by dsimp [Y1, Y2]; omega
            rw [this]; exact Nat.dvd_sub h9Y1 h9Y2
          have h3p2 : 3 ∣ p ^ 2 := by obtain ⟨k, hk⟩ := h9p; exact ⟨k, by omega⟩
          have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3p2
          have h3q2 : 3 ∣ q ^ 2 := by
            have : q ^ 2 = Y1 + p ^ 2 := by dsimp [Y1]; omega
            rw [this]; exact Nat.dvd_add (dvd_trans (by decide : 3 ∣ 9) h9Y1) (dvd_trans h3p (dvd_pow_self p (by decide)))
          exact Nat.prime_three.not_dvd_one (hpq_cop ▸ Nat.dvd_gcd h3p (Nat.prime_three.dvd_of_dvd_pow h3q2))
        have hdiv3 : g ∣ 3 := by
          by_contra hnd
          let g' := g / 3
          have hg' : g = 3 * g' := (Nat.mul_div_cancel' htg).symm
          have hg'1 : g' ≠ 1 := fun h => hnd (by rw [hg', h])
          obtain ⟨t', ht', htg'⟩ := Nat.exists_prime_and_dvd hg'1
          have ht'3 := hY_cop3 t' ht' (htg'.trans (dvd_mul_left g' 3) |>.trans (hg' ▸ Nat.gcd_dvd_left Y1 Y2))
            (htg'.trans (dvd_mul_left g' 3) |>.trans (hg' ▸ Nat.gcd_dvd_right Y1 Y2))
          subst ht'3
          apply h9
          rw [hg']
          exact mul_dvd_mul_left 3 htg'
        rcases (Nat.dvd_prime Nat.prime_three).mp hdiv3 with h1g | h3g
        · exact Or.inl h1g
        · exact Or.inr h3g
    rcases hY_gcd with hg1 | hg3
    · obtain ⟨A, B, hA_pos, hB_pos, -, hA_eq, hB_eq⟩ := coprime_mul_eq_sq hY1_pos hY2_pos hg1 hY_mul
      obtain ⟨x, y, s1, v1, hx_pos, hy_pos, hx_lt_p, hs1_odd, hxs1_cop, h1_new, h2_new⟩ :=
        step36 p q A B hp_pos hq_pos hA_pos hB_pos hq_odd hpq_cop hA_eq hB_eq
      have hppq : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
      exact ih x (by omega) s1 y v1 hx_pos hy_pos hs1_odd hxs1_cop h1_new h2_new
    · have h3Y1 : 3 ∣ Y1 := hg3 ▸ Nat.gcd_dvd_left Y1 Y2
      have h3Y2 : 3 ∣ Y2 := hg3 ▸ Nat.gcd_dvd_right Y1 Y2
      have h3u : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow (hY_mul ▸ dvd_mul_of_dvd_left h3Y1 Y2)
      obtain ⟨y1, hy1⟩ := h3Y1
      obtain ⟨y2, hy2⟩ := h3Y2
      obtain ⟨u', hu'⟩ := h3u
      have hy_cop : Nat.Coprime y1 y2 := by
        have : 3 * Nat.gcd y1 y2 = 3 := by rw [← Nat.gcd_mul_left, ← hy1, ← hy2]; exact hg3
        omega
      have hy_mul : y1 * y2 = u' ^ 2 := by
        have : 9 * (y1 * y2) = 9 * u' ^ 2 := by
          calc 9 * (y1 * y2) = (3 * y1) * (3 * y2) := by ring
            _ = Y1 * Y2 := by rw [← hy1, ← hy2]
            _ = u ^ 2 := hY_mul
            _ = (3 * u') ^ 2 := by rw [hu']
            _ = 9 * u' ^ 2 := by ring
        omega
      have hy1_pos : 0 < y1 := Nat.pos_of_ne_zero fun h => by subst h; simp at hy1; omega
      have hy2_pos : 0 < y2 := Nat.pos_of_ne_zero fun h => by subst h; simp at hy2; omega
      obtain ⟨A, B, -, -, -, hA, hB⟩ := coprime_mul_eq_sq hy1_pos hy2_pos hy_cop hy_mul
      have hY1_eq : Y1 = 3 * A ^ 2 := by rw [hy1, hA]
      have hY2_eq : Y2 = 3 * B ^ 2 := by rw [hy2, hB]
      have hq8 := odd_sq_mod_eight hq_odd
      have hp8 := sq_mod_eight p
      have hB8 := sq_mod_eight B
      have h4p3B : 4 * p ^ 2 + 3 * B ^ 2 = q ^ 2 := by
        have h41 : 4 * Y1 - Y2 = 3 * q ^ 2 := by dsimp [Y1, Y2]; omega
        have h42 : 4 * (3 * A ^ 2) - 3 * B ^ 2 = 3 * q ^ 2 := by rw [← hY1_eq, ← hY2_eq, h41]
        have h43 : 4 * A ^ 2 - B ^ 2 = q ^ 2 := by omega
        have h3p2 : 3 * p ^ 2 = Y1 - Y2 := by dsimp [Y1, Y2]; omega
        rw [hY1_eq, hY2_eq] at h3p2
        omega
      rcases hp8 with hp0 | hp1 | hp4 <;> rcases hB8 with hB0 | hB1 | hB4 <;> omega

end OMA.Proofs.Arxiv2107_03197_R2_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2107_03197_R2_H1_R1.H1 := by
  intro h s u hh hs2 hodd hcop h1 h2
  obtain ⟨v, hv⟩ := Rat.isSquare_intCast_iff.mp h2
  have h1nat : u ^ 2 + h ^ 2 = s ^ 2 := by exact_mod_cast h1
  have h2nat : 8 * h ^ 2 + s ^ 2 = v.natAbs ^ 2 := by
    have hz : (8 * (h : ℤ) ^ 2 + (s : ℤ) ^ 2) = (v.natAbs : ℤ) ^ 2 := by
      calc (8 * (h : ℤ) ^ 2 + (s : ℤ) ^ 2) = v * v := hv
        _ = v ^ 2 := by ring
        _ = (v.natAbs : ℤ) ^ 2 := (Int.natAbs_sq v).symm
    exact_mod_cast hz
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => by
    subst hu0
    have hhs : h = s := Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa using h1nat)
    omega
  exact OMA.Proofs.Arxiv2107_03197_R2_H1_R1_H1.descent h s u v.natAbs hh hu_pos hodd hcop h1nat h2nat
