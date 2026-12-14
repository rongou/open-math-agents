import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R11.H2.R3.H3.R1.H3.R2.H1: every odd prime q dividing 2^a+1 has exponent at most that of 2^(q-1)-1 plus that of a (lifting the exponent), so 2^a+1 divides a times the product of 2^(q-1)-1 over q up to P, which bounds a
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R2.H1 := by
  have tLg : ∀ p q a : ℕ, p.Prime → p ≠ 2 → q.Prime → p ∣ 1 + q ^ a → (1 + q ^ a).factorization p ≤ (q ^ (p - 1) - 1).factorization p + a.factorization p := by
    intro p q a hp hp2 hq hdiv
    haveI : Fact p.Prime := ⟨hp⟩
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have ha : a ≠ 0 := by
      rintro rfl
      have h2 : p ∣ 2 := by simpa using hdiv
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    have hpq : ¬ p ∣ q := by
      intro h
      have h1 : p ∣ q ^ a := dvd_pow h ha
      have hdiv' : p ∣ q ^ a + 1 := by rwa [add_comm] at hdiv
      have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdiv'
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hcop : Nat.Coprime q p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq).symm
    have hfer : q ^ (p - 1) ≡ 1 [MOD p] := by
      have h := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at h
    have hx1 : 1 < q ^ (p - 1) := Nat.one_lt_pow (by have := hp.two_le; omega) hq.one_lt
    have hxy : p ∣ q ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hx1.le).mp hfer.symm
    have hx : ¬ p ∣ q ^ (p - 1) := fun h => hpq (hp.dvd_of_dvd_pow h)
    have hlte := padicValNat.pow_sub_pow hodd hx1 hxy hx ha
    rw [one_pow] at hlte
    obtain ⟨t, ht⟩ := hodd
    have hdv : 1 + q ^ a ∣ (q ^ (p - 1)) ^ a - 1 := by
      have e : (q ^ (p - 1)) ^ a = ((q ^ a) ^ 2) ^ t := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        have h : p - 1 = 2 * t := by omega
        rw [h]
        ring
      rw [e]
      have h1 : (q ^ a) ^ 2 - 1 ∣ ((q ^ a) ^ 2) ^ t - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow ((q ^ a) ^ 2) 1 t
      have h2 : 1 + q ^ a ∣ (q ^ a) ^ 2 - 1 := by
        have hqa : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq.pos
        obtain ⟨u, hu⟩ : ∃ u, q ^ a = u + 1 := ⟨q ^ a - 1, by omega⟩
        rw [hu]
        refine ⟨u, ?_⟩
        have h : (u + 1) ^ 2 = (1 + (u + 1)) * u + 1 := by ring
        omega
      exact h2.trans h1
    have hne : (q ^ (p - 1)) ^ a - 1 ≠ 0 := by
      have h : 1 < (q ^ (p - 1)) ^ a := Nat.one_lt_pow ha hx1
      omega
    have hmono := (Nat.factorization_le_iff_dvd (by positivity) hne).mpr hdv p
    simp only [Nat.factorization_def _ hp] at hmono ⊢
    rw [hlte] at hmono
    exact hmono
  intro P
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∏ q ∈ Finset.Icc 2 P, (2 ^ (q - 1) - 1) := ⟨_, rfl⟩
  have hfac : ∀ q : ℕ, 2 ≤ q → 2 ^ (q - 1) - 1 ≠ 0 := by
    intro q h2
    have h1 : 2 ^ 1 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_one] at h1
    omega
  have hCpos : 0 < C := by
    rw [hC]
    apply Finset.prod_pos
    intro q hq
    exact Nat.pos_of_ne_zero (hfac q (Finset.mem_Icc.mp hq).1)
  refine ⟨6 * C + 1, ?_⟩
  intro a ha
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · omega
  have key : ∀ q : ℕ, (2 ^ a + 1).factorization q ≤ (C * a).factorization q := by
    intro q
    by_cases hq : q.Prime
    · by_cases hqd : q ∣ 2 ^ a + 1
      · have hqP : q ≤ P := ha q hq hqd
        have hq2 : q ≠ 2 := by
          rintro rfl
          have h1 : 2 ∣ 2 ^ a := dvd_pow_self 2 hpos.ne'
          have h2 : 2 ∣ 1 := (Nat.dvd_add_right h1).mp hqd
          omega
        have hqd' : q ∣ 1 + 2 ^ a := by rwa [add_comm] at hqd
        have h := tLg q 2 a hq hq2 Nat.prime_two hqd'
        have hCq : (2 ^ (q - 1) - 1) ∣ C := by
          rw [hC]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hq.two_le, hqP⟩)
        have hmono := (Nat.factorization_le_iff_dvd (hfac q hq.two_le) hCpos.ne').mpr hCq q
        have e1 : (C * a).factorization q = C.factorization q + a.factorization q := by
          first
            | simp [Nat.factorization_mul hCpos.ne' hpos.ne']
            | (rw [Nat.factorization_mul hCpos.ne' hpos.ne']; rfl)
        have e2 : 2 ^ a + 1 = 1 + 2 ^ a := add_comm _ _
        rw [e1, e2]
        exact le_trans h (Nat.add_le_add_right hmono _)
      · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _
  have hdvd : 2 ^ a + 1 ∣ C * a :=
    (Nat.factorization_le_iff_dvd (by positivity) (Nat.mul_ne_zero hCpos.ne' hpos.ne')).mp key
  have hle : 2 ^ a + 1 ≤ C * a := Nat.le_of_dvd (Nat.mul_pos hCpos hpos) hdvd
  have hk : a / 2 < 2 ^ (a / 2) := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow_self _
      | exact Nat.lt_pow_self (by norm_num)
  have hk2 : 2 ^ (a / 2) * 2 ^ (a / 2) ≤ 2 ^ a := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  by_contra hcon
  have hk3 : 3 * C + 1 ≤ a / 2 := by omega
  have h1 : (3 * C + 1) * (a / 2) ≤ (a / 2) * (a / 2) := Nat.mul_le_mul_right _ hk3
  have h2 : (a / 2) * (a / 2) < 2 ^ (a / 2) * 2 ^ (a / 2) := by
    first
      | exact Nat.mul_self_lt_mul_self hk
      | exact Nat.mul_lt_mul'' hk hk
  have h3 : C * a ≤ C * (2 * (a / 2) + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : C * 1 ≤ C * (a / 2) := Nat.mul_le_mul_left _ (by omega)
  first
    | linarith
    | nlinarith [h1, h2, hk2, hle, h3, h4]
