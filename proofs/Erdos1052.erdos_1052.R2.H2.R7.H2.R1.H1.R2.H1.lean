import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2

/-!
Proof of `OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2.H1`:
when `b = 2 ^ a * (19 ^ 2 * 181 ^ h)` with `a % 4 = 2`, `5 ∣ 1 + 2 ^ a ∣ u` forces `5 ∈ S`,
then `3 ∣ 1 + 5` forces `3 ∈ S`, and since neither `3` nor `5` divides `2 * b`, each appears
with multiplicity `1` on the right-hand side, forcing `Nat.Coprime (1 + p) 15` for all other `p ∈ S`.
-/

private lemma five_dvd_one_add_two_pow {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma not_sq_dvd_rhs {r M : ℕ} {S : Finset ℕ} (hr : r.Prime)
    (hS : ∀ p ∈ S, p.Prime) (hrM : ¬ r ∣ M) (hrS : r ∈ S) :
    ¬ r * r ∣ M * ∏ p ∈ S, p := by
  intro hd
  rw [← Finset.mul_prod_erase S (fun p => p) hrS, ← mul_assoc, mul_comm M r, mul_assoc] at hd
  have hd' : r ∣ M * ∏ p ∈ S.erase r, p := Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp hd' with hM | hP
  · exact hrM hM
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hP
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hr (hS q hqS)).mp hrq).symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2.H1 := by
  intro a h S ha18 ha4 hh4
  dsimp only
  set b := 2 ^ a * (19 ^ 2 * 181 ^ h) with hb_def
  set u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) with hu_def
  intro hS heq
  have hb_pos : 0 < b := by positivity
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have h5p : Nat.Prime 5 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h5_not_dvd : ¬ 5 ∣ 2 * b := by
    rw [hb_def]
    intro hd
    rcases h5p.dvd_mul.mp hd with h2 | hrest
    · norm_num at h2
    · rcases h5p.dvd_mul.mp hrest with h2a | h19181
      · exact absurd (h5p.dvd_of_dvd_pow h2a) (by norm_num)
      · rcases h5p.dvd_mul.mp h19181 with h19 | h181
        · exact absurd (h5p.dvd_of_dvd_pow h19) (by norm_num)
        · exact absurd (h5p.dvd_of_dvd_pow h181) (by norm_num)
  have h3_not_dvd : ¬ 3 ∣ 2 * b := by
    rw [hb_def]
    intro hd
    rcases h3p.dvd_mul.mp hd with h2 | hrest
    · norm_num at h2
    · rcases h3p.dvd_mul.mp hrest with h2a | h19181
      · exact absurd (h3p.dvd_of_dvd_pow h2a) (by norm_num)
      · rcases h3p.dvd_mul.mp h19181 with h19 | h181
        · exact absurd (h3p.dvd_of_dvd_pow h19) (by norm_num)
        · exact absurd (h3p.dvd_of_dvd_pow h181) (by norm_num)
  have h2_mem : 2 ∈ b.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hb_ne⟩
    rw [hb_def]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h2_fac : b.factorization 2 = a := by
    rw [hb_def, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 19),
      Finsupp.single_eq_of_ne (by norm_num),
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 181),
      Finsupp.single_eq_of_ne (by norm_num)]
    omega
  have h5_u : 5 ∣ u := by
    have hd : 1 + 2 ^ b.factorization 2 ∣ u :=
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) h2_mem
    rw [h2_fac] at hd
    exact (five_dvd_one_add_two_pow ha4).trans hd
  have h5_mem : 5 ∈ S := by
    have hd : 5 ∣ (2 * b) * ∏ p ∈ S, p := by
      rw [← heq]
      exact dvd_mul_of_dvd_left h5_u _
    rcases h5p.dvd_mul.mp hd with h2b | hP
    · exact absurd h2b h5_not_dvd
    · obtain ⟨q, hq, h5q⟩ := (h5p.prime.dvd_finsetProd_iff _).mp hP
      have hq5 : 5 = q := (Nat.prime_dvd_prime_iff_eq h5p (hS q hq).1).mp h5q
      exact hq5 ▸ hq
  have h3_mem : 3 ∈ S := by
    have h6 : 1 + 5 ∣ ∏ p ∈ S, (1 + p) := Finset.dvd_prod_of_mem (fun p => 1 + p) h5_mem
    have h3_prod : 3 ∣ ∏ p ∈ S, (1 + p) := (by norm_num : 3 ∣ 1 + 5).trans h6
    have hd : 3 ∣ (2 * b) * ∏ p ∈ S, p := by
      rw [← heq]
      exact dvd_mul_of_dvd_right h3_prod _
    rcases h3p.dvd_mul.mp hd with h2b | hP
    · exact absurd h2b h3_not_dvd
    · obtain ⟨q, hq, h3q⟩ := (h3p.prime.dvd_finsetProd_iff _).mp hP
      have hq3 : 3 = q := (Nat.prime_dvd_prime_iff_eq h3p (hS q hq).1).mp h3q
      exact hq3 ▸ hq
  have h5_nosq := not_sq_dvd_rhs h5p (fun p hp => (hS p hp).1) h5_not_dvd h5_mem
  have h3_nosq := not_sq_dvd_rhs h3p (fun p hp => (hS p hp).1) h3_not_dvd h3_mem
  refine ⟨h5_mem, h3_mem, ?_⟩
  intro p hp hp5 hp3
  have hnot5 : ¬ 5 ∣ 1 + p := by
    intro h5p'
    apply h5_nosq
    rw [← heq]
    exact mul_dvd_mul h5_u (h5p'.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hp))
  have hnot3 : ¬ 3 ∣ 1 + p := by
    intro h3p'
    apply h3_nosq
    rw [← heq]
    have hp_er : p ∈ S.erase 5 := Finset.mem_erase.mpr ⟨hp5, hp⟩
    have hmul : (1 + 5) * (1 + p) ∣ ∏ q ∈ S, (1 + q) := by
      rw [← Finset.mul_prod_erase S (fun q => 1 + q) h5_mem]
      exact mul_dvd_mul_left (1 + 5) (Finset.dvd_prod_of_mem (fun q => 1 + q) hp_er)
    exact dvd_mul_of_dvd_right ((mul_dvd_mul (by norm_num : 3 ∣ 1 + 5) h3p').trans hmul) u
  have hc3 : Nat.Coprime (1 + p) 3 := (h3p.coprime_iff_not_dvd.mpr hnot3).symm
  have hc5 : Nat.Coprime (1 + p) 5 := (h5p.coprime_iff_not_dvd.mpr hnot5).symm
  simpa only [show (3 * 5 : ℕ) = 15 by norm_num] using hc3.mul_right hc5
