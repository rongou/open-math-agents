import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1

/-!
An odd prime `r` divides `1 + p` for at most `c + 1` primes `p ∈ S`.

If `k` primes of `S` have `r ∣ 1 + p`, then `r ^ k` divides the left side, hence
`(2 * 2 ^ a) * (c * ∏ p)`. As `r` is odd it divides `c * ∏ p`; the primes of `S` other than `r`
are prime to `r`, and the part of `∏ p` equal to `r` divides `r`, so `r ^ k ∣ c * r` and
`k ≤ v_r(c) + 1 ≤ c + 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1.H3 := by
  classical
  intro c a U S hc hU hS heq r hr hodd
  have := Fact.mk hr
  have h1 : r ^ (S.filter (fun p => r ∣ 1 + p)).card ∣ ∏ p ∈ S, (1 + p) := by
    have e : r ^ (S.filter (fun p => r ∣ 1 + p)).card
        = ∏ p ∈ S.filter (fun p => r ∣ 1 + p), r := by
      rw [Finset.prod_const]
    rw [e]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.1 hp).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  generalize hk : (S.filter (fun p => r ∣ 1 + p)).card = k at h1 ⊢
  have h2 : r ^ k ∣ (2 * 2 ^ a) * (c * ∏ p ∈ S, p) := by
    have e : (2 * 2 ^ a) * (c * ∏ p ∈ S, p) = U * ∏ p ∈ S, (1 + p) := by
      rw [heq]; ring
    rw [e]
    exact Dvd.dvd.mul_left h1 U
  have hr2 : Nat.Coprime r 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    obtain ⟨t, ht⟩ := hodd
    omega
  have h3 : r ^ k ∣ c * ∏ p ∈ S, p := by
    have hco : Nat.Coprime (r ^ k) (2 * 2 ^ a) := by
      rw [← pow_succ']
      exact Nat.Coprime.pow k (a + 1) hr2
    exact hco.dvd_of_dvd_mul_left h2
  have hsplit : ∏ p ∈ S, p
      = (∏ p ∈ S.filter (fun p => p = r), p) * ∏ p ∈ S.filter (fun p => ¬ p = r), p :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p = r) (fun p => p)).symm
  have hAr : (∏ p ∈ S.filter (fun p => p = r), p) ∣ r := by
    have hsub : S.filter (fun p => p = r) ⊆ {r} := by
      intro p hp
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.1 hp).2
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
    rwa [Finset.prod_singleton] at h
  have hBr : Nat.Coprime (r ^ k) (∏ p ∈ S.filter (fun p => ¬ p = r), p) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hr]
    intro hdvd
    obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 hdvd
    have hp' := Finset.mem_filter.1 hp
    have hpr := (Nat.prime_dvd_prime_iff_eq hr (hS p hp'.1)).1 hrp
    exact hp'.2 hpr.symm
  have h4 : r ^ k ∣ c * r := by
    have h' : r ^ k ∣ (c * ∏ p ∈ S.filter (fun p => p = r), p)
        * ∏ p ∈ S.filter (fun p => ¬ p = r), p := by
      rw [mul_assoc, ← hsplit]
      exact h3
    exact (hBr.dvd_of_dvd_mul_right h').trans (Nat.mul_dvd_mul_left c hAr)
  have hc0 : c ≠ 0 := by omega
  have h5 : k ≤ padicValNat r (c * r) :=
    (padicValNat_dvd_iff_le (Nat.mul_ne_zero hc0 hr.ne_zero)).1 h4
  rw [padicValNat.mul hc0 hr.ne_zero, padicValNat_self] at h5
  have h6 : padicValNat r c < c := by
    have hdv : r ^ padicValNat r c ∣ c := pow_padicValNat_dvd
    have hle : r ^ padicValNat r c ≤ c := Nat.le_of_dvd (by omega) hdv
    have hlt : padicValNat r c < r ^ padicValNat r c := Nat.lt_pow_self hr.one_lt
    omega
  omega
