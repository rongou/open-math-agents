import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R2.H1.R1.H1
-- Credit: @dogaozden (Claude Opus 5.5); the unitary-divisor product formula is from @adammcarter / @mijuny (merged step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1)
-- Each odd p in S gives a factor 2 of 1 + p; the identity's 2-adic valuation is a + 1.

namespace OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1

theorem two_dvd_one_add_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p ^ e := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  rcases hodd with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

theorem one_le_fact_two {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by positivity) (two_dvd_one_add_pow hp hp2)

theorem card_le_sum_fact_two (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => one_le_fact_two (hP p hp).1 (hP p hp).2

theorem sum_v2_S_le {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 1 ≤ a)
    (hP : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := Nat.odd_iff.mp hc
    omega
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hP2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, fun h => (hP p hp).2 (h ▸ h2b)⟩
  generalize hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) = u at heq
  have hu0 : u ≠ 0 := by
    rw [← hu]
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hS0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hSp0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).1.ne_zero)
  have hnd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
    exact (hP2 p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP2 p hp).1).mp hd).symm
  have hB : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hS2 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have key := congrArg (fun x : ℕ => x.factorization 2) heq
  rw [Nat.factorization_mul hu0 hS0, Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hSp0,
    Nat.factorization_mul two_ne_zero hb0] at key
  simp only [Finsupp.add_apply, hS2, hB, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnd] at key
  omega

theorem S_eq_R {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hp2, hd⟩
    have h2 := (hp.pow_dvd_iff_le_factorization hn).mp hd
    exact ⟨⟨hp, (dvd_pow_self p two_ne_zero).trans hd, hn⟩, hp2, by omega⟩
  · rintro ⟨⟨hp, hpn, -⟩, hp2, h1⟩
    have h0 := (hp.dvd_iff_one_le_factorization hn).mp hpn
    exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩


end OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1

open OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1.H1
  intro c hc _ a S
  dsimp only
  intro ha hP heq
  have hsum := sum_v2_S_le hc (by omega) hP heq
  have hne : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, fun h => (hP p hp).2 (by rw [h]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)⟩
  have hcard := card_le_sum_fact_two S (fun _ => 1) hne
  simp only [pow_one] at hcard
  omega
