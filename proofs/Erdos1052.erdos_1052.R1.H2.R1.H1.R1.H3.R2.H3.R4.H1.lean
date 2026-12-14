import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H1 := by
  intro n hn S hS hS2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hp2n⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p (by decide)).trans hp2n, hn0⟩⟩
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra h0
    push Not at h0
    have hfac0 : n.factorization 2 = 0 := by omega
    have h2nd : ¬ 2 ∣ n := by
      intro hd
      have := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp hd
      omega
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have h2S : 2 ^ S.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      have hsub : S ⊆ n.primeFactors := hS_sub.trans (Finset.erase_subset 2 _)
      rw [← Finset.prod_sdiff hsub]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨hpp, hp2, _⟩ := (hS p).mp hp
      have hodd_pw : Odd (p ^ n.factorization p) := (Nat.odd_iff.mpr ((hpp.eq_two_or_odd).resolve_left hp2)).pow
      obtain ⟨k, hk⟩ := hodd_pw
      exact ⟨k + 1, by omega⟩
    rw [hprod] at h2S
    have h4 : 2 * 2 ∣ 2 * n := by
      have : 2 ^ 2 ∣ 2 ^ S.card := Nat.pow_dvd_pow 2 hS2
      simpa [pow_two] using this.trans h2S
    exact h2nd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4)
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  set a := n.factorization 2
  set E := n.primeFactors.erase 2
  have hbal : (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) =
      2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by
    have hL : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) :=
      (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
    have hR : n = 2 ^ a * ∏ p ∈ E, p ^ n.factorization p :=
      hself.symm.trans (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    calc (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := hL.symm
      _ = 2 * n := hprod
      _ = 2 * (2 ^ a * ∏ p ∈ E, p ^ n.factorization p) := congrArg (2 * ·) hR
      _ = 2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by rw [pow_succ]; ring
  have hE_odd : ∀ p ∈ E, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
  have h1a : 1 + 2 ^ a ≠ 0 := by positivity
  have hL0 : (∏ p ∈ E, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have h2a0 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hR0 : (∏ p ∈ E, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hE_odd p hp).1.ne_zero
  have hfac := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul h1a hL0, Nat.factorization_mul h2a0 hR0,
      Finsupp.add_apply, Finsupp.add_apply] at hfac
  have hv1a : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hd
    omega
  have hv2a : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hvL : (∏ p ∈ E, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hvR : (∏ p ∈ E, p ^ n.factorization p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hE_odd p hp).1.ne_zero),
        Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hE_odd p hp).1.factorization_pow, Finsupp.single_apply, if_neg (hE_odd p hp).2]
  have hv2_eq : ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
    rw [hv1a, hv2a, hvL, hvR] at hfac; omega
  have h1_le : ∀ p ∈ E, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hodd_p : Odd p := Nat.odd_iff.mpr (((hE_odd p hp).1.eq_two_or_odd).resolve_left (hE_odd p hp).2)
    have hodd_pw : Odd (p ^ n.factorization p) := hodd_p.pow
    obtain ⟨k, hk⟩ := hodd_pw
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have h2_le : ∀ p ∈ E, p % 4 = 3 ∧ Odd (n.factorization p) →
      2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    rintro p _ ⟨hp4, ⟨k, hk⟩⟩
    have hmod_all : ∀ t : ℕ, p ^ (2 * t + 1) % 4 = 3 := by
      intro t
      induction t with
      | zero => simp [hp4]
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
        have hp2 : p ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, hp4]
        rw [hp2]
    have hmod := hmod_all k
    have h4d : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
      rw [hk]; exact Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4d
  have hcard4 : E.card + (E.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ a + 1 := by
    set S3 := E.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
    set S1 := E.filter (fun p => ¬ (p % 4 = 3 ∧ Odd (n.factorization p)))
    have hsplit : ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2 +
        ∑ p ∈ S1, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_filter_add_sum_filter_not E (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) _
    have hcs : S3.card + S1.card = E.card := by
      have h1 := Finset.sum_filter_add_sum_filter_not E (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) (fun _ => (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
    have hS3 : 2 * S3.card ≤ ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2 := by
      calc 2 * S3.card = ∑ _p ∈ S3, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp =>
            h2_le p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hS1 : S1.card ≤ ∑ p ∈ S1, (1 + p ^ n.factorization p).factorization 2 := by
      calc S1.card = ∑ _p ∈ S1, 1 := by simp
        _ ≤ ∑ p ∈ S1, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => h1_le p (Finset.mem_filter.mp hp).1
    omega
  exact ⟨ha1, hS_sub, hv2_eq, hcard4⟩
