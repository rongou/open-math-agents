import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1

/-!
# Odd-Part Abundancy, Unitary Divisibility, and Mod-4/8 Valuation Bound

From the unitary divisor product formula `∏_{p ∈ n.primeFactors} (1 + p^{e_p}) = 2 * n`,
we prove three consequences for any unitary perfect number `n` with `10 ≤ v_2(n)`:
1. The rational abundancy product over odd prime factors equals `2 * 2^a / (2^a + 1)`.
2. Every odd prime-power factor `q^{e_q}` divides `(1 + 2^a) * ∏_{r ≠ 2, q} (1 + r^{e_r})`.
3. Summing `v_2(1 + p^{e_p}) ≥ 1 + [e_p = 1 ∧ p ≡ 3 (mod 4)] + [e_p = 1 ∧ p ≡ 7 (mod 8)]`
   over odd prime factors bounds the weighted count by `a + 1`.
-/

open Finset
open scoped BigOperators

private lemma unitary_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, mem_erase, mem_filter, mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdne⟩,
        hdvd, hcop⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hn.1] at h1
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (mem_powerset.mp hS₁), ← hf_pf S₂ (mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hsumU, ← hbij]
  have hpoa := prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1.H3 := by
  intro n hn _ _ _ _ _ ha10
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  set P := n.primeFactors.erase 2
  have hsplit_lhs : (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ P, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hf2, mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hsplit_n : 2 ^ padicValNat 2 n * ∏ p ∈ P, p ^ n.factorization p = n := by
    rw [← hf2, mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hpart1 : ∏ p ∈ P, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
    have hprod_eq : ∏ p ∈ P, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
        (∏ p ∈ P, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
          (∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℚ)) := by
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).ne_zero)
      push_cast
      field_simp [hp0]
      ring
    rw [hprod_eq]
    have hden_ne : (∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℚ)) ≠ 0 := by
      apply (prod_pos fun p hp => ?_).ne'
      have := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos
      positivity
    have h2_ne : ((2 : ℚ) ^ padicValNat 2 n + 1) ≠ 0 := by positivity
    have hQ : ((1 + 2 ^ padicValNat 2 n : ℕ) : ℚ) * (∏ p ∈ P, ((1 + p ^ n.factorization p : ℕ) : ℚ)) =
        2 * (((2 ^ padicValNat 2 n : ℕ) : ℚ) * (∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℚ))) := by
      have hN : (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ P, (1 + p ^ n.factorization p) =
          2 * (2 ^ padicValNat 2 n * ∏ p ∈ P, p ^ n.factorization p) := by
        rw [hsplit_lhs, hsplit_n]
      exact_mod_cast hN
    push_cast at hQ
    rw [div_eq_div_iff hden_ne h2_ne]
    push_cast
    linarith
  have hpart2 : ∀ q ∈ P,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ P.erase q, (1 + r ^ n.factorization r) := by
    intro q hq
    have hq_dvd_n : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
    have hq_dvd_2n : q ^ n.factorization q ∣ 2 * n := dvd_mul_of_dvd_right hq_dvd_n 2
    have hsplit_q : (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * ∏ r ∈ P.erase q, (1 + r ^ n.factorization r)) = 2 * n := by
      rw [← hsplit_lhs, ← mul_prod_erase P (fun r => 1 + r ^ n.factorization r) hq]
      ring
    rw [← hsplit_q] at hq_dvd_2n
    have hcop : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left hq_dvd_2n
  have hpart3 : P.card +
      (P.filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      (P.filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1 := by
    have hodd1 : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      intro h; have := (Nat.dvd_add_left h2d).mp h; omega
    have hsum_v2 : ∑ p ∈ P, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1 := by
      have hL0 : 1 + 2 ^ padicValNat 2 n ≠ 0 := by positivity
      have hP0 : ∏ p ∈ P, (1 + p ^ n.factorization p) ≠ 0 :=
        (prod_pos fun _ _ => by positivity).ne'
      have h2n_fac : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
        rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, hf2, add_comm]
      have hfeq := congrArg (fun x => x.factorization 2) hsplit_lhs
      rw [h2n_fac, Nat.factorization_mul hL0 hP0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hodd1, zero_add,
        Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at hfeq
      rw [← hfeq]
      exact sum_congr rfl fun p _ => (Nat.factorization_def _ Nat.prime_two).symm
    have hterm_le : ∀ p ∈ P,
        1 + (if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
          (if n.factorization p = 1 ∧ p % 8 = 7 then 1 else 0) ≤
        padicValNat 2 (1 + p ^ n.factorization p) := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
      have hp2 : p ≠ 2 := (mem_erase.mp hp).1
      have hpodd : p % 2 = 1 := hpP.eq_two_or_odd.resolve_left hp2
      have hpow_odd : p ^ n.factorization p % 2 = 1 := by
        rw [Nat.pow_mod, hpodd, one_pow]; norm_num
      have hne0 : 1 + p ^ n.factorization p ≠ 0 := by positivity
      have hle_of_dvd : ∀ k : ℕ, 2 ^ k ∣ 1 + p ^ n.factorization p →
          k ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
        intro k hk
        rw [← Nat.factorization_def _ Nat.prime_two]
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp hk
      split_ifs with h4 h8 h8'
      · exact hle_of_dvd 3 (by rw [h8.1, pow_one]; omega)
      · exact hle_of_dvd 2 (by rw [h4.1, pow_one]; omega)
      · omega
      · exact hle_of_dvd 1 (by omega)
    have hsum_le := sum_le_sum hterm_le
    rw [hsum_v2, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      sum_boole, sum_boole] at hsum_le
    exact_mod_cast hsum_le
  exact ⟨hpart1, hpart2, hpart3⟩
