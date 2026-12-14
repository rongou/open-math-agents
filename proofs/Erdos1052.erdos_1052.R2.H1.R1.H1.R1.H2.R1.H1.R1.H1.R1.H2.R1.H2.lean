import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.lean (via LTS Wiki)

-- adapted from proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean by @Whiteoak789

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2: for an odd prime power q^e exactly dividing a unitary perfect n, the product formula
-- (q^e + 1) * prod_{p != q} (p^e_p + 1) = 2 n = 2 q^e (n / q^e) and gcd(q^e, q^e + 1) = 1 give both divisibilities.
-- Credit: @Whiteoak789

namespace OMA.P_Erdos1052_upf_split

-- The lemmas below (through pf) are copied from the merged proof file
-- proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R2.H1.lean (which copies them from the merged root reduction Erdos1052.erdos_1052.R2).

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

-- The product formula for the unitary divisor sum, with the factors written p ^ e + 1.
theorem pf : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)


theorem split : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣
        ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
      1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)) := by
  intro n hn q hq
  have hqP : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← pf n hn]
    exact Finset.prod_congr rfl (fun p _ => add_comm _ _)
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqP
  rw [hprod] at hsplit
  set R := ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) with hR
  set Q := q ^ n.factorization q with hQ
  have hQdvd : Q ∣ n := Nat.ordProj_dvd n q
  obtain ⟨m, hm⟩ := hQdvd
  have hQpos : 0 < Q := by
    have : 0 < q := Nat.pos_of_mem_primeFactors hqP
    positivity
  have hmdiv : n / Q = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hQpos
  have hcop : Nat.Coprime Q (1 + Q) := by
    rw [add_comm]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right _)
  have hsplit' : (1 + Q) * R = Q * (2 * m) := by
    rw [hsplit, hm]; ring
  refine ⟨?_, ?_⟩
  · have h1 : Q ∣ (1 + Q) * R := ⟨2 * m, hsplit'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  · rw [hmdiv]
    have h2 : (1 + Q) ∣ Q * (2 * m) := ⟨R, hsplit'.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left h2

end OMA.P_Erdos1052_upf_split

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_upf_split.split
