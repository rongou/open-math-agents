import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1

/-!
# Structural mod-8, 2-adic ledger, and Ω-budget reduction for Erdos1052...R1.H2

Unconditionally from the balance equation and the `gcd ≤ Nat.sqrt c` bound, we derive:
1. `seed_divisibility`: `(2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q)`.
2. For every prime `p ∈ (2 ^ a + 1).primeFactors`: `p % 8 ≠ 7` (by quadratic reciprocity
   for `-1` and `-2` modulo `p`), so `(1 + p).factorization 2 ≤ 2` and
   `p + 1 ≤ 4 * ordCompl[2] (1 + p)`.
3. For every prime `p ∈ (2 ^ a + 1).primeFactors` with `c < p`: `p ∈ S`,
   `(2 ^ a + 1).factorization p = 1`, and `∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q)`.
4. Exact 2-adic ledger:
   `a + 1 = (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) + ∑ q ∈ S, (1 + q).factorization 2`.
5. Prime-multiplicity (`Ω`) budget at cutoff `K = 15`: since every `q ∈ S` with
   `15 < q` and `q % 32 ≠ 31` has `3 ≤ ordCompl[2] (1 + q)`, canceling those shifts yields
   `Ω(2 ^ a + 1) ≤ Ω(c) + 5 + #{q ∈ S | 15 < q ∧ q % 32 = 31}`.

Splitting on whether `S` contains a prime `q > 15` with `q % 32 = 31` produces:
- `H1`: no `q ∈ S` with `15 < q ∧ q % 32 = 31`, giving the uniform `S`-independent bound
  `Ω(2 ^ a + 1) ≤ Ω(c) + 5` and `1 ≤ (1 + q).factorization 2 ≤ 4`, `3 ≤ ordCompl[2] (1 + q)`
  for all `q ∈ S` with `15 < q`.
- `H2`: `∃ q ∈ S, 15 < q ∧ q % 32 = 31`, retaining all five structural invariants above.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H2
-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2

open Finset
open scoped BigOperators

private lemma prime_mod_eight_ne_seven {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : p % 8 ≠ 7 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  have hpow : (2 : ZMod p) ^ a = -1 := by
    push_cast at hz
    linear_combination hz
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsq : ((2 : ZMod p) ^ k) ^ 2 = -1 := by
      rw [← pow_mul, show k * 2 = k + k by ring]
      exact hpow
    have h4 : p % 4 ≠ 3 :=
      ZMod.exists_sq_eq_neg_one_iff.mp ⟨(2 : ZMod p) ^ k, by rw [← sq]; exact hsq.symm⟩
    omega
  · intro h7
    have hsq : ((2 : ZMod p) ^ (k + 1)) ^ 2 = (-2 : ℤ) := by
      have h1 : (2 : ZMod p) ^ (2 * k + 1) = -1 := hpow
      calc
        ((2 : ZMod p) ^ (k + 1)) ^ 2 = 2 * (2 : ZMod p) ^ (2 * k + 1) := by ring
        _ = 2 * (-1) := by rw [h1]
        _ = ((-2 : ℤ) : ZMod p) := by push_cast; ring
    have hneg2_ne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd2 : p ∣ 2 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
        exact Int.natCast_dvd.mp (by simpa using this)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.ne_one)
    have hleg1 : legendreSym p (-2) = 1 :=
      (legendreSym.eq_one_iff p hneg2_ne).mpr ⟨(2 : ZMod p) ^ (k + 1), by rw [← hsq]; ring⟩
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have hp4 : p % 4 = 3 := by omega
      simp [hp4, hodd]
    have htwo : legendreSym p 2 = 1 := by
      rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h7, hodd]
    have hmul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
      simpa using legendreSym.mul p (-1) 2
    rw [hleg1, hneg1, htwo] at hmul
    norm_num at hmul

private lemma shift_two_val_le_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : p % 8 ≠ 7) :
    (1 + p).factorization 2 ≤ 2 ∧ p + 1 ≤ 4 * ordCompl[2] (1 + p) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hnot8 : ¬ 8 ∣ 1 + p := by omega
  have hle : (1 + p).factorization 2 ≤ 2 := by
    by_contra! hgt
    have h3 : 3 ≤ (1 + p).factorization 2 := by omega
    have hd8 : 2 ^ 3 ∣ 1 + p :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h3
    exact hnot8 (by simpa using hd8)
  have hmul : 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) = 1 + p := by
    simpa [Nat.factorization_def] using Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hpow : 2 ^ (1 + p).factorization 2 ≤ 4 := by
    calc
      2 ^ (1 + p).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
      _ = 4 := by norm_num
  have hmul_le : 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) ≤ 4 * ordCompl[2] (1 + p) :=
    Nat.mul_le_mul_right _ hpow
  refine ⟨hle, by omega⟩

private lemma two_adic_ledger {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    a + 1 = (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) +
      ∑ q ∈ S, (1 + q).factorization 2 := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2a0 : (2 ^ a : ℕ) ≠ 0 := (Nat.two_pow_pos a).ne'
  have hnot2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2notmem : 2 ∉ c.primeFactors := fun h => hnot2c (Nat.dvd_of_mem_primeFactors h)
  have hpf_eq : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    ext r
    simp [Finset.mem_insert]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnot2c, add_zero]
  have hfac_c : ∀ r ∈ c.primeFactors, (2 ^ a * c).factorization r = c.factorization r := by
    intro r hr
    have hr2 : r ≠ 2 := fun h => h2notmem (h ▸ hr)
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_apply, if_neg hr2.symm, zero_add]
  have hprod_split : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (1 + 2 ^ a) * ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r) := by
    rw [hpf_eq, Finset.prod_insert h2notmem, hfac2]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by rw [hfac_c r hr]
  have hval := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [hprod_split, mul_assoc] at hval
  have hp1_nz : 1 + 2 ^ a ≠ 0 := by positivity
  have hp2_nz : (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
  have hp3_nz : (∏ q ∈ S, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have hS_odd : ∀ q ∈ S, ¬ 2 ∣ q := fun q hq => by
    have hq2 : q ≠ 2 := by
      intro h
      subst h
      exact (hSp 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact ((hSp q hq).1.odd_of_ne_two hq2).not_two_dvd_nat
  have hS_prod_odd : ¬ 2 ∣ ∏ q ∈ S, q := by
    intro h
    obtain ⟨q, hq, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    exact hS_odd q hq h2q
  have hS_prod_nz : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hSp q hq).1.ne_zero
  have h_not2_pow : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.factorization_mul hp1_nz (mul_ne_zero hp2_nz hp3_nz), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h_not2_pow, zero_add,
    Nat.factorization_mul hp2_nz hp3_nz, Finsupp.add_apply,
    Nat.factorization_prod (fun r _ => by positivity),
    Nat.factorization_prod (fun q _ => by positivity),
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hval
  have hrhs_eq : (2 * (2 ^ a * c) * ∏ q ∈ S, q).factorization 2 = a + 1 := by
    rw [show 2 * (2 ^ a * c) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by rw [pow_succ]; ring]
    rw [Nat.factorization_mul (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc0 hS_prod_nz),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (Nat.Prime.not_dvd_mul Nat.prime_two hnot2c hS_prod_odd),
      add_zero]
  rw [hrhs_eq] at hval
  exact hval.symm

private lemma large_seed_prime_info {c a p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (_ha : 5 ≤ a)
    (hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hdiv : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q))
    (hgcd : Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c)
    (hp_pf : p ∈ (2 ^ a + 1).primeFactors) (hpc : c < p) :
    p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hpF : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp_pf
  have hcpos : 0 < c := hc.pos
  have hpnc : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hcpos hpc
  have hp_prod : p ∣ ∏ q ∈ S, q := by
    have hd : p ∣ c * ∏ q ∈ S, q := (hpF.trans (dvd_mul_right _ _)).trans hdiv
    exact (hp.dvd_mul.mp hd).resolve_left hpnc
  have hpS : p ∈ S := by
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hp_prod
    have heq := ((hSp q hqS).1.dvd_iff_eq hp.ne_one).mp hpq
    exact heq ▸ hqS
  have hno_ord : ∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q) := by
    intro q hqS hpd
    have hpg : p ∣ Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) :=
      Nat.dvd_gcd hpF (hpd.trans (Finset.dvd_prod_of_mem _ hqS))
    have hgpos : 0 < Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have hle : p ≤ Nat.sqrt c := (Nat.le_of_dvd hgpos hpg).trans hgcd
    have hsq : Nat.sqrt c ≤ c := Nat.sqrt_le_self c
    omega
  have hfact1 : (2 ^ a + 1).factorization p = 1 := by
    have hpos : 1 ≤ (2 ^ a + 1).factorization p :=
      hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hpF
    have hle1 : (2 ^ a + 1).factorization p ≤ 1 := by
      by_contra! hgt
      have hp2 : p ^ 2 ∣ 2 ^ a + 1 :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hgt
      have hp2_rhs : p * p ∣ p * (c * ∏ q ∈ S.erase p, q) := by
        have h1 : p ^ 2 ∣ c * ∏ q ∈ S, q := (hp2.trans (dvd_mul_right _ _)).trans hdiv
        rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hpS, pow_two] at h1
        simpa [mul_left_comm, mul_assoc] using h1
      have hp_rem : p ∣ c * ∏ q ∈ S.erase p, q :=
        Nat.dvd_of_mul_dvd_mul_left hp.pos hp2_rhs
      have hp_erase : p ∣ ∏ q ∈ S.erase p, q := (hp.dvd_mul.mp hp_rem).resolve_left hpnc
      obtain ⟨q, hq_er, hpq⟩ :=
        (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hp_erase
      have heq :=
        ((hSp q (Finset.mem_of_mem_erase hq_er)).1.dvd_iff_eq hp.ne_one).mp hpq
      exact Finset.ne_of_mem_erase hq_er heq
    omega
  exact ⟨hpS, hfact1, hno_ord⟩

private lemma ordinary_shift_bounds {q : ℕ} (hq : q.Prime) (hq15 : 15 < q) (hq31 : q % 32 ≠ 31) :
    1 ≤ (1 + q).factorization 2 ∧ (1 + q).factorization 2 ≤ 4 ∧ 3 ≤ ordCompl[2] (1 + q) := by
  have hq2 : q ≠ 2 := by omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have h1q_ne : 1 + q ≠ 0 := by omega
  have h2dvd : 2 ∣ 1 + q := by obtain ⟨k, hk⟩ := hq_odd; omega
  have hj1 : 1 ≤ (1 + q).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two h1q_ne h2dvd
  have hsplit : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hj4 : (1 + q).factorization 2 ≤ 4 := by
    by_contra! hj5
    have h32 : 32 ∣ 1 + q := calc
      32 = 2 ^ 5 := by norm_num
      _ ∣ 2 ^ (1 + q).factorization 2 := Nat.pow_dvd_pow 2 hj5
      _ ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := dvd_mul_right _ _
      _ = 1 + q := hsplit
    omega
  have hu_odd : Odd (ordCompl[2] (1 + q)) := by
    rw [Nat.odd_iff]
    have hndvd : ¬ 2 ∣ ordCompl[2] (1 + q) := Nat.not_dvd_ordCompl Nat.prime_two h1q_ne
    omega
  have hu3 : 3 ≤ ordCompl[2] (1 + q) := by
    by_contra! hu_lt
    have hu1 : ordCompl[2] (1 + q) = 1 := by
      obtain ⟨k, hk⟩ := hu_odd
      omega
    have hpow_le : 2 ^ (1 + q).factorization 2 ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hj4
    rw [hu1, mul_one] at hsplit
    omega
  exact ⟨hj1, hj4, hu3⟩

private def omegaVal (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, m.factorization p

private lemma omegaVal_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    omegaVal (m * n) = omegaVal m + omegaVal n := by
  unfold omegaVal
  rw [Nat.factorization_mul hm hn]
  have hsub_m : m.primeFactors ⊆ (m * n).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right m n) (mul_ne_zero hm hn)
  have hsub_n : n.primeFactors ⊆ (m * n).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left n m) (mul_ne_zero hm hn)
  have hsum_m : ∑ p ∈ (m * n).primeFactors, m.factorization p =
      ∑ p ∈ m.primeFactors, m.factorization p := by
    symm
    apply Finset.sum_subset hsub_m
    intro p _ hp
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have hsum_n : ∑ p ∈ (m * n).primeFactors, n.factorization p =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    symm
    apply Finset.sum_subset hsub_n
    intro p _ hp
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsum_m, hsum_n]

private lemma omegaVal_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) :
    omegaVal m ≤ omegaVal n := by
  obtain ⟨k, rfl⟩ := hd
  have hm : m ≠ 0 := left_ne_zero_of_mul hn
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  rw [omegaVal_mul hm hk]
  omega

private lemma omegaVal_prod {T : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ q ∈ T, f q ≠ 0) :
    omegaVal (∏ q ∈ T, f q) = ∑ q ∈ T, omegaVal (f q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [omegaVal]
  | @insert a s has ih =>
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hprod : ∏ q ∈ s, f q ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert has, omegaVal_mul ha hprod, Finset.sum_insert has, ih hs]

private lemma omegaVal_prime {q : ℕ} (hq : q.Prime) : omegaVal q = 1 := by
  unfold omegaVal
  rw [hq.primeFactors, Finset.sum_singleton, hq.factorization_self]

private lemma one_le_omegaVal_of_one_lt {m : ℕ} (hm : 1 < m) : 1 ≤ omegaVal m := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  have h1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd (by omega) hpd
  have hle : m.factorization p ≤ ∑ r ∈ m.primeFactors, m.factorization r :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpf
  exact h1.trans hle

private lemma omega_budget_bound {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hdiv : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q)) :
    omegaVal (2 ^ a + 1) ≤
      omegaVal c + (S.filter (fun q => q ≤ 15)).card +
        (S.filter (fun q => 15 < q ∧ q % 32 = 31)).card := by
  have hc_ne : c ≠ 0 := hc.pos.ne'
  have hF_ne : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero (2 ^ a)
  have hS_ne : ∀ q ∈ S, q ≠ 0 := fun q hq => (hSp q hq).1.ne_zero
  have hprodS_ne : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hS_ne
  have hord_ne : ∀ q ∈ S, ordCompl[2] (1 + q) ≠ 0 := fun q _ =>
    (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have hprod_ord_ne : ∏ q ∈ S, ordCompl[2] (1 + q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hord_ne
  have hle := omegaVal_le_of_dvd (mul_ne_zero hc_ne hprodS_ne) hdiv
  rw [omegaVal_mul hF_ne hprod_ord_ne,
    omegaVal_mul hc_ne hprodS_ne,
    omegaVal_prod _ hord_ne,
    omegaVal_prod (fun q : ℕ => q) hS_ne] at hle
  have hsum_S : ∑ q ∈ S, omegaVal q = S.card := by
    calc ∑ q ∈ S, omegaVal q = ∑ _q ∈ S, 1 := Finset.sum_congr rfl fun q hq => omegaVal_prime (hSp q hq).1
      _ = S.card := by simp
  rw [hsum_S] at hle
  let S_small := S.filter (fun q => q ≤ 15)
  let S_large := S.filter (fun q => ¬ q ≤ 15)
  let S_31 := S_large.filter (fun q => q % 32 = 31)
  let S_ord := S_large.filter (fun q => q % 32 ≠ 31)
  have hcard1 : S_small.card + S_large.card = S.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ 15) (fun _ => (1 : ℕ))
    simpa [S_small, S_large] using h
  have hcard2 : S_31.card + S_ord.card = S_large.card := by
    have h := Finset.sum_filter_add_sum_filter_not S_large (fun q => q % 32 = 31) (fun _ => (1 : ℕ))
    simpa [S_31, S_ord] using h
  have hS31_eq : S_31 = S.filter (fun q => 15 < q ∧ q % 32 = 31) := by
    ext q
    simp only [S_31, S_large, Finset.mem_filter, not_le]
    tauto
  have hord_sub : S_ord ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hord_sum : S_ord.card ≤ ∑ q ∈ S, omegaVal (ordCompl[2] (1 + q)) := by
    have h1 : S_ord.card ≤ ∑ q ∈ S_ord, omegaVal (ordCompl[2] (1 + q)) := by
      calc S_ord.card = ∑ _q ∈ S_ord, 1 := by simp
        _ ≤ ∑ q ∈ S_ord, omegaVal (ordCompl[2] (1 + q)) := by
          apply Finset.sum_le_sum
          intro q hq
          have hql := Finset.mem_filter.mp hq
          have hqL := Finset.mem_filter.mp hql.1
          have hq15 : 15 < q := by omega
          have h3 := (ordinary_shift_bounds (hSp q hqL.1).1 hq15 hql.2).2.2
          exact one_le_omegaVal_of_one_lt (by omega)
    exact h1.trans (Finset.sum_le_sum_of_subset hord_sub)
  rw [← hS31_eq]
  change omegaVal (2 ^ a + 1) ≤ omegaVal c + S_small.card + S_31.card
  omega

private lemma small_S_card_le_five {c a : ℕ} {S : Finset ℕ}
    (hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) (ha : 1 ≤ a) :
    (S.filter (fun q => q ≤ 15)).card ≤ 5 := by
  have h2div : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hsub : S.filter (fun q => q ≤ 15) ⊆ ({3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqS, hq15⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqnd⟩ := hSp q hqS
    have hq2 : q ≠ 2 := fun h => hqnd (h ▸ h2div)
    interval_cases q <;> first
      | exact absurd hqp (by decide)
      | contradiction
      | decide
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Non-exceptional case (`∀ q ∈ S, 15 < q → q % 32 ≠ 31`): `2 ^ a + 1` has at most
`Ω(c) + 5` prime factors counted with multiplicity, every `q ∈ S` with `15 < q` satisfies
`1 ≤ v_2(1 + q) ≤ 4` and `3 ≤ ordCompl[2](1 + q)`, and all structural mod-8,
large-seed-prime, and 2-adic ledger invariants hold. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) →
      (∀ p ∈ (2 ^ a + 1).primeFactors,
        p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧ p + 1 ≤ 4 * ordCompl[2] (1 + p)) →
      (∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
        p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q)) →
      a + 1 = (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) +
        ∑ q ∈ S, (1 + q).factorization 2 →
      (∀ q ∈ S, 15 < q →
        q % 32 ≠ 31 ∧ 1 ≤ (1 + q).factorization 2 ∧ (1 + q).factorization 2 ≤ 4 ∧
          3 ≤ ordCompl[2] (1 + q)) →
      (∑ p ∈ (2 ^ a + 1).primeFactors, (2 ^ a + 1).factorization p) ≤
        (∑ r ∈ c.primeFactors, c.factorization r) + 5 →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

/-- Exceptional case (`∃ q ∈ S, 15 < q ∧ q % 32 = 31`): retains `seed_divisibility`,
the mod-8 / 2-adic shift bounds, large-seed-prime classification, 2-adic ledger, and
the `Ω`-budget bound in terms of `#{q ∈ S | 15 < q ∧ q % 32 = 31}`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) →
      (∀ p ∈ (2 ^ a + 1).primeFactors,
        p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧ p + 1 ≤ 4 * ordCompl[2] (1 + p)) →
      (∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
        p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q)) →
      a + 1 = (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) +
        ∑ q ∈ S, (1 + q).factorization 2 →
      (∃ q ∈ S, 15 < q ∧ q % 32 = 31) →
      (∑ p ∈ (2 ^ a + 1).primeFactors, (2 ^ a + 1).factorization p) ≤
        (∑ r ∈ c.primeFactors, c.factorization r) + 5 +
          (S.filter (fun q => 15 < q ∧ q % 32 = 31)).card →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 c hc hpower
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpower
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpower
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha5 hS4 hSI hSp hbal hgcd
  have hdiv : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal
  have hmod8 : ∀ p ∈ (2 ^ a + 1).primeFactors,
      p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧ p + 1 ≤ 4 * ordCompl[2] (1 + p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2).mp hpd)
    have h8 := prime_mod_eight_ne_seven hpp hp2 hpd
    exact ⟨h8, shift_two_val_le_two hpp hp2 h8⟩
  have hlarge : ∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
      p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ ordCompl[2] (1 + q) :=
    fun p hp hpc => large_seed_prime_info hc ha5 hSp hdiv hgcd hp hpc
  have hledger : a + 1 = (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) +
      ∑ q ∈ S, (1 + q).factorization 2 :=
    two_adic_ledger hc ha5 hSp hbal
  have homega := omega_budget_bound hc hSp hdiv
  have hsmall := small_S_card_le_five hSp (by omega)
  by_cases hex : ∃ q ∈ S, 15 < q ∧ q % 32 = 31
  · have homega_ex : (∑ p ∈ (2 ^ a + 1).primeFactors, (2 ^ a + 1).factorization p) ≤
        (∑ r ∈ c.primeFactors, c.factorization r) + 5 +
          (S.filter (fun q => 15 < q ∧ q % 32 = 31)).card := by
      change omegaVal (2 ^ a + 1) ≤ omegaVal c + 5 +
        (S.filter (fun q => 15 < q ∧ q % 32 = 31)).card
      omega
    have hle := hB₂ a S ha5 hS4 hSI hSp hbal hgcd hdiv hmod8 hlarge hledger hex homega_ex
    have hsub : (2 ^ a + 1).primeFactors.filter (fun p => max B₁ B₂ < p) ⊆
        (2 ^ a + 1).primeFactors.filter (fun p => B₂ < p) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpf, lt_of_le_of_lt (le_max_right B₁ B₂) hlt⟩
    exact (Finset.card_le_card hsub).trans hle
  · have hS31_empty : S.filter (fun q => 15 < q ∧ q % 32 = 31) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hbad
      exact hex ⟨q, hq, hbad⟩
    have homega_ord : (∑ p ∈ (2 ^ a + 1).primeFactors, (2 ^ a + 1).factorization p) ≤
        (∑ r ∈ c.primeFactors, c.factorization r) + 5 := by
      change omegaVal (2 ^ a + 1) ≤ omegaVal c + 5
      rw [hS31_empty, Finset.card_empty, add_zero] at homega
      omega
    have hord_all : ∀ q ∈ S, 15 < q →
        q % 32 ≠ 31 ∧ 1 ≤ (1 + q).factorization 2 ∧ (1 + q).factorization 2 ≤ 4 ∧
          3 ≤ ordCompl[2] (1 + q) := by
      intro q hqS hq15
      have hq31 : q % 32 ≠ 31 := fun h => hex ⟨q, hqS, hq15, h⟩
      exact ⟨hq31, ordinary_shift_bounds (hSp q hqS).1 hq15 hq31⟩
    have hle := hB₁ a S ha5 hS4 hSI hSp hbal hgcd hdiv hmod8 hlarge hledger hord_all homega_ord
    have hsub : (2 ^ a + 1).primeFactors.filter (fun p => max B₁ B₂ < p) ⊆
        (2 ^ a + 1).primeFactors.filter (fun p => B₁ < p) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpf, lt_of_le_of_lt (le_max_left B₁ B₂) hlt⟩
    exact (Finset.card_le_card hsub).trans hle

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2
