import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1

import Mathlib

/-!
In the unitary product, primes of even multiplicity contribute at most
one factor of two each. For odd multiplicity a large power of two must
already divide p+1. Thus it suffices to bound the number of primes and
exclude one residue class for primes of odd multiplicity.
-/
-- Source: reductions/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R1.H1.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

private theorem lift {x e : ℕ} (hx : Odd x) (he : Odd e) (k : ℕ)
    (h : 2 ^ k ∣ 1 + x ^ e) : 2 ^ k ∣ 1 + x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih ((pow_dvd_pow 2 (Nat.le_succ k)).trans h)
    have hsq : 1 ≡ x ^ 2 [MOD 2 ^ (k + 1)] := by
      apply Nat.modEq_iff_dvd.mpr
      have ha : (2 : ℤ) ^ k ∣ 1 + (x : ℤ) := by exact_mod_cast hprev
      have hb : (2 : ℤ) ∣ (x : ℤ) - 1 := by
        obtain ⟨t, ht⟩ := hx
        omega
      push_cast
      rw [pow_succ (2 : ℤ) k, show (x : ℤ) ^ 2 - 1 = (1 + (x : ℤ)) * ((x : ℤ) - 1) by ring]
      exact mul_dvd_mul ha hb
    obtain ⟨t, ht⟩ := he
    have hm : x ≡ x ^ e [MOD 2 ^ (k + 1)] := by
      rw [ht, pow_succ x (2 * t), pow_mul x 2 t]
      simpa only [one_pow, one_mul] using (hsq.pow t).mul_right x
    exact ((hm.add_left 1).dvd_iff dvd_rfl).mpr h

private theorem no_four (x : ℕ) : ¬ 4 ∣ 1 + x ^ 2 := by
  rcases Nat.even_or_odd' x with ⟨t, ht | ht⟩
  · have h : x ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
    omega
  · have h : x ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [ht]; ring
    omega

private theorem term_bound {p e b : ℕ} (hp : p.Prime)
    (h : Odd e → p ≠ 2 → ¬ 2 ^ (b + 2) ∣ 1 + p) :
    (1 + p ^ e).factorization 2 ≤ b + 1 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  by_contra! hgt
  have hd : 2 ^ (b + 2) ∣ 1 + p ^ e :=
    (pow_dvd_pow 2 (show b + 2 ≤ padicValNat 2 (1 + p ^ e) by omega)).trans
      (pow_padicValNat_dvd (p := 2) (n := 1 + p ^ e))
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨t, ht⟩ := he
    have h4 : 4 ∣ 1 + p ^ e :=
      (show 4 ∣ 2 ^ (b + 2) from pow_dvd_pow 2 (show 2 ≤ b + 2 by omega)).trans hd
    rw [ht, pow_add, ← pow_two] at h4
    exact no_four _ h4
  · by_cases h2 : p = 2
    · subst p
      have ha : 2 ∣ 1 + 2 ^ e := (dvd_pow_self 2 (by omega : b + 2 ≠ 0)).trans hd
      have hb : 2 ∣ 2 ^ e := dvd_pow_self 2 he.pos.ne'
      omega
    exact h he h2 (lift (hp.odd_of_ne_two h2) he _ hd)

private theorem budget {n b : ℕ}
    (hn : 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h : ∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≠ 2 →
      ¬ 2 ^ (b + 2) ∣ 1 + p) :
    padicValNat 2 n ≤ n.primeFactors.card * (b + 1) := by
  have hf := congrArg (fun m : ℕ => m.factorization 2) hn.2
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at hf
  rw [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p)
      (fun p _ => by omega), Nat.factorization_mul (by decide) hn.1.ne',
      Finsupp.add_apply, Nat.factorization_def n Nat.prime_two] at hf
  have hs : (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2) ≤
      ∑ _p ∈ n.primeFactors, (b + 1) :=
    sum_le_sum fun p hp => term_bound (Nat.prime_of_mem_primeFactors hp) (h p hp)
  rw [sum_const, smul_eq_mul] at hs
  omega

/-- Uniform bound on the number of distinct primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n P r : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 →
    r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ (1 + r ^ n.factorization r) / 2 →
    ((1 + r ^ n.factorization r) / 2) % 2 = 1 →
    (1 + r ^ n.factorization r) / 2 ∣ n →
    Nat.Coprime r ((1 + r ^ n.factorization r) / 2) →
    3 ≤ (1 + P) / 2 → ((1 + P) / 2) % 2 = 1 → (1 + P) / 2 ∣ n → Nat.Coprime P ((1 + P) / 2) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ (1 + P) / 2) →
    1 ≤ padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n → n.primeFactors.card ≤ B

/-- Exclude primes congruent to minus one at one fixed power of two
among the odd primes occurring with odd multiplicity. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 →
    r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ (1 + r ^ n.factorization r) / 2 →
    ((1 + r ^ n.factorization r) / 2) % 2 = 1 →
    (1 + r ^ n.factorization r) / 2 ∣ n →
    Nat.Coprime r ((1 + r ^ n.factorization r) / 2) →
    3 ≤ (1 + P) / 2 → ((1 + P) / 2) % 2 = 1 → (1 + P) / 2 ∣ n → Nat.Coprime P ((1 + P) / 2) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ (1 + P) / 2) →
    1 ≤ padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n →
    ∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≠ 2 → ¬ 2 ^ (B + 2) ∣ 1 + p

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h1
  obtain ⟨B, hB⟩ := h2
  refine ⟨C * (B + 1), fun n P r hn hP h5 h41 hmax hsingle hr h3 hrP h2e hev hdiv
    hodd hdvd hcop h3P hoddP hdvdP hcopP hq ha hda => ?_⟩
  have hc := hC n P r hn hP h5 h41 hmax hsingle hr h3 hrP h2e hev hdiv hodd hdvd
    hcop h3P hoddP hdvdP hcopP hq ha hda
  have hb := hB n P r hn hP h5 h41 hmax hsingle hr h3 hrP h2e hev hdiv hodd hdvd
    hcop h3P hoddP hdvdP hcopP hq ha hda
  exact (budget hn hb).trans (Nat.mul_le_mul_right _ hc)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1_H2_R1
