import OMAReductions.R_oeis_a242169_R1_H3_R1
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.ModEq

/-! A Lucas congruence detects the distinct small prime divisors of a Franel
number from its base-p digits. The two remaining estimates concern that
squarefree product and the extra multiplicities, respectively. The digit
congruence is the classical Lucas theorem for Franel numbers. -/

namespace OMA.R_oeis_a242169_R1_H3_R1_H1_R1

open Finset OMA.S_oeis_a242169

private theorem padded (n B : ℕ) (h : n < B) :
    franel n = ∑ j ∈ range B, (n.choose j)^3 := by
  unfold franel
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hsmall
  have : n < j := by simpa using hsmall
  simp [Nat.choose_eq_zero_of_lt this]

private theorem blocks (f : ℕ → ℕ) (p b : ℕ) :
    ∑ k ∈ range (p*b), f k =
      ∑ i ∈ range b, ∑ j ∈ range p, f (j+p*i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    simp [Nat.add_comm]

/-- The Franel-number specialization of Lucas' congruence. -/
theorem franel_lucas (p n : ℕ) (hp : p.Prime) :
    franel n ≡ franel (n % p) * franel (n / p) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have rem := Nat.mod_lt n hp.pos
  have split := Nat.mod_add_div n p
  have bound : n < p * (n/p+1) := by rw [Nat.mul_succ]; omega
  calc
    franel n = ∑ i ∈ range (n/p+1), ∑ j ∈ range p, (n.choose (j+p*i))^3 :=
      (padded n _ bound).trans (blocks _ _ _)
    _ ≡ ∑ i ∈ range (n/p+1), ∑ j ∈ range p,
        ((n%p).choose j)^3 * ((n/p).choose i)^3 [MOD p] := by
      apply Nat.ModEq.sum
      intro i hi
      apply Nat.ModEq.sum
      intro j hj
      have lt := Finset.mem_range.mp hj
      simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos,
        Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, mul_pow] using
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := j+p*i)).pow 3
    _ = franel (n%p) * franel (n/p) := by
      rw [padded (n%p) p rem]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, franel]

/-- A prime divides the Franel number exactly when it divides a digit's Franel number. -/
theorem prime_dvd_franel_digits (p : ℕ) (hp : p.Prime) (n : ℕ) :
    p ∣ franel n ↔ ∃ d ∈ Nat.digits p n, p ∣ franel d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [franel, hp.not_dvd_one]
    rw [(franel_lucas p n hp).dvd_iff (dvd_refl p), hp.dvd_mul,
      ih (n/p) (Nat.div_lt_self hn hp.one_lt), Nat.digits_of_two_le_of_pos hp.two_le hn]
    simp

/-- Squarefree contribution, detected without factoring the full Franel number. -/
def H1 : Prop := ∀ n : ℕ, 64 < n →
  (∏ p ∈ (range (2*n+1)).filter (fun p => p.Prime ∧ (Nat.digits p n).any (fun d => decide (p ∣ franel d))), p) ≤ 2 ^ (n/2)

/-- Excess multiplicities above the first copy of each small prime. -/
def H2 : Prop := ∀ n : ℕ, 64 < n →
  (∏ p ∈ (range (2*n+1)).filter (fun p => p.Prime ∧ p^2 ∣ franel n),
    p ^ (padicValNat p (franel n) - 1)) ≤ 2 ^ (n-n/2)

theorem main : H1 → H2 → OMA.R_oeis_a242169_R1_H3_R1.H1 := by
  intro hrad hpow n hn
  let S := (franel n).primeFactors.filter (fun p => p ≤ 2*n)
  have positive : 0 < franel n := by
    unfold franel
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0, by simp, by simp⟩
  have support_eq : S = (range (2*n+1)).filter (fun p => p.Prime ∧ (Nat.digits p n).any (fun d => decide (p ∣ franel d))) := by
    ext p
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero positive.ne',
      Finset.mem_range, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hp,hd⟩,hle⟩
      exact ⟨by omega,hp,(prime_dvd_franel_digits p hp n).mp hd⟩
    · rintro ⟨hlt,hp,hd⟩
      exact ⟨⟨hp,(prime_dvd_franel_digits p hp n).mpr hd⟩,by omega⟩
  have first : (∏ p ∈ S, p) ≤ 2 ^ (n/2) := by rw [support_eq]; exact hrad n hn
  let T := (range (2*n+1)).filter (fun p => p.Prime ∧ p^2 ∣ franel n)
  have sub : T ⊆ S := by
    intro p hp
    obtain ⟨hb,hp,h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h2) positive.ne', by simpa using hb⟩
  have extra : (∏ p ∈ S, p ^ ((franel n).factorization p - 1)) ≤ 2 ^ (n-n/2) := by
    calc
      _ = ∏ p ∈ T, p ^ ((franel n).factorization p - 1) := by
        symm
        apply Finset.prod_subset sub
        intro p hs ht
        obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hs
        have pp := Nat.prime_of_mem_primeFactors hm
        have low : (franel n).factorization p < 2 := by
          by_contra! h
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,
            (pp.pow_dvd_iff_le_factorization positive.ne').mpr h⟩)
        rw [show (franel n).factorization p - 1 = 0 by omega, pow_zero]
      _ = ∏ p ∈ T, p ^ (padicValNat p (franel n) - 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2.1]
      _ ≤ _ := hpow n hn
  change (∏ p ∈ S, p ^ (franel n).factorization p) ≤ _
  calc
    _ = ∏ p ∈ S, p * p ^ ((franel n).factorization p - 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have mem := (Finset.mem_filter.mp hp).1
      have hx := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd positive.ne' (Nat.dvd_of_mem_primeFactors mem)
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ = _ := Finset.prod_mul_distrib
    _ ≤ 2 ^ (n/2) * 2 ^ (n-n/2) := Nat.mul_le_mul first extra
    _ = 2 ^ n := by rw [← pow_add]; congr 1; omega

end OMA.R_oeis_a242169_R1_H3_R1_H1_R1
