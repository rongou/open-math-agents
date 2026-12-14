import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1
import Mathlib

open Finset

namespace RareSmallPrimes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53a182f5888be7cd17c9de64edafd76cc2073d35/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R1.H1.lean (accepted proof; reused abundancy lemmas)

theorem index_mul_of_coprime (a b : ℕ) (h : a.Coprime b) :
    (a * b).abundancyIndex = a.abundancyIndex * b.abundancyIndex := by
  simp only [Nat.abundancyIndex, Nat.Coprime.sum_divisors_mul h, Nat.cast_mul]
  ring

theorem prime_power_index_lt (p e : ℕ) (hp : p.Prime) :
    (p ^ e).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  apply (div_lt_div_iff₀ hpow (by linarith : (0 : ℚ) < (p : ℚ) - 1)).2
  have hgeom := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at hgeom
  linarith

theorem index_prod_prime_powers (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ e p).abundancyIndex = ∏ p ∈ s, (p ^ e p).abundancyIndex := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.abundancyIndex]
  | @insert p s hp ih =>
    have hprime : p.Prime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := by
      intro q hq; exact hs q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := by intro heq; subst q; exact hp hq
      have hc : p.Coprime q := hprime.coprime_iff_not_dvd.mpr (by
        intro hdvd
        exact hne ((Nat.prime_dvd_prime_iff_eq hprime (hs' q hq)).mp hdvd))
      exact (hc.pow_left _).pow_right _
    simp only [Finset.prod_insert hp]
    rw [index_mul_of_coprime _ _ hcop, ih hs']

theorem index_factorization (n : ℕ) (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors,
      (p ^ n.factorization p).abundancyIndex := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply index_prod_prime_powers
  exact fun p hp => Nat.prime_of_mem_primeFactors hp

theorem index_factorization_upper (n : ℕ) (hn : n ≠ 0) :
    n.abundancyIndex ≤ ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  rw [index_factorization n hn]
  apply Finset.prod_le_prod
  · intro p hp
    unfold Nat.abundancyIndex
    positivity
  · intro p hp
    exact le_of_lt (prime_power_index_lt p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))

theorem prime_ratio_antitone (p k : ℕ) (hk : 1 < k) (hpk : k ≤ p) :
    (p : ℚ) / ((p : ℚ) - 1) ≤ (k : ℚ) / ((k : ℚ) - 1) := by
  have hkq : (1 : ℚ) < k := by exact_mod_cast hk
  have hpq : (k : ℚ) ≤ p := by exact_mod_cast hpk
  apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)
    (by linarith : (0 : ℚ) < (k : ℚ) - 1)).2
  nlinarith

end RareSmallPrimes

open RareSmallPrimes

private lemma nextPrimeLower {q a b : ℕ} (hp : q.Prime) (ha : a < q)
    (hn : ∀ p ∈ Finset.Ico (a+1) b, ¬ p.Prime) : b ≤ q := by
  by_contra! h
  exact hn q (Finset.mem_Ico.mpr ⟨by omega, h⟩) hp

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1.H4 := by
  intro n hlim ho ha hd h3 hc he1 he2 hn5 hn7 hn
  exfalso
  have hn0 : n ≠ 0 := Nat.ne_of_gt ha.pos
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  let S := n.primeFactors.erase 3
  have hS : S.card = 7 := by rw [Finset.card_erase_of_mem h3mem, hc]
  let f := S.orderEmbOfFin hS
  have hmem (i : Fin 7) : f i ∈ S := S.orderEmbOfFin_mem hS i
  have hp (i : Fin 7) : (f i).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hmem i))
  have hsmall (p : ℕ) (h : p ∈ S) : 17 ≤ p := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hm
    have hn2 : ¬ 2 ∣ n := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hn11 : ¬ 11 ∣ n := hn 11 (by decide)
    have hn13 : ¬ 13 ∣ n := hn 13 (by decide)
    by_contra! hlt
    interval_cases p <;> norm_num at * <;> omega
  have h0 : 17 ≤ f 0 := hsmall _ (hmem 0)
  have h1 : 19 ≤ f 1 := nextPrimeLower (hp 1) (lt_of_le_of_lt h0 (f.strictMono (by decide : (0 : Fin 7) < 1))) (by decide)
  have h2 : 23 ≤ f 2 := nextPrimeLower (hp 2) (lt_of_le_of_lt h1 (f.strictMono (by decide : (1 : Fin 7) < 2))) (by decide)
  have h3' : 29 ≤ f 3 := nextPrimeLower (hp 3) (lt_of_le_of_lt h2 (f.strictMono (by decide : (2 : Fin 7) < 3))) (by decide)
  have h4 : 31 ≤ f 4 := nextPrimeLower (hp 4) (lt_of_le_of_lt h3' (f.strictMono (by decide : (3 : Fin 7) < 4))) (by decide)
  have h5 : 37 ≤ f 5 := nextPrimeLower (hp 5) (lt_of_le_of_lt h4 (f.strictMono (by decide : (4 : Fin 7) < 5))) (by decide)
  have h6 : 41 ≤ f 6 := nextPrimeLower (hp 6) (lt_of_le_of_lt h5 (f.strictMono (by decide : (5 : Fin 7) < 6))) (by decide)
  let b : Fin 7 → ℕ := ![17, 19, 23, 29, 31, 37, 41]
  have hb (i : Fin 7) : b i ≤ f i := by
    fin_cases i <;> assumption
  have hb1 (i : Fin 7) : 1 < b i := by fin_cases i <;> decide
  have hsprod : (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) =
      ∏ i : Fin 7, ((f i : ℕ) : ℚ) / ((f i : ℚ) - 1) := by
    rw [← S.image_orderEmbOfFin_univ hS, Finset.prod_image]
    exact fun _ _ _ _ h => f.injective h
  have hbound : (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ i : Fin 7, (b i : ℚ) / ((b i : ℚ) - 1) := by
    rw [hsprod]
    apply Finset.prod_le_prod
    · intro i hi
      have hfp : 1 < f i := (hp i).one_lt
      have hfp' : (1 : ℚ) < f i := by exact_mod_cast hfp
      positivity
    · intro i hi
      exact prime_ratio_antitone (f i) (b i) (hb1 i) (hb i)
  have hprod := index_factorization_upper n hn0
  have hsplit : (∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) =
    (3 : ℚ) / 2 * ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    rw [← Finset.insert_erase h3mem, Finset.prod_insert (Finset.notMem_erase _ _)]
    norm_num [S]
  rw [hsplit] at hprod
  have hnumer : (3 : ℚ) / 2 * (∏ i : Fin 7, (b i : ℚ) / ((b i : ℚ) - 1)) < 2 := by
    decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge
    (le_of_lt (lt_of_le_of_lt (hprod.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))) hnumer))
