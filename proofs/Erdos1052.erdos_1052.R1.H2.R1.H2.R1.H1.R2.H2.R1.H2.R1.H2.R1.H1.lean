import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-
Adapted from merged Apache-2.0-licensed sources in
https://github.com/lefttosolve2/open-math-agents
at main commit 8c2e948ada22735a7845752402ace851a933282f.

The master32 inequality adapts master by @adammcarter in
reductions/Erdos1052.erdos_1052.R1.H2.R1.lean,
changing the exponent threshold from 10 to 32 and its corresponding factor.

The balance preparation in H1Proof.core adapts chain_core by @zimmmo in
reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.lean.
The parent bounds and the weights for the 37 branch are new.
-/

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace OMA.Erdos1052Aux

set_option maxHeartbeats 4000000 in
theorem master32 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 32 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 4294967297 / 4294967296 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (2101 / 2097) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3 : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 4294967297 / 4294967296 := by
    have h2 : (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 32 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 4294967297 / 4294967296 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      4294967297 / 4294967296 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 4294967297 / 4294967296 * ((K' : ℚ) / K) *
          ((∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 4294967297 / 4294967296 * ((K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 4294967297 / 4294967296 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith


end OMA.Erdos1052Aux

namespace H1Bounds

set_option maxHeartbeats 4000000 in
theorem parent127 {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (h3 : p % 3 = 1)
    (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → 127 ≤ r) :
    32257 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hpj⟩ : ∃ j : ℕ, p = 762 * j + 253 := ⟨p / 762, by omega⟩
  have hj : j ≤ 41 := by omega
  interval_cases j <;> norm_num at hpj <;> subst p <;> norm_num at hp
  · have h := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega

set_option maxHeartbeats 4000000 in
theorem parent37 {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (ho : p % 2 = 1) (h3 : p % 3 = 1) (hd : 37 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → 37 ≤ r)
    (hcl : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → r ∈ P)
    (hno : ∀ r ∈ ({11, 13, 17, 23, 29, 31, 41, 43, 53, 59, 61, 67, 73, 97, 103} : Finset ℕ), r ∉ P) : 9397 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hpj⟩ : ∃ j : ℕ, p = 222 * j + 73 := ⟨p / 222, by omega⟩
  have hj : j ≤ 41 := by omega
  interval_cases j <;> norm_num at hpj <;> subst p <;> norm_num at hp
  · exact hno 73 (by norm_num) hpP
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 43 (by norm_num) (hcl 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 61 (by norm_num) (hcl 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 67 (by norm_num) (hcl 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h := hmin 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 41 (by norm_num) (hcl 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 97 (by norm_num) (hcl 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 103 (by norm_num) (hcl 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 59 (by norm_num) (hcl 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

set_option maxHeartbeats 4000000 in
theorem parent7small {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (ho : p % 2 = 1) (h3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → 7 ≤ r)
    (hcl : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → r ∈ P)
    (hno : ∀ r ∈ ({11, 13, 17, 23, 29, 31, 41, 43, 53, 59, 61, 67, 73, 97, 103} : Finset ℕ), r ∉ P)
    (hsq : ¬ 7 * 7 ∣ p + 1) : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hpj⟩ : ∃ j : ℕ, p = 42 * j + 13 := ⟨p / 42, by omega⟩
  have hj : j ≤ 4 := by omega
  interval_cases j <;> norm_num at hpj <;> subst p <;> norm_num at hp
  · exact hno 13 (by norm_num) hpP
  · exact hno 97 (by norm_num) hpP
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 13 (by norm_num) (hcl 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

set_option maxHeartbeats 4000000 in
theorem parent7big {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (ho : p % 2 = 1) (h3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → 7 ≤ r)
    (hcl : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → r ∈ P)
    (hno : ∀ r ∈ ({11, 13, 17, 23, 29, 31, 41, 43, 53, 59, 61, 67, 73, 97, 103} : Finset ℕ), r ∉ P)
    (hsq : ¬ 7 * 7 ∣ p + 1)
    (hno223 : 223 ∉ P) (h19 : ∀ r ∈ P, 19 ∣ r + 1 → r = 37) : 1777 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hpj⟩ : ∃ j : ℕ, p = 42 * j + 13 := ⟨p / 42, by omega⟩
  have hj : j ≤ 41 := by omega
  interval_cases j <;> norm_num at hpj <;> subst p <;> norm_num at hp
  · exact hno 13 (by norm_num) hpP
  · exact hno 97 (by norm_num) hpP
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 13 (by norm_num) (hcl 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno223 hpP
  · exact hno 11 (by norm_num) (hcl 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 31 (by norm_num) (hcl 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 43 (by norm_num) (hcl 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 23 (by norm_num) (hcl 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 13 (by norm_num) (hcl 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 29 (by norm_num) (hcl 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 61 (by norm_num) (hcl 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 67 (by norm_num) (hcl 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hno 73 (by norm_num) (hcl 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := h19 1063 hpP (by norm_num)
    omega
  · exact hno 11 (by norm_num) (hcl 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 53 (by norm_num) (hcl 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact hsq (by norm_num)
  · have h := hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact hno 11 (by norm_num) (hcl 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end H1Bounds

namespace H1Proof

set_option maxHeartbeats 16000000 in
theorem core {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 32 ≤ padicValNat 2 n)
    (h3d : 3 ∣ n) (h5d : 5 ∣ n) (h7d : 7 ∣ n) (h19 : 19 ∣ n)
    (h13 : ¬ 13 ∣ n) (h37 : 37 ∣ n)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ N → p % 3 = 1) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 32 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have hmemP : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N),
      q.Prime ∧ q ∣ n ∧ q ∉ N := fun q hq => by
    obtain ⟨h1, hqN⟩ := Finset.mem_filter.mp hq
    have hq' := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hq', Nat.dvd_of_mem_primeFactors hq', hqN⟩
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N) := ⟨_, rfl⟩
  rw [← hPd] at E hP hmemP
  have h19P : 19 ∈ P := by
    rw [hPd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩⟩, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.small_notMem hN (by norm_num)⟩
  obtain ⟨S1, -, S2, -, -, S5, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  -- facts about a prime of P
  have hodd : ∀ p ∈ P, p % 2 = 1 := fun p hp => by
    rcases (hP p hp).1.eq_two_or_odd with he | ho
    · exact absurd he (hP p hp).2
    · exact ho
  have hm3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp e3 e5 =>
    hmod p (Nat.mem_primeFactors.mpr ⟨(hmemP p hp).1, (hmemP p hp).2.1, hn0⟩) (hP p hp).2 e3 e5
      (hmemP p hp).2.2
  have hsmallmem : ∀ c : ℕ, c.Prime → c ≠ 2 → c < 128 → c ∣ n → c ∈ P := by
    intro c hc hc2 hc128 hcn
    rw [hPd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc2,
      Nat.mem_primeFactors.mpr ⟨hc, hcn, hn0⟩⟩, small_notMem hN hc128⟩
  have h3P : 3 ∈ P := hsmallmem 3 (by norm_num) (by norm_num) (by norm_num) h3d
  have h5P : 5 ∈ P := hsmallmem 5 (by norm_num) (by norm_num) (by norm_num) h5d
  have h7P : 7 ∈ P := hsmallmem 7 (by norm_num) (by norm_num) (by norm_num) h7d
  have h37P : 37 ∈ P := hsmallmem 37 (by norm_num) (by norm_num) (by norm_num) h37
  have hcl : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c < 128 → c ∣ p + 1 → c ∈ P := by
    intro p hp c hc hc2 hc128 hcd
    exact S1 c hc hc2 (small_notMem hN hc128) p hp hcd
  have habund : ∀ A : Finset ℕ, A ⊆ P → ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p :=
    fun A hA => S_abund hP (K_pos hN hK) hK1 E hA
  have hn31 : 31 ∉ P := by
    intro h31P
    have hA : ({3, 5, 7, 19, 37, 31} : Finset ℕ) ⊆ P := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hh := habund _ hA
    norm_num at hh
  have hn73 : 73 ∉ P := by
    intro h73P
    have hA : ({3, 5, 7, 19, 37, 73} : Finset ℕ) ⊆ P := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hh := habund _ hA
    norm_num at hh
  have hn13 : 13 ∉ P := fun hp => h13 (hmemP 13 hp).2.1
  have hn_mod : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c % 3 ≠ 1 → c ∉ P :=
    fun c hc3 hc5 hcm hcP => hcm (hm3 c hcP hc3 hc5)
  have hn11 : 11 ∉ P := hn_mod 11 (by norm_num) (by norm_num) (by norm_num)
  have hn17 : 17 ∉ P := hn_mod 17 (by norm_num) (by norm_num) (by norm_num)
  have hn23 : 23 ∉ P := hn_mod 23 (by norm_num) (by norm_num) (by norm_num)
  have hn29 : 29 ∉ P := hn_mod 29 (by norm_num) (by norm_num) (by norm_num)
  have hn41 : 41 ∉ P := hn_mod 41 (by norm_num) (by norm_num) (by norm_num)
  have hn53 : 53 ∉ P := hn_mod 53 (by norm_num) (by norm_num) (by norm_num)
  have hn59 : 59 ∉ P := hn_mod 59 (by norm_num) (by norm_num) (by norm_num)
  have hn43 : 43 ∉ P := fun hp => hn11 (hcl 43 hp 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn61 : 61 ∉ P := fun hp => hn31 (hcl 61 hp 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn67 : 67 ∉ P := fun hp => hn17 (hcl 67 hp 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn103 : 103 ∉ P := fun hp => hn13 (hcl 103 hp 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hsq7 : ∀ p ∈ P, ¬ 7 * 7 ∣ p + 1 :=
    S5 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num))
  have hn97 : 97 ∉ P := fun hp => hsq7 97 hp (by norm_num)
  have hno : ∀ r ∈ ({11, 13, 17, 23, 29, 31, 41, 43, 53, 59, 61, 67, 73, 97, 103} : Finset ℕ), r ∉ P := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpar19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 37 := by
    intro p hp hd
    exact S2 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num))
      p hp 37 h37P hd (by norm_num)
  have hn223 : 127 ∈ P → 223 ∉ P := by
    intro h127P h223P
    have hA : ({3, 5, 7, 19, 37, 127, 223} : Finset ℕ) ⊆ P := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hh := habund _ hA
    norm_num at hh
  have hmod_parent : ∀ p ∈ P, ∀ c : ℕ, 7 ≤ c → c ∣ p + 1 → p % 3 = 1 := by
    intro p hp c hc hd
    apply hm3 p hp
    · intro he; subst p
      have := Nat.le_of_dvd (by norm_num : 0 < 3 + 1) hd
      exact (by decide : ¬ (7 : ℕ) ≤ 4) (hc.trans this)
    · intro he; subst p
      have := Nat.le_of_dvd (by norm_num : 0 < 5 + 1) hd
      exact (by decide : ¬ (7 : ℕ) ≤ 6) (hc.trans this)
  by_cases h127P : 127 ∈ P
  · let w : ℚ := (38 / 37) * (9398 / 9396)
    let β : ℕ → ℚ := fun p => if p = 3 then (4 / 3) * (6 / 5) * (20 / 19) * w else
      if p = 5 then (6 / 5) * (20 / 19) * w else if p = 19 then (20 / 19) * w else
      if p = 37 then w else if p = 7 then (8 / 7) * (1778 / 1776) else
      if p = 31 then 1 else if p = 127 then (128 / 127) * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst p; norm_num [β, w]
      by_cases e5 : p = 5
      · subst p; norm_num [β, w]
      by_cases e19 : p = 19
      · subst p; norm_num [β, w]
      by_cases e37 : p = 37
      · subst p; norm_num [β, w]
      by_cases e7 : p = 7
      · subst p; norm_num [β, w]
      by_cases e31 : p = 31
      · exact (hn31 (e31 ▸ hp)).elim
      by_cases e127 : p = 127
      · subst p; norm_num [β, w]
      simp only [β, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    refine OMA.Erdos1052Aux.master32 hP hN hK ⟨hK1, hK2⟩ E hm β hB ?_ ?_ ?_
    · intro p hp c hc hd hmin hne
      have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → c ≤ r :=
        fun r hr hr2 hr128 hrd => hmin r hr hr2 (small_notMem hN hr128) hrd
      by_cases e3 : c = 3
      · subst c
        have hp5 : p = 5 := by
          by_contra hne5
          have hp3 : p ≠ 3 := by intro he; subst p; norm_num at hd
          have := hm3 p hp hp3 hne5
          clear * - this hd
          omega
        subst p
        norm_num [β, w]
      by_cases e5 : c = 5
      · subst c
        have hp19 : p = 19 := S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num))
          p hp 19 h19P hd (by norm_num)
        subst p
        norm_num [β, w]
      by_cases e19 : c = 19
      · subst c
        have hp37 := hpar19 p hp hd
        subst p
        norm_num [β, w]
      by_cases e37 : c = 37
      · subst c
        have hge := H1Bounds.parent37 (hP p hp).1 hp (hodd p hp)
          (hmod_parent p hp 37 (by norm_num) hd) hd hmin' (hcl p hp) hno
        have hh := step_ge (c := 37) (t := 9397) (x := β p)
          (y := (38 / 37 : ℚ) * (9398 / 9396)) (by norm_num) hge (hB p hp).2 (by norm_num)
        simpa [β, w] using hh
      by_cases e7 : c = 7
      · subst c
        have hge := H1Bounds.parent7big (hP p hp).1 hp (hodd p hp)
          (hmod_parent p hp 7 (by norm_num) hd) hd hmin' (hcl p hp) hno (hsq7 p hp)
          (hn223 h127P) hpar19
        have hh := step_ge (c := 7) (t := 1777) (x := β p)
          (y := (8 / 7 : ℚ) * (1778 / 1776)) (by norm_num) hge (hB p hp).2 (by norm_num)
        simpa [β, w] using hh
      by_cases e31 : c = 31
      · exact (hn31 (e31 ▸ hc)).elim
      by_cases e127 : c = 127
      · subst c
        have hge := H1Bounds.parent127 (hP p hp).1 (hodd p hp)
          (hmod_parent p hp 127 (by norm_num) hd) hd hmin'
        have hh := step_ge (c := 127) (t := 32257) (x := β p)
          (y := (128 / 127 : ℚ) * (32258 / 32256)) (by norm_num) hge (hB p hp).2 (by norm_num)
        simpa [β, w] using hh
      exact (hne (by simp only [β, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127])).elim
    · norm_num [β, w]
    · norm_num [β, w]
  · let w : ℚ := (38 / 37) * (9398 / 9396)
    let β : ℕ → ℚ := fun p => if p = 3 then (4 / 3) * (6 / 5) * (20 / 19) * w else
      if p = 5 then (6 / 5) * (20 / 19) * w else if p = 19 then (20 / 19) * w else
      if p = 37 then w else if p = 7 then (8 / 7) * (224 / 222) else
      if p = 31 then 1 else if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst p; norm_num [β, w]
      by_cases e5 : p = 5
      · subst p; norm_num [β, w]
      by_cases e19 : p = 19
      · subst p; norm_num [β, w]
      by_cases e37 : p = 37
      · subst p; norm_num [β, w]
      by_cases e7 : p = 7
      · subst p; norm_num [β, w]
      by_cases e31 : p = 31
      · exact (hn31 (e31 ▸ hp)).elim
      by_cases e127 : p = 127
      · exact (h127P (e127 ▸ hp)).elim
      simp only [β, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    refine OMA.Erdos1052Aux.master32 hP hN hK ⟨hK1, hK2⟩ E hm β hB ?_ ?_ ?_
    · intro p hp c hc hd hmin hne
      have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 128 → r ∣ p + 1 → c ≤ r :=
        fun r hr hr2 hr128 hrd => hmin r hr hr2 (small_notMem hN hr128) hrd
      by_cases e3 : c = 3
      · subst c
        have hp5 : p = 5 := by
          by_contra hne5
          have hp3 : p ≠ 3 := by intro he; subst p; norm_num at hd
          have := hm3 p hp hp3 hne5
          clear * - this hd
          omega
        subst p
        norm_num [β, w]
      by_cases e5 : c = 5
      · subst c
        have hp19 : p = 19 := S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num))
          p hp 19 h19P hd (by norm_num)
        subst p
        norm_num [β, w]
      by_cases e19 : c = 19
      · subst c
        have hp37 := hpar19 p hp hd
        subst p
        norm_num [β, w]
      by_cases e37 : c = 37
      · subst c
        have hge := H1Bounds.parent37 (hP p hp).1 hp (hodd p hp)
          (hmod_parent p hp 37 (by norm_num) hd) hd hmin' (hcl p hp) hno
        have hh := step_ge (c := 37) (t := 9397) (x := β p)
          (y := (38 / 37 : ℚ) * (9398 / 9396)) (by norm_num) hge (hB p hp).2 (by norm_num)
        simpa [β, w] using hh
      by_cases e7 : c = 7
      · subst c
        have hge := H1Bounds.parent7small (hP p hp).1 hp (hodd p hp)
          (hmod_parent p hp 7 (by norm_num) hd) hd hmin' (hcl p hp) hno (hsq7 p hp)
        have hh := step_ge (c := 7) (t := 223) (x := β p)
          (y := (8 / 7 : ℚ) * (224 / 222)) (by norm_num) hge (hB p hp).2 (by norm_num)
        simpa [β, w] using hh
      by_cases e31 : c = 31
      · exact (hn31 (e31 ▸ hc)).elim
      by_cases e127 : c = 127
      · exact (h127P (e127 ▸ hc)).elim
      exact (hne (by simp only [β, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127])).elim
    · norm_num [β, w]
    · norm_num [β, w]

end H1Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ S hS hadm hΛ h32 _ h3 h5 h7 h19 h13 hmod _ _ h37
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩
  exact (H1Proof.core hn hNS hΛ hs h32 h3 h5 h7 h19 h13 h37 hmod).elim
