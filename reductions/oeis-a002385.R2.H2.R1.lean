import OMAReductions.R_oeis_a002385_R2

/-!
Reduction oeis-a002385.R2.H2.R1 of the unequal-length case H2 of oeis-a002385.R2.
Unconditionally proves d' <= d - 2 from primeCounting p < p, eliminates d = 3 and d = 5
via primeCounting lower bounds (including a small-prime kernel sieve for pi(8200) >= 1000),
derives the Chebyshev lower bound 3 * 10^(d - 2) <= (d - 1) * pi(p) for all d >= 7,
forces d' = d - 2 across 7 <= d <= 31, and partitions d >= 7 across H1..H4.
-/

namespace OMA.R_oeis_a002385_R2_H2_R1

open OMA.S_oeis_a002385

section Helpers

private theorem primeCounting_lt_self {p : ℕ} (hp : 2 ≤ p) : p.primeCounting < p := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (p + 1)).filter Nat.Prime ⊆
      ((Finset.range (p + 1)).erase 0).erase 1 := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hq.1⟩⟩
    · exact hq.2.ne_one
    · exact hq.2.ne_zero
  have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  have hcard : (((Finset.range (p + 1)).erase 0).erase 1).card = p - 1 := by
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0, Finset.card_range]
    omega
  have hle : ((Finset.range (p + 1)).filter Nat.Prime).card ≤ p - 1 :=
    (Finset.card_le_card hsub).trans_eq hcard
  have hlt : ((Finset.range (p + 1)).filter Nat.Prime).card < p := by omega
  simpa using hlt

private theorem digits10_len_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (Nat.digits 10 n).length :=
  (Nat.lt_digits_length_iff (b := 10) (k := 0) (by norm_num) n).mpr (by simpa using hn)

private theorem digits10_pow_le {n d : ℕ} (hd : 1 ≤ d) (hlen : (Nat.digits 10 n).length = d) :
    10 ^ (d - 1) ≤ n :=
  (Nat.lt_digits_length_iff (b := 10) (k := d - 1) (by norm_num) n).mp (by rw [hlen]; omega)

private theorem digits10_lt_pow {n d : ℕ} (hlen : (Nat.digits 10 n).length ≤ d) :
    n < 10 ^ d := by
  by_contra hge
  push Not at hge
  have hlt := (Nat.lt_digits_length_iff (b := 10) (k := d) (by norm_num) n).mpr hge
  omega

private theorem digits10_len_le_of_lt {a b : ℕ} (hab : a < b) :
    (Nat.digits 10 a).length ≤ (Nat.digits 10 b).length := by
  by_contra hgt
  push Not at hgt
  have hge : 10 ^ (Nat.digits 10 b).length ≤ a :=
    (Nat.lt_digits_length_iff (b := 10) (k := (Nat.digits 10 b).length) (by norm_num) a).mp hgt
  have hblt : b < 10 ^ (Nat.digits 10 b).length := digits10_lt_pow le_rfl
  omega

private theorem hundred_primeCounting_ge : 25 ≤ Nat.primeCounting 100 := by
  decide +kernel

private theorem smallPrimes_mem {q : ℕ} (hq : q.Prime) (hq100 : q < 100) :
    q ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
         53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := by
  have hchk : ∀ n : ℕ, n < 100 → n.Prime →
      n ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
           53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := by
    decide +kernel
  exact hchk q hq100 hq

private theorem ten_thousand_primeCounting_ge : 1000 ≤ Nat.primeCounting 10000 := by
  let qs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  let ps : List ℕ := (List.range 8200).filter fun n =>
    decide (100 ≤ n) && qs.all fun q => decide (n % q ≠ 0)
  have hlen : 1000 ≤ ps.length := by decide +kernel
  have hnodup : ps.Nodup := (List.nodup_range (n := 8200)).filter _
  have hsub : ps.toFinset ⊆ (Finset.range 10001).filter Nat.Prime := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [ps, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hx
    rcases hx with ⟨hxlt, hx100, hqdiv⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    by_contra hnp
    have hm_prime : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt : x.minFac < 100 := by nlinarith
    have hm_mem : x.minFac ∈ qs := smallPrimes_mem hm_prime hm_lt
    have hm_ndvd := hqdiv x.minFac hm_mem
    exact hm_ndvd (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd x))
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc 1000 ≤ ps.length := hlen
    _ = ps.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ ((Finset.range 10001).filter Nat.Prime).card := Finset.card_le_card hsub

private theorem nat_lin_le_pow10 : ∀ k : ℕ, 1500 * (k + 7) ≤ 10 ^ (k + 6)
  | 0 => by decide
  | k + 1 => by
    have ih := nat_lin_le_pow10 k
    rw [show k + 1 + 6 = (k + 6) + 1 by omega, pow_succ]
    omega

private theorem chebyshev_pi_lower_bound {p d : ℕ} (hd7 : 7 ≤ d)
    (hlen : (Nat.digits 10 p).length = d) :
    3 * 10 ^ (d - 2) ≤ (d - 1) * p.primeCounting := by
  have hpge : 10 ^ (d - 1) ≤ p := digits10_pow_le (by omega) hlen
  have hpc_mono : Nat.primeCounting (10 ^ (d - 1)) ≤ p.primeCounting :=
    Nat.monotone_primeCounting hpge
  have hpi_ge := Chebyshev.pi_ge (10 ^ (d - 1))
  set n : ℕ := 10 ^ (d - 1)
  have hn_eq : (n : ℝ) = 10 * (10 : ℝ) ^ (d - 2) := by
    dsimp [n]
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    push_cast
    ring
  have hn_ge_pow6 : 10 ^ 6 ≤ n := by
    dsimp [n]
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 6 ≤ d - 1 by omega)
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by decide) hn_ge_pow6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge1_nat : 1 ≤ n := le_trans (by decide) hn_ge_pow6
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1_nat
  have hlog10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_n : Real.log (n : ℝ) = ((d : ℝ) - 1) * Real.log 10 := by
    dsimp [n]
    push_cast
    rw [Real.log_pow]
    have h1d : 1 ≤ d := by omega
    push_cast [h1d]
    ring
  have hden_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd7
    linarith
  have hlog_n_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    rw [hlog_n]
    exact mul_pos hden_pos hlog10
  have hlog_n1_le : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith) h1
    rwa [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog10_lt : Real.log 10 < 2.3025851 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlin_nat : 1500 * d ≤ n := by
    have := nat_lin_le_pow10 (d - 7)
    have hsub1 : d - 7 + 7 = d := by omega
    have hsub2 : d - 7 + 6 = d - 1 := by omega
    rw [hsub1, hsub2] at this
    exact this
  have hlin_R : 1500 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlin_nat
  have hlog_bd : Real.log 2 + ((d : ℝ) - 1) * Real.log 10 ≤ 0.002 * (n : ℝ) := by
    have h1 : Real.log 2 + ((d : ℝ) - 1) * Real.log 10 ≤ 3 * (d : ℝ) := by
      nlinarith
    linarith
  have hgap : (0.002 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (Real.log 2 - 0.3 * Real.log 10) := by
    have hcoeff : (0.002 : ℝ) ≤ Real.log 2 - 0.3 * Real.log 10 := by linarith
    nlinarith [hn_pos]
  have hnumer : (n : ℝ) * (0.3 * Real.log 10) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
    rw [hlog_n] at hlog_n1_le
    linarith
  have hdiv : (3 * (10 : ℝ) ^ (d - 2)) / ((d : ℝ) - 1) ≤
      ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hlog_n_pos, hlog_n]
    have hmul : (3 * (10 : ℝ) ^ (d - 2)) * (((d : ℝ) - 1) * Real.log 10) =
        ((n : ℝ) * (0.3 * Real.log 10)) * ((d : ℝ) - 1) := by
      rw [hn_eq]
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hnumer (le_of_lt hden_pos)
  have hreal_bound : (3 * (10 : ℝ) ^ (d - 2)) / ((d : ℝ) - 1) ≤ (p.primeCounting : ℝ) := by
    have hmonoR : (Nat.primeCounting n : ℝ) ≤ (p.primeCounting : ℝ) := by exact_mod_cast hpc_mono
    linarith
  have hreal_mul : (3 * (10 : ℝ) ^ (d - 2)) ≤ ((d : ℝ) - 1) * (p.primeCounting : ℝ) := by
    exact (div_le_iff₀ hden_pos).mp hreal_bound |>.trans_eq (by ring)
  have h1d : 1 ≤ d := by omega
  have hcast : (((3 * 10 ^ (d - 2) : ℕ) : ℝ)) ≤ (((((d - 1) * p.primeCounting : ℕ) : ℝ))) := by
    push_cast [h1d]
    exact hreal_mul
  exact_mod_cast hcast

end Helpers

def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    (Nat.digits 10 p).length = 7 →
    (Nat.digits 10 p.primeCounting).length = 5 → False

def H2 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    9 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 13 →
    (Nat.digits 10 p.primeCounting).length = (Nat.digits 10 p).length - 2 → False

def H3 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    15 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 31 →
    (Nat.digits 10 p.primeCounting).length = (Nat.digits 10 p).length - 2 → False

def H4 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    33 ≤ (Nat.digits 10 p).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 →
    3 * 10 ^ ((Nat.digits 10 p).length - 2) ≤ ((Nat.digits 10 p).length - 1) * p.primeCounting →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002385_R2.H2 := by
  intro h1 h2 h3 h4 p hp100 hp hq hdodd hqodd hne
  set d := (Nat.digits 10 p).length
  set d' := (Nat.digits 10 p.primeCounting).length
  have hd3 : 3 ≤ d := by
    have hlt := (Nat.lt_digits_length_iff (b := 10) (k := 2) (by norm_num) p).mpr (by omega)
    exact hlt
  have hpc_lt : p.primeCounting < p := primeCounting_lt_self (by omega)
  have hd'_le : d' ≤ d := digits10_len_le_of_lt hpc_lt
  have hd'_le2 : d' ≤ d - 2 := by
    rcases hdodd with ⟨kd, hkd⟩
    rcases hqodd with ⟨kq, hkq⟩
    omega
  have hd_ne3 : d ≠ 3 := by
    intro hd3_eq
    have hd'1 : d' = 1 := by
      rcases hqodd with ⟨kq, hkq⟩
      omega
    have hlt10 : p.primeCounting < 10 := by
      simpa using digits10_lt_pow (d := 1) (by omega)
    have hge25 : 25 ≤ p.primeCounting :=
      le_trans hundred_primeCounting_ge (Nat.monotone_primeCounting hp100)
    omega
  have hd_ne5 : d ≠ 5 := by
    intro hd5_eq
    have hd'3 : d' ≤ 3 := by omega
    have hlt1000 : p.primeCounting < 1000 := by
      simpa using digits10_lt_pow (d := 3) hd'3
    have hp10000 : 10000 ≤ p := by
      simpa [hd5_eq] using digits10_pow_le (by omega) hd5_eq
    have hge1000 : 1000 ≤ p.primeCounting :=
      le_trans ten_thousand_primeCounting_ge (Nat.monotone_primeCounting hp10000)
    omega
  have hd7 : 7 ≤ d := by
    rcases hdodd with ⟨kd, hkd⟩
    omega
  have hcheb : 3 * 10 ^ (d - 2) ≤ (d - 1) * p.primeCounting :=
    chebyshev_pi_lower_bound hd7 rfl
  by_cases hd31 : d ≤ 31
  · have hpow_le : 10 ^ (d - 3) ≤ p.primeCounting := by
      have hmul : 3 * 10 ^ (d - 2) ≤ 30 * p.primeCounting :=
        hcheb.trans (Nat.mul_le_mul_right _ (by omega))
      have h10 : 10 ^ (d - 2) = 10 * 10 ^ (d - 3) := by
        rw [show d - 2 = (d - 3) + 1 by omega, pow_succ']
      omega
    have hd'_ge2 : d - 2 ≤ d' := by
      have hlt := (Nat.lt_digits_length_iff (b := 10) (k := d - 3) (by norm_num) p.primeCounting).mpr hpow_le
      omega
    have hd'_eq : d' = d - 2 := by omega
    by_cases hd7_eq : d = 7
    · exact h1 p hp100 hp hq hd7_eq (by omega)
    · by_cases hd13 : d ≤ 13
      · have hd9 : 9 ≤ d := by
          rcases hdodd with ⟨kd, hkd⟩
          omega
        exact h2 p hp100 hp hq hd9 hd13 hd'_eq
      · have hd15 : 15 ≤ d := by
          rcases hdodd with ⟨kd, hkd⟩
          omega
        exact h3 p hp100 hp hq hd15 hd31 hd'_eq
  · have hd33 : 33 ≤ d := by
      rcases hdodd with ⟨kd, hkd⟩
      omega
    exact h4 p hp100 hp hq hdodd hqodd hd33 hd'_le2 hcheb

end OMA.R_oeis_a002385_R2_H2_R1
