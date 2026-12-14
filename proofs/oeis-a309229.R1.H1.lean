import OMAReductions.R_oeis_a309229_R1
import Mathlib

-- Step oeis-a309229.R1.H1: hypothesis H1 of reduction oeis-a309229.R1.
-- The body below is the merged root proof proofs/oeis-a309229.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a309229_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
open Finset

namespace OMA.A309229Proof

open OMA.S_oeis_a309229

/-- Sum of the Moebius function over the divisors: `[m = 1]`. -/
theorem sum_mu (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
      (1 : ArithmeticFunction ℤ) m := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h

/-- For `m ∣ N`: `Sum_{k=1..N} g(gcd(m,k)) = N * Sum_{d ∣ m} μ(d)`. -/
theorem key (m N : ℕ) (hm : m ≠ 0) (hmN : m ∣ N) :
    ∑ k ∈ Icc 1 N, g (Nat.gcd m k) =
      (N : ℤ) * ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
  have h1 : ∀ k, g (Nat.gcd m k) =
      ∑ d ∈ m.divisors, if d ∣ k then (ArithmeticFunction.moebius d : ℤ) * d else 0 := by
    intro k
    unfold g
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    tauto
  rw [sum_congr rfl (fun k _ => h1 k), sum_comm, mul_sum]
  refine sum_congr rfl (fun d hd => ?_)
  have hdN : d ∣ N := (Nat.dvd_of_mem_divisors hd).trans hmN
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  have hc : ((N / d : ℕ) : ℤ) * (d : ℤ) = N := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdN]
  rw [← hc]
  ring

theorem T_zero (n : ℕ) : T 0 n = 0 := by
  simp [T, Icc_eq_empty_of_lt]

theorem T_succ (i n : ℕ) : T (i + 1) n = T i n + g (Nat.gcd (i + 1) n) := by
  unfold T A191898
  rw [sum_Icc_succ_top (show 1 ≤ i + 1 by omega)]

/-- Period sum: `T(n, n) = 0` for `n > 1`. -/
theorem T_self (n : ℕ) (hn : 1 < n) : T n n = 0 := by
  have h := key n n (by omega) (dvd_refl n)
  rw [sum_mu, if_neg (show n ≠ 1 by omega), mul_zero] at h
  unfold T A191898
  rw [← h]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Nat.gcd_comm]

theorem T_pred (n : ℕ) (hn : 1 < n) : T (n - 1) n = -g n := by
  have h := T_succ (n - 1) n
  rw [show n - 1 + 1 = n by omega, T_self n hn, Nat.gcd_self] at h
  linarith

/-- Reflection: `T(i, n) + T(n-1-i, n) = -g(n)` for `i ≤ n - 1`. -/
theorem T_reflect (n : ℕ) (hn : 1 < n) : ∀ i, i ≤ n - 1 → T i n + T (n - 1 - i) n = -g n := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero, T_zero, T_pred n hn, zero_add]
  | succ i ih =>
    intro hi
    have h1 := T_succ i n
    have ha : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
    have h2 := T_succ (n - 1 - (i + 1)) n
    rw [← ha] at h2
    have hc : Nat.gcd (n - 1 - i) n = Nat.gcd (i + 1) n := by
      rw [show n - 1 - i = n - (i + 1) by omega, Nat.gcd_self_sub_left (show i + 1 ≤ n by omega)]
    rw [hc] at h2
    have h3 := ih (by omega)
    linarith

theorem conj1 (n : ℕ) (hn : 1 < n) :
    (Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) +
      (Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) = -g n := by
  have hpair : ∀ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n, T j n = -g n - T i n := by
    intro i hi
    rw [mem_Icc] at hi
    rcases (show i = n ∨ i = n - 1 ∨ i < n - 1 by omega) with h | h | h
    · refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [h]
      linarith [T_self n hn, T_pred n hn]
    · refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩, ?_⟩
      rw [h]
      linarith [T_self n hn, T_pred n hn]
    · refine ⟨n - 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have := T_reflect n hn i (by omega)
      linarith
  obtain ⟨i0, hi0, hM⟩ :=
    exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
  obtain ⟨i1, hi1, hm⟩ :=
    exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
  obtain ⟨j0, hj0, hj0e⟩ := hpair i0 hi0
  obtain ⟨j1, hj1, hj1e⟩ := hpair i1 hi1
  have e1 : (Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) ≤ T j0 n :=
    inf'_le (fun i => T i n) hj0
  have e2 : T j1 n ≤ (Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) :=
    le_sup' (fun i => T i n) hj1
  have hM' : (Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) = T i0 n := hM
  have hm' : (Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) = T i1 n := hm
  linarith

theorem sum_Icc_eq_range (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Icc 1 m, f i + f 0 = ∑ i ∈ range (m + 1), f i := by
  induction m with
  | zero => simp [Icc_eq_empty_of_lt]
  | succ m ih =>
    rw [sum_Icc_succ_top (show 1 ≤ m + 1 by omega), sum_range_succ, ← ih]
    ring

/-- Column sum: `2 * Sum_{i=1..n} T(i, n) = -n g(n)` for `n > 1`. -/
theorem sum_col (n : ℕ) (hn : 1 < n) : 2 * ∑ i ∈ Icc 1 n, T i n = -((n : ℤ) * g n) := by
  have h1 := sum_Icc_eq_range (fun i => T i n) n
  rw [sum_range_succ, T_zero, T_self n hn] at h1
  have h2 : ∑ i ∈ Icc 1 n, T i n = ∑ i ∈ range n, T i n := by linarith
  have h3 : ∑ i ∈ range n, T (n - 1 - i) n = ∑ i ∈ range n, T i n :=
    sum_range_reflect (fun i => T i n) n
  calc 2 * ∑ i ∈ Icc 1 n, T i n
      = ∑ i ∈ range n, T i n + ∑ i ∈ range n, T (n - 1 - i) n := by
        rw [h2, h3]; ring
    _ = ∑ i ∈ range n, (T i n + T (n - 1 - i) n) := by rw [sum_add_distrib]
    _ = ∑ _i ∈ range n, (-g n) := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [mem_range] at hi
        exact T_reflect n hn i (by omega)
    _ = -((n : ℤ) * g n) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

theorem mean_part (n : ℕ) (hn : 1 < n) :
    2 * ((∑ i ∈ Icc 1 n, T i n : ℚ) / n) = -g n := by
  have hZ := sum_col n hn
  have hQ : 2 * (∑ i ∈ Icc 1 n, T i n : ℚ) = -((n : ℚ) * (g n : ℚ)) := by
    exact_mod_cast hZ
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_div_assoc, hQ, neg_div, mul_div_cancel_left₀ _ hn0]

/-- Row sum over a full period: `Sum_{k=1..n!} T(n, k) = n!` for `n ≥ 1`. -/
theorem conj2_int (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n.factorial, T n k = (n.factorial : ℤ) := by
  unfold T A191898
  rw [sum_comm, sum_eq_single 1]
  · rw [key 1 n.factorial one_ne_zero (one_dvd _), sum_mu, if_pos rfl, mul_one]
  · intro i hi hi1
    rw [mem_Icc] at hi
    rw [key i n.factorial (by omega) (Nat.dvd_factorial (by omega) hi.2), sum_mu, if_neg hi1,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩) h

theorem conj2 (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n.factorial, T n k : ℚ) / n.factorial = 1 := by
  have h : (∑ k ∈ Icc 1 n.factorial, T n k : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast conj2_int n hn
  rw [h]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

end OMA.A309229Proof

theorem OMA.root : type_of% @OMA.S_oeis_a309229.main := by
  exact ⟨fun n hn => ⟨OMA.A309229Proof.conj1 n hn, OMA.A309229Proof.mean_part n hn⟩,
    fun n hn => OMA.A309229Proof.conj2 n hn⟩

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a309229_R1.H1 := OMA.root.1
