import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3
import Mathlib.NumberTheory.Chebyshev

-- Credit: @longvvy

/-!
# Linear lower bound on consecutive-prime blocks below `x`

Using Mertens' first theorem (derived from `Chebyshev.psi_le_const_mul_self` and
`ArithmeticFunction.vonMangoldt_sum`) together with discrete summation by parts,
we show `∑_{A < p ≤ x - 1} 1 / p ≥ 0.52` for `A ≈ 16 √x log₂ x` and all large `x`.
Mapping each pair `(p, k)` with `A < p < x` and `1 ≤ k ≤ (x - 1) / p` to the
index interval `(count Nat.Prime p - k, count Nat.Prime p)` embeds injectively into
`blocks x`, yielding `(blocks x).card ≥ 0.5 x`.
-/

namespace OMA.E358H1

open Filter Finset Real ArithmeticFunction
open scoped BigOperators Topology

private lemma Ioc_zero_eq_Icc_one (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext k; simp only [mem_Ioc, mem_Icc]; omega

private lemma sum_Ico_sub_eq (h : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Ico A B, (h (m + 1) - h m) = h B - h A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [sum_Ico_succ_top hAB, ih]
    ring

private lemma sum_Ico_sub_rev (h : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Ico A B, (h m - h (m + 1)) = h A - h B := by
  have h1 : ∑ m ∈ Ico A B, (h m - h (m + 1)) = - ∑ m ∈ Ico A B, (h (m + 1) - h m) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m _ => by ring
  rw [h1, sum_Ico_sub_eq h hAB]
  ring

private lemma sum_log_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) =
      ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∑ k ∈ Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine sum_congr rfl fun k hk => ?_
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := k)]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, ne_eq]
    constructor
    · rintro ⟨hd, _⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; simp at hd; omega)
      exact ⟨⟨hd0, (Nat.le_of_dvd hk0 hd).trans hkn⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, hk0.ne'⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
    have hbij : ((Icc 1 n).filter (fun k => d ∣ k)) =
        (Icc 1 (n / d)).image (fun m => d * m) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, m, rfl⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0
          have : m = 0 := by omega
          subst this
          simp at hk1
        · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using hkn)
      · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd0 hm1, ?_⟩, ⟨m, rfl⟩⟩
        calc
          d * m ≤ d * (n / d) := Nat.mul_le_mul_left d hmn
          _ ≤ n := Nat.mul_div_le n d
    rw [hbij, card_image_of_injective _ (fun a b h => mul_left_cancel₀ hd0.ne' h), Nat.card_Icc]
    exact Nat.add_sub_cancel (n / d) 1
  rw [hcard]

private lemma n_mul_log_sub_le_sum_log (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) ≤ (∑ k ∈ Icc 1 n, Real.log (k : ℝ)) + (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hratio : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1R hnR)
      have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        field_simp [hnR.ne']
        ring
      linarith
    have hmul : (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 := by
      calc
        (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hnR.le
        _ = 1 := mul_one_div_cancel hnR.ne'
    have hlog_eq : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      Real.log_div hn1R.ne' hnR.ne'
    rw [hlog_eq] at hmul
    push_cast
    nlinarith

private lemma sum_log_le_n_mul_log (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  calc
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ ∑ _k ∈ Icc 1 n, Real.log (n : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
      exact Real.log_le_log hk1 hkn
    _ = (n : ℝ) * Real.log (n : ℝ) := by simp

private lemma sum_vonMangoldt_div_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ∧
      ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤ Real.log (n : ℝ) + (Real.log 4 + 4) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv_le (d : ℕ) (hd : d ∈ Icc 1 n) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    exact (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have hdiv_ge (d : ℕ) (hd : d ∈ Icc 1 n) : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hlt : n < (n / d + 1) * d := by
      have := Nat.lt_div_mul_add hd0 (a := n)
      linarith [Nat.add_mul (n / d) 1 d]
    have hltR : (n : ℝ) ≤ ((n / d : ℕ) + 1 : ℝ) * d := by
      exact_mod_cast hlt.le
    exact (div_le_iff₀ hdR).mpr hltR
  have hsum_le : ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d ≤
      (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc
      ((n / d : ℕ) : ℝ) * Λ d ≤ ((n : ℝ) / (d : ℝ)) * Λ d :=
        mul_le_mul_of_nonneg_right (hdiv_le d hd) hΛ
      _ = (n : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hpsi : ∑ d ∈ Icc 1 n, Λ d ≤ (Real.log 4 + 4) * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simpa [Chebyshev.psi, Nat.floor_natCast, Ioc_zero_eq_Icc_one] using h
  have hsum_ge : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
      (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) + (Real.log 4 + 4) * (n : ℝ) := by
    have h1 : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
        ∑ d ∈ Icc 1 n, (((n / d : ℕ) : ℝ) + 1) * Λ d := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      calc
        (n : ℝ) * (Λ d / (d : ℝ)) = ((n : ℝ) / (d : ℝ)) * Λ d := by ring
        _ ≤ (((n / d : ℕ) : ℝ) + 1) * Λ d := mul_le_mul_of_nonneg_right (hdiv_ge d hd) hΛ
    have h2 : ∑ d ∈ Icc 1 n, (((n / d : ℕ) : ℝ) + 1) * Λ d =
        (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) + ∑ d ∈ Icc 1 n, Λ d := by
      simp only [add_mul, one_mul, sum_add_distrib]
    linarith
  have hlog := sum_log_eq_sum_vonMangoldt_mul_div n
  have hlow := n_mul_log_sub_le_sum_log n
  have hhi := sum_log_le_n_mul_log n
  constructor
  · have hmul : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hnR
  · have hmul : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) + (Real.log 4 + 4)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hnR

private lemma sum_by_parts (f g : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Ioc A B, (f m - f (m - 1)) * g m =
      f B * g B - f A * g A +
        ∑ m ∈ Ico A B, f m * (g m - g (m + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    have hIoc : Ioc A (B + 1) = insert (B + 1) (Ioc A B) := by
      ext k; simp only [mem_insert, mem_Ioc]; omega
    have hnot : B + 1 ∉ Ioc A B := by simp
    rw [hIoc, sum_insert hnot, ih, sum_Ico_succ_top hAB]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sqrt_diff_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
  have hdiff_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
  have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
    have : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hm1.le, Real.sq_sqrt hm0.le]
      push_cast
      ring
    linarith
  have h1 : 1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
    have hmul : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
      eq_one_div_of_mul_eq_one_left hsq_diff
    rw [div_sub_div (1 : ℝ) (1 : ℝ) hsm.ne' hsm1.ne', one_mul, mul_one, hmul]
    field_simp [hsm.ne', hsm1.ne']
  rw [h1, show 2 * (1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)))) =
      2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) by ring]
  have hm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
  have hprod : Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤ 2 * ((m : ℝ) + 1) := by
    calc
      Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
          Real.sqrt ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        gcongr
        linarith
      _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ = 2 * ((m + 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hm1.le]
      _ = 2 * ((m : ℝ) + 1) := by push_cast; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) =
        (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by ring
    _ = (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by rw [Real.sq_sqrt hm0.le]
    _ ≤ (m : ℝ) * (2 * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hprod hm0.le
    _ = 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by ring

private lemma sum_primes_log_div_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) - C ≤
        ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (n : ℝ) + C := by
  obtain ⟨C1, hC1⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC1_nonneg : 0 ≤ C1 := by
    have h := hC1 2
    have hpos : 0 ≤ Chebyshev.psi 2 - Chebyshev.theta 2 :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi 2)
    have hsq : 0 < Real.sqrt 2 := by positivity
    exact nonneg_of_mul_nonneg_left (hpos.trans h) hsq
  let C := max (3 * C1 + 1) (Real.log 4 + 4)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC0, fun n hn => ?_⟩
  let S (m : ℕ) : ℝ := ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  let V (m : ℕ) : ℝ := ∑ d ∈ Icc 1 m, Λ d / (d : ℝ)
  have hVb := sum_vonMangoldt_div_bounds n hn
  have hS_le_V : S n ≤ V n := by
    dsimp [S, V]
    rw [sum_filter]
    refine sum_le_sum fun d _ => ?_
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hdiff_eq : V n - S n = ∑ m ∈ Ioc 0 n,
      ((Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) -
        (Chebyshev.psi ((m - 1 : ℕ) : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ))) * (1 / (m : ℝ)) := by
    dsimp [V, S]
    rw [sum_filter, ← sum_sub_distrib, Ioc_zero_eq_Icc_one]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hIcc_ins : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hm_not : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    have hpsi : Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) = Λ m := by
      simp only [Chebyshev.psi, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
      rw [hIcc_ins, sum_insert hm_not]
      ring
    have htheta : Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ) =
        if m.Prime then Real.log (m : ℝ) else 0 := by
      simp only [Chebyshev.theta, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
      rw [sum_filter, sum_filter, hIcc_ins, sum_insert hm_not]
      split_ifs <;> ring
    have hsub : (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) -
        (Chebyshev.psi ((m - 1 : ℕ) : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ)) =
        Λ m - (if m.Prime then Real.log (m : ℝ) else 0) := by linarith
    rw [hsub]
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · ring
  have hparts := sum_by_parts (fun m : ℕ => Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ))
    (fun m => 1 / (m : ℝ)) 0 n (Nat.zero_le n)
  have h0_diff : Chebyshev.psi ((0 : ℕ) : ℝ) - Chebyshev.theta ((0 : ℕ) : ℝ) = 0 := by
    simp [Chebyshev.psi_zero, Chebyshev.theta_zero]
  rw [h0_diff, zero_mul, sub_zero] at hparts
  rw [hparts] at hdiff_eq
  have hsum_bound : ∑ m ∈ Ico 0 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
      (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤ 2 * C1 := by
    have hsplit : ∑ m ∈ Ico 0 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
        (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Ico 1 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
          (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [show Ico 0 n = insert 0 (Ico 1 n) by
        ext k; simp only [mem_insert, mem_Ico]; omega]
      rw [sum_insert (by simp)]
      simp
    rw [hsplit]
    calc
      ∑ m ∈ Ico 1 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
          (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤
          ∑ m ∈ Ico 1 n, (C1 * Real.sqrt (m : ℝ)) *
            (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
        have h1 : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          push_cast
          field_simp [hm0.ne']
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hC1 m) (by positivity)
      _ = ∑ m ∈ Ico 1 n, C1 * (Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
        refine sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ Ico 1 n, C1 * (2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
        refine sum_le_sum fun m hm => ?_
        exact mul_le_mul_of_nonneg_left (sqrt_diff_bound m (mem_Ico.mp hm).1) hC1_nonneg
      _ = 2 * C1 * ∑ m ∈ Ico 1 n, (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => by ring
      _ ≤ 2 * C1 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_Ico_sub_rev (fun m : ℕ => 1 / Real.sqrt (m : ℝ)) hn]
        have hnn : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith
      _ = 2 * C1 := mul_one _
  have hfirst : (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * (1 / (n : ℝ)) ≤ C1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn0.le
    calc
      (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * (1 / (n : ℝ)) ≤
          (C1 * Real.sqrt (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hC1 n) (by positivity)
      _ ≤ (C1 * (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC1_nonneg) (by positivity)
      _ = C1 := by field_simp [hn0.ne']
  have hVS : V n - S n ≤ 3 * C1 := by linarith
  constructor
  · have : Real.log (n : ℝ) - 1 - 3 * C1 ≤ S n := by linarith [hVb.1]
    have hC_ge : 3 * C1 + 1 ≤ C := le_max_left _ _
    linarith
  · have hC_ge : Real.log 4 + 4 ≤ C := le_max_right _ _
    linarith [hVb.2]

private lemma sum_inv_primes_Ioc (A B : ℕ) (hA : 3 ≤ A) (hAB : A ≤ B) (C : ℝ) (hC0 : 0 ≤ C)
    (hS : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) - C ≤ ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + C) :
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - (3 * C + 2) / Real.log (A : ℝ) -
      1 / ((A : ℝ) - 1) ≤ ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let S (m : ℕ) : ℝ := ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hsum_eq : ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ m ∈ Ioc A B, (S m - S (m - 1)) * (1 / Real.log (m : ℝ)) := by
    rw [sum_filter]
    refine sum_congr rfl fun m hm => ?_
    have hmA : A < m := (mem_Ioc.mp hm).1
    have hm1 : 1 ≤ m := by omega
    have hm_gt1 : 1 < m := by omega
    have hIcc_ins : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hm_not : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    have hSdiff : S m - S (m - 1) = if m.Prime then Real.log (m : ℝ) / (m : ℝ) else 0 := by
      dsimp [S]
      rw [sum_filter, sum_filter, hIcc_ins, sum_insert hm_not]
      split_ifs <;> ring
    rw [hSdiff]
    have hlog_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm_gt1)).ne'
    split_ifs with hp
    · field_simp [hlog_ne]
    · simp
  rw [hsum_eq, sum_by_parts S (fun m => 1 / Real.log (m : ℝ)) A B hAB]
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlogA_ge1 : 1 ≤ Real.log (A : ℝ) := by
    have h3 : (2.7182818286 : ℝ) ≤ (A : ℝ) := by
      have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (A : ℝ) := Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le h3)
  have hSB : 1 - C / Real.log (B : ℝ) ≤ S B * (1 / Real.log (B : ℝ)) := by
    have h1 := (hS B (by omega)).1
    rw [← div_eq_mul_one_div, le_div_iff₀ hlogB_pos]
    nlinarith [div_mul_cancel₀ C hlogB_pos.ne']
  have hCB : C / Real.log (B : ℝ) ≤ C / Real.log (A : ℝ) :=
    div_le_div_of_nonneg_left hC0 hlogA_pos (Real.log_le_log (by positivity) (by exact_mod_cast hAB))
  have hSA : S A * (1 / Real.log (A : ℝ)) ≤ 1 + C / Real.log (A : ℝ) := by
    have h1 := (hS A (by omega)).2
    rw [← div_eq_mul_one_div, div_le_iff₀ hlogA_pos]
    nlinarith [div_mul_cancel₀ C hlogA_pos.ne']
  have hmid : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - C / Real.log (A : ℝ) -
      1 / ((A : ℝ) - 1) ≤
      ∑ m ∈ Ico A B, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
    let f1 (m : ℕ) := Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))
    let f2 (m : ℕ) := C * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))
    let f3 (m : ℕ) := 1 / ((m : ℝ) - 1) - 1 / (m : ℝ)
    have hterm (m : ℕ) (hm : m ∈ Ico A B) :
        f1 m - f2 m - f3 m ≤
          S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      have hmA : A ≤ m := (mem_Ico.mp hm).1
      have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlm : 1 ≤ Real.log (m : ℝ) :=
        hlogA_ge1.trans (Real.log_le_log (by positivity) (by exact_mod_cast hmA))
      have hlm1 : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        hlm.trans (Real.log_le_log hmR (by exact_mod_cast Nat.le_succ m))
      have hdiff_nonneg : 0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
        apply sub_nonneg.mpr
        exact one_div_le_one_div_of_le (by linarith : (0 : ℝ) < Real.log (m : ℝ))
          (Real.log_le_log hmR (by exact_mod_cast Nat.le_succ m))
      have hSm : (Real.log (m : ℝ) - C) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hS m (by omega)).1 hdiff_nonneg
      have hloglog : f1 m ≤ (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) := by
        dsimp [f1]
        rw [← Real.log_div (by linarith) (by linarith)]
        have hle1 := Real.log_le_sub_one_of_pos
          (div_pos (by linarith : (0 : ℝ) < Real.log ((m + 1 : ℕ) : ℝ))
            (by linarith : (0 : ℝ) < Real.log (m : ℝ)))
        have hsub : Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1 =
            (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) := by
          field_simp [(by linarith : Real.log (m : ℝ) ≠ 0)]
        linarith
      have hstep : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hm1R.ne' hmR.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm1R hmR)
        have h2 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp [hmR.ne']; ring
        linarith
      have hstep_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hmR (by exact_mod_cast Nat.le_succ m))
      have hsq : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤ f3 m := by
        dsimp [f3]
        have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          linarith
        have h1 : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
          nlinarith
        have h2 : (1 / (m : ℝ)) ^ 2 / (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
            (1 / (m : ℝ)) ^ 2 / 1 := by
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        have h3 : (1 / (m : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
          rw [div_sub_div (1 : ℝ) (1 : ℝ) hm_sub.ne' hmR.ne', one_mul, mul_one]
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h0 : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
            (1 / (m : ℝ)) ^ 2 / (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        linarith
      have hid1 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) := by
        field_simp [(by linarith : Real.log (m : ℝ) ≠ 0), (by linarith : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0)]
      have hid2 : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) -
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) =
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
        field_simp [(by linarith : Real.log (m : ℝ) ≠ 0), (by linarith : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0)]
      have hsub_mul : (Real.log (m : ℝ) - C) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) - f2 m := by
        dsimp [f2]; ring
      linarith
    have hsum_terms : (∑ m ∈ Ico A B, f1 m) - (∑ m ∈ Ico A B, f2 m) - (∑ m ∈ Ico A B, f3 m) ≤
        ∑ m ∈ Ico A B, S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      have h := sum_le_sum hterm
      simpa only [sum_sub_distrib] using h
    have ht1 : ∑ m ∈ Ico A B, f1 m = Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      calc ∑ m ∈ Ico A B, f1 m
          = Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) :=
            sum_Ico_sub_eq (fun m : ℕ => Real.log (Real.log (m : ℝ))) hAB
        _ = Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
            (Real.log_div hlogB_pos.ne' hlogA_pos.ne').symm
    have ht2 : ∑ m ∈ Ico A B, f2 m ≤ C / Real.log (A : ℝ) := by
      have hpull : ∑ m ∈ Ico A B, f2 m =
          C * ∑ m ∈ Ico A B, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
        dsimp [f2]; rw [mul_sum]
      rw [hpull, sum_Ico_sub_rev (fun m : ℕ => 1 / Real.log (m : ℝ)) hAB]
      have hpos : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
      calc
        C * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) ≤ C * (1 / Real.log (A : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        _ = C / Real.log (A : ℝ) := by ring
    have ht3 : ∑ m ∈ Ico A B, f3 m ≤ 1 / ((A : ℝ) - 1) := by
      have heq : ∑ m ∈ Ico A B, f3 m =
          ∑ m ∈ Ico A B, (1 / ((m : ℝ) - 1) - 1 / (((m + 1 : ℕ) : ℝ) - 1)) := by
        refine sum_congr rfl fun m _ => ?_
        dsimp [f3]; push_cast; ring_nf
      rw [heq, sum_Ico_sub_rev (fun m : ℕ => 1 / ((m : ℝ) - 1)) hAB]
      have hBpos : 0 ≤ 1 / ((B : ℝ) - 1) := by
        have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
        positivity
      linarith
    linarith
  have hfinal : 3 * (C / Real.log (A : ℝ)) ≤ (3 * C + 2) / Real.log (A : ℝ) := by
    rw [show 3 * (C / Real.log (A : ℝ)) = (3 * C) / Real.log (A : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hlogA_pos.le
  linarith

private lemma log_nine_fifths_gt : (11 : ℝ) / 20 < Real.log ((9 : ℝ) / 5) := by
  have hexp : Real.exp (11 / 20 : ℝ) < (9 : ℝ) / 5 := by
    have he := Real.exp_one_lt_d9
    have hpow : (Real.exp 1) ^ 11 < ((9 : ℝ) / 5) ^ 20 := by
      have h1 : Real.exp 1 < 2.72 := by linarith
      have h2 : (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
      have h3 : (2.72 : ℝ) ^ 11 < ((9 : ℝ) / 5) ^ 20 := by norm_num
      linarith
    have h20 : (Real.exp (11 / 20 : ℝ)) ^ 20 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    by_contra! hge
    have hpow2 : ((9 : ℝ) / 5) ^ 20 ≤ (Real.exp (11 / 20 : ℝ)) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hge 20
    linarith
  rw [← Real.exp_lt_exp]
  rwa [Real.exp_log (by norm_num)]

private lemma pow_log_eventually_small :
    ∀ᶠ x : ℕ in atTop, (64 * (Nat.log 2 x + 1)) ^ 20 ≤ x := by
  have htend : Tendsto (fun x : ℕ => ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ^ 20 / (x : ℝ))
      atTop (𝓝 0) := by
    have h1 : (fun x : ℕ => ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ^ 20 / (x : ℝ)) =O[atTop]
        (fun x : ℕ => (Real.log (x : ℝ) + 1) ^ 20 / (x : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound ((64 / Real.log 2 + 1) ^ 20) ?_
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hx2 : (2 : ℕ) ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hle : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hx2)
      have hlog_le : (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hle
      have hbound : ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ≤
          (64 / Real.log 2 + 1) * (Real.log (x : ℝ) + 1) := by
        push_cast
        have h0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
        have hdiv_ge1 : 1 ≤ 1 / Real.log 2 :=
          (one_le_div hlog2_pos).mpr (by linarith [Real.log_two_lt_d9])
        have h64 : 64 ≤ 64 / Real.log 2 + 1 := by
          have : 64 ≤ 64 * (1 / Real.log 2) := by nlinarith
          linarith [show 64 * (1 / Real.log 2) = 64 / Real.log 2 by ring]
        have hstep1 : 64 * ((Nat.log 2 x : ℝ) + 1) ≤ 64 * (Real.log (x : ℝ) / Real.log 2 + 1) := by
          gcongr
        have hstep2 : 64 * (Real.log (x : ℝ) / Real.log 2 + 1) =
            (64 / Real.log 2) * Real.log (x : ℝ) + 64 := by ring
        nlinarith
      have hpow : ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ^ 20 ≤
          ((64 / Real.log 2 + 1) * (Real.log (x : ℝ) + 1)) ^ 20 :=
        pow_le_pow_left₀ (by positivity) hbound 20
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc
        ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ^ 20 / (x : ℝ) ≤
            ((64 / Real.log 2 + 1) * (Real.log (x : ℝ) + 1)) ^ 20 / (x : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
        _ = (64 / Real.log 2 + 1) ^ 20 * ((Real.log (x : ℝ) + 1) ^ 20 / (x : ℝ)) := by
          rw [mul_pow]; ring
    have h2 : Tendsto (fun x : ℕ => (Real.log (x : ℝ) + 1) ^ 20 / (x : ℝ)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun y : ℝ => (Real.log y + 1) ^ 20 / y) atTop (𝓝 0) := by
        have ha : Tendsto (fun y : ℝ => (Real.log y) ^ 20 / y) atTop (𝓝 0) := by
          have ho : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ ((1 : ℝ) / 20)) :=
            isLittleO_log_rpow_atTop (by norm_num)
          have ht : Tendsto (fun y : ℝ => Real.log y / y ^ ((1 : ℝ) / 20)) atTop (𝓝 0) :=
            ho.tendsto_div_nhds_zero
          have ht20 : Tendsto (fun y : ℝ => (Real.log y / y ^ ((1 : ℝ) / 20)) ^ 20) atTop (𝓝 ((0 : ℝ) ^ 20)) :=
            ht.pow 20
          rw [zero_pow (by decide)] at ht20
          refine ht20.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          rw [div_pow, ← Real.rpow_natCast (y ^ ((1 : ℝ) / 20)) 20, ← Real.rpow_mul hy.le]
          norm_num
        have hb : (fun y : ℝ => (Real.log y + 1) ^ 20 / y) =O[atTop] (fun y : ℝ => (Real.log y) ^ 20 / y) := by
          refine Asymptotics.IsBigO.of_bound (2 ^ 20) ?_
          filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
          have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
          have h1 : 1 ≤ Real.log y := by simpa using Real.log_le_log (Real.exp_pos 1) hy
          have hlog_nonneg : 0 ≤ Real.log y := by linarith
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          have hp : (Real.log y + 1) ^ 20 ≤ (2 * Real.log y) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 20
          rw [mul_pow] at hp
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hp hy_pos.le
        exact hb.trans_tendsto ha
      exact hlog.comp tendsto_natCast_atTop_atTop
    exact h1.trans_tendsto h2
  filter_upwards [htend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with x hx hx1
  have h1 : ((64 * (Nat.log 2 x + 1) : ℕ) : ℝ) ^ 20 / (x : ℝ) < 1 := hx
  rw [div_lt_one (by exact_mod_cast hx1)] at h1
  exact_mod_cast h1.le

private lemma A_pow9_le_B_pow5 (A B x L s : ℕ) (hx : 10000 ≤ x) (hB : B = x - 1)
    (hs : s ^ 2 ≤ x) (hA : A ≤ 64 * s * L) (h5 : 2 * (64 * L) ^ 9 ≤ s) :
    A ^ 9 ≤ B ^ 5 := by
  have h1 : A ^ 9 ≤ (64 * s * L) ^ 9 := pow_le_pow_left₀ (Nat.zero_le _) hA 9
  have h2 : s ^ 9 ≤ x ^ 4 * s := by
    calc s ^ 9 = (s ^ 2) ^ 4 * s := by ring
      _ ≤ x ^ 4 * s := Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) hs 4)
  have h3 : (64 * s * L) ^ 9 = (64 * L) ^ 9 * s ^ 9 := by ring
  have h6 : 2 * (64 * s * L) ^ 9 ≤ x ^ 5 := by
    calc 2 * (64 * s * L) ^ 9
        = (2 * (64 * L) ^ 9) * s ^ 9 := by rw [h3]; ring
      _ ≤ s * (x ^ 4 * s) := Nat.mul_le_mul h5 h2
      _ = s ^ 2 * x ^ 4 := by ring
      _ ≤ x * x ^ 4 := Nat.mul_le_mul_right _ hs
      _ = x ^ 5 := by ring
  have h7 : x ^ 5 ≤ 2 * B ^ 5 := by
    have h10 : 10 * x ≤ 11 * B := by omega
    have h10p : (10 * x) ^ 5 ≤ (11 * B) ^ 5 := pow_le_pow_left₀ (Nat.zero_le _) h10 5
    have h10p' : 10 ^ 5 * x ^ 5 ≤ 11 ^ 5 * B ^ 5 := by
      calc 10 ^ 5 * x ^ 5 = (10 * x) ^ 5 := by ring
        _ ≤ (11 * B) ^ 5 := h10p
        _ = 11 ^ 5 * B ^ 5 := by ring
    have h11 : 11 ^ 5 ≤ 2 * 10 ^ 5 := by decide
    have hmul10 : 10 ^ 5 * x ^ 5 ≤ 10 ^ 5 * (2 * B ^ 5) := by
      calc 10 ^ 5 * x ^ 5 ≤ 11 ^ 5 * B ^ 5 := h10p'
        _ ≤ (2 * 10 ^ 5) * B ^ 5 := Nat.mul_le_mul_right _ h11
        _ = 10 ^ 5 * (2 * B ^ 5) := by ring
    exact Nat.le_of_mul_le_mul_left hmul10 (by positivity)
  nlinarith

end OMA.E358H1

theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3.H1 := by
  classical
  obtain ⟨C, hC0, hS⟩ := OMA.E358H1.sum_primes_log_div_bounds
  have hpi := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hpi_nat : ∀ᶠ x : ℕ in Filter.atTop,
      (Nat.primeCounting x : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
    have hcomp := tendsto_natCast_atTop_atTop.eventually hpi
    filter_upwards [hcomp] with x hx
    simpa [Nat.floor_natCast] using hx
  filter_upwards [Filter.eventually_ge_atTop 10000, hpi_nat, OMA.E358H1.pow_log_eventually_small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (max (100 * (3 * C + 2) + 100) (1000 * (Real.log 4 + 1))))] with
    x hx10000 hpi_le hpow_small hlog_big
  let total (b : ℕ) := ∑ i ∈ Finset.range b, Nat.nth Nat.Prime (i + 1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((Finset.range x) ×ˢ (Finset.range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  change x ≤ 2 * (blocks x).card
  obtain ⟨L, hL_def⟩ : ∃ L, L = Nat.log 2 x + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = Nat.sqrt x := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K, K = s / (16 * L) := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B, B = x - 1 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A, A = B / K := ⟨_, rfl⟩
  have hsq_ge : 100 ≤ s := by rw [hs_def]; exact Nat.le_sqrt.mpr (by omega)
  have hsq_le : s ^ 2 ≤ x := by rw [hs_def]; exact Nat.sqrt_le' x
  have hlt_sq : x < (s + 1) ^ 2 := by rw [hs_def]; exact Nat.lt_succ_sqrt' x
  have hL_pos : 1 ≤ L := by omega
  have hK_pos : 1 ≤ K := by
    rw [hK_def, Nat.le_div_iff_mul_le (by positivity)]
    have hpow2 : (16 * L) ^ 2 ≤ x := by
      have h1 : (16 * L) ^ 2 ≤ (64 * L) ^ 20 := by
        calc
          (16 * L) ^ 2 ≤ (64 * L) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 2
          _ ≤ (64 * L) ^ 20 := Nat.pow_le_pow_right (by omega) (by decide)
      exact h1.trans (by rw [hL_def]; exact hpow_small)
    rw [hs_def]
    exact Nat.le_sqrt.mpr (by simpa [one_mul, pow_two] using hpow2)
  have hK_le_sqrt : K ≤ s := by rw [hK_def]; exact Nat.div_le_self _ _
  have hA_le_64 : A ≤ 64 * s * L := by
    have hK_ge : s ≤ 32 * K * L := by
      have hrem : s < (16 * L) * (K + 1) := by
        rw [hK_def]; exact Nat.lt_mul_div_succ s (by positivity : 0 < 16 * L)
      have hK1 : K + 1 ≤ 2 * K := by omega
      calc
        s ≤ 16 * L * (K + 1) := hrem.le
        _ ≤ 16 * L * (2 * K) := Nat.mul_le_mul_left _ hK1
        _ = 32 * K * L := by ring
    have hx_le : B ≤ 2 * s ^ 2 := by
      have hsq1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      have h2s : 2 * s + 1 ≤ s ^ 2 := by nlinarith
      omega
    rw [hA_def, Nat.div_le_iff_le_mul_add_pred hK_pos]
    calc
      B ≤ 2 * s ^ 2 := hx_le
      _ = 2 * s * s := by ring
      _ ≤ 2 * s * (32 * K * L) := Nat.mul_le_mul_left _ hK_ge
      _ = K * (64 * s * L) := by ring
      _ ≤ K * (64 * s * L) + (K - 1) := Nat.le_add_right _ _
  have hB_ge : x ≤ 2 * B := by omega
  have h5_sq : 2 * (64 * L) ^ 9 ≤ s := by
    rw [hs_def]
    apply Nat.le_sqrt.mpr
    rw [← pow_two]
    have h4a : 4 ≤ (64 * L) ^ 2 := by
      have : 64 ≤ 64 * L := by omega
      nlinarith only [this]
    calc (2 * (64 * L) ^ 9) ^ 2 = 4 * (64 * L) ^ 18 := by ring
      _ ≤ (64 * L) ^ 2 * (64 * L) ^ 18 := Nat.mul_le_mul_right _ h4a
      _ = (64 * L) ^ 20 := by ring
      _ ≤ x := by rw [hL_def]; exact hpow_small
  have hA9_le_B5 : A ^ 9 ≤ B ^ 5 :=
    OMA.E358H1.A_pow9_le_B_pow5 A B x L s hx10000 hB_def hsq_le hA_le_64 h5_sq
  have hA_ge_4sqrt : 4 * s * L ≤ A := by
    have h1 : 16 * L * K ≤ s := by
      rw [hK_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have hB_half : s ^ 2 ≤ 2 * B + 2 := by omega
    have h2' : 16 * s * L * K ≤ 2 * B + 2 := by
      calc 16 * s * L * K = (16 * L * K) * s := by ring
        _ ≤ s * s := Nat.mul_le_mul_right _ h1
        _ = s ^ 2 := by ring
        _ ≤ 2 * B + 2 := hB_half
    have h3 : 8 * s * L * K ≤ B + 1 := by
      have h16 : 2 * (8 * s * L * K) ≤ 2 * (B + 1) := by linarith only [h2']
      omega
    have hrem : B < (A + 1) * K := by
      rw [hA_def, Nat.mul_comm]; exact Nat.lt_mul_div_succ B hK_pos
    have hAK : 8 * s * L * K ≤ (A + 1) * K := by omega
    have h4 : 8 * s * L ≤ A + 1 := Nat.le_of_mul_le_mul_right hAK hK_pos
    have h5 : 4 * s * L + 1 ≤ 8 * s * L := by nlinarith only [hsq_ge, hL_pos]
    omega
  have hA_ge_400 : 400 ≤ A := by
    have : 4 * 100 * 1 ≤ 4 * s * L := by nlinarith only [hsq_ge, hL_pos]
    omega
  have hA_le_B : A ≤ B := by rw [hA_def]; exact Nat.div_le_self _ _
  have hA_ge_sqrt : s ≤ A := by
    calc s ≤ 4 * s * L := by nlinarith only [hsq_ge, hL_pos]
      _ ≤ A := hA_ge_4sqrt
  have hK_le_piA : K ≤ Nat.primeCounting A := by
    have hpiA := Chebyshev.pi_ge A
    have hA_R : (400 : ℝ) ≤ A := by exact_mod_cast hA_ge_400
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith only [hA_R])
    have hlogA1 : Real.log ((A : ℝ) + 1) ≤ (A : ℝ) * Real.log 2 / 2 := by
      have hA1_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
      have hrp := Real.log_le_rpow_div hA1_pos.le (ε := 1 / 2) (by norm_num)
      have hsq : ((A : ℝ) + 1) ^ (1 / 2 : ℝ) = Real.sqrt ((A : ℝ) + 1) :=
        (Real.sqrt_eq_rpow _).symm
      rw [hsq] at hrp
      have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hsq_le : 2 * Real.sqrt ((A : ℝ) + 1) ≤ 0.3 * (A : ℝ) := by
        have h1 : (2 * Real.sqrt ((A : ℝ) + 1)) ^ 2 ≤ (0.3 * (A : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hA1_pos.le]
          nlinarith only [hA_R]
        nlinarith only [h1, hA_R, Real.sqrt_nonneg ((A : ℝ) + 1)]
      have hdiv : 2 * Real.sqrt ((A : ℝ) + 1) =
          Real.sqrt ((A : ℝ) + 1) / (1 / 2 : ℝ) := by ring
      nlinarith only [hrp, hsq_le, hdiv, hlog2, hA_R]
    have hlogA_le_x : Real.log (A : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      have hx2 : x < 2 ^ L := by rw [hL_def]; exact Nat.lt_pow_succ_log_self (by decide) x
      have hAx : A ≤ x := hA_le_B.trans (by omega)
      have h1 : Real.log (A : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (hAx.trans_lt hx2).le)
      simpa [Real.log_pow] using h1
    have hnum_pos : 0 ≤ (A : ℝ) * Real.log 2 / 2 := by positivity
    have hdiv1 : ((A : ℝ) * Real.log 2 / 2) / ((L : ℝ) * Real.log 2) ≤
        ((A : ℝ) * Real.log 2 - Real.log ((A : ℝ) + 1)) / Real.log (A : ℝ) := by
      calc ((A : ℝ) * Real.log 2 / 2) / ((L : ℝ) * Real.log 2)
          ≤ ((A : ℝ) * Real.log 2 / 2) / Real.log (A : ℝ) :=
            div_le_div_of_nonneg_left hnum_pos hlogA_pos hlogA_le_x
        _ ≤ ((A : ℝ) * Real.log 2 - Real.log ((A : ℝ) + 1)) / Real.log (A : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hlogA1]) hlogA_pos.le
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hK_le : (K : ℝ) ≤ ((A : ℝ) * Real.log 2 / 2) / ((L : ℝ) * Real.log 2) := by
      have h1 : ((A : ℝ) * Real.log 2 / 2) / ((L : ℝ) * Real.log 2) =
          (A : ℝ) / (2 * (L : ℝ)) := by field_simp [hlog2_ne]
      rw [h1, le_div_iff₀ (by positivity)]
      have hA_R' : 4 * (s : ℝ) * (L : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge_4sqrt
      have hK_R' : (K : ℝ) ≤ (s : ℝ) := by exact_mod_cast hK_le_sqrt
      have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [hA_R', hK_R', hL_R]
    exact_mod_cast (hK_le.trans hdiv1).trans hpiA
  have hsum_inv : (0.52 : ℝ) ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hIoc := OMA.E358H1.sum_inv_primes_Ioc A B (by omega) hA_le_B C hC0 hS
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
    have hratio : (9 : ℝ) / 5 ≤ Real.log (B : ℝ) / Real.log (A : ℝ) := by
      rw [le_div_iff₀ hlogA_pos]
      have h1 : Real.log ((A : ℝ) ^ 9) ≤ Real.log ((B : ℝ) ^ 5) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hA9_le_B5)
      rw [Real.log_pow, Real.log_pow] at h1
      norm_num at h1
      linarith only [h1]
    have hlog_ratio : (11 : ℝ) / 20 < Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
      OMA.E358H1.log_nine_fifths_gt.trans_le (Real.log_le_log (by norm_num) hratio)
    have hlogA_big : 50 * (3 * C + 2) ≤ Real.log (A : ℝ) := by
      have h1 : (x : ℝ) ≤ (A : ℝ) ^ 2 * 4 := by
        have hxA : x ≤ 4 * s ^ 2 := by nlinarith only [hlt_sq, hsq_ge]
        have hsqA : s ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hA_ge_sqrt 2
        have hxA2 : x ≤ A ^ 2 * 4 := by nlinarith only [hxA, hsqA]
        exact_mod_cast hxA2
      have h2 : Real.log (x : ℝ) ≤ 2 * Real.log (A : ℝ) + Real.log 4 := by
        have h := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
        norm_num at h
        linarith only [h]
      have h3 : 100 * (3 * C + 2) + 100 ≤ Real.log (x : ℝ) :=
        le_trans (le_max_left _ _) hlog_big
      have h4 : Real.log 4 < 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith only [this, Real.log_two_lt_d9]
      linarith only [h2, h3, h4]
    have herr1 : (3 * C + 2) / Real.log (A : ℝ) ≤ 1 / 50 := by
      rw [div_le_iff₀ hlogA_pos]
      linarith only [hlogA_big]
    have herr2 : 1 / ((A : ℝ) - 1) ≤ 1 / 100 := by
      have hA_R : (400 : ℝ) ≤ A := by exact_mod_cast hA_ge_400
      rw [div_le_div_iff₀ (by linarith only [hA_R]) (by norm_num)]
      linarith only [hA_R]
    linarith only [hIoc, hlog_ratio, herr1, herr2]
  let S_p := (Finset.Ioc A B).filter Nat.Prime
  let dom := S_p.sigma (fun p => Finset.Icc 1 (B / p))
  let φ : (Σ p : ℕ, ℕ) → ℕ × ℕ := fun z => (Nat.count Nat.Prime z.1 - z.2, Nat.count Nat.Prime z.1)
  have hmaps : ∀ z ∈ dom, φ z ∈ blocks x := by
    intro z hz
    obtain ⟨hp_mem, hk_mem⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hpA, hpB⟩ := Finset.mem_Ioc.mp hp_Ioc
    obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk_mem
    have hk_lt_K : z.2 ≤ K := by
      have hlt : B < (A + 1) * K := by rw [hA_def, Nat.mul_comm]; exact Nat.lt_mul_div_succ B hK_pos
      have hp1 : A + 1 ≤ z.1 := by omega
      have hmul : z.2 * (A + 1) ≤ z.2 * z.1 := Nat.mul_le_mul_left _ hp1
      have hmul2 : z.2 * z.1 ≤ B := by
        calc z.2 * z.1 ≤ (B / z.1) * z.1 := Nat.mul_le_mul_right _ hkB
          _ ≤ B := Nat.div_mul_le_self B z.1
      have hmul3 : z.2 * (A + 1) < (A + 1) * K := by omega
      have hmul4 : (A + 1) * z.2 < (A + 1) * K := by simpa [Nat.mul_comm] using hmul3
      have hltK : z.2 < K := Nat.lt_of_mul_lt_mul_left hmul4
      omega
    have hm_ge : K ≤ Nat.count Nat.Prime z.1 := by
      have hpi_eq : Nat.primeCounting A = Nat.count Nat.Prime (A + 1) := rfl
      have hmono : Nat.count Nat.Prime (A + 1) ≤ Nat.count Nat.Prime z.1 :=
        Nat.count_monotone Nat.Prime (by omega)
      omega
    have hm_le_p : Nat.count Nat.Prime z.1 ≤ z.1 := by
      have h := Nat.nth_count hp_prime
      have hge : ∀ r : ℕ, r ≤ Nat.nth Nat.Prime r := by
        intro r
        induction r with
        | zero => omega
        | succ r ih =>
          have hlt : Nat.nth Nat.Prime r < Nat.nth Nat.Prime (r + 1) :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self r)
          omega
      have hge1 := hge (Nat.count Nat.Prime z.1)
      rw [h] at hge1
      exact hge1
    have hb_lt : (φ z).2 < x := by
      change Nat.count Nat.Prime z.1 < x
      omega
    have ha_lt_b : (φ z).1 < (φ z).2 := by
      change Nat.count Nat.Prime z.1 - z.2 < Nat.count Nat.Prime z.1
      omega
    have hweight : weight (φ z) < x := by
      dsimp [weight, total, φ]
      have hsub : Nat.count Nat.Prime z.1 - z.2 ≤ Nat.count Nat.Prime z.1 := Nat.sub_le _ _
      have hadd := Finset.sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i + 1)) hsub
      rw [← hadd, Nat.add_sub_cancel_left]
      have hterm : ∀ i ∈ Finset.Ico (Nat.count Nat.Prime z.1 - z.2) (Nat.count Nat.Prime z.1),
          Nat.nth Nat.Prime (i + 1) ≤ z.1 := by
        intro i hi
        have hi_lt : i < Nat.count Nat.Prime z.1 := (Finset.mem_Ico.mp hi).2
        have hi_le : i + 1 ≤ Nat.count Nat.Prime z.1 := by omega
        calc Nat.nth Nat.Prime (i + 1)
            ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime z.1) :=
              (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hi_le
          _ = z.1 := Nat.nth_count hp_prime
      have hsum_le : ∑ i ∈ Finset.Ico (Nat.count Nat.Prime z.1 - z.2) (Nat.count Nat.Prime z.1),
          Nat.nth Nat.Prime (i + 1) ≤
          (Nat.count Nat.Prime z.1 - (Nat.count Nat.Prime z.1 - z.2)) * z.1 := by
        calc ∑ i ∈ Finset.Ico (Nat.count Nat.Prime z.1 - z.2) (Nat.count Nat.Prime z.1),
              Nat.nth Nat.Prime (i + 1)
            ≤ ∑ _i ∈ Finset.Ico (Nat.count Nat.Prime z.1 - z.2) (Nat.count Nat.Prime z.1), z.1 :=
              Finset.sum_le_sum hterm
          _ = _ := by simp
      have hcard_eq : Nat.count Nat.Prime z.1 - (Nat.count Nat.Prime z.1 - z.2) = z.2 := by omega
      rw [hcard_eq] at hsum_le
      calc ∑ i ∈ Finset.Ico (Nat.count Nat.Prime z.1 - z.2) (Nat.count Nat.Prime z.1),
            Nat.nth Nat.Prime (i + 1)
          ≤ z.2 * z.1 := hsum_le
        _ ≤ (B / z.1) * z.1 := Nat.mul_le_mul_right _ hkB
        _ ≤ B := Nat.div_mul_le_self B z.1
        _ < x := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (ha_lt_b.trans hb_lt), Finset.mem_range.mpr hb_lt⟩, ha_lt_b, hweight⟩
  have hinj : Set.InjOn φ (dom : Set (Σ p : ℕ, ℕ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hp1, hk1⟩ := Finset.mem_sigma.mp hz₁
    obtain ⟨hp2, hk2⟩ := Finset.mem_sigma.mp hz₂
    obtain ⟨_, hp1_prime⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hp2_prime⟩ := Finset.mem_filter.mp hp2
    have hk1' := (Finset.mem_Icc.mp hk1).2
    have hk2' := (Finset.mem_Icc.mp hk2).2
    have hm1 : z₁.2 ≤ Nat.count Nat.Prime z₁.1 := by
      have hlt : B < (A + 1) * K := by rw [hA_def, Nat.mul_comm]; exact Nat.lt_mul_div_succ B hK_pos
      have hp1A : A + 1 ≤ z₁.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1; omega
      have hmul3 : z₁.2 * (A + 1) < (A + 1) * K := by
        calc z₁.2 * (A + 1) ≤ z₁.2 * z₁.1 := Nat.mul_le_mul_left _ hp1A
          _ ≤ (B / z₁.1) * z₁.1 := Nat.mul_le_mul_right _ hk1'
          _ ≤ B := Nat.div_mul_le_self B z₁.1
          _ < (A + 1) * K := hlt
      have hmul4 : (A + 1) * z₁.2 < (A + 1) * K := by simpa [Nat.mul_comm] using hmul3
      have : z₁.2 < K := Nat.lt_of_mul_lt_mul_left hmul4
      have : K ≤ Nat.count Nat.Prime z₁.1 :=
        hK_le_piA.trans (Nat.count_monotone Nat.Prime (by omega))
      omega
    have hm2 : z₂.2 ≤ Nat.count Nat.Prime z₂.1 := by
      have hlt : B < (A + 1) * K := by rw [hA_def, Nat.mul_comm]; exact Nat.lt_mul_div_succ B hK_pos
      have hp2A : A + 1 ≤ z₂.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
      have hmul3 : z₂.2 * (A + 1) < (A + 1) * K := by
        calc z₂.2 * (A + 1) ≤ z₂.2 * z₂.1 := Nat.mul_le_mul_left _ hp2A
          _ ≤ (B / z₂.1) * z₂.1 := Nat.mul_le_mul_right _ hk2'
          _ ≤ B := Nat.div_mul_le_self B z₂.1
          _ < (A + 1) * K := hlt
      have hmul4 : (A + 1) * z₂.2 < (A + 1) * K := by simpa [Nat.mul_comm] using hmul3
      have : z₂.2 < K := Nat.lt_of_mul_lt_mul_left hmul4
      have : K ≤ Nat.count Nat.Prime z₂.1 :=
        hK_le_piA.trans (Nat.count_monotone Nat.Prime (by omega))
      omega
    have he1 : (φ z₁).1 = (φ z₂).1 := congrArg Prod.fst heq
    have he2 : (φ z₁).2 = (φ z₂).2 := congrArg Prod.snd heq
    change Nat.count Nat.Prime z₁.1 = Nat.count Nat.Prime z₂.1 at he2
    have hp_eq : z₁.1 = z₂.1 := by
      rw [← Nat.nth_count hp1_prime, ← Nat.nth_count hp2_prime, he2]
    have hk_eq : z₁.2 = z₂.2 := by
      change Nat.count Nat.Prime z₁.1 - z₁.2 = Nat.count Nat.Prime z₂.1 - z₂.2 at he1
      omega
    cases z₁; cases z₂; simp only at hp_eq hk_eq; subst hp_eq; subst hk_eq; rfl
  have hcard_dom : dom.card ≤ (blocks x).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hdom_eq : dom.card = ∑ p ∈ S_p, (B / p) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Nat.card_Icc]
  have hsum_R : (0.5 : ℝ) * (x : ℝ) ≤ ((dom.card : ℕ) : ℝ) := by
    rw [hdom_eq, Nat.cast_sum]
    have hdiv_ge : ∑ p ∈ S_p, ((B : ℝ) / (p : ℝ) - 1) ≤ ∑ p ∈ S_p, ((B / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
      have hlt : B < (B / p + 1) * p := by
        simpa [Nat.add_mul, one_mul] using Nat.lt_div_mul_add hp_pos
      have hltR : (B : ℝ) ≤ ((B / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hlt.le
      have hdiv := (div_le_iff₀ hpR).mpr hltR
      linarith only [hdiv]
    have hsplit : ∑ p ∈ S_p, ((B : ℝ) / (p : ℝ) - 1) =
        (B : ℝ) * (∑ p ∈ S_p, (1 : ℝ) / (p : ℝ)) - (S_p.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    have hSp_le : S_p.card ≤ Nat.primeCounting x := by
      have hpi_eq : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
        simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [hpi_eq]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      have hpB := (Finset.mem_Ioc.mp hpI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    have hpi_small : (Nat.primeCounting x : ℝ) ≤ 0.001 * (x : ℝ) := by
      have hlogx : 1000 * (Real.log 4 + 1) ≤ Real.log (x : ℝ) :=
        le_trans (le_max_right _ _) hlog_big
      have hlogx_pos : 0 < Real.log (x : ℝ) := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith only [this, hlogx]
      have h1 : (Real.log 4 + 1) * (x : ℝ) / Real.log (x : ℝ) ≤ 0.001 * (x : ℝ) := by
        rw [div_le_iff₀ hlogx_pos]
        nlinarith only [hlogx]
      linarith only [hpi_le, h1]
    have hB_R : 0.99 * (x : ℝ) ≤ (B : ℝ) := by
      have hxR : (10000 : ℝ) ≤ x := by exact_mod_cast hx10000
      have hBeq : (B : ℝ) = (x : ℝ) - 1 := by
        rw [hB_def, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
      linarith only [hxR, hBeq]
    have hSp_R : (S_p.card : ℝ) ≤ 0.001 * (x : ℝ) :=
      le_trans (by exact_mod_cast hSp_le) hpi_small
    have hmul : 0.52 * (0.99 * (x : ℝ)) ≤ (B : ℝ) * ∑ p ∈ S_p, (1 : ℝ) / (p : ℝ) := by
      calc 0.52 * (0.99 * (x : ℝ)) ≤ 0.52 * (B : ℝ) := by nlinarith only [hB_R]
        _ ≤ (∑ p ∈ S_p, (1 : ℝ) / (p : ℝ)) * (B : ℝ) :=
            mul_le_mul_of_nonneg_right hsum_inv (Nat.cast_nonneg B)
        _ = (B : ℝ) * ∑ p ∈ S_p, (1 : ℝ) / (p : ℝ) := mul_comm _ _
    have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    linarith only [hdiv_ge, hsplit, hSp_R, hmul, hx_nonneg]
  have h2 : (x : ℝ) ≤ 2 * ((blocks x).card : ℝ) := by
    have : ((dom.card : ℕ) : ℝ) ≤ ((blocks x).card : ℝ) := by exact_mod_cast hcard_dom
    linarith only [hsum_R, this]
  exact_mod_cast h2
